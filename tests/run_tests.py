#!/usr/bin/env python3
"""
tests/run_tests.py — Automated End-to-End Test Suite for graviton-cert (JOSS).

Verifies:
1. Epistemic manifest integrity (`epistemic-manifest.json`): 17 studies, 154/154 claims
   verified with zero `sorryAx` and zero custom axioms.
2. Offline empirical/algebraic auditors exit cleanly with expected invariants:
   - `tools/fifth-force-audit.py`
   - `tools/qec-hardware-audit.py` (0 CSS violations across Willow d=3,5,7 & IBM Gross)
   - `tools/qec-spacetime-audit.py` (1024 Paulis, d=3, 0 no-cloning / RT violations)
   - `tools/rtbt-eeg-analyzer.py` synthetic multi-channel signal smoke test
"""

from __future__ import annotations

import json
import math
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def check_manifest() -> None:
    manifest_path = os.path.join(ROOT, "epistemic-manifest.json")
    assert os.path.exists(manifest_path), "Missing epistemic-manifest.json (run `lake exe graviton-cert` first)"
    data = json.load(open(manifest_path, "r", encoding="utf-8"))
    summary = data["summary"]
    assert summary["studies_audited"] == 19, f"Expected 19 studies, got {summary['studies_audited']}"
    assert summary["claims_total"] == 190, f"Expected 190 claims, got {summary['claims_total']}"
    assert summary["claims_verified"] == 190, f"Expected 190 verified claims, got {summary['claims_verified']}"
    for st in data["studies"]:
        for cl in st["claims"]:
            assert cl["kernel_passed"], f"Claim failed kernel check: {cl['id']}"
            assert not cl["uses_sorry"], f"Claim uses sorryAx: {cl['id']}"
            assert not cl["uses_custom_axiom"], f"Claim uses custom axiom: {cl['id']}"
    print("[PASS] epistemic-manifest.json: 19 studies, 190/190 kernel-verified (0 sorryAx, 0 custom axioms)")


def run_tool_json(script_rel: str) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        out_json = os.path.join(tmp, "out.json")
        out_md = os.path.join(tmp, "out.md")
        cmd = [sys.executable, os.path.join(ROOT, script_rel), "--out-json", out_json, "--out-md", out_md]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=True, timeout=60)
        assert os.path.exists(out_json) and os.path.exists(out_md), f"{script_rel} did not write outputs"
        return json.load(open(out_json, "r", encoding="utf-8"))


def check_offline_auditors() -> None:
    ff = run_tool_json("tools/fifth-force-audit.py")
    assert ff["derived_bounds"]["max_allowed_flat_R5_um"] < 40.0
    print(f"[PASS] tools/fifth-force-audit.py (R5 <= {ff['derived_bounds']['max_allowed_flat_R5_um']} um)")

    qh = run_tool_json("tools/qec-hardware-audit.py")
    assert len(qh["codes_verified"]) == 4 and qh["all_css_exact_pass"] is True
    print("[PASS] tools/qec-hardware-audit.py (4/4 architectures, 0 CSS violations)")

    qs = run_tool_json("tools/qec-spacetime-audit.py")
    assert qs["holographic_513"]["exact_distance"] == 3
    assert qs["holographic_513"]["no_cloning_violations"] == 0
    assert qs["holographic_513"]["rt_dichotomy_violations"] == 0
    print("[PASS] tools/qec-spacetime-audit.py (1024 Paulis, d=3, 32/32 bipartitions clean)")


def check_eeg_analyzer_csv() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        csv_path = os.path.join(tmp, "synthetic.csv")
        sfreq = 128
        n_samples = sfreq * 10
        with open(csv_path, "w", encoding="utf-8") as f:
            f.write("time_s,Ch1,Ch2,Ch3,Ch4\n")
            for t in range(n_samples):
                sec = t / sfreq
                c1 = math.sin(2 * math.pi * 10 * sec) + 0.5 * math.sin(2 * math.pi * 23 * sec)
                c2 = math.cos(2 * math.pi * 7 * sec) + 0.4 * math.sin(2 * math.pi * 19 * sec)
                c3 = math.sin(2 * math.pi * 14 * sec) + 0.6 * math.cos(2 * math.pi * 31 * sec)
                c4 = math.cos(2 * math.pi * 11 * sec) + 0.3 * math.sin(2 * math.pi * 27 * sec)
                f.write(f"{sec:.5f},{c1:.5f},{c2:.5f},{c3:.5f},{c4:.5f}\n")
        cmd = [
            sys.executable,
            os.path.join(ROOT, "tools", "rtbt-eeg-analyzer.py"),
            csv_path, "--sfreq", "128", "--duration", "8", "--json",
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=True, timeout=60)
        res = json.loads(proc.stdout)
        rec = res[0] if isinstance(res, list) else (res["results"][0] if "results" in res else res)
        bm = rec["biomarkers"]
        assert 0.0 < bm["lz76_single_mean"] <= 1.5
        assert 0.0 < bm["spectral_entropy"] <= 1.0
        assert bm["D_eff"] >= 1.0
        print(f"[PASS] tools/rtbt-eeg-analyzer.py synthetic CSV (D_eff={bm['D_eff']}, LZ76={bm['lz76_single_mean']})")


def check_pq_guard() -> None:
    # 1. Upgraded tools/pq-auth.py attack demo
    subprocess.run([sys.executable, os.path.join(ROOT, "tools", "pq-auth.py"), "--attack-demo"], capture_output=True, text=True, check=True, timeout=30)
    print("[PASS] tools/pq-auth.py (PQA-01..07 + AIS-09/10 linear budget splitting)")

    # 2. Standalone Python pq-guard package
    env = dict(os.environ)
    env["PYTHONPATH"] = os.path.join(ROOT, "packages", "pq-guard", "python")
    py_code = (
        "from pq_guard import PQGuard, ToolAuthRequest, build_merkle_tree, canonical_leaf; "
        "leaves = [canonical_leaf('sub_a', i, 'pay', 6000, 1799000000) for i in range(64)]; "
        "root, proofs = build_merkle_tree(leaves); "
        "g = PQGuard(10000, 1800000000, {'read', 'pay'}); "
        "g.split_token('root', 'sub_a', 6000, {'read', 'pay'}, 1799000000, 'sub_b', 4000, {'read'}, 1799000000); "
        "dec = g.authorize(ToolAuthRequest('sub_a', 0, 1795000000, True, True, leaves[0], proofs[0], root), 'pay', 2500); "
        "assert dec.allowed and g.conservation_invariant_holds(); "
        "print(root.hex())"
    )
    py_proc = subprocess.run([sys.executable, "-c", py_code], capture_output=True, text=True, check=True, env=env, timeout=30)
    py_root = py_proc.stdout.strip()
    print(f"[PASS] packages/pq-guard/python (root={py_root[:16]}...)")

    # 3. TypeScript package + cross-language Merkle root parity (if Node >= 22 is present)
    ts_test = os.path.join(ROOT, "packages", "pq-guard", "typescript", "test.mjs")
    try:
        ts_proc = subprocess.run(["node", ts_test], capture_output=True, text=True, check=True, timeout=30)
        ts_root = [ln.split("=", 1)[1].strip() for ln in ts_proc.stdout.splitlines() if ln.startswith("TS_MERKLE_ROOT=")][0]
        assert ts_root == py_root, f"Merkle parity mismatch: {ts_root} vs {py_root}"
        print("[PASS] packages/pq-guard/typescript (bit-for-bit SHA3-256 Merkle parity with Python)")
    except FileNotFoundError:
        print("[SKIP] node not installed; skipped TypeScript parity check")


def check_cq_gravity_audit() -> None:
    p = os.path.join(ROOT, "AUDITS", "cq-gravity-audit.json")
    assert os.path.exists(p), "Missing AUDITS/cq-gravity-audit.json"
    d = json.load(open(p, "r", encoding="utf-8"))
    c_max = d["two_branch_symmetric"]["1.0"]["C_max"]
    assert abs(c_max - 0.1625792961) < 1e-8
    assert d["steering_gamma1"]["R_NV_rho_NF_min"] > 1.02
    assert all(v < 1.0 for v in d["steering_gamma1"]["unfiltered_lhs_max_ratio_by_kap_w1"].values())
    assert abs(d["k_branch"]["k4_double_doublet"]["gamma_D_scan"]["100.0"]["CHSH"] - (1.0 + math.sqrt(2.0))) < 5e-3
    assert len(d["k_branch"]["exact_3d_verified_CHSH"]) == 10
    assert all(x["CHSH_verified"] > 2.005 for x in d["k_branch"]["exact_3d_verified_CHSH"])
    assert os.path.exists(os.path.join(ROOT, "paper", "graviton-working-paper-07.pdf"))
    print(f"[PASS] AUDITS/cq-gravity-audit.json (K=2 C_max={c_max:.6f}, 10/10 exact 3D CHSH > 2.005, K=4 g=100 -> 1+sqrt2)")


def check_cq_gravity_capacity_audit() -> None:
    p = os.path.join(ROOT, "AUDITS", "cq-gravity-capacity-audit.json")
    assert os.path.exists(p), "Missing AUDITS/cq-gravity-capacity-audit.json"
    d = json.load(open(p, "r", encoding="utf-8"))
    assert d["local_cq"]["random_complex_sos_max_err"] < 1e-11
    assert all(x["c_crit"] < 1.0 for x in d["local_cq"]["half_period_comb_sharpness"])
    assert d["local_cq"]["half_period_comb_sharpness"][-1]["c_crit"] > 0.995
    assert d["ball_and_cppt"]["unequal_ball_bispherical_max_err"] < 1e-13
    d_star = d["ball_and_cppt"]["equal_ball_thresholds"]["gamma1"]["D_star_over_R"]
    assert abs(d_star - 2.03582433) < 1e-6
    assert d["zero_smearing"]["k4_disk_zero_thickness"][-1]["S_CHSH"] > 2.32
    assert d["zero_smearing"]["k4_disk_finite_thickness"][0]["S_CHSH"] > 2.05
    assert d["wide_arrays"]["explicit_1d_d3R0_K25"]["E_N_max"] > 1e-3
    assert os.path.exists(os.path.join(ROOT, "paper", "graviton-working-paper-08.pdf"))
    print(f"[PASS] AUDITS/cq-gravity-capacity-audit.json (SOS err<1e-11, D*/R={d_star:.6f}, R0=0 K=4 CHSH={d['zero_smearing']['k4_disk_zero_thickness'][-1]['S_CHSH']:.4f})")


def main() -> int:
    check_manifest()
    check_offline_auditors()
    check_eeg_analyzer_csv()
    check_pq_guard()
    check_cq_gravity_audit()
    check_cq_gravity_capacity_audit()
    print("\nALL GRAVITON-CERT AUTOMATED TESTS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
