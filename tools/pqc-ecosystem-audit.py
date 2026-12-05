#!/usr/bin/env python3
"""
pqc-ecosystem-audit.py — Graviton Research Foundation (graviton-cert)
Live Upstream CNSA 2.0 Post-Quantum Cryptography Ecosystem Audit (HQC-06..HQC-10).

Fetches live upstream source files directly from public production PQC repositories
via GitHub raw HTTPS across:
  - NIST FIPS 203 (ML-KEM): OpenSSL, PQClean ML-KEM-768, RustCrypto ml-kem
  - NIST FIPS 204 (ML-DSA / Dilithium): OpenSSL, PQClean ML-DSA-65, RustCrypto ml-dsa, Cloudflare CIRCL (Go)
  - NIST Backup KEM (HQC): PQClean HQC-128

Audits against Graviton's machine-checked HQC / ML-KEM / ML-DSA implementation rules:
  - KyberSlash / secret-dependent division or modulo (`/` or `%`, HQC-09)
  - Unsigned Barrett multiplier check (`20158` floor vs. `20159` underflow, HQC-09)
  - CVE-2025-48946 ciphertext-bound implicit rejection (HQC-06)
  - Naive XOR hybrid combiner & classical downgrade flags (HQC-07, HQC-08)
  - ML-DSA non-CSPRNG signing nonce (`rand()`, `math/rand`) & naive secret-norm branching

Zero external dependencies (pure Python 3 stdlib + system curl TLS fallback).
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import re
import ssl
import subprocess
import sys
import urllib.error
import urllib.request
from datetime import datetime, timezone
from typing import Dict, List

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("pqc_audit", os.path.join(SCRIPT_DIR, "pqc-audit.py"))
assert _spec and _spec.loader
pqc = importlib.util.module_from_spec(_spec)
sys.modules["pqc_audit"] = pqc
_spec.loader.exec_module(pqc)


TARGETS = [
    # --- NIST FIPS 203 (ML-KEM) & HQC ---
    {
        "standard": "FIPS 203 (ML-KEM)",
        "lang": "C",
        "project": "OpenSSL (master)",
        "repo": "openssl/openssl",
        "path": "crypto/ml_kem/ml_kem.c",
        "url": "https://raw.githubusercontent.com/openssl/openssl/master/crypto/ml_kem/ml_kem.c",
    },
    {
        "standard": "FIPS 203 (ML-KEM)",
        "lang": "C",
        "project": "PQClean ML-KEM-768 (reduce)",
        "repo": "PQClean/PQClean",
        "path": "crypto_kem/ml-kem-768/clean/reduce.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_kem/ml-kem-768/clean/reduce.c",
    },
    {
        "standard": "FIPS 203 (ML-KEM)",
        "lang": "C",
        "project": "PQClean ML-KEM-768 (kem)",
        "repo": "PQClean/PQClean",
        "path": "crypto_kem/ml-kem-768/clean/kem.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_kem/ml-kem-768/clean/kem.c",
    },
    {
        "standard": "NIST HQC",
        "lang": "C",
        "project": "PQClean HQC-128 (kem)",
        "repo": "PQClean/PQClean",
        "path": "crypto_kem/hqc-128/clean/kem.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_kem/hqc-128/clean/kem.c",
    },
    {
        "standard": "NIST HQC",
        "lang": "C",
        "project": "PQClean HQC-128 (reed_muller)",
        "repo": "PQClean/PQClean",
        "path": "crypto_kem/hqc-128/clean/reed_muller.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_kem/hqc-128/clean/reed_muller.c",
    },
    {
        "standard": "FIPS 203 (ML-KEM)",
        "lang": "Rust",
        "project": "RustCrypto ml-kem (compress)",
        "repo": "RustCrypto/KEMs",
        "path": "ml-kem/src/compress.rs",
        "url": "https://raw.githubusercontent.com/RustCrypto/KEMs/master/ml-kem/src/compress.rs",
    },
    {
        "standard": "FIPS 203 (ML-KEM)",
        "lang": "Rust",
        "project": "RustCrypto ml-kem (decap)",
        "repo": "RustCrypto/KEMs",
        "path": "ml-kem/src/decapsulation_key.rs",
        "url": "https://raw.githubusercontent.com/RustCrypto/KEMs/master/ml-kem/src/decapsulation_key.rs",
    },
    # --- NIST FIPS 204 (ML-DSA / Dilithium) ---
    {
        "standard": "FIPS 204 (ML-DSA)",
        "lang": "C",
        "project": "OpenSSL ML-DSA (sign)",
        "repo": "openssl/openssl",
        "path": "crypto/ml_dsa/ml_dsa_sign.c",
        "url": "https://raw.githubusercontent.com/openssl/openssl/master/crypto/ml_dsa/ml_dsa_sign.c",
    },
    {
        "standard": "FIPS 204 (ML-DSA)",
        "lang": "C",
        "project": "OpenSSL ML-DSA (sample)",
        "repo": "openssl/openssl",
        "path": "crypto/ml_dsa/ml_dsa_sample.c",
        "url": "https://raw.githubusercontent.com/openssl/openssl/master/crypto/ml_dsa/ml_dsa_sample.c",
    },
    {
        "standard": "FIPS 204 (ML-DSA)",
        "lang": "C",
        "project": "PQClean ML-DSA-65 (sign)",
        "repo": "PQClean/PQClean",
        "path": "crypto_sign/ml-dsa-65/clean/sign.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_sign/ml-dsa-65/clean/sign.c",
    },
    {
        "standard": "FIPS 204 (ML-DSA)",
        "lang": "C",
        "project": "PQClean ML-DSA-65 (rounding)",
        "repo": "PQClean/PQClean",
        "path": "crypto_sign/ml-dsa-65/clean/rounding.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_sign/ml-dsa-65/clean/rounding.c",
    },
    {
        "standard": "FIPS 204 (ML-DSA)",
        "lang": "Rust",
        "project": "RustCrypto ml-dsa (lib)",
        "repo": "RustCrypto/signatures",
        "path": "ml-dsa/src/lib.rs",
        "url": "https://raw.githubusercontent.com/RustCrypto/signatures/master/ml-dsa/src/lib.rs",
    },
    {
        "standard": "FIPS 204 (ML-DSA)",
        "lang": "Rust",
        "project": "RustCrypto ml-dsa (hint)",
        "repo": "RustCrypto/signatures",
        "path": "ml-dsa/src/hint.rs",
        "url": "https://raw.githubusercontent.com/RustCrypto/signatures/master/ml-dsa/src/hint.rs",
    },
    {
        "standard": "FIPS 204 (ML-DSA)",
        "lang": "Go",
        "project": "Cloudflare CIRCL ML-DSA-65 (sign)",
        "repo": "cloudflare/circl",
        "path": "sign/mldsa/mldsa65/internal/dilithium.go",
        "url": "https://raw.githubusercontent.com/cloudflare/circl/main/sign/mldsa/mldsa65/internal/dilithium.go",
    },
    {
        "standard": "FIPS 204 (ML-DSA)",
        "lang": "Go",
        "project": "Cloudflare CIRCL ML-DSA-65 (rounding)",
        "repo": "cloudflare/circl",
        "path": "sign/mldsa/mldsa65/internal/rounding.go",
        "url": "https://raw.githubusercontent.com/cloudflare/circl/main/sign/mldsa/mldsa65/internal/rounding.go",
    },
]

# Additional FIPS 204 (ML-DSA) side-channel & nonce safety rules
EXTRA_RULES = [
    {
        "id": "PQC-MLDSA-WEAK-RNG",
        "theorem_ref": "FIPS-204 / HQC-06",
        "severity": "HIGH",
        "pattern": re.compile(r'\b(math/rand|srand\s*\(|(?<![A-Za-z0-9_])rand\s*\()'),
    },
    {
        "id": "PQC-MLDSA-SECRET-DIV",
        "theorem_ref": "HQC-09 (Constant-Time)",
        "severity": "HIGH",
        "pattern": re.compile(r'\b(a0|a1|r0|r1|z|s1|s2|t0|cs1|cs2|y)\b[^;]*[/%]\s*(Q|GAMMA2|2\s*\*\s*GAMMA2|8380417)\b'),
    },
]


def fetch_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "graviton-cert/pqc-ecosystem-audit"})
    try:
        with urllib.request.urlopen(req, timeout=25) as r:
            return r.read().decode("utf-8", errors="ignore")
    except urllib.error.URLError as exc:
        if isinstance(exc.reason, ssl.SSLCertVerificationError):
            proc = subprocess.run(["curl", "-fsSL", url], capture_output=True, check=True, timeout=25)
            return proc.stdout.decode("utf-8", errors="ignore")
        raise


def audit_source_text(text: str, rel_path: str) -> Dict:
    lines = text.splitlines()
    findings: List[Dict] = []
    in_block_comment = False
    all_rules = list(pqc.RULES) + EXTRA_RULES
    for lineno, raw in enumerate(lines, 1):
        s = raw.strip()
        if in_block_comment:
            if "*/" in s:
                in_block_comment = False
            continue
        if s.startswith("/*"):
            if "*/" not in s:
                in_block_comment = True
            continue
        if s.startswith("//") or s.startswith("*") or s.startswith("#"):
            continue
        for rule in all_rules:
            m = rule["pattern"].search(raw)
            if m:
                # Ignore compile-time array size declarations like `uint8_t message[DEGREE / 8]`
                if rule["id"] == "PQC-DIV-KYBERSLASH" and re.search(r"\[[^\]]*[/%][^\]]*\]", raw):
                    continue
                # Ignore Rust doc-test / comment strings or compile-time const expressions
                if s.startswith("const ") or s.startswith("pub const ") or s.startswith("///"):
                    continue
                findings.append({
                    "rule_id": rule["id"],
                    "theorem_ref": rule["theorem_ref"],
                    "severity": rule["severity"],
                    "line": lineno,
                    "snippet": s[:120],
                })
    has_20159 = bool(re.search(r"\b20159\b", text))
    has_20158 = bool(re.search(r"\b20158\b", text))
    has_ct_decomp = bool(re.search(r"(1025|11275|8380417|decompose|power2round|use_hint|make_hint)", text, re.I))
    return {
        "lines": len(lines),
        "finding_count": len(findings),
        "findings": findings[:12],
        "barrett_20159_signed_present": has_20159,
        "barrett_20158_unsigned_present": has_20158,
        "mldsa_ct_arith_present": has_ct_decomp,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Live CNSA 2.0 upstream PQC source audit (FIPS 203, FIPS 204, HQC).")
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    parser.add_argument("--out-json", default=os.path.join(root, "AUDITS", "pqc-ecosystem-audit.json"))
    parser.add_argument("--out-md", default=os.path.join(root, "AUDITS", "pqc-ecosystem-audit.md"))
    args = parser.parse_args()

    results = []
    for t in TARGETS:
        try:
            src = fetch_text(t["url"])
            res = audit_source_text(src, t["path"])
            res.update({
                "standard": t["standard"],
                "lang": t["lang"],
                "project": t["project"],
                "repo": t["repo"],
                "path": t["path"],
                "status": "AUDITED",
            })
        except Exception as exc:
            res = {
                "standard": t["standard"],
                "lang": t["lang"],
                "project": t["project"],
                "repo": t["repo"],
                "path": t["path"],
                "status": "FETCH_ERROR",
                "error": str(exc),
                "lines": 0,
                "finding_count": 0,
                "findings": [],
            }
        results.append(res)

    stamp = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    report = {
        "title": "Live CNSA 2.0 Open-Source PQC Ecosystem Audit (FIPS 203 ML-KEM, FIPS 204 ML-DSA & HQC)",
        "audited_utc": stamp,
        "targets_audited": sum(1 for r in results if r["status"] == "AUDITED"),
        "targets_total": len(TARGETS),
        "total_lines_scanned": sum(r["lines"] for r in results),
        "total_findings": sum(r["finding_count"] for r in results),
        "results": results,
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.out_json)), exist_ok=True)
    with open(args.out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    md = [
        "# Live CNSA 2.0 Post-Quantum Cryptography Ecosystem Audit (FIPS 203 ML-KEM · FIPS 204 ML-DSA · HQC)",
        "",
        f"> **Audited UTC:** `{stamp}` · **Targets Audited:** `{report['targets_audited']}/{len(TARGETS)}` (C, Rust & Go) · **Lines Scanned:** `{report['total_lines_scanned']:,}` · **Static Findings:** `{report['total_findings']}`",
        "",
        "| Standard | Lang | Production Library | Source File | Lines | Findings | CT Arithmetic Note | Status |",
        "| :--- | :---: | :--- | :--- | :---: | :---: | :---: | :---: |",
    ]
    for r in results:
        if r.get("barrett_20159_signed_present"):
            note = "Barrett `20159` (signed)"
        elif r.get("barrett_20158_unsigned_present"):
            note = "Barrett `20158` (unsigned)"
        elif r["standard"].startswith("FIPS 204") and r.get("mldsa_ct_arith_present"):
            note = "Shift-mult CT `decompose`"
        else:
            note = "—"
        md.append(
            f"| {r['standard']} | `{r['lang']}` | {r['project']} | `{r['path']}` | {r['lines']} | `{r['finding_count']}` | {note} | **{r['status']}** |"
        )

    flagged = [r for r in results if r["finding_count"] > 0]
    if flagged:
        md += ["", "## Detailed Findings (Manual Review Notes)"]
        for r in flagged:
            for fl in r["findings"]:
                md.append(f"- `{r['repo']}/{r['path']}:{fl['line']}` (`{fl['rule_id']}`, `{fl['theorem_ref']}`): `{fl['snippet']}`")
    else:
        md += [
            "",
            "## Detailed Findings",
            "- Zero high-severity KyberSlash division, ML-DSA secret-modulo (`decompose`/`power2round`), weak PRNG (`rand()`/`math/rand`), naive XOR combiner, or implicit-rejection regex hits across all audited C, Rust, and Go production files.",
        ]

    md += [
        "",
        "> **Epistemic Boundary (`HQC-GATE-02` / `HQC-GATE-03`):** Source-level static scanning catches secret-dependent `/` or `%` expressions, weak RNG calls, and naive combiners, but does not verify downstream compiler assembly output (`udiv`/`sdiv` codegen) or physical power/EM side-channel masking.",
    ]

    with open(args.out_md, "w", encoding="utf-8") as f:
        f.write("\n".join(md) + "\n")

    print("\n".join(md))
    return 0


if __name__ == "__main__":
    sys.exit(main())
