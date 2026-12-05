#!/usr/bin/env python3
"""
pqc-ecosystem-audit.py — Graviton Research Foundation (graviton-cert)
Live Upstream CNSA 2.0 Post-Quantum Cryptography Ecosystem Audit (HQC-06..HQC-10).

Fetches live upstream source files directly from public production PQC repositories
via GitHub raw HTTPS (OpenSSL ML-KEM, PQClean ML-KEM-768 & HQC-128, RustCrypto ML-KEM)
and runs Graviton's machine-checked HQC/ML-KEM implementation rules:
  - KyberSlash secret-dependent division/modulo (`/` or `%`, HQC-09)
  - Unsigned Barrett multiplier check (`20158` floor vs. `20159` underflow, HQC-09)
  - CVE-2025-48946 ciphertext-bound implicit rejection (HQC-06)
  - Naive XOR hybrid combiner & classical downgrade flags (HQC-07, HQC-08)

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
    {
        "project": "OpenSSL (master)",
        "repo": "openssl/openssl",
        "path": "crypto/ml_kem/ml_kem.c",
        "url": "https://raw.githubusercontent.com/openssl/openssl/master/crypto/ml_kem/ml_kem.c",
    },
    {
        "project": "PQClean ML-KEM-768 (clean)",
        "repo": "PQClean/PQClean",
        "path": "crypto_kem/ml-kem-768/clean/reduce.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_kem/ml-kem-768/clean/reduce.c",
    },
    {
        "project": "PQClean ML-KEM-768 (kem)",
        "repo": "PQClean/PQClean",
        "path": "crypto_kem/ml-kem-768/clean/kem.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_kem/ml-kem-768/clean/kem.c",
    },
    {
        "project": "PQClean HQC-128 (kem)",
        "repo": "PQClean/PQClean",
        "path": "crypto_kem/hqc-128/clean/kem.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_kem/hqc-128/clean/kem.c",
    },
    {
        "project": "PQClean HQC-128 (reed_muller)",
        "repo": "PQClean/PQClean",
        "path": "crypto_kem/hqc-128/clean/reed_muller.c",
        "url": "https://raw.githubusercontent.com/PQClean/PQClean/master/crypto_kem/hqc-128/clean/reed_muller.c",
    },
    {
        "project": "RustCrypto ml-kem (compress)",
        "repo": "RustCrypto/KEMs",
        "path": "ml-kem/src/compress.rs",
        "url": "https://raw.githubusercontent.com/RustCrypto/KEMs/master/ml-kem/src/compress.rs",
    },
    {
        "project": "RustCrypto ml-kem (decap)",
        "repo": "RustCrypto/KEMs",
        "path": "ml-kem/src/decapsulation_key.rs",
        "url": "https://raw.githubusercontent.com/RustCrypto/KEMs/master/ml-kem/src/decapsulation_key.rs",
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
        for rule in pqc.RULES:
            m = rule["pattern"].search(raw)
            if m:
                # Ignore compile-time C array size declarations like `uint8_t message[DEGREE / 8]`
                if rule["id"] == "PQC-DIV-KYBERSLASH" and re.search(r"\[[^\]]*[/%][^\]]*\]", raw):
                    continue
                findings.append({
                    "rule_id": rule["id"],
                    "theorem_ref": rule["theorem_ref"],
                    "severity": rule["severity"],
                    "line": lineno,
                    "snippet": s[:120],
                })
    # Inspect Barrett multiplier constants if present (HQC-09: 20159 signed vs 20158 unsigned)
    has_20159 = bool(re.search(r"\b20159\b", text))
    has_20158 = bool(re.search(r"\b20158\b", text))
    return {
        "lines": len(lines),
        "finding_count": len(findings),
        "findings": findings[:12],
        "barrett_20159_signed_present": has_20159,
        "barrett_20158_unsigned_present": has_20158,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Live CNSA 2.0 upstream PQC source audit.")
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    parser.add_argument("--out-json", default=os.path.join(root, "AUDITS", "pqc-ecosystem-audit.json"))
    parser.add_argument("--out-md", default=os.path.join(root, "AUDITS", "pqc-ecosystem-audit.md"))
    args = parser.parse_args()

    results = []
    for t in TARGETS:
        try:
            src = fetch_text(t["url"])
            res = audit_source_text(src, t["path"])
            res.update({"project": t["project"], "repo": t["repo"], "path": t["path"], "status": "AUDITED"})
        except Exception as exc:
            res = {
                "project": t["project"], "repo": t["repo"], "path": t["path"],
                "status": "FETCH_ERROR", "error": str(exc), "lines": 0, "finding_count": 0, "findings": [],
            }
        results.append(res)

    stamp = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    report = {
        "title": "Live CNSA 2.0 Open-Source PQC Ecosystem Audit (HQC-06..HQC-10)",
        "audited_utc": stamp,
        "targets_audited": sum(1 for r in results if r["status"] == "AUDITED"),
        "total_lines_scanned": sum(r["lines"] for r in results),
        "total_findings": sum(r["finding_count"] for r in results),
        "results": results,
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.out_json)), exist_ok=True)
    with open(args.out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    md = [
        "# Live CNSA 2.0 Post-Quantum Cryptography Ecosystem Audit (`HQC-06`–`HQC-10`)",
        "",
        f"> **Audited UTC:** `{stamp}` · **Targets Audited:** `{report['targets_audited']}/{len(TARGETS)}` · **Lines Scanned:** `{report['total_lines_scanned']}` · **Static Findings:** `{report['total_findings']}`",
        "",
        "| Production Library | Source File | Lines | Static Findings | Barrett Const (`20159`/`20158`) | Status |",
        "| :--- | :--- | :---: | :---: | :---: | :---: |",
    ]
    for r in results:
        bconst = (
            "20159 (signed)" if r.get("barrett_20159_signed_present")
            else ("20158 (unsigned)" if r.get("barrett_20158_unsigned_present") else "—")
        )
        md.append(
            f"| {r['project']} | `{r['path']}` | {r['lines']} | `{r['finding_count']}` | {bconst} | **{r['status']}** |"
        )

    flagged = [r for r in results if r["finding_count"] > 0]
    if flagged:
        md += ["", "## Detailed Findings (Manual Review Notes)"]
        for r in flagged:
            for fl in r["findings"]:
                md.append(f"- `{r['repo']}/{r['path']}:{fl['line']}` (`{fl['rule_id']}`, `{fl['theorem_ref']}`): `{fl['snippet']}`")
    else:
        md += ["", "## Detailed Findings", "- Zero high-severity KyberSlash division, naive XOR combiner, or implicit-rejection regex hits across audited production files."]

    md += [
        "",
        "> **Epistemic Boundary (`HQC-GATE-02` / `HQC-GATE-03`):** Source-level static scanning catches obvious secret-dependent `/` or `%` expressions and naive combiners, but does not verify downstream compiler assembly output or physical power/EM side-channel masking.",
    ]

    with open(args.out_md, "w", encoding="utf-8") as f:
        f.write("\n".join(md) + "\n")

    print("\n".join(md))
    return 0


if __name__ == "__main__":
    sys.exit(main())
