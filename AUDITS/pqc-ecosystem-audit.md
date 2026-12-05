# Live CNSA 2.0 Post-Quantum Cryptography Ecosystem Audit (`HQC-06`–`HQC-10`)

> **Audited UTC:** `2026-12-05T04:14:13Z` · **Targets Audited:** `7/7` · **Lines Scanned:** `3594` · **Static Findings:** `0`

| Production Library | Source File | Lines | Static Findings | Barrett Const (`20159`/`20158`) | Status |
| :--- | :--- | :---: | :---: | :---: | :---: |
| OpenSSL (master) | `crypto/ml_kem/ml_kem.c` | 2531 | `0` | — | **AUDITED** |
| PQClean ML-KEM-768 (clean) | `crypto_kem/ml-kem-768/clean/reduce.c` | 41 | `0` | — | **AUDITED** |
| PQClean ML-KEM-768 (kem) | `crypto_kem/ml-kem-768/clean/kem.c` | 164 | `0` | — | **AUDITED** |
| PQClean HQC-128 (kem) | `crypto_kem/hqc-128/clean/kem.c` | 138 | `0` | — | **AUDITED** |
| PQClean HQC-128 (reed_muller) | `crypto_kem/hqc-128/clean/reed_muller.c` | 193 | `0` | — | **AUDITED** |
| RustCrypto ml-kem (compress) | `ml-kem/src/compress.rs` | 192 | `0` | — | **AUDITED** |
| RustCrypto ml-kem (decap) | `ml-kem/src/decapsulation_key.rs` | 335 | `0` | — | **AUDITED** |

## Detailed Findings
- Zero high-severity KyberSlash division, naive XOR combiner, or implicit-rejection regex hits across audited production files.

> **Epistemic Boundary (`HQC-GATE-02` / `HQC-GATE-03`):** Source-level static scanning catches obvious secret-dependent `/` or `%` expressions and naive combiners, but does not verify downstream compiler assembly output or physical power/EM side-channel masking.
