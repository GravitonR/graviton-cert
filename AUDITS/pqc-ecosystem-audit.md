# Live CNSA 2.0 Post-Quantum Cryptography Ecosystem Audit (FIPS 203 ML-KEM · FIPS 204 ML-DSA · HQC)

> **Audited UTC:** `2026-12-05T04:32:11Z` · **Targets Audited:** `15/15` (C, Rust & Go) · **Lines Scanned:** `6,699` · **Static Findings:** `0`

| Standard | Lang | Production Library | Source File | Lines | Findings | CT Arithmetic Note | Status |
| :--- | :---: | :--- | :--- | :---: | :---: | :---: | :---: |
| FIPS 203 (ML-KEM) | `C` | OpenSSL (master) | `crypto/ml_kem/ml_kem.c` | 2531 | `0` | — | **AUDITED** |
| FIPS 203 (ML-KEM) | `C` | PQClean ML-KEM-768 (reduce) | `crypto_kem/ml-kem-768/clean/reduce.c` | 41 | `0` | — | **AUDITED** |
| FIPS 203 (ML-KEM) | `C` | PQClean ML-KEM-768 (kem) | `crypto_kem/ml-kem-768/clean/kem.c` | 164 | `0` | — | **AUDITED** |
| NIST HQC | `C` | PQClean HQC-128 (kem) | `crypto_kem/hqc-128/clean/kem.c` | 138 | `0` | — | **AUDITED** |
| NIST HQC | `C` | PQClean HQC-128 (reed_muller) | `crypto_kem/hqc-128/clean/reed_muller.c` | 193 | `0` | — | **AUDITED** |
| FIPS 203 (ML-KEM) | `Rust` | RustCrypto ml-kem (compress) | `ml-kem/src/compress.rs` | 192 | `0` | — | **AUDITED** |
| FIPS 203 (ML-KEM) | `Rust` | RustCrypto ml-kem (decap) | `ml-kem/src/decapsulation_key.rs` | 335 | `0` | — | **AUDITED** |
| FIPS 204 (ML-DSA) | `C` | OpenSSL ML-DSA (sign) | `crypto/ml_dsa/ml_dsa_sign.c` | 586 | `0` | Shift-mult CT `decompose` | **AUDITED** |
| FIPS 204 (ML-DSA) | `C` | OpenSSL ML-DSA (sample) | `crypto/ml_dsa/ml_dsa_sample.c` | 447 | `0` | — | **AUDITED** |
| FIPS 204 (ML-DSA) | `C` | PQClean ML-DSA-65 (sign) | `crypto_sign/ml-dsa-65/clean/sign.c` | 407 | `0` | Shift-mult CT `decompose` | **AUDITED** |
| FIPS 204 (ML-DSA) | `C` | PQClean ML-DSA-65 (rounding) | `crypto_sign/ml-dsa-65/clean/rounding.c` | 92 | `0` | Shift-mult CT `decompose` | **AUDITED** |
| FIPS 204 (ML-DSA) | `Rust` | RustCrypto ml-dsa (lib) | `ml-dsa/src/lib.rs` | 580 | `0` | — | **AUDITED** |
| FIPS 204 (ML-DSA) | `Rust` | RustCrypto ml-dsa (hint) | `ml-dsa/src/hint.rs` | 336 | `0` | Shift-mult CT `decompose` | **AUDITED** |
| FIPS 204 (ML-DSA) | `Go` | Cloudflare CIRCL ML-DSA-65 (sign) | `sign/mldsa/mldsa65/internal/dilithium.go` | 515 | `0` | Shift-mult CT `decompose` | **AUDITED** |
| FIPS 204 (ML-DSA) | `Go` | Cloudflare CIRCL ML-DSA-65 (rounding) | `sign/mldsa/mldsa65/internal/rounding.go` | 142 | `0` | Shift-mult CT `decompose` | **AUDITED** |

## Detailed Findings
- Zero high-severity KyberSlash division, ML-DSA secret-modulo (`decompose`/`power2round`), weak PRNG (`rand()`/`math/rand`), naive XOR combiner, or implicit-rejection regex hits across all audited C, Rust, and Go production files.

> **Epistemic Boundary (`HQC-GATE-02` / `HQC-GATE-03`):** Source-level static scanning catches secret-dependent `/` or `%` expressions, weak RNG calls, and naive combiners, but does not verify downstream compiler assembly output (`udiv`/`sdiv` codegen) or physical power/EM side-channel masking.
