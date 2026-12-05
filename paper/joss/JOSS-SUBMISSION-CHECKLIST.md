# JOSS Submission Checklist & Ready-to-Paste Form (`graviton-cert v1.8.0`)

Submit at: **https://joss.theoj.org/papers/new**

## Pre-Flight Checklist (All Verified Passing)
- [x] **OSI-Approved Open Source License:** `LICENSE` (MIT)
- [x] **Citation Metadata:** `CITATION.cff` (v1.8.0, ORCID `0009-0005-4331-0409`, DOI `10.5281/zenodo.24570906`)
- [x] **Community Guidelines:** `CONTRIBUTING.md` (contribution workflow, verification standard, issue reporting, support)
- [x] **Automated Test Suite:** `tests/run_tests.py` + GitHub Actions CI `.github/workflows/verify.yml`
- [x] **Statement of Need & Paper:** `paper/joss/paper.md` (~1,000 words, within JOSS guidelines) + `paper/joss/paper.bib`
- [x] **Zero-Warning Clean Build:** `lake build && lake exe graviton-cert` (`154/154` proofs, `0 sorryAx`, `0 custom axioms`)
- [x] **Archived Release:** GitHub Release `v1.8.0` (`https://github.com/GravitonR/graviton-cert/releases/tag/v1.8.0`)

## Form Fields (Copy-Paste)
- **Title:** `graviton-cert: Zero-Dependency Lean 4 Epistemic Verification for Physics, Cryptography, Neuroscience, and AI Safety`
- **Repository URL:** `https://github.com/GravitonR/graviton-cert`
- **Software Version:** `v1.8.0`
- **Paper Path:** `paper/joss/paper.md`
- **Author:** Inam Haq (`ORCID: 0009-0005-4331-0409`, Graviton Research Foundation)
- **Suggested Subject Track:** Formal Methods / Computational Physics / Interdisciplinary Research Software
- **Message to Editors:**
  > `graviton-cert` is a zero-dependency Lean 4.36 epistemic verification harness (154 kernel-checked theorems across 17 studies, 0 `sorryAx`, 0 custom axioms, <30s clean build) paired with zero-dependency Python 3 empirical confrontation auditors (118-subject clinical EEG validation, Google Willow 105Q real-hardware QEC shot verification, live FIPS 203/204 PQC ecosystem scanning, Eöt-Wash/MICROSCOPE fifth-force checks, and holographic `[[5,1,3]]` subregion duality). Running `lake build && lake exe graviton-cert && python3 tests/run_tests.py` reproduces the entire verification ledger offline.
