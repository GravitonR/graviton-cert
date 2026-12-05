---
title: 'graviton-cert: Zero-Dependency Lean 4 Epistemic Verification for Physics, Post-Quantum Cryptography, and Quantitative Neuroscience'
tags:
  - Lean 4
  - formal verification
  - theoretical physics
  - post-quantum cryptography
  - quantum error correction
  - computational neuroscience
  - reproducibility
authors:
  - name: Inam Haq
    orcid: 0009-0005-4331-0409
    affiliation: 1
affiliations:
  - name: Graviton Research Foundation
    index: 1
date: 04 December 2026
bibliography: paper.bib
---

# Summary

`graviton-cert` is an open-source, zero-dependency Lean 4 verification harness and companion scientific auditing toolkit that compiles machine-checked mathematical theorems directly into structured **Epistemic Manifests** (`epistemic-manifest.json` and `VERIFICATION.md`). Rather than building an all-purpose textbook mathematics library, `graviton-cert` operates at the *research-paper and auditing layer*: every certified study binds Lean 4 kernel-verified theorems to explicit physical or security assumptions, explicit non-claims (`does_not_establish`), and typed open empirical or theoretical gates (`open_gates`). Running `lake exe graviton-cert` inspects every registered declaration via `Lean.CollectAxioms.collect`, enforces zero `sorryAx` and zero unapproved custom axioms, and exits with a non-zero status code on any regression—providing continuous integration for scientific rigor.

Version `v1.6.0` [@haq2026gravitoncert] certifies **121 kernel-checked theorems across 13 research studies** with zero external dependencies beyond Lean 4's core library (`v4.36.0`) and zero floating-point proof steps, paired with zero-dependency Python 3 empirical auditors for human clinical EEG (`.edf`, BrainVision `.vhdr`/`.eeg`, `.csv`), fifth-force gravity bounds, post-quantum cryptography (PQC) implementations, and quantum error correction (QEC) stabilizer architectures.

# Statement of Need

Quantitative and theoretical research frequently suffers from three structural gaps:

1. **Unverified algebraic steps and numerical drift:** Conservation laws, ghost exclusions, cryptographic arithmetic bounds, and dynamical stability inequalities are commonly presented only in prose or floating-point scripts, hiding sign slips or unsigned integer underflows.
2. **Epistemic overclaiming:** Even when a theorem is formally true, narrative summaries often blur the boundary between what a model proves and what requires nonlinear theory, hardware codegen checks, or empirical data.
3. **Disconnection between formal proofs and real datasets:** Formalization libraries such as Mathlib [@mathlib2020] provide deep abstract infrastructure, but carry large build footprints and do not pair each theorem with typed scope quarantines (`open_gates`) and executable empirical confrontation scripts.

`graviton-cert` addresses these gaps with a self-contained Lean 4 kernel auditor (`< 30 s` clean build on commodity hardware) coupled directly to zero-dependency Python confrontation suites tested on real public clinical EEG recordings, published fifth-force limits, live upstream PQC source trees, and real QEC hardware check matrices.

# Architecture and Verification Standard

`graviton-cert` separates a compact verification core (`GravitonCert/Core/`) from modular studies (`GravitonCert/Studies/`) and empirical auditors (`tools/`):

- **`GravitonCert/Core/Boundary.lean`**: Typed `StudyCertificate`, `Assumption`, `CertifiedClaim`, and `OpenGate` schemas enforcing explicit `assumptionIds` and `doesNotEstablish` boundaries.
- **`GravitonCert/Core/Inspect.lean`**: Invokes Lean 4's kernel axiom collector on every claim's `leanDecl`, rejecting any `sorryAx` or nonstandard axiom outside `propext`, `Classical.choice`, and `Quot.sound`.
- **`GravitonCert/Core/Interval.lean`**: Exact rational interval arithmetic for zero-floating-point spectral and sign-reversal proofs.

# Certified Studies and Companion Empirical Tools

Release `v1.6.0` certifies **121 theorems across 13 studies** organized into three research pillars:

1. **Gravity & Geometric Origin of Matter (38 theorems, Studies 1, 2, 6, 7):**
   - `TimelessGravity` (`TG-01`–`TG-12`): 256-component linearized 4D Riemann vanishing, contracted Bianchi identity, ADM Fierz–Pauli uniqueness ($c_2 = 1$) [@FierzPauli1939], and de Sitter Higuchi ghost bound ($\mu^2 \ge \frac{2}{3}\Lambda$) [@Higuchi1987].
   - `PageWootters` (`PW-01`–`PW-06`) & `NullConeGravity` (`NC-01`–`NC-05`): Universal $n$-level relational clock backreaction [@PageWootters1983] and independent external preprint audit.
   - `GeometricMatter` (`GM-01`–`GM-15`): Warped 5D vacuum emergence of $U(1)$ Maxwell fields, ghost-free $5 = 2+2+1$ mode split, automatic Fierz–Pauli KK towers, warped hierarchies [@RandallSundrum1999], Goldberger–Wise radion screening [@GoldbergerWise1999], nonlinear $SU(2)$ Yang–Mills invariance, $S^1/\mathbb{Z}_2$ orbifold chiral fermion projection (`GM-12`), Standard Model $SU(3)\times SU(2)\times U(1)_Y$ chiral anomaly cancellation and hypercharge uniqueness (`GM-13`), exponential Yukawa localization (`GM-14`), and cubic-screened Eöt-Wash/MICROSCOPE survival (`GM-15`), paired with `tools/fifth-force-audit.py`.
2. **Post-Quantum Cryptography, QEC & Agent Security (25 theorems, Studies 8, 9, 10):**
   - `PostQuantumHQC` (`HQC-01`–`HQC-10`): Exact $\mathbb{F}_2[X]/\langle X^n - 1\rangle$ NIST HQC algebra, `CVE-2025-48946` ciphertext-bound implicit rejection, X-Wing hybrid `MAL-BIND` security, and division-free Barrett arithmetic (catching unsigned underflow at $m=20159$ vs.\ $20158$), paired with `tools/pqc-audit.py` and `tools/pqc-ecosystem-audit.py` auditing live OpenSSL, PQClean, and RustCrypto sources.
   - `QuantumErrorCorrection` (`QEC-01`–`QEC-08`) & `PostQuantumAgentAuth` (`PQA-01`–`PQA-07`): CSS stabilizer algebra, syndrome-trap soundness, and cryptographic agent-authority invariants, paired with `tools/qec-bridge.py` and `tools/qec-hardware-audit.py` verifying Google Willow rotated surface codes ($d=3,5,7$) and IBM's `[[144,12,12]]` Gross Code [@Bravyi2024].
3. **Quantum Neurobiology & Relational Temporal Binding (58 theorems, Studies 3, 4, 5, 11, 12, 13):**
   - `SpinChemistry` (`SC-01`–`SC-05`), `CircadianTiming` (`CT-01`–`CT-04`), `ObservationWindow` (`OW-01`–`OW-07`), `BioQuantumGates` (`BQ-01`–`BQ-06`), `NeuralQuantumAssembly` (`NQA-01`–`NQA-07`), and `RelationalTemporalBinding` (`RTBT-01`–`RTBT-29`): Continuous-time Wilson–Cowan Lyapunov stability and critical slowing down, Fisher–Cramér–Rao estimation ceilings, two-sided anesthesia/seizure collapse, Kelz–Proekt neural inertia [@Friedman2010], Bell-singlet no-signaling, and bracketed 3-isotope cancellation protocols.
   - Paired with `tools/rtbt-dynamics-sim.py` (continuous-time SDE + Kaspar–Schuster LZ76 PCI [@Casali2013]) and `tools/rtbt-eeg-analyzer.py` (zero-dependency `.edf`/BrainVision/`.csv` EEG analyzer validated across 72 real human subjects / 210 epochs from five PhysioNet and OpenNeuro cohorts, separating Wake vs.\ N3 sleep with AUROC $0.914$ and covert REM vs.\ N3 with AUROC $0.946$, $p = 3.81 \times 10^{-6}$ [@Schartner2015; @Bajwa2024]).

# Reproducibility and Usage

`graviton-cert` requires only Lean 4 (`v4.36.0` via `elan`) and Python 3 (stdlib only):

```bash
git clone https://github.com/GravitonR/graviton-cert.git
cd graviton-cert
lake build && lake exe graviton-cert          # Verify all 121/121 Lean 4 proofs
python3 tools/rtbt-eeg-analyzer.py --physionet-demo
python3 tools/fifth-force-audit.py
python3 tools/qec-hardware-audit.py
python3 tools/pqc-ecosystem-audit.py
```

# References
