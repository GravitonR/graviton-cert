# `graviton-cert`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24570906.svg)](https://doi.org/10.5281/zenodo.24570906)

**Boundary-Explicit Science in Lean 4** — an open-source framework and kernel-verified research ledger from the [Graviton Research Foundation](https://gravitonresearch.org).

- **Working Paper 03 Preprint DOI (Warped 5D Gravity):** https://doi.org/10.5281/zenodo.24571255 (all versions: https://doi.org/10.5281/zenodo.24571254)
- **Working Paper 04 Preprint DOI (Post-Quantum HQC & Hybrid KEM):** https://doi.org/10.5281/zenodo.24576927 (all versions: https://doi.org/10.5281/zenodo.24576926)
- **Working Paper 05 Preprint DOI (Biophysical Quantum-to-Neuron Gates):** https://doi.org/10.5281/zenodo.24577879 (all versions: https://doi.org/10.5281/zenodo.24577878)
- **Working Paper 06 Preprint DOI (Relational Temporal Binding Theory, v1.5.0):** https://doi.org/10.5281/zenodo.24852632 (all versions: https://doi.org/10.5281/zenodo.24598696)
- **Empirical Clinical EEG Preprint DOI (118-Subject IMRaD Benchmark):** https://doi.org/10.5281/zenodo.24853492 (all versions: https://doi.org/10.5281/zenodo.24853491)
- **Working Paper 07 Preprint DOI (Classical-Quantum Gravity Nonlocality, v1.10.0):** https://doi.org/10.5281/zenodo.25513294 (all versions: https://doi.org/10.5281/zenodo.25513293; PDF: [`paper/graviton-working-paper-07.pdf`](paper/graviton-working-paper-07.pdf); web: https://gravitonresearch.org/writing/cq-gravity-nonlocality/)
- **Working Paper 08 Preprint DOI (Local-Noise No-Go & Zero-Smearing CQ Gravity, v1.11.0):** https://doi.org/10.5281/zenodo.25555074 (all versions: https://doi.org/10.5281/zenodo.25555073; PDF: [`paper/graviton-working-paper-08.pdf`](paper/graviton-working-paper-08.pdf); web: https://gravitonresearch.org/writing/cq-gravity-capacity/)
- **Software Archive DOI (`graviton-cert`):** https://doi.org/10.5281/zenodo.24570906 (all versions: https://doi.org/10.5281/zenodo.24570905)
- **Live Kernel Audit Ledger:** https://gravitonresearch.org/#kernel-audit
- **Repository:** https://github.com/GravitonR/graviton-cert
- **License:** MIT

> *"We want researchers to be able to explain both what their methods reveal and where those methods stop."*

## What Makes This Different

Most formalization efforts either build general textbook libraries (like `Mathlib` or `Physlib`) or ship untrusted floating-point Python scripts beside research prose.

`graviton-cert` sits at the **research-note layer**: every study compiles into a **machine-checked Epistemic Manifest** directly from Lean 4's kernel (`Lean.collectAxioms`), explicitly separating:

1. **Kernel-Verified Claims** — theorems, null benchmarks, algebraic repairs, and exclusion bounds verified with **zero `sorryAx`** and **zero custom axioms**.
2. **Explicit Assumptions** — the exact physical regime, idealizations, or numerical scope required.
3. **Explicit Non-Claims (`does_not_establish`)** — what the proof formally does *not* prove.
4. **Open Empirical Gates** — unmeasured biological, physical, or theoretical obligations that mathematics alone cannot close.

## Included Certified Studies (v1.11.0 — 190/190 Kernel-Verified Claims across 19 Studies)

All active research lines on `gravitonresearch.org` are formally verified with zero external dependencies beyond Lean 4's core kernel (`0 sorryAx`, `0 custom axioms`, zero floating-point proofs):

| Study | Domain | Key Machine-Checked Results |
| :--- | :--- | :--- |
| **`RelationalTemporalBinding`** (29 claims) | Theoretical Neuroscience / Consciousness (Working Paper 06) | **Relational Temporal Binding Theory (RTBT)**: continuous-time Wilson–Cowan Lyapunov stability & critical slowing down (`RTBT-28`); exact Fisher Information & Cramér–Rao variance floor (`RTBT-29`); Laplacian Fiedler connectivity (`RTBT-23`); axonal conduction delay horizon (`RTBT-24`); Kelz–Proekt anesthesia hysteresis (`RTBT-25`); Bell-singlet quantum no-signaling (`RTBT-26`); data-processing SNR contraction (`RTBT-27`); Participation Ratio `D_eff` excluding thermostats/seizures (`RTBT-19`); refractory saturation (`RTBT-20`); heterogeneous connectomes (`RTBT-21`); cerebellum/feedforward exclusion (`RTBT-13`); REM/locked-in covert binding (`RTBT-14`); split-brain callosotomy (`RTBT-15`); finite-`N` scaling (`RTBT-16`); 20 W ATP floor (`RTBT-10`); and μs→100 ms chemical spin bridge (`RTBT-17`). Paired with continuous-time SDE + Lempel–Ziv PCI simulator [`tools/rtbt-dynamics-sim.py`](tools/rtbt-dynamics-sim.py), 14-case benchmark [`tools/rtbt-benchmark.py`](tools/rtbt-benchmark.py), and [`paper/graviton-working-paper-06.pdf`](paper/graviton-working-paper-06.pdf). |
| **`NeuralQuantumAssembly`** (7 claims) | Quantum Neurobiology / Cortical Assemblies (Working Paper 06) | Micro-to-macro obstructions & COGITATE-style protocols: No-Free-Coupling partial-trace invariance (`NQA-01`); Correlated-Noise Cortical Assembly Ceiling (`SNR_pop² < SNR₁²/ρ` for all `N ≥ 1`, `NQA-02`); recurrent loop shared-noise SNR invariance & readout-floor boost (`NQA-03`); bracketed 3-isotope (`¹²⁸Xe/¹²⁹Xe/¹³⁰Xe`) linear-mass confound cancellation (`NQA-04`); non-Markovian spin-yield memory bound (`NQA-05`); exact two-arm pre-registration sample-size equivalence (`NQA-06`); 4-way `AdversarialProtocolClassifier` (`NQA-07`). Paired with executable simulator [`tools/bioquantum-sim.py`](tools/bioquantum-sim.py). |
| **`BioQuantumGates`** (6 claims) | Quantum Biology / Computational Neuroscience (Working Paper 05) | Machine-checked Three-Gate standard for quantum-brain claims: 310 K decoherence separation (`≥ 10¹¹×` charge gap vs. radical-pair & `³¹P` spin windows, `BQ-01`); Johnson–Nyquist thermal noise variance `σ_I² = 4k_B T Δf / R_m` & SNR exclusion (`BQ-02`); nanoscale microdomain inverse-volume amplification & exact exclusion ceiling `V_max = |g'|ΔN / δ_y` closing `SC-04`'s caveat (`BQ-03`); matched-SAR Larmor RF confound cancellation (`BQ-04`); nonlinear LIF firing-threshold margin (`BQ-05`); executable `QuantumNeuralAcceptanceGate` quarantining the Hard Problem (`BQ-06`, `BQ-GATE-01`). Paired with Working Paper 05 PDF [`paper/graviton-working-paper-05.pdf`](paper/graviton-working-paper-05.pdf). |
| **`PostQuantumAgentAuth`** (7 claims) | Post-Quantum Protocol & AI Agent Security (`PQ-Guard`) | Merkle-batched PQ capability delegation strictly beating per-call `ML-DSA-65` signing (`>13×` wire savings at 64 calls, `PQA-01`); transitive monotone spend/expiry/bitmask attenuation (`PQA-02`); pre-execution authority firewall & replay-nonce double-spend blocking (`PQA-03`–`04`); hybrid `Ed25519 + ML-DSA` anti-downgrade (`PQA-05`); TLS 1.3 `ML-DSA-65`/`ML-KEM-768` MTU fragmentation bounds (`PQA-06`); executable `PQGuardAcceptanceGate` (`PQA-07`). Paired with linear-budget upgraded [`tools/pq-auth.py`](tools/pq-auth.py), [`tools/pq-probe.py`](tools/pq-probe.py), standalone zero-dependency Python + TypeScript MCP middleware [`packages/pq-guard/`](packages/pq-guard/), and live interactive sandbox https://gravitonresearch.org/writing/post-quantum-agent-auth/. |
| **`PostQuantumHQC`** (10 claims) | Post-Quantum Crypto (NIST HQC / FIPS 203 & 204) | Exact `𝔽₂[X]/⟨Xⁿ-1⟩` quasi-cyclic ring laws (`HQC-01`); exact HQC decryption noise cancellation & Hamming-weight ceiling (`HQC-02`–`04`); official NIST HQC-128/192/256 MDS geometry & padding slack (`5, 11, 37` bits, `HQC-05`); formal `CVE-2025-48946` implicit-rejection collision & full-ciphertext binding fix (`HQC-06`); broken XOR combiner vs. X-Wing `MAL-BIND` & anti-downgrade (`HQC-07`–`08`); Anti-KyberSlash branchless `cmov` & division-free ML-KEM Barrett reduction (`q=3329, m=20158`, catching unsigned `20159` underflow, `HQC-09`); executable `PQCImplementationAcceptanceGate` (`HQC-10`). Paired with [`tools/pqc-audit.py`](tools/pqc-audit.py), live 15-file FIPS 203 ML-KEM / FIPS 204 ML-DSA / HQC audit across OpenSSL, PQClean, RustCrypto & Cloudflare CIRCL (C, Rust & Go; `6,699` lines, `0` findings) [`tools/pqc-ecosystem-audit.py`](tools/pqc-ecosystem-audit.py) ([`AUDITS/pqc-ecosystem-audit.md`](AUDITS/pqc-ecosystem-audit.md)), and Working Paper 04 PDF [`paper/graviton-working-paper-04.pdf`](paper/graviton-working-paper-04.pdf). |
| **`QuantumErrorCorrection`** (8 claims) | Quantum Error Correction (`QEC-Bridge`) | Universal binary symplectic Pauli laws (`QEC-01`); CSS orthogonality `H_X H_Z^T = 0` & stabilizer invisibility (`QEC-02`–`03`); complete in-kernel Steane `[[7,1,3]]` (exhaustive distance-3 proof over all 128 errors, `QEC-04`) & Shor `[[9,1,3]]` (`QEC-05`); verified in-kernel `𝔽₂` Gaussian elimination kernel preservation (`QEC-06`); decoder syndrome consistency vs. silent logical symmetry-trap witness (`QEC-07`); executable `QECBridgeAcceptanceGate` (`QEC-08`). Paired with [`tools/qec-bridge.py`](tools/qec-bridge.py), Willow $d=3,5,7$ + IBM Gross `[[144,12,12]]` algebraic verifier [`tools/qec-hardware-audit.py`](tools/qec-hardware-audit.py) ([`AUDITS/qec-hardware-audit.md`](AUDITS/qec-hardware-audit.md)), and real-hardware Google Willow 105-qubit `.b8` bitfile verifier (`7.2M` decoded shots from Zenodo `10.5281/zenodo.13273331`, reproducing `Λ = 2.08–2.25×` below threshold) [`tools/willow-real-data-audit.py`](tools/willow-real-data-audit.py) ([`AUDITS/willow-real-data-audit.md`](AUDITS/willow-real-data-audit.md)). |
| **`TimelessGravity`** (12 claims) | Quantum Gravity / Linearized GR | Pure-gauge Riemann vanishing (`R^(1)_{abcd} = 0`, all 256 components); contracted 4D Bianchi identity (`∂^μ G^(1)_{μν} = 0`); ADM Fierz–Pauli uniqueness (`c₂ = 1`); de Sitter Higuchi ghost bound (`μ² ≥ 2Λ/3`); unified quadratic ghost filter; exact partially massless scalar gauge invariance iff `μ² = 2Λ/3`. |
| **`GeometricMatter`** (15 claims) | Warped 5D Gravity, Chiral Orbifolds & Gauge Emergence | Constructive emergence of `U(1)` Maxwell curvature & field equations (`2 R̂^(1)_{5ν} = -∂^μ F_{μν} = 0`); `5 = 2+2+1` ghost-free split; relativistic rest mass & auto Fierz–Pauli; warped exponential hierarchy (`GM-07`); Goldberger–Wise stabilization & Yukawa fifth-force screening (`GM-08`); full KK-tower Higuchi survival (`GM-09`); non-Abelian `SU(2)` Yang–Mills algebra (`GM-10`); relational clock–mass duality (`GM-11`); **Phase 4:** 5D $S^1/\mathbb{Z}_2$ orbifold chiral fermion projection (`GM-12`), Standard Model $SU(3)\times SU(2)\times U(1)_Y$ chiral anomaly cancellation + hypercharge uniqueness (`GM-13`), exponential bulk fermion Yukawa localization (`GM-14`), and cubic-screened Eöt-Wash/MICROSCOPE survival (`GM-15`). Paired with [`tools/fifth-force-audit.py`](tools/fifth-force-audit.py) ([`AUDITS/fifth-force-audit.md`](AUDITS/fifth-force-audit.md)) and [`paper/main.tex`](paper/main.tex). |
| **`PageWootters`** (6 claims) | Quantum Foundations / Relational Time | Universal constraint annihilation `𝒞|Ψ_n⟩ = 0` (`n ≥ 1`); exact conditional phase-state recovery; qutrit noise discrimination `(2/9)(V²-1)² cos 2θ`; universal clock-bandwidth backreaction law `‖𝒞_λ|Ψ_{m+1}⟩‖² = λ² m(m-1)(m²+1)/30` (`PW-06`). |
| **`NullConeGravity`** (5 claims) | Independent External Paper Audit | Independent Lean 4 & epistemic audit of `arXiv:2611.34924` (Raychaudhuri area ceiling, boost correlator attenuation, cycle-grouping variance & sign gap, unconditional trace finiteness, 4D harmonic/radial degeneracy) + 4 explicit open gates ([`AUDITS/arXiv-2611.34924.md`](AUDITS/arXiv-2611.34924.md)). |
| **`SpinChemistry`** (5 claims) | Quantum Biology / Kinetics | Exact steady-state & SI-unit accounting; opposite-shift antisymmetry; **Universal Pathway Exclusion Theorem** (`|Δŷ| ≤ G_max F_max B_Φ / k_min < δ_y`); 4 typed open wet-lab `EmpiricalGate`s. |
| **`CircadianTiming`** (4 claims) | Circadian Psychophysics / Timing Reliability | Scale-invariance of `CV²`; universal Kuramoto bounds `0 ≤ R_φ² ≤ 1`; statistical identifiability of `κ > 0`; tier classifier soundness (`CT-04`); paired with **ChronoScope** (`/lab/chronoscope/`). |
| **`ObservationWindow`** (7 claims, 0 open gates) | Quantum Many-Body Dynamics | Exact 4-qubit Majorana Clifford algebra (64 pairs); spectator conservation across all 35 quartic terms; exact 4-block 2×2 Clifford reduction; **zero-floating-point rational-interval proof** of the window sign reversal between `[12,24]` and `[36,48]` (`propext` only). |
| **`GodelOntological`** (12 claims) | Formal Philosophy / Higher-Order S5 Modal Logic & Information Theory | Zero-dependency Lean 4 formalization of Kripke S5 modal logic (`GO-01`), Kurt Gödel's (1970) & Dana Scott's (1972) ontological proof (`GO-02`–`05`) + Monotheism/Leibniz uniqueness (`GO-09`), Benzmüller–Woltzenlogel Paleo's 1970 inconsistency proof (`GO-06`), Sobel's (1987) Modal Collapse (`GO-07`) + 1-world witness (`GO-08`), C. Anthony Anderson's (1990) non-collapsing fix + explicit 2-world contingent countermodel (`GO-10`), and a formal **Modal Information-Theoretic Phase Transition**: proving Gödel–Scott forces exact `Var(X) = 0` for every rational observable over accessible worlds (`GO-11`) while dropping a single logical arrow (`←` in `A1`) preserves `□ ∃ x, GodlikeA x` with `Var(X) = 1 > 0` (`GO-12`). |
| **`AISafetyConstraints`** (10 claims) | AI Safety / Formal Verification / Agent Authority | Zero-dependency Lean 4 formalization of AI safety boundaries: instrumental shutdown resistance (`AIS-01`), Hadfield-Menell Off-Switch Game + noisy-human Bayes threshold (`AIS-02`), overconfidence cliff (`AIS-03`), extremal Goodhart collapse (`AIS-04`) vs. trust-region regret ceiling (`AIS-05`), multi-step trace reference-monitor isolation (`AIS-06`), arbitrary `N`-hop capability delegation (`AIS-07`), Asimov flat-rule deadlock vs. lexicographic safety (`AIS-08`), explicit **budget-amplification exploit** against naive `AIS-07` (`$100 → $200`, `AIS-09`), and **Linear Conservation-of-Budget Multi-Agent Runtime Invariant** proving `poolSum active + spent ≤ B₀` across arbitrary split/spend/revoke/replay traces (`AIS-10`). |
| **`ArrowImpossibility`** (5 claims) | Social Choice Theory / RLHF AI Alignment | Complete, from-scratch, zero-Mathlib Lean 4 proof of **Kenneth Arrow's (1951) Impossibility Theorem** via Geanakoplos's (2005) Extremal Lemma (`ARR-01`), discrete switching Pivotal Voter (`ARR-02`), off-`b` dictatorship (`ARR-03`), full general dictatorship for any finite `N` voters and `|A| ≥ 3` outcomes (`ARR-04`), plus its multi-annotator **RLHF impossibility corollary** and an explicit 3-annotator **Condorcet cycle** breaking majority transitivity (`ARR-05`). |
| **`QECSpacetimeClock`** (6 claims) | Quantum Gravity / Holographic QEC / Relational Time | **The QEC-Spacetime Clock Bridge**: binary symplectic laws of the holographic `[[5,1,3]]` perfect code (`QSC-01`), exhaustive kernel verification across all `1,024` 5-qubit Paulis proving exact `d = 3` (`QSC-02`), subregion duality & finite no-cloning across all `32` boundary bipartitions (`QSC-03`), discrete Ryu–Takayanagi complementarity (`QSC-04`), two-sided QEC-Spacetime Clock Horizon bridging `PW-06` backreaction to below-threshold suppression (`QSC-05`), and direct instantiation on real Google Willow 105Q hardware error rates (`M = 98, 217, 438` ticks at `d = 3, 5, 7`, `QSC-06`). Paired with [`tools/qec-spacetime-audit.py`](tools/qec-spacetime-audit.py) ([`AUDITS/qec-spacetime-audit.md`](AUDITS/qec-spacetime-audit.md)). |
| **`ClassicalQuantumGravity`** (22 claims) | Quantum Gravity / Bell Nonlocality / Quantum Foundations (Working Paper 07) | **Two-Branch Ceilings & Multi-Branch Tsirelson-Bound Nonlocality in Continuous Markovian CQ Gravity**: DD trade-off AM-GM floor (`CQG-01`), saturated-boundary dephasing reduction (`CQG-02`), symmetric/asymmetric entanglement thresholds (`CQG-03..04`), Verstraete weight bound (`CQG-05..06`), bilinear unit-square reduction & the three cubic positivity identities proving `F_3 <= 1` and `S_CHSH <= 2` for all passive `K = 2` states (`CQG-07..12`), exact `s -> 0+` SLOCC normal-form identities (`CQG-13..15`), Gaussian CV entanglement/steering thresholds (`CQG-16..18`), exhaustive CHSH (16-case) & CGLMP_3 (81-case) LHV bounds (`CQG-19..20`), and the two-scale `K = M^2` coarse-phase factorization & inductive Schmidt-rank sum `M(2M^2+1)/3` (`CQG-21..22`). Paired with [`tools/cq-gravity-audit.py`](tools/cq-gravity-audit.py), [`AUDITS/cq-gravity-audit.json`](AUDITS/cq-gravity-audit.json), [`AUDITS/cq-gravity-audit.md`](AUDITS/cq-gravity-audit.md), and [`paper/graviton-working-paper-07.pdf`](paper/graviton-working-paper-07.pdf). |
| **`CQGravityCapacity`** (14 claims) | Quantum Gravity / Operator Theory / Bell Nonlocality (Working Paper 08) | **Local-Noise No-Go, Geometric Capacity Thresholds & Zero-Smearing Bell Nonlocality in Continuous Markovian CQ Gravity**: inductive complex-vector disjoint-support norm law & cross-imaginary cancellation (`CQC-01..02`), exact sum-of-squares identity and unconditional CPPT positivity for spatially local CQ gravity (`lam0 * W0 >= 1`, `CQC-03..04`), momentum-space pointwise determinant (`CQC-05`), congruence monotonicity `D >= gamma_D D_*` (`CQC-06`), Schur-complement & Gaussian-recoil CPPT equivalence (`CQC-07..08`), closed-form bispherical equal- and unequal-ball CPPT laws (`D/R >= 3/sqrt(2)`, exact mass-conserving `D_*/R = 2.035824`, `CQC-09..10`), Newton shell-theorem touching-sphere obstruction `5/12 < 1/sqrt(2)` (`CQC-11`), zero-smearing parallel-plate threshold (`CQC-12`), crystal nuclear-graininess scaling (`5.40e-7 < 10^-6`, `CQC-13`), and Gaussian-overlap AM-GM minimization (`CQC-14`). Paired with [`tools/cq-gravity-capacity-audit.py`](tools/cq-gravity-capacity-audit.py), [`AUDITS/cq-gravity-capacity-audit.json`](AUDITS/cq-gravity-capacity-audit.json), [`AUDITS/cq-gravity-capacity-audit.md`](AUDITS/cq-gravity-capacity-audit.md), and [`paper/graviton-working-paper-08.pdf`](paper/graviton-working-paper-08.pdf). |

## Preprint, PDF & JOSS Peer-Review Package

- **Compiled Preprint PDF:** [`paper/graviton-working-paper-03.pdf`](paper/graviton-working-paper-03.pdf) (also hosted live at https://gravitonresearch.org/writing/geometric-origin-of-matter/graviton-working-paper-03.pdf)
- **Working Paper 07 PDF & LaTeX Source:** [`paper/graviton-working-paper-07.pdf`](paper/graviton-working-paper-07.pdf) ([LaTeX source](paper/cq-gravity-nonlocality/paper.tex), also hosted live at https://gravitonresearch.org/writing/cq-gravity-nonlocality/)
- **Working Paper 08 PDF & LaTeX Source:** [`paper/graviton-working-paper-08.pdf`](paper/graviton-working-paper-08.pdf) ([LaTeX source](paper/cq-gravity-capacity/paper.tex), also hosted live at https://gravitonresearch.org/writing/cq-gravity-capacity/)
- **arXiv LaTeX Source:** [`paper/main.tex`](paper/main.tex) (*Machine-Checked Obstructions and Constructive Geometric Matter Emergence in Warped 5D Relational Gravity*)
- **Pure-Neuroscience 118-Subject Clinical EEG IMRaD Preprint:** [`paper/eeg-biomarker/graviton-eeg-imrad-118-subjects.pdf`](paper/eeg-biomarker/graviton-eeg-imrad-118-subjects.pdf) ([LaTeX source](paper/eeg-biomarker/eeg-imrad.tex))
- **JOSS Submission Package:** [`paper/joss/paper.md`](paper/joss/paper.md) + [`paper/joss/paper.bib`](paper/joss/paper.bib)
- **Submission & Distribution Guide:** [`paper/ARXIV-SUBMISSION-GUIDE.md`](paper/ARXIV-SUBMISSION-GUIDE.md)
- **Live Interactive Paper:** https://gravitonresearch.org/writing/geometric-origin-of-matter/

## Quickstart

Requires [Lean 4](https://lean-lang.org) (`v4.36.0`, managed via `elan`).

```bash
# 1. Build and kernel-verify every theorem
lake build

# 2. Run the kernel axiom auditor & generate epistemic-manifest.json + VERIFICATION.md
lake exe graviton-cert
```

If any registered claim introduces `sorry`, a missing declaration, or an unapproved custom axiom, `lake exe graviton-cert` exits with a non-zero status code—making it directly usable as **CI/CD for scientific truth**.

## Open-Source Human EEG Biomarker Analyzer (`tools/rtbt-eeg-analyzer.py`)

Zero-dependency Python 3 analyzer implementing RTBT's exact formal biomarkers directly on standard `.edf` / `.edf+` and multi-channel `.csv` human EEG recordings (with built-in HTTP byte-range streaming for public PhysioNet EDF datasets):

- **Effective Dimensionality (`D_eff`, `D_eff/N`) & Spatial Redundancy (`rho`)** — exact covariance Participation Ratio (`RTBT-19`, `RTBT-07`, `RTBT-16`)
- **Graph Laplacian Fiedler Connectivity (`lambda_2`)** — exact Jacobi eigensolver on unnormalized and normalized functional Laplacians (`RTBT-23`)
- **Cortical Autocorrelation Timescale (`tau_1e`, `tau_int`)** — Wiener–Khinchin FFT decay time capturing critical slowing down (`RTBT-28`)
- **Spatiotemporal Lempel–Ziv Complexity (`LZ76` / `LZc`)** — exact Kaspar–Schuster / Schartner et al. (2015) complexity on FFT-Hilbert analytic envelopes (`RTBT-22`)

```bash
# Run the reproducible 3-dataset, 7-state public human EEG benchmark directly from PhysioNet
python3 tools/rtbt-eeg-analyzer.py --physionet-demo

# Track a real-time sliding-window trajectory across a CHB-MIT clinical seizure (onset 2996s, offset 3036s)
python3 tools/rtbt-eeg-analyzer.py \
  --url https://physionet.org/files/chbmit/1.0.0/chb01/chb01_03.edf \
  --start 2970 --duration 85 --window 15 --step 10

# Analyze any local .edf or multi-channel .csv human EEG recording
python3 tools/rtbt-eeg-analyzer.py path/to/recording.edf --start 0 --duration 20 --json
python3 tools/rtbt-eeg-analyzer.py path/to/recording.csv --sfreq 250 --duration 20

# Reproduce the 101-subject (268-epoch) PhysioNet benchmark (118 subjects / 333 epochs with OpenNeuro anesthesia & propofol)
python3 tools/rtbt-cohort-benchmark.py --n-hmc 45 --n-chb 24 --n-mmidb 35

# Reproduce the OpenNeuro general anesthesia & controlled propofol sedation audits
python3 tools/rtbt-anesthesia-benchmark.py
python3 tools/rtbt-propofol-benchmark.py
```

See the complete 5-cohort (`N = 72` real human subjects, `210` EEG epochs) empirical audit reports:
- [AUDITS/rtbt-cohort-validation.md](AUDITS/rtbt-cohort-validation.md) — PhysioNet HMC Sleep (`N=20`: Wake vs. N3 AUROC `0.914`, $p = 3.81 \times 10^{-6}$; Covert REM vs. N3 `RTBT-14` AUROC `0.946`, $p = 3.81 \times 10^{-6}$), EEGMMIDB (`N=20`, Eyes-Closed `20/20`), and CHB-MIT Epilepsy (`N=15` + honest failure-mode audit).
- [AUDITS/rtbt-anesthesia-validation.md](AUDITS/rtbt-anesthesia-validation.md) — OpenNeuro `ds004541` Surgical General Anesthesia (`N=7`: `pre-LOC` vs. `pre-ROC` spectral entropy neural inertia asymmetry `6/7`, $d_z = +1.04$, $p = 0.0469$).
- [AUDITS/rtbt-propofol-validation.md](AUDITS/rtbt-propofol-validation.md) — OpenNeuro `ds005620` Controlled Propofol Sedation (`N=10`, Bajwa et al. 2024: dreaming-preserved vs. deep slow-wave collapse bifurcation + light-propofol beta shift).

> **Epistemic Quarantine (`RTBT-GATE-01`):** Research biomarker tool only — not a medical device or clinical diagnostic instrument, and makes no claim to measure subjective qualia. Uncleaned ocular blink artifacts in eyes-open frontal EEG can elevate `1–4 Hz` delta power independently of consciousness state.

## License

MIT License — Graviton Research Foundation.
