# Real-Hardware QEC Verification: Google Quantum AI 105-Qubit Willow Surface Code (`QEC-01`–`QEC-06`)

> **Audited UTC:** `2026-12-05T04:40:55Z` · **Source Dataset:** Google Quantum AI (*Nature* 2024, Zenodo [`10.5281/zenodo.13273331`](https://doi.org/10.5281/zenodo.13273331))
> **Scope:** `48` hardware memory experiments (`6` central Willow patches: `3× d=3`, `2× d=5`, `1× d=7`; `X` & `Z` bases; cycles `r = 10, 30, 50, 90`), **`2,400,000` real superconducting chip shots per decoder** (`7,200,000` total decoded shot checks) streamed directly from raw `.b8` bitfiles.

## 1. Independent Below-Threshold Scaling Verification (`ε_d` and `Λ = ε_d / ε_{d+2}`)

| Decoder Pathway | `ε₃` (per cycle) | `ε₅` (per cycle) | `ε₇` (per cycle) | `Λ₃→₅` | `Λ₅→₇` | Geometric `Λ` | Fit `R²` (`d=7`) | Below Threshold? |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Harmony (Tensor/Belief + RL prior) | `1.015%` | `0.459%` | `0.228%` | `2.210×` | `2.012×` | **`2.109×`** | `0.98677` | **PASS (`Λ > 1`)** |
| Correlated MWPM + RL prior | `1.044%` | `0.485%` | `0.240%` | `2.155×` | `2.017×` | **`2.084×`** | `0.98917` | **PASS (`Λ > 1`)** |
| Libra Real-Time + RL prior | `0.994%` | `0.425%` | `0.197%` | `2.336×` | `2.158×` | **`2.245×`** | `0.98983` | **PASS (`Λ > 1`)** |

## 2. Raw Hardware Logical Error Probability `p_L(r)` by Cycle Depth (Harmony + RL Prior)

| Cycle Depth `r` | `d=3` (`3` patches, `300k` shots) | `d=5` (`2` patches, `200k` shots) | `d=7` (`1` patch, `100k` shots) |
| :---: | :---: | :---: | :---: |
| `r = 10` | `7.845%` | `3.179%` | `1.372%` |
| `r = 30` | `20.536%` | `11.623%` | `5.572%` |
| `r = 50` | `28.066%` | `14.802%` | `8.053%` |
| `r = 90` | `41.838%` | `27.933%` | `16.393%` |

## 3. Raw Stabilizer Syndrome Defect Rates (`detection_events.b8`, `r = 10`, `X` Basis)

| Patch | Distance | Stabilizers (`d²-1`) | Hardware Shots | Detector Samples | Mean Defect Fraction |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `d3_at_q6_7` | `d=3` | `8` | `50,000` | `4,000,000` | **`6.85%`** |
| `d5_at_q6_5` | `d=5` | `24` | `50,000` | `12,000,000` | **`6.80%`** |
| `d7_at_q6_7` | `d=7` | `48` | `50,000` | `24,000,000` | **`7.33%`** |

> **Epistemic Boundary (`QEC-GATE-01` / `QEC-GATE-02`):** This audit independently reproduces Google Willow's below-threshold exponential error suppression (`Λ > 2×` per distance step) directly from the raw superconducting `.b8` bitfiles. Reaching cryptographic fault tolerance (`ε ~ 10⁻¹²` for Shor factoring) still requires scaling past correlated cosmic-ray / leakage burst error floors (~`10⁻⁶`–`10⁻⁷`) and real-time multi-qubit logical gates (`T`-magic-state distillation / lattice surgery).
