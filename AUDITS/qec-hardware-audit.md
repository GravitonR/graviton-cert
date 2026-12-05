# Real-Hardware QEC Stabilizer Algebra & Decoder Audit (`QEC-01`–`QEC-08`)

Exact $\mathbb{F}_2$ algebraic verification of the actual stabilizer architectures deployed in Google Quantum AI's **Willow** ($d=3,5,7$ rotated surface codes) and IBM's **Gross Code** ($[[144,12,12]]$ Bivariate Bicycle qLDPC), paired with greedy syndrome-decoder symmetry-trap testing (`QEC-07`):

| QEC Hardware Architecture | $n$ | $\mathrm{rank}(H_X)$ | $\mathrm{rank}(H_Z)$ | Exact $k$ | Rate $k/n$ | $H_X H_Z^T = 0$ | Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Google Willow/Sycamore Rotated Surface d=3 [[9,1,3]] | 9 | 4 | 4 | **1** | `0.1111` | `0 viol.` | **PASS** |
| Google Willow/Sycamore Rotated Surface d=5 [[25,1,5]] | 25 | 12 | 12 | **1** | `0.0400` | `0 viol.` | **PASS** |
| Google Willow/Sycamore Rotated Surface d=7 [[49,1,7]] | 49 | 24 | 24 | **1** | `0.0204` | `0 viol.` | **PASS** |
| IBM Gross Code Bivariate Bicycle qLDPC [[144,12,12]] | 144 | 66 | 66 | **12** | `0.0833` | `0 viol.` | **PASS** |

## Greedy Decoder vs. Willow-Scale Noise ($p = 0.003$, 2,000 Shots per Distance)
| Surface Code | Syndrome-Inconsistent | Silent Logical Failures | Low-Weight Traps (`wt=1`) |
| :--- | :---: | :---: | :---: |
| Google Willow/Sycamore Rotated Surface d=3 [[9,1,3]] | `0/2000` | `0/2000` | `0` |
| Google Willow/Sycamore Rotated Surface d=5 [[25,1,5]] | `0/2000` | `0/2000` | `0` |
| Google Willow/Sycamore Rotated Surface d=7 [[49,1,7]] | `5/2000` | `0/2000` | `0` |

## Hardware Context
- IBM's exact `[[144, 12, 12]]` Gross Code achieves a **4.08×** higher physical-to-logical encoding rate than a `d=7` rotated surface code (`0.0833` vs `0.0204`) with uniform weight-6 checks (`x_check_weights = z_check_weights = [6]`).
- Notice that on `d=5` and `d=7`, naive greedy bit-flip decoding leaves unresolvable syndrome-inconsistent traps (illustrating why MWPM / BP+OSD post-processing is mandatory in hardware, `QEC-07` / `QEC-GATE-02`).
