# Study 19 Audit: CQ Gravity Local-Noise No-Go, Capacity Thresholds & Zero-Smearing Bell Nonlocality (`CQC-01`..`CQC-14`)

- **Script:** `tools/cq-gravity-capacity-audit.py` (deterministic seed, Python 3 + `numpy`, `scipy`, `matplotlib`)
- **Output:** `AUDITS/cq-gravity-capacity-audit.json`
- **Lean 4 Module:** `GravitonCert/Studies/CQGravityCapacity.lean` (14 theorems, Lean `v4.36.0`, zero external libraries, zero `sorryAx`, zero custom axioms)
- **Working Paper 08:** `paper/graviton-working-paper-08.pdf` (source in `paper/cq-gravity-capacity/`, Preprint DOI: https://doi.org/10.5281/zenodo.25555074)

## Verified Headlines (`gamma_D = 1` unless noted)

| Quantity | Value | Check |
| :--- | :--- | :--- |
| Local CQ sum-of-squares identity error | `<= 1.71e-13` | 200 random 12D complex disjoint vectors (`CQC-03..04`) |
| Local CQ sharpness (half-period comb, `P = 4`) | `c_crit = 0.998398 < 1` | Exact generalized eigensolver, approaches `1^-` |
| Local CQ + Gaussian $g_{R_0}$ overlap cutoffs | `0.588323 R0` (col.), `1.095972 R0` (tr.) | Brent root-finding (`CQC-14`) |
| Two-center bipolar $C_{2,2}^{(0)}$ quadrature error | `8.26e-15` | 60-pt Gauss-Legendre at $D/R = 2.5$ |
| Unequal-ball bispherical $\sigma_{\mathrm{all}} = e^{-\mu/2}$ error | `<= 3.33e-16` | Tested up to $R_2/R_1 = 10$ (`CQC-09..10`) |
| Equal spherical-lab CPPT wall ($R_0 = 0$) | `D_*/R = 2.03582433` (`d_* = 0.035824 R`) | Mass-conserving $\ell \ge 1$; closed-form bound `3/sqrt(2) = 2.121320` |
| Touching uniform spheres ceiling ($R_0 = 0$) | `b/a <= 5/12 = 0.416667` | Newton shell theorem (`CQC-11`) |
| $R_0 = 0$ square plates ($K=2$, $W/d = 12, 20, 30$) | `C_max = 0.0329, 0.0793, 0.1126` | Pixel $1/r$ self-integral; `b/a = 0.7984, 0.8815, 0.9324` |
| Crystal nuclear graininess ($1\,\text{mm} \times 10\,\mu\text{m}$) | `5.40e-7` (`< 1e-6`) | $a_{\mathrm{lat}} = 3\,\text{\AA}$, $r_n = 5\,\text{fm}$ (`CQC-13`) |
| $R_0 = 0$ $K=4$ thin-disk CHSH ($h/d = 0$) | `2.0871` ($R/d=300$), `2.3271` ($R/d=5000$) | 96-pt Gauss-Legendre, exact 16D DP master equation |
| $R_0 = 0$ $K=4$ finite-thickness disk CHSH | `2.0777` ($h/d=0.1$), `2.2530` ($h/d=0.5$) | $R/d = 300, 1500$, strictly plane-separated |
| Wide 1D array at $d = 3\,R_0$ ($F_g/F_N = 78.8\%$) | `sigma_0 = 0.747161`, `E_N = 0.001256` | $K = 25$, $L = 100\,R_0$, exact 625D partial transpose |
