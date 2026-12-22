# Study 18 Audit: Classical-Quantum Gravity Nonlocality (`CQG-01`..`CQG-22`)

- **Script:** `tools/cq-gravity-audit.py` (deterministic seed, Python 3 + `numpy`, `scipy`, `matplotlib`)
- **Output:** `AUDITS/cq-gravity-audit.json`
- **Lean 4 Module:** `GravitonCert/Studies/ClassicalQuantumGravity.lean` (22 theorems, Lean `v4.36.0`, zero external libraries, zero `sorryAx`, zero custom axioms)
- **Working Paper 07:** `paper/graviton-working-paper-07.pdf` (source in `paper/cq-gravity-nonlocality/`, Preprint DOI: https://doi.org/10.5281/zenodo.25513294)

## Verified Headlines (`gamma_D = 1`)

| Quantity | Value | Check |
| :--- | :--- | :--- |
| Passive $K = 2$ max concurrence $C_{\max}$ | `0.1625792961` ($s_* = 0.747462$) | Exact 4x4 + 20,000 random 3D configs (max `0.101559`) |
| Passive $K = 2$ max negativity $\mathcal{N}_{\max}$ / $E_N$ | `0.0812896481` / `0.2173291216` | Hermitian `eigvalsh` + exact 3D DP err `1.20e-7` |
| Symmetric CHSH / CJWR thresholds | $\gamma_D^{\mathrm{CHSH}} = 0.41405111$, $\gamma_D^{\mathrm{CJWR}} = 0.53038055$ | `brentq` (`xtol=1e-13`) |
| Hidden CHSH / CJWR / steering thresholds | $\gamma_D^{\mathrm{hCHSH}} = 0.51854877$, $\gamma_D^{\mathrm{hCJWR}} = 0.64168188$, $\gamma_D^{\mathrm{hSteer}} = 0.929906$ | Exact closed-form SLOCC NF (Sinkhorn err `7.93e-14`) |
| SLOCC normal form ($\gamma_D = 1$) | $C_{\mathrm{NF}} \le 0.184798$, $S_{\mathrm{NF}}(0^+) = 1.742084$, $F_{3,\mathrm{NF}} \le 0.883625$, $\min R_{\mathrm{NV}} = 1.020753 > 1$ | Singularity-free $64\times 64$ Gauss-Legendre quadrature |
| Unfiltered projective LHS ratio ($\kappa \in [0.2, 5.0]$, $w_1 \in [0.05, 0.5]$) | All `< 0.9997` (`< 1`) | Support-function zonoid duality |
| Active local driving ($K = 2$) | Single-qubit $0.5 X_1$: $C = 0.215545$ ($S = 1.6013$, LHS `0.9852`); general constant drive: $C = 0.224506$ ($S = 1.5188$, LHS `0.9834`) | Exact 16x16 superoperator `expm` |
| Ultralocal CQ minimal ratio $\gamma_D^{\mathrm{loc}}$ | `1.7320508076` ($\sqrt{3}$) | Gaussian-smeared curvature integral |
| Two-scale $K = M^2$ Tsirelson approach | $M = 2$: `2.413834` (exact `2.414214`), $M = 3$: `2.551722` (`2.552285`), $M = 4$: `2.620519` (`2.621320`); $\gamma_D = 100$ hits `2.410429` | Explicit analytic dichotomic observables ($A_i^2 = B_j^2 = I$) |
| $K = 4$ double-doublet finite separation | $\eta_c = 1.007370$ ($d < 0.1277\,R_0$ collinear, $0.2213\,R_0$ transversal) | Verified on exact 3D DP (e.g. `2.3789` at $d = 0.01\,R_0$ transv.) |
| Uniform lattice CHSH violations | Starts at $K = 5$ ($\gamma_D = 1$: `2.0399` to `2.3322` at $K = 24$) and $K = 8$ ($\gamma_D = 2$: `2.0054` to `2.1122` at $K = 20$) | 10 exact 3D DP cases verified (`all > 2.005`) |
| Two-mode Gaussian CV (static mass) | Entanglement $\eta < \sqrt{2}$ ($0.8509\,R_0$ col., $1.5471\,R_0$ tr.); steering $\eta < \sqrt{5}/2$ ($0.4932\,R_0$ col., $0.8671\,R_0$ tr.) | Matches $K = 24$ lattice at $\tau = 1$ to `2.86e-7` |
| BMV diamond benchmark ($10^{-14}\,\text{kg}$) | CP floor $d_{\min} \ge 156.94\,\mu\text{m}$ ($10\%$); $\tau = 2.5\,\text{s}$ gives $C_{\mathrm{QG}} = 0.156323 < 0.162579$; crossing requires $\tau > 2.6009\,\text{s}$ | Exact CODATA 2022 constants |
