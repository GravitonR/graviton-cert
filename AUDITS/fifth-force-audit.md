# Experimental Fifth-Force Confrontation Audit (`GM-GATE-01`)

Direct evaluation of Warped 5D Goldberger–Wise radion and Kaluza–Klein spin-2 gravity (`GM-05`, `GM-07`, `GM-08`, `GM-15`) against published experimental limits:
- **Eöt-Wash Torsion Balance (Lee et al. 2020, *PRL* 124, 101101):** excludes $|\alpha| = 1$ at $\lambda = 38.6\,\mu\mathrm{m}$ (95% CL).
- **MICROSCOPE Final Result (Touboul et al. 2022, *PRL* 129, 121102):** $|\eta(\mathrm{Ti,Pt})| < 1.5 \times 10^{-15}$.

## Derived Experimental Survival Ceilings
- **Maximum allowed flat $S^1$ radius ($\alpha_{\mathrm{KK}} = 2$):** $R_5 \le 33.2\,\mu\mathrm{m}$ ($m_1 \ge 5.94\,\mathrm{meV}$).
- **Minimum Goldberger–Wise radion mass ($\alpha_{\mathrm{rad}} = 1/3$):** $m_\phi \ge 3.8\,\mathrm{meV}$ (simultaneously screening MICROSCOPE orbital $|\eta| \ll 10^{-100}$).

## Parameter-Space Confrontation Table
| Model Point | $\lambda_{\mathrm{KK}}$ | $m_1$ | Eöt-Wash KK | Eöt-Wash Radion | MICROSCOPE $|\eta|$ | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Unstabilized Flat 5D (R5 = 100 um, m_phi = 0) | `1.00e-04 m` | `1.97e-03 eV` | FAIL | FAIL | `3.3e-04` | **EXCLUDED** |
| Unstabilized Flat 5D (R5 = 10 um, m_phi = 0) | `1.00e-05 m` | `1.97e-02 eV` | PASS | FAIL | `3.3e-04` | **EXCLUDED** |
| Stabilized Flat 5D Margin (R5 = 60 um, m_phi = 10 meV) | `6.00e-05 m` | `3.29e-03 eV` | FAIL | PASS | `< 1e-300` | **EXCLUDED** |
| Stabilized Flat 5D Frontier (R5 = 25 um, m_phi = 10 meV) | `2.50e-05 m` | `7.89e-03 eV` | PASS | PASS | `< 1e-300` | **SURVIVES_BOTH** |
| Stabilized Flat 5D Tight (R5 = 5 um, m_phi = 50 meV) | `5.00e-06 m` | `3.95e-02 eV` | PASS | PASS | `< 1e-300` | **SURVIVES_BOTH** |
| Warped RS1 TeV-Scale (k^-1 = l_Pl, kL = 35, m_phi = 100 GeV) | `2.56e-20 m` | `7.70e+12 eV` | PASS | PASS | `< 1e-300` | **SURVIVES_BOTH** |
| Warped RS1 Intermediate (k^-1 = 10^-20 m, kL = 20, m_phi = 1 MeV) | `4.85e-12 m` | `4.07e+04 eV` | PASS | PASS | `< 1e-300` | **SURVIVES_BOTH** |
