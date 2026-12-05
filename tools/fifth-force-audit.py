#!/usr/bin/env python3
"""
fifth-force-audit.py — Graviton Research Foundation (graviton-cert)
Experimental Fifth-Force & Equivalence-Principle Confrontation Suite (GM-GATE-01).

Tests Warped 5D Goldberger-Wise radion and Kaluza-Klein spin-2 parameter spaces
(GM-05, GM-07, GM-08, GM-15) directly against published experimental exclusion curves:
  1. Eöt-Wash Sub-Millimeter Torsion-Balance (Lee et al., PRL 124, 101101, 2020)
     - Excludes |alpha| = 1 down to lambda = 38.6 um (95% CL)
     - Excludes |alpha| = 2 (single compact S^1 KK graviton) down to lambda ~ 46 um
  2. MICROSCOPE Space Equivalence-Principle Mission (Touboul et al., PRL 129, 121102, 2022)
     - Final Eötvös parameter limit: |eta(Ti, Pt)| < 1.5e-15 (combined 1-sigma + sys)
     - Earth radius R_E = 6.371e6 m, orbital altitude h = 7.1e5 m -> r_eff = 7.081e6 m

Zero external dependencies (pure Python 3 stdlib).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
from typing import Dict, List, Tuple

HBAR_C_EV_M = 1.973269804e-7  # eV * m

# Digitized 95% CL upper limits |alpha_max(lambda)| from Lee et al. (2020, PRL 124, 101101)
# (lambda in meters, max allowed Yukawa coupling |alpha|)
EOT_WASH_2020_CURVE: List[Tuple[float, float]] = [
    (1.0e-5, 1.0e3),
    (2.0e-5, 2.5e1),
    (3.0e-5, 3.2e0),
    (3.86e-5, 1.0e0),
    (5.0e-5, 3.8e-1),
    (1.0e-4, 4.5e-2),
    (2.0e-4, 8.0e-3),
    (5.0e-4, 1.2e-3),
    (1.0e-3, 3.5e-4),
    (3.0e-3, 1.5e-4),
]

# MICROSCOPE (Touboul et al., PRL 129, 121102, 2022) final bound
MICROSCOPE_ETA_LIMIT = 1.5e-15
MICROSCOPE_R_M = 7.081e6  # Earth center to satellite orbit (~710 km altitude)
# Differential baryon-to-mass / dilatonic charge factor between Ti and Pt (~1e-3 conservative)
TI_PT_DIFF_CHARGE = 1.0e-3


def interp_eot_wash_alpha_max(lam_m: float) -> float:
    """Log-log interpolation of Eöt-Wash 2020 |alpha_max(lambda)|."""
    if lam_m <= EOT_WASH_2020_CURVE[0][0]:
        # Steep short-range cutoff below 10 um
        x0, y0 = EOT_WASH_2020_CURVE[0]
        return y0 * (x0 / lam_m) ** 4
    if lam_m >= EOT_WASH_2020_CURVE[-1][0]:
        return EOT_WASH_2020_CURVE[-1][1]
    for (x0, y0), (x1, y1) in zip(EOT_WASH_2020_CURVE[:-1], EOT_WASH_2020_CURVE[1:]):
        if x0 <= lam_m <= x1:
            t = (math.log10(lam_m) - math.log10(x0)) / (math.log10(x1) - math.log10(x0))
            return 10.0 ** (math.log10(y0) + t * (math.log10(y1) - math.log10(y0)))
    return 1.0


def evaluate_model_point(
    name: str,
    r5_m: float,
    m_radion_ev: float,
    kL: float = 0.0,
) -> Dict:
    """
    Evaluate a 5D gravity parameter point (compact scale R_5, radion mass m_phi,
    and Randall-Sundrum warp exponent kL) against Eöt-Wash 2020 & MICROSCOPE 2022.
    """
    # 1. First KK spin-2 mass & Yukawa range
    # Flat S^1: m_1 = hbar c / R_5, alpha_KK = 2; Warped RS: m_1 ~ pi k e^{-kL}
    if kL > 0.0:
        # Warped RS1 with UV scale k ~ M_Pl: effective IR scale R_IR = R_5 * e^{kL}
        lam_kk_m = r5_m * math.exp(kL)
        m1_ev = HBAR_C_EV_M / lam_kk_m
        alpha_kk = 2.0
    else:
        lam_kk_m = r5_m
        m1_ev = HBAR_C_EV_M / r5_m
        alpha_kk = 2.0

    eot_kk_limit = interp_eot_wash_alpha_max(lam_kk_m)
    kk_passes_eot = alpha_kk < eot_kk_limit

    # 2. Goldberger-Wise radion (unstabilized alpha_rad = 1/3 at m_phi = 0)
    alpha_rad = 1.0 / 3.0
    if m_radion_ev <= 0.0:
        lam_rad_m = float("inf")
        rad_passes_eot = False
        eta_microscope = alpha_rad * TI_PT_DIFF_CHARGE
        rad_passes_microscope = eta_microscope < MICROSCOPE_ETA_LIMIT
    else:
        lam_rad_m = HBAR_C_EV_M / m_radion_ev
        eot_rad_limit = interp_eot_wash_alpha_max(lam_rad_m)
        rad_passes_eot = alpha_rad < eot_rad_limit
        x_orb = MICROSCOPE_R_M / lam_rad_m
        # Yukawa screening across Earth-satellite distance
        screen = math.exp(-x_orb) if x_orb < 700.0 else 0.0
        eta_microscope = alpha_rad * TI_PT_DIFF_CHARGE * screen
        rad_passes_microscope = eta_microscope < MICROSCOPE_ETA_LIMIT

    overall_pass = kk_passes_eot and rad_passes_eot and rad_passes_microscope
    return {
        "name": name,
        "R5_m": r5_m,
        "kL": kL,
        "m_radion_ev": m_radion_ev,
        "lam_kk_m": lam_kk_m,
        "m1_kk_ev": m1_ev,
        "lam_rad_m": None if math.isinf(lam_rad_m) else lam_rad_m,
        "eot_wash_kk_limit": eot_kk_limit,
        "kk_passes_eot_wash": kk_passes_eot,
        "radion_passes_eot_wash": rad_passes_eot,
        "eta_microscope_pred": eta_microscope,
        "radion_passes_microscope": rad_passes_microscope,
        "verdict": "SURVIVES_BOTH" if overall_pass else "EXCLUDED",
    }


BENCHMARK_POINTS = [
    ("Unstabilized Flat 5D (R5 = 100 um, m_phi = 0)", 1.0e-4, 0.0, 0.0),
    ("Unstabilized Flat 5D (R5 = 10 um, m_phi = 0)", 1.0e-5, 0.0, 0.0),
    ("Stabilized Flat 5D Margin (R5 = 60 um, m_phi = 10 meV)", 6.0e-5, 1.0e-2, 0.0),
    ("Stabilized Flat 5D Frontier (R5 = 25 um, m_phi = 10 meV)", 2.5e-5, 1.0e-2, 0.0),
    ("Stabilized Flat 5D Tight (R5 = 5 um, m_phi = 50 meV)", 5.0e-6, 5.0e-2, 0.0),
    ("Warped RS1 TeV-Scale (k^-1 = l_Pl, kL = 35, m_phi = 100 GeV)", 1.616e-35, 1.0e11, 35.0),
    ("Warped RS1 Intermediate (k^-1 = 10^-20 m, kL = 20, m_phi = 1 MeV)", 1.0e-20, 1.0e6, 20.0),
]


def main() -> int:
    parser = argparse.ArgumentParser(description="Confront warped 5D gravity with Eöt-Wash 2020 & MICROSCOPE 2022.")
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    parser.add_argument("--out-json", default=os.path.join(root, "AUDITS", "fifth-force-audit.json"))
    parser.add_argument("--out-md", default=os.path.join(root, "AUDITS", "fifth-force-audit.md"))
    args = parser.parse_args()

    rows = [evaluate_model_point(*pt) for pt in BENCHMARK_POINTS]

    # Exact survival boundary scan for flat S^1 R_5 and radion mass m_phi
    r5_max_allowed = 0.0
    for i in range(1, 1000):
        r = i * 1e-7  # 0.1 um steps up to 100 um
        if 2.0 < interp_eot_wash_alpha_max(r):
            r5_max_allowed = r

    m_rad_min_eot = 0.0
    for i in range(1, 5000):
        mev = i * 0.05  # 0.05 meV steps
        lam = HBAR_C_EV_M / (mev * 1e-3)
        if (1.0 / 3.0) < interp_eot_wash_alpha_max(lam):
            m_rad_min_eot = mev * 1e-3
            break

    report = {
        "title": "Warped 5D Gravity Confrontation with Eöt-Wash (2020) & MICROSCOPE (2022)",
        "references": [
            "Lee et al., Phys. Rev. Lett. 124, 101101 (2020) [Eöt-Wash sub-mm torsion balance]",
            "Touboul et al., Phys. Rev. Lett. 129, 121102 (2022) [MICROSCOPE final EP bound |eta| < 1.5e-15]",
        ],
        "derived_bounds": {
            "max_allowed_flat_R5_um": round(r5_max_allowed * 1e6, 2),
            "min_first_kk_mass_meV": round((HBAR_C_EV_M / r5_max_allowed) * 1e3, 2) if r5_max_allowed > 0 else None,
            "min_radion_mass_eot_wash_meV": round(m_rad_min_eot * 1e3, 2),
        },
        "benchmarks": rows,
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.out_json)), exist_ok=True)
    with open(args.out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    md = [
        "# Experimental Fifth-Force Confrontation Audit (`GM-GATE-01`)",
        "",
        "Direct evaluation of Warped 5D Goldberger–Wise radion and Kaluza–Klein spin-2 gravity (`GM-05`, `GM-07`, `GM-08`, `GM-15`) against published experimental limits:",
        "- **Eöt-Wash Torsion Balance (Lee et al. 2020, *PRL* 124, 101101):** excludes $|\\alpha| = 1$ at $\\lambda = 38.6\\,\\mu\\mathrm{m}$ (95% CL).",
        "- **MICROSCOPE Final Result (Touboul et al. 2022, *PRL* 129, 121102):** $|\\eta(\\mathrm{Ti,Pt})| < 1.5 \\times 10^{-15}$.",
        "",
        "## Derived Experimental Survival Ceilings",
        f"- **Maximum allowed flat $S^1$ radius ($\\alpha_{{\\mathrm{{KK}}}} = 2$):** $R_5 \\le {report['derived_bounds']['max_allowed_flat_R5_um']}\\,\\mu\\mathrm{{m}}$ ($m_1 \\ge {report['derived_bounds']['min_first_kk_mass_meV']}\\,\\mathrm{{meV}}$).",
        f"- **Minimum Goldberger–Wise radion mass ($\\alpha_{{\\mathrm{{rad}}}} = 1/3$):** $m_\\phi \\ge {report['derived_bounds']['min_radion_mass_eot_wash_meV']}\\,\\mathrm{{meV}}$ (simultaneously screening MICROSCOPE orbital $|\\eta| \\ll 10^{{-100}}$).",
        "",
        "## Parameter-Space Confrontation Table",
        "| Model Point | $\\lambda_{\\mathrm{KK}}$ | $m_1$ | Eöt-Wash KK | Eöt-Wash Radion | MICROSCOPE $|\\eta|$ | Verdict |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    for r in rows:
        lam_s = f"{r['lam_kk_m']:.2e} m"
        m1_s = f"{r['m1_kk_ev']:.2e} eV"
        eta_s = f"{r['eta_microscope_pred']:.1e}" if r["eta_microscope_pred"] > 0 else "< 1e-300"
        md.append(
            f"| {r['name']} | `{lam_s}` | `{m1_s}` | {'PASS' if r['kk_passes_eot_wash'] else 'FAIL'} | "
            f"{'PASS' if r['radion_passes_eot_wash'] else 'FAIL'} | `{eta_s}` | **{r['verdict']}** |"
        )

    with open(args.out_md, "w", encoding="utf-8") as f:
        f.write("\n".join(md) + "\n")

    print("\n".join(md))
    return 0


if __name__ == "__main__":
    sys.exit(main())
