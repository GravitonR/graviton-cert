#!/usr/bin/env python3
"""
Standalone reproducible verification and figure-generation suite for:
  "Sharp Quantum-Correlation Ceilings and Multi-Branch Bell Nonlocality
   in Continuous Markovian Classical-Quantum Gravity"

Reproduces every analytical identity, numerical ceiling, threshold, steering
certificate, active-control protocol, K-branch qudit Bell violation,
two-mode Gaussian CV bound, and experimental benchmark reported in the paper.
Writes results.json and four publication-quality vector PDF/PNG figures in
paper/figures/.
"""

import json
import math
import os
import time
import numpy as np
from scipy.linalg import expm, sqrtm
from scipy.optimize import brentq, minimize, minimize_scalar
from scipy.special import erf

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# ---------------------------------------------------------------------------
# Basic constants and Pauli operators
# ---------------------------------------------------------------------------
I2 = np.eye(2, dtype=complex)
SX = np.array([[0, 1], [1, 0]], dtype=complex)
SY = np.array([[0, -1j], [1j, 0]], dtype=complex)
SZ = np.array([[1, 0], [0, -1]], dtype=complex)
PAULIS = [SX, SY, SZ]
S4 = [I2, SX, SY, SZ]
YY = np.kron(SY, SY)

Z1_EIG = np.array([1.0, 1.0, -1.0, -1.0])
Z2_EIG = np.array([1.0, -1.0, 1.0, -1.0])
DZ1 = 0.5 * (Z1_EIG[:, None] - Z1_EIG[None, :])
DZ2 = 0.5 * (Z2_EIG[:, None] - Z2_EIG[None, :])
DZZ = 0.5 * (Z1_EIG[:, None] * Z2_EIG[:, None] - Z1_EIG[None, :] * Z2_EIG[None, :])

G_N = 6.67430e-11       # m^3 kg^-1 s^-2 (CODATA 2022)
HBAR = 1.054571817e-34  # J s
C_LIGHT = 2.99792458e8  # m s^-1

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(ROOT, "paper", "cq-gravity-nonlocality", "figures")
os.makedirs(FIG_DIR, exist_ok=True)


# ---------------------------------------------------------------------------
# Helper functions: two-qubit states & quantum-information functionals
# ---------------------------------------------------------------------------
def rho_two_branch(s, gamma=1.0, kappa=1.0, w1=0.5, w2=0.5, da1=0.0, da2=0.0):
    """Exact two-branch state with a1/b = kappa + da1, a2/b = 1/kappa + da2, s = b*t/2."""
    c1 = np.array([math.sqrt(w1), math.sqrt(1.0 - w1)], dtype=complex)
    c2 = np.array([math.sqrt(w2), math.sqrt(1.0 - w2)], dtype=complex)
    psi = np.kron(c1, c2)
    a1 = kappa + da1
    a2 = 1.0 / kappa + da2
    decay = gamma * s * (a1 * DZ1**2 + a2 * DZ2**2 + 2.0 * DZ1 * DZ2)
    return np.outer(psi, psi.conj()) * np.exp(-decay + 1j * DZZ * s)


def assert_valid_state(rho, tol=1e-10):
    assert abs(np.trace(rho) - 1.0) < tol, f"trace={np.trace(rho)}"
    assert np.max(np.abs(rho - rho.conj().T)) < tol, "non-Hermitian"
    mev = float(np.min(np.linalg.eigvalsh(rho)))
    assert mev > -tol, f"not PSD: min_ev={mev}"
    return mev


def two_qubit_metrics(rho):
    """Compute C, N, S_CHSH, F3, sigma1+sigma2, ||T||_1, I_c (A->B)."""
    rt = YY @ rho.conj() @ YY
    ev = np.sort(np.sqrt(np.maximum(np.linalg.eigvals(rho @ rt).real, 0.0)))[::-1]
    C = max(0.0, float(ev[0] - ev[1] - ev[2] - ev[3]))

    rho_pt = rho.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
    ev_pt = np.linalg.eigvalsh(rho_pt)
    N = max(0.0, float(-np.sum(ev_pt[ev_pt < 0.0])))

    T = np.array([[np.trace(rho @ np.kron(Pi, Pj)).real for Pj in PAULIS] for Pi in PAULIS])
    sv = np.linalg.svd(T, compute_uv=False)
    S_chsh = float(2.0 * math.sqrt(sv[0]**2 + sv[1]**2))
    F3 = float(math.sqrt(float(np.sum(sv**2))))
    sig12 = float(sv[0] + sv[1])
    t1 = float(np.sum(sv))
    return C, N, S_chsh, F3, sig12, t1, T, sv


def vn_entropy(rho):
    ev = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    ev = ev[ev > 1e-15]
    return float(-np.sum(ev * np.log2(ev)))


def nf_closed_form(s, gamma=1.0):
    """Exact closed-form Bell-diagonal SLOCC normal form of rho_quad(s, gamma)."""
    a = np.exp(-gamma * s) * np.cos(s)
    b = 0.5 * (1.0 + np.exp(-4.0 * gamma * s))
    c = 0.5 * (1.0 - np.exp(-4.0 * gamma * s))
    y = np.exp(-gamma * s) * np.sin(s)
    D0 = np.sqrt(np.maximum(0.0, (1.0 + b)**2 - 4.0 * a**2))
    Dy = np.sqrt(c**2 + 4.0 * y**2)
    s0 = 0.5 * (D0 + c)
    tx = 0.5 * (D0 - c) / s0
    ty = 0.5 * (Dy + c) / s0
    tz = 0.5 * (Dy - c) / s0  # equals C_NF identically!
    return tx, ty, tz


def sinkhorn_nf(rho, iters=600):
    """Iterative Verstraete-Dehaene-De Moor local filtering to Bell-diagonal normal form."""
    r = rho.copy()
    for _ in range(iters):
        rA = np.trace(r.reshape(2, 2, 2, 2), axis1=1, axis2=3)
        rB = np.trace(r.reshape(2, 2, 2, 2), axis1=0, axis2=2)
        if np.min(np.linalg.eigvalsh(rA)) < 1e-14 or np.min(np.linalg.eigvalsh(rB)) < 1e-14:
            break
        F = np.kron(np.linalg.inv(sqrtm(rA)), np.linalg.inv(sqrtm(rB)))
        r = F @ r @ F.conj().T
        r = 0.5 * (r + r.conj().T)
        r /= np.trace(r).real
    a = np.array([np.trace(r @ np.kron(P, I2)).real for P in PAULIS])
    b = np.array([np.trace(r @ np.kron(I2, P)).real for P in PAULIS])
    resid = float(np.linalg.norm(a) + np.linalg.norm(b))
    return r, resid


# ---------------------------------------------------------------------------
# Cancellation-free 3D Gaussian-smeared Diósi-Penrose integral
# ---------------------------------------------------------------------------
def W_diff_from_0(dist, sigma=1.0):
    """Cancellation-free W(0) - W(dist) for W(r) = erf(r/(2*sigma))/r."""
    dist = np.asarray(dist, dtype=float)
    out = np.empty_like(dist)
    u = dist / (2.0 * sigma)
    mask = u < 0.05
    um = u[mask]
    acc = np.zeros_like(um)
    term = um**2
    fact = 1.0
    for n in range(1, 11):
        fact *= n
        acc += ((-1.0)**(n - 1)) * term / (fact * (2 * n + 1))
        term = term * um**2
    out[mask] = acc / (math.sqrt(math.pi) * sigma)
    out[~mask] = 1.0 / (math.sqrt(math.pi) * sigma) - erf(u[~mask]) / dist[~mask]
    return out


def exact_3d_dp_rho(pts1, pts2, t_eff, sigma=1.0, gamma=1.0, m1=1.0, m2=1.0, w1=None, w2=None):
    """Exact static-branch solution of the 3D DP master equation (t_eff = G t / hbar)."""
    K1, K2 = len(pts1), len(pts2)
    c1 = np.ones(K1) / math.sqrt(K1) if w1 is None else np.sqrt(w1) / np.linalg.norm(np.sqrt(w1))
    c2 = np.ones(K2) / math.sqrt(K2) if w2 is None else np.sqrt(w2) / np.linalg.norm(np.sqrt(w2))

    def Dmat(P, Q):
        return W_diff_from_0(np.linalg.norm(P[:, None, :] - Q[None, :, :], axis=-1), sigma)

    D11 = Dmat(pts1, pts1)
    D22 = Dmat(pts2, pts2)
    D12 = Dmat(pts1, pts2)
    a = np.repeat(np.arange(K1), K2)
    b = np.tile(np.arange(K2), K1)
    decay = gamma * t_eff * (
        m1**2 * D11[a[:, None], a[None, :]]
        + m2**2 * D22[b[:, None], b[None, :]]
        + m1 * m2 * (
            D12[a[:, None], b[None, :]] + D12[a[None, :], b[:, None]]
            - D12[a, b][:, None] - D12[a, b][None, :]
        )
    )
    phase = -t_eff * m1 * m2 * (D12[a, b][:, None] - D12[a, b][None, :])
    amp = (c1[a] * c2[b])[:, None] * (c1[a] * c2[b])[None, :]
    return amp * np.exp(-decay + 1j * phase)


def eta_gaussian_small_L(d_over_sigma):
    """Return (eta_collinear, eta_transversal) = a/|b| for Gaussian smearing as L -> 0."""
    u = d_over_sigma
    a = 1.0 / (6.0 * math.sqrt(math.pi))
    z = 0.5 * u
    e = math.exp(-z**2) / math.sqrt(math.pi)
    er = erf(z)
    Vp = e / u - er / u**2
    Vpp = -0.5 * e - 2.0 * e / u**2 + 2.0 * er / u**3
    return a / abs(-Vpp), a / abs(-Vp / u)


# ---------------------------------------------------------------------------
# Smooth Nguyen-Vu (2016) / Jevtic (2015) projective steering radius & LHS
# ---------------------------------------------------------------------------
def make_sphere_grid(n_leg, n_w):
    zs, wz = np.polynomial.legendre.leggauss(n_leg)
    phis = np.linspace(0.0, 2.0 * math.pi, n_leg, endpoint=False)
    Z_, P_ = np.meshgrid(zs, phis, indexing="ij")
    Wk = np.broadcast_to(wz[:, None] * (2.0 * math.pi / n_leg), Z_.shape).ravel().copy()
    Kpts = np.vstack([
        (np.sqrt(1.0 - Z_**2) * np.cos(P_)).ravel(),
        (np.sqrt(1.0 - Z_**2) * np.sin(P_)).ravel(),
        Z_.ravel(),
    ])
    idx = np.arange(n_w)
    phi = math.pi * (3.0 - math.sqrt(5.0)) * idx
    zz = 1.0 - 2.0 * (idx + 0.5) / n_w
    rr = np.sqrt(1.0 - zz**2)
    Ws = np.vstack([rr * np.cos(phi), rr * np.sin(phi), zz]).T
    return Kpts, Wk, Ws


def nguyen_vu_R(t, Kpts, Wk):
    """Exact singularity-free T-state critical radius R = 2*pi / int ||T k|| dS(k)."""
    t = np.abs(np.asarray(t, dtype=float))
    norms = np.linalg.norm(t[:, None] * Kpts, axis=0)
    return 2.0 * math.pi / float(norms @ Wk)


def lhs_support_ratio(a, t, m, grid):
    """Return max_{||w||=1, c>=0} ||c a + T w|| / int u_m(n) |c + w.n| dS(n).
    Value <= 1 certifies an explicit projective LHS model (A -> B)."""
    Kpts, Wk, Ws = grid
    m = np.maximum(np.asarray(m, dtype=float), 1e-12)
    Mk = m[:, None] * Kpts
    nMk = np.linalg.norm(Mk, axis=0)
    Zn = float(nMk @ Wk)
    wMk = Ws @ Mk
    anorm = float(np.linalg.norm(a))
    c_max = float(np.max(t)) / max(1.0 - anorm, 1e-4)
    cs = np.concatenate([[0.0], np.logspace(-3.0, math.log10(max(c_max, 0.1)), 28)])
    best = 0.0
    for c in cs:
        lhs = np.linalg.norm(c * a[None, :] + Ws * t[None, :], axis=1)
        rhs = (np.abs(c * nMk[None, :] + wMk) @ Wk) / Zn
        val = float(np.max(lhs / rhs))
        if val > best:
            best = val
    return best


def canonical_a_t(rho):
    rB = np.trace(rho.reshape(2, 2, 2, 2), axis1=0, axis2=2)
    F = np.kron(I2, np.linalg.inv(sqrtm(rB)))
    rc = F @ rho @ F.conj().T
    rc = 0.5 * (rc + rc.conj().T)
    rc /= np.trace(rc).real
    a = np.array([np.trace(rc @ np.kron(P, I2)).real for P in PAULIS])
    T = np.array([[np.trace(rc @ np.kron(Pi, Pj)).real for Pj in PAULIS] for Pi in PAULIS])
    U, t, _ = np.linalg.svd(T)
    return U.T @ a, t


# ---------------------------------------------------------------------------
# K-branch qudit states & see-saw CHSH / CGLMP_3
# ---------------------------------------------------------------------------
def k_quad_rho(K, u, eta=1.0, gamma=1.0, pos=None, weights=None):
    """Exact K-branch qudit state in the quadratic limit (spacing 1 by default)."""
    if pos is None:
        pos = np.arange(K, dtype=float) - 0.5 * (K - 1)
    c = np.ones(K) / math.sqrt(K) if weights is None else np.sqrt(weights) / np.linalg.norm(np.sqrt(weights))
    a = np.repeat(np.arange(K), K)
    b = np.tile(np.arange(K), K)
    dx1 = pos[a][:, None] - pos[a][None, :]
    dx2 = pos[b][:, None] - pos[b][None, :]
    dxy = (pos[a] * pos[b])[:, None] - (pos[a] * pos[b])[None, :]
    amp = (c[a] * c[b])[:, None] * (c[a] * c[b])[None, :]
    return amp * np.exp(-0.5 * gamma * u * (eta * dx1**2 + eta * dx2**2 + 2.0 * dx1 * dx2) + 1j * u * dxy)


def k_kron_rho(K, u, q=1.0, gamma=1.0):
    """Wide-spacing (dy >> sigma) transversal K-branch state with q = W(d)/W(0)."""
    a = np.repeat(np.arange(K), K)
    b = np.tile(np.arange(K), K)
    daa = (a[:, None] == a[None, :]).astype(float)
    dbb = (b[:, None] == b[None, :]).astype(float)
    dab = (a == b).astype(float)
    dabp = (a[:, None] == b[None, :]).astype(float)
    dapb = (a[None, :] == b[:, None]).astype(float)
    decay = gamma * u * ((1.0 - daa) + (1.0 - dbb) + q * (dab[:, None] + dab[None, :] - dabp - dapb))
    phase = q * u * (dab[:, None] - dab[None, :])
    return (1.0 / K**2) * np.exp(-decay + 1j * phase)


def sign_herm(M):
    M = 0.5 * (M + M.conj().T)
    ev, V = np.linalg.eigh(M)
    return V @ np.diag(np.where(ev >= 0.0, 1.0, -1.0)) @ V.conj().T


def see_saw_chsh(rho, K, n_starts=20, seed=0, verify_ops=False):
    rng = np.random.default_rng(seed)
    r4 = rho.reshape(K, K, K, K)
    best = 0.0
    best_ops = None
    for _ in range(n_starts):
        B0 = sign_herm(rng.normal(size=(K, K)) + 1j * rng.normal(size=(K, K)))
        B1 = sign_herm(rng.normal(size=(K, K)) + 1j * rng.normal(size=(K, K)))
        for _ in range(35):
            A0 = sign_herm(np.einsum("abcd,db->ac", r4, B0 + B1))
            A1 = sign_herm(np.einsum("abcd,db->ac", r4, B0 - B1))
            B0 = sign_herm(np.einsum("abcd,ca->bd", r4, A0 + A1))
            B1 = sign_herm(np.einsum("abcd,ca->bd", r4, A0 - A1))
        val = float(np.real(
            np.trace(np.einsum("abcd,db->ac", r4, B0 + B1) @ A0)
            + np.trace(np.einsum("abcd,db->ac", r4, B0 - B1) @ A1)
        ))
        if val > best:
            best = val
            best_ops = (A0, A1, B0, B1)
    if verify_ops and best_ops is not None:
        A0, A1, B0, B1 = best_ops
        for op in best_ops:
            assert np.max(np.abs(op - op.conj().T)) < 1e-11
            assert np.max(np.abs(op @ op - np.eye(K))) < 1e-11
        sc = float(np.real(
            np.trace(rho @ np.kron(A0, B0))
            + np.trace(rho @ np.kron(A0, B1))
            + np.trace(rho @ np.kron(A1, B0))
            - np.trace(rho @ np.kron(A1, B1))
        ))
        assert abs(sc - best) < 1e-11
    return best, best_ops


def log_negativity(rho, K):
    rpt = rho.reshape(K, K, K, K).transpose(0, 3, 2, 1).reshape(K * K, K * K)
    ev = np.linalg.eigvalsh(0.5 * (rpt + rpt.conj().T))
    neg = float(-np.sum(ev[ev < 0.0]))
    return math.log2(1.0 + 2.0 * neg), neg


def superop_2q(gamma=1.0, kappa=1.0, h1=(0.0, 0.0, 0.0), h2=(0.0, 0.0, 0.0)):
    Z1 = np.kron(SZ, I2)
    Z2 = np.kron(I2, SZ)
    H = (
        -0.5 * (Z1 @ Z2)
        + np.kron(h1[0] * SX + h1[1] * SY + h1[2] * SZ, I2)
        + np.kron(I2, h2[0] * SX + h2[1] * SY + h2[2] * SZ)
    )
    L = 0.5 * (math.sqrt(kappa) * Z1 + Z2 / math.sqrt(kappa))
    I4 = np.eye(4, dtype=complex)
    L2 = L @ L
    return (
        -1j * (np.kron(H, I4) - np.kron(I4, H.T))
        - gamma * (np.kron(L2, I4) - 2.0 * np.kron(L, L.T) + np.kron(I4, L2.T))
    )


def gaussian_static(tau, eta=1.0, gamma=1.0):
    """Exact static-mass 2-mode Gaussian logarithmic negativity and WJD steering."""
    Vp = np.array([[1.0, tau], [tau, 1.0 + tau**2 + 2.0 * gamma * (eta + 1.0) * tau]])
    Vm = np.array([[1.0, -tau], [-tau, 1.0 + tau**2 + 2.0 * gamma * (eta - 1.0) * tau]])
    A = 0.5 * (Vp + Vm)
    C = 0.5 * (Vp - Vm)
    detA = float(np.linalg.det(A))
    detC = float(np.linalg.det(C))
    detV = float(np.linalg.det(Vp) * np.linalg.det(Vm))
    Dt = 2.0 * detA - 2.0 * detC
    nu_m = math.sqrt(max(0.0, 0.5 * (Dt - math.sqrt(max(0.0, Dt**2 - 4.0 * detV)))))
    EN = max(0.0, -math.log2(nu_m))
    Gs = max(0.0, 0.5 * math.log2(detA / detV))
    return nu_m, EN, Gs


# ---------------------------------------------------------------------------
# Main verification pipeline
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    out = {}

    # ------------------------------------------------------------------
    # 1. Exact symmetric two-branch ceilings & analytic identities
    # ------------------------------------------------------------------
    print("[1/7] Two-branch symmetric ceilings & exact thresholds...")
    sym_table = {}
    for g in [0.0, 0.25, 0.4, 0.5, 1.0, 1.5, 2.0, 3.0]:
        if g == 0.0:
            sym_table["0.0"] = {
                "C_max": 1.0, "N_max": 0.5, "EN_max": 1.0,
                "s_Cmax": math.pi / 2.0, "S_chsh_max": 2.0 * math.sqrt(2.0),
                "F3_max": math.sqrt(3.0),
            }
            continue

        def neg_C(s):
            c = 0.25 * (1.0 - math.exp(-4.0 * g * s))
            y = math.exp(-g * s) * math.sin(s)
            return -(math.sqrt(c**2 + y**2) - c)

        res_c = minimize_scalar(neg_C, bounds=(1e-5, math.pi), method="bounded", options={"xatol": 1e-13})
        s_c = float(res_c.x)
        C_max = float(-res_c.fun)
        N_max = 0.5 * C_max
        EN_max = math.log2(1.0 + 2.0 * N_max)

        # Verify against full 4x4 matrix
        rho_c = rho_two_branch(s_c, g, 1.0, 0.5, 0.5)
        assert_valid_state(rho_c)
        Cm, Nm, *_ = two_qubit_metrics(rho_c)
        assert abs(Cm - C_max) < 1e-7 and abs(Nm - N_max) < 1e-13, f"g={g}: {Cm} vs {C_max}, {Nm} vs {N_max}"

        # Exact max of S_chsh and F3 on s in (0, 6]
        ss = np.concatenate([np.logspace(-6, -2, 400), np.linspace(0.01, 5.0, 20000)])
        Txx = 0.5 * (1.0 + np.exp(-4.0 * g * ss))
        Tyy = 0.5 * (1.0 - np.exp(-4.0 * g * ss))
        Tyz = np.exp(-g * ss) * np.sin(ss)
        ux = Txx**2
        Dy = np.sqrt(Tyy**2 + 4.0 * Tyz**2)
        up = (0.5 * (Tyy + Dy))**2
        um = (0.5 * (Dy - Tyy))**2
        S_arr = 2.0 * np.sqrt(np.maximum(ux + up, up + um))
        F3_arr = np.sqrt(ux + up + um)
        # Closed-form F3^2 check:
        F3_cf = np.sqrt(0.5 * (1.0 + np.exp(-8.0 * g * ss)) + 2.0 * np.exp(-2.0 * g * ss) * np.sin(ss)**2)
        assert np.max(np.abs(F3_arr - F3_cf)) < 1e-14
        iS, iF = int(np.argmax(S_arr)), int(np.argmax(F3_arr))

        # Closed-form SLOCC normal form maxima
        tx, ty, tz = nf_closed_form(ss, g)
        ts = np.sort(np.stack([tx, ty, tz], axis=-1), axis=-1)
        C_nf = tz
        S_nf = 2.0 * np.sqrt(ts[:, 1]**2 + ts[:, 2]**2)
        F3_nf = np.sqrt(tx**2 + ty**2 + tz**2)

        sym_table[str(g)] = {
            "C_max": C_max, "N_max": N_max, "EN_max": EN_max, "s_Cmax": s_c,
            "S_chsh_max": float(S_arr[iS]), "s_Smax": float(ss[iS]),
            "F3_max": float(F3_arr[iF]), "s_F3max": float(ss[iF]),
            "C_NF_max": float(np.max(C_nf)), "s_CNFmax": float(ss[int(np.argmax(C_nf))]),
            "S_NF_max": float(np.max(S_nf)), "F3_NF_max": float(np.max(F3_nf)),
        }

    # Exact critical gamma_D thresholds (CHSH, CJWR, hidden CHSH, hidden CJWR)
    ss_fine = np.concatenate([np.logspace(-6, -2, 300), np.linspace(0.01, 4.0, 20000)])

    def max_S_sym(g):
        Txx = 0.5 * (1.0 + np.exp(-4.0 * g * ss_fine))
        Tyy = 0.5 * (1.0 - np.exp(-4.0 * g * ss_fine))
        Tyz = np.exp(-g * ss_fine) * np.sin(ss_fine)
        up = (0.5 * (Tyy + np.sqrt(Tyy**2 + 4.0 * Tyz**2)))**2
        um = (0.5 * (np.sqrt(Tyy**2 + 4.0 * Tyz**2) - Tyy))**2
        return float(2.0 * np.sqrt(np.max(np.maximum(Txx**2 + up, up + um))))

    def max_F3_sym(g):
        return float(np.sqrt(np.max(
            0.5 * (1.0 + np.exp(-8.0 * g * ss_fine)) + 2.0 * np.exp(-2.0 * g * ss_fine) * np.sin(ss_fine)**2
        )))

    def max_nf_sym(g, which):
        tx, ty, tz = nf_closed_form(ss_fine, g)
        if which == "S":
            ts = np.sort(np.stack([tx, ty, tz], axis=-1), axis=-1)
            return float(2.0 * np.sqrt(np.max(ts[:, 1]**2 + ts[:, 2]**2)))
        return float(np.sqrt(np.max(tx**2 + ty**2 + tz**2)))

    g_chsh = float(brentq(lambda g: max_S_sym(g) - 2.0, 0.35, 0.45, xtol=1e-13))
    g_cjwr = float(brentq(lambda g: max_F3_sym(g) - 1.0, 0.45, 0.60, xtol=1e-13))
    g_hchsh = float(brentq(lambda g: max_nf_sym(g, "S") - 2.0, 0.45, 0.58, xtol=1e-13))
    g_hcjwr = float(brentq(lambda g: max_nf_sym(g, "F") - 1.0, 0.58, 0.70, xtol=1e-13))

    # Verify closed-form SLOCC normal form against Sinkhorn & s -> 0 formula
    nf_err = 0.0
    for s_chk in [0.005, 0.1, 0.5, 0.7475, 1.5]:
        rnf, resid = sinkhorn_nf(rho_two_branch(s_chk, 1.0))
        assert resid < 1e-13
        _, _, _, _, _, _, _, sv = two_qubit_metrics(rnf)
        cf = np.sort(np.array(nf_closed_form(s_chk, 1.0)))[::-1]
        nf_err = max(nf_err, float(np.max(np.abs(sv - cf))))
    assert nf_err < 1e-12

    # Witnesses and coherent information at gamma_D = 1.0
    ss_w = np.linspace(1e-5, 5.0, 50000)
    Txx1 = 0.5 * (1.0 + np.exp(-4.0 * ss_w))
    Tyy1 = 0.5 * (1.0 - np.exp(-4.0 * ss_w))
    Tyz1 = np.exp(-ss_w) * np.sin(ss_w)
    C1_arr = np.sqrt((0.5 * Tyy1)**2 + Tyz1**2) - 0.5 * Tyy1
    cpk_sum_max = float(np.max(Txx1 + 2.0 * Tyz1))
    cpk_s_opt = float(ss_w[int(np.argmax(Txx1 + 2.0 * Tyz1))])
    W_cpk_min = 0.25 * (1.0 - cpk_sum_max)
    # Axis-aligned 2-term witnesses
    assert np.max(Txx1 + np.abs(Tyz1)) <= 1.0 + 1e-15
    assert abs(float(np.max(2.0 * np.abs(Tyz1))) - math.sqrt(2.0) * math.exp(-math.pi / 4.0)) < 1e-9
    # Optimal rotated 2-term witness sig1 + sig2 = 1 + C_max, CCNR ||T||_1 = 1 + 2 C_max
    sig12_arr = Txx1 + 0.5 * (Tyy1 + np.sqrt(Tyy1**2 + 4.0 * Tyz1**2))
    ccnr_arr = Txx1 + np.sqrt(Tyy1**2 + 4.0 * Tyz1**2)
    assert np.max(np.abs(sig12_arr - (1.0 + C1_arr))) < 1e-15
    assert np.max(np.abs(ccnr_arr - (1.0 + 2.0 * C1_arr))) < 1e-15
    C1_max = sym_table["1.0"]["C_max"]
    sig12_max = 1.0 + C1_max
    ccnr_max = 1.0 + 2.0 * C1_max
    # Coherent information I_c = S(rho_B) - S(rho_AB)
    ic_vals = []
    for s_i in np.linspace(1e-4, 4.0, 400):
        ri = rho_two_branch(s_i, 1.0)
        rB = np.trace(ri.reshape(2, 2, 2, 2), axis1=0, axis2=2)
        ic_vals.append(vn_entropy(rB) - vn_entropy(ri))
    ic_max = float(max(ic_vals))
    assert ic_max < 0.0

    # Check exact 3D DP vs quadratic rho_quad at d = dx = 1e-3 sigma
    dx_t = 1e-3
    p1_t = np.array([[0.0, -0.5 * dx_t, 0.0], [0.0, 0.5 * dx_t, 0.0]])
    p2_t = np.array([[dx_t, -0.5 * dx_t, 0.0], [dx_t, 0.5 * dx_t, 0.0]])
    b_t = dx_t**2 / (6.0 * math.sqrt(math.pi))
    r3d = exact_3d_dp_rho(p1_t, p2_t, 2.0 * sym_table["1.0"]["s_Cmax"] / b_t, sigma=1.0)
    C3d, N3d, *_ = two_qubit_metrics(r3d)
    assert abs(C3d - C1_max) < 5e-7

    out["two_branch_symmetric"] = sym_table
    out["thresholds_gamma_D"] = {
        "CHSH": g_chsh,
        "CJWR_3": g_cjwr,
        "hidden_CHSH": g_hchsh,
        "hidden_CJWR_3": g_hcjwr,
        "S_NF_0plus_gamma1": (2.0 / 3.0) * math.sqrt(4.0 + 2.0 * math.sqrt(2.0)),
        "C_NF_0plus_gamma1": (math.sqrt(2.0) - 1.0) / 3.0,
    }
    out["witnesses_gamma1"] = {
        "two_term_Txx_Tyz_max": 1.0,
        "two_term_Tyz_Tzy_max": math.sqrt(2.0) * math.exp(-math.pi / 4.0),
        "rotated_two_term_sig12_max": sig12_max,
        "ccnr_T1_max": ccnr_max,
        "cpk_corr_sum_max": cpk_sum_max,
        "cpk_s_opt": cpk_s_opt,
        "W_cpk_min": W_cpk_min,
        "W_cpk_min_QG": -0.5,
        "coherent_info_max_bits": ic_max,
        "sinkhorn_closed_form_err": nf_err,
        "exact_3d_C_match_err": abs(C3d - C1_max),
    }

    # ------------------------------------------------------------------
    # 2. Asymmetric two-branch optimality & analytic F_3 <= 1 checks
    # ------------------------------------------------------------------
    print("[2/7] Asymmetric (kappa, w1, w2) optimality & 20,000 random 3D checks...")
    rng = np.random.default_rng(20261218)

    # Verify Verstraete exact weight identity and exact F_3^2 bilinear formula
    verst_err = 0.0
    f3_err = 0.0
    # Note: remove dead branch in random loop
    for _ in range(500):
        s = rng.uniform(0.01, 4.0)
        g = rng.uniform(0.2, 3.0)
        kap = 10.0**rng.uniform(-2.0, 2.0)
        w1, w2 = rng.uniform(0.01, 0.99, 2)
        da1, da2 = rng.uniform(0.0, 1.0, 2)
        C0 = two_qubit_metrics(rho_two_branch(s, g, kap, 0.5, 0.5, da1, da2))[0]
        Cw, _, _, F3m, *_ = two_qubit_metrics(rho_two_branch(s, g, kap, w1, w2, da1, da2))
        verst_err = max(verst_err, abs(Cw - 4.0 * math.sqrt(w1 * (1 - w1) * w2 * (1 - w2)) * C0))
        if da1 < 0.0:
            pass
        # Check exact F3^2 for saturated state (da1=da2=0)
        _, _, _, F3s, *_ = two_qubit_metrics(rho_two_branch(s, g, kap, w1, w2))
        r12, r22 = 4.0 * w1 * (1.0 - w1), 4.0 * w2 * (1.0 - w2)
        x, y = kap, 1.0 / kap
        omF2 = (
            r12 * (1.0 - math.exp(-2 * g * s * x))
            + r22 * (1.0 - math.exp(-2 * g * s * y))
            - r12 * r22 * (
                1.0 + 0.5 * (math.exp(-2 * g * s * (x + y - 2)) + math.exp(-2 * g * s * (x + y + 2)))
                - (math.exp(-2 * g * s * x) + math.exp(-2 * g * s * y)) * math.cos(s)**2
            )
        )
        f3_err = max(f3_err, abs(F3s**2 - (1.0 - omF2)))
    assert verst_err < 1e-6 and f3_err < 1e-14, f"verst={verst_err}, f3={f3_err}"

    # Dense (kappa, s) scan for C and N (w1=w2=0.5, gamma=1)
    kappas = np.concatenate([np.logspace(-5, -1, 40), np.linspace(0.12, 1.0, 45)])
    ss_k = np.concatenate([np.logspace(-5, -1, 30), np.linspace(0.11, 2.5, 60)])
    maxC_kap = 0.0
    maxN_kap = 0.0
    for kap in kappas:
        for s in ss_k:
            Cm, Nm, Sm, F3m, *_ = two_qubit_metrics(rho_two_branch(s, 1.0, kap, 0.5, 0.5))
            if Cm > maxC_kap:
                maxC_kap = Cm
            if Nm > maxN_kap:
                maxN_kap = Nm
            assert Sm <= 2.0 + 1e-12 and F3m <= 1.0 + 1e-12
    assert maxC_kap <= C1_max + 1e-7 and maxN_kap <= 0.5 * C1_max + 1e-12

    # Verify elementary F_3 <= 1 reduction on [0, 0.5] and [0.5, 1] and s >= 1
    xs_v = np.logspace(-6, 0.0, 600)
    ss_v = np.logspace(-6, 1.2, 600)
    Xv, Sv = np.meshgrid(xs_v, ss_v, indexing="ij")
    Yv = 1.0 / Xv
    f_bnd = (
        1.0 - 0.5 * (np.exp(-2 * Sv * (Xv + Yv - 2)) + np.exp(-2 * Sv * (Xv + Yv + 2)))
        - (np.exp(-2 * Sv * Xv) + np.exp(-2 * Sv * Yv)) * np.minimum(Sv**2, 1.0)
    )
    assert float(np.min(f_bnd)) > 0.0

    # 20,000 random 3D two-branch configurations (arbitrary m1, m2, w1, w2, 3D coords, sigma)
    n_rand = 20000
    maxC_r, maxS_r, maxF3_r = 0.0, 0.0, 0.0
    for _ in range(n_rand):
        p1 = rng.normal(scale=0.35, size=(2, 3))
        p2 = rng.normal(scale=0.35, size=(2, 3))
        m1 = 10.0**rng.uniform(-1.0, 1.0)
        m2 = 10.0**rng.uniform(-1.0, 1.0)
        w1 = rng.uniform(0.02, 0.98)
        w2 = rng.uniform(0.02, 0.98)
        t_eff = 10.0**rng.uniform(-2.0, 3.5)
        rho = exact_3d_dp_rho(p1, p2, t_eff, sigma=1.0, gamma=1.0, m1=m1, m2=m2, w1=[w1, 1 - w1], w2=[w2, 1 - w2])
        Cm, _, Sm, F3m, *_ = two_qubit_metrics(rho)
        maxC_r = max(maxC_r, Cm)
        maxS_r = max(maxS_r, Sm)
        maxF3_r = max(maxF3_r, F3m)
    assert maxC_r <= C1_max + 1e-12 and maxS_r <= 2.0 + 1e-12 and maxF3_r <= 1.0 + 1e-12

    out["asymmetric_and_random"] = {
        "verstraete_identity_err": verst_err,
        "F3_bilinear_identity_err": f3_err,
        "dense_kappa_max_C": maxC_kap,
        "dense_kappa_max_N": maxN_kap,
        "random_3d_trials": n_rand,
        "random_3d_max_C": maxC_r,
        "random_3d_max_S": maxS_r,
        "random_3d_max_F3": maxF3_r,
    }

    # ------------------------------------------------------------------
    # 3. Projective EPR steering & explicit LHS certificates (K = 2)
    # ------------------------------------------------------------------
    print("[3/7] Exact Nguyen-Vu T-state steering & explicit LHS certificates...")
    Kpts, Wk, Ws = make_sphere_grid(64, 300)
    grid_v = (Kpts, Wk, Ws)
    assert abs(nguyen_vu_R([0.5, 0.5, 0.5], Kpts, Wk) - 1.0) < 1e-12
    assert abs(nguyen_vu_R([2.0 / math.pi, 2.0 / math.pi, 0.0], Kpts, Wk) - 1.0) < 5e-6

    def min_RNV_nf(g):
        ss_s = np.concatenate([np.logspace(-4, -1, 15), np.linspace(0.11, 2.5, 60)])
        vals = [nguyen_vu_R(nf_closed_form(s, g), Kpts, Wk) for s in ss_s]
        return float(min(vals)), float(ss_s[int(np.argmin(vals))])

    minR_1, s_minR_1 = min_RNV_nf(1.0)
    assert minR_1 > 1.0
    g_hsteer = float(brentq(lambda g: min_RNV_nf(g)[0] - 1.0, 0.85, 0.98, xtol=1e-6))

    # Platonic Saunders 6- and 10-setting bounds on rho_quad(s, 1.0)
    phi_g = 0.5 * (1.0 + math.sqrt(5.0))
    ico = np.array([[0, 1, phi_g], [0, -1, phi_g], [1, phi_g, 0], [-1, phi_g, 0], [phi_g, 0, 1], [-phi_g, 0, 1]])
    ico /= np.linalg.norm(ico, axis=1, keepdims=True)
    dod = np.array([
        [1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1],
        [0, 1 / phi_g, phi_g], [0, -1 / phi_g, phi_g],
        [1 / phi_g, phi_g, 0], [-1 / phi_g, phi_g, 0],
        [phi_g, 0, 1 / phi_g], [-phi_g, 0, 1 / phi_g],
    ])
    dod /= np.linalg.norm(dod, axis=1, keepdims=True)
    C_ico = float(np.max(np.linalg.norm(np.array(np.meshgrid(*[[-1, 1]] * 6)).T.reshape(-1, 6) @ ico, axis=1)))
    C_dod = float(np.max(np.linalg.norm(np.array(np.meshgrid(*[[-1, 1]] * 10)).T.reshape(-1, 10) @ dod, axis=1)))
    F6_max = (6.0 / 3.0) * ccnr_max / C_ico
    F10_max = (10.0 / 3.0) * ccnr_max / C_dod

    # Explicit LHS support-function certificate for unfiltered rho_2b(s, 1.0, kap, w1, 0.5)
    lhs_certs = {}
    for kap, w1 in [(1.0, 0.5), (1.0, 0.2), (1.0, 0.05), (0.5, 0.5), (0.2, 0.5), (2.0, 0.5), (5.0, 0.5)]:
        worst = 0.0
        for s_l in [0.002, 0.01, 0.05, 0.15, 0.35, 0.55, 0.7475, 1.0, 1.5, 2.0]:
            a_v, t_v = canonical_a_t(rho_two_branch(s_l, 1.0, kap, w1, 0.5))
            r_v = lhs_support_ratio(a_v, t_v, t_v, grid_v)
            if r_v >= 0.995:
                ia = int(np.argmax(np.abs(a_v)))
                for fac in [1.3, 1.7, 2.5, 4.0, 8.0, 16.0]:
                    m_try = t_v.copy()
                    m_try[ia] *= fac
                    r_v = min(r_v, lhs_support_ratio(a_v, t_v, m_try, grid_v))
                    if r_v < 0.99:
                        break
            worst = max(worst, r_v)
        assert worst < 1.0, f"LHS cert failed for kap={kap}, w1={w1}: {worst}"
        lhs_certs[f"kap={kap},w1={w1}"] = worst

    # Check kappa != 1 for R_NV(rho_NF)
    rnv_kap = {}
    for kap in [0.05, 0.2, 0.5, 0.8, 1.0]:
        mr = min(
            nguyen_vu_R(two_qubit_metrics(sinkhorn_nf(rho_two_branch(s_l, 1.0, kap))[0])[7], Kpts, Wk)
            for s_l in [0.002, 0.02, 0.1, 0.3, 0.5, 0.75, 1.0]
        )
        assert mr > 1.0
        rnv_kap[str(kap)] = float(mr)

    out["steering_gamma1"] = {
        "F6_icosahedron_max": F6_max,
        "F10_dodecahedron_max": F10_max,
        "R_NV_rho_NF_min": minR_1,
        "R_NV_rho_NF_min_s": s_minR_1,
        "gamma_D_hidden_steering_proj": g_hsteer,
        "R_NV_rho_NF_min_by_kappa": rnv_kap,
        "unfiltered_lhs_max_ratio_by_kap_w1": lhs_certs,
    }

    # ------------------------------------------------------------------
    # 4. Active local unitary control (K = 2, gamma_D = 1)
    # ------------------------------------------------------------------
    print("[4/7] Active local unitary control (K = 2, gamma_D = 1)...")
    psi_pp = np.ones(4, dtype=complex) / 2.0
    v_pp = np.outer(psi_pp, psi_pp.conj()).reshape(16)
    L_oneX = superop_2q(1.0, 1.0, (0.5, 0.0, 0.0), (0.0, 0.0, 0.0))
    ts_drv = np.linspace(0.05, 4.0, 400)
    E_step = expm(L_oneX * (ts_drv[1] - ts_drv[0]))
    v = expm(L_oneX * ts_drv[0]) @ v_pp
    best_oneX = (0.0, 0.0, None)
    for t_d in ts_drv:
        r_d = v.reshape(4, 4)
        Cd = two_qubit_metrics(r_d)[0]
        if Cd > best_oneX[0]:
            best_oneX = (Cd, float(t_d), r_d.copy())
        v = E_step @ v
    r_oneX = best_oneX[2]
    assert_valid_state(r_oneX)
    C_ox, N_ox, S_ox, F3_ox, *_ = two_qubit_metrics(r_oneX)
    a_ox, t_ox = canonical_a_t(r_oneX)
    lhs_ox = lhs_support_ratio(a_ox, t_ox, t_ox, grid_v)

    # Optimize general constant local drive (h1, h2, t, theta1, phi1, theta2, phi2)
    def eval_cd(p):
        h1, h2 = p[0:3], p[3:6]
        t_d = min(max(abs(p[6]), 0.05), 10.0)
        c1 = np.array([math.cos(p[7] / 2), np.exp(1j * p[8]) * math.sin(p[7] / 2)])
        c2 = np.array([math.cos(p[9] / 2), np.exp(1j * p[10]) * math.sin(p[9] / 2)])
        v0 = np.outer(np.kron(c1, c2), np.kron(c1, c2).conj()).reshape(16)
        r = (expm(superop_2q(1.0, 1.0, h1, h2) * t_d) @ v0).reshape(4, 4)
        return -two_qubit_metrics(r)[0]

    best_cd = (0.0, None)
    seeds = [
        np.array([0.5, 0, 0, 0, 0, 0, 1.5, math.pi / 2, 0, math.pi / 2, 0]),
        np.array([0.2429, -0.0365, 1.121, -0.3628, 0.2039, -0.0324, 2.0912, math.pi / 2, 0, math.pi / 2, 0]),
        np.array([0.456, -0.037, -0.325, -0.166, -0.319, 0.294, 2.13, math.pi / 2, 0, math.pi / 2, 0]),
    ]
    for _ in range(12):
        seeds.append(np.concatenate([rng.normal(scale=0.6, size=6), [rng.uniform(0.5, 3.5)], rng.uniform(0, 2 * math.pi, 4)]))
    for p0 in seeds:
        res = minimize(eval_cd, p0, method="Nelder-Mead", options={"maxiter": 600})
        if -res.fun > best_cd[0]:
            best_cd = (float(-res.fun), res.x)
    p = best_cd[1]
    c1 = np.array([math.cos(p[7] / 2), np.exp(1j * p[8]) * math.sin(p[7] / 2)])
    c2 = np.array([math.cos(p[9] / 2), np.exp(1j * p[10]) * math.sin(p[9] / 2)])
    r_cd = (expm(superop_2q(1.0, 1.0, p[0:3], p[3:6]) * abs(p[6])) @ np.outer(np.kron(c1, c2), np.kron(c1, c2).conj()).reshape(16)).reshape(4, 4)
    assert_valid_state(r_cd)
    C_cd, N_cd, S_cd, F3_cd, *_ = two_qubit_metrics(r_cd)
    a_cd, t_cd = canonical_a_t(r_cd)
    lhs_cd = lhs_support_ratio(a_cd, t_cd, t_cd, grid_v)

    out["active_control_gamma1"] = {
        "one_qubit_X_0.5": {
            "C": C_ox, "N": N_ox, "S_chsh": S_ox, "F3": F3_ox,
            "s_opt": best_oneX[1], "lhs_ratio": lhs_ox,
            "rel_gain_over_passive": (C_ox / C1_max) - 1.0,
        },
        "general_const_drive": {
            "C": C_cd, "N": N_cd, "S_chsh": S_cd, "F3": F3_cd,
            "s_opt": float(abs(p[6])), "h1": [float(x) for x in p[0:3]], "h2": [float(x) for x in p[3:6]],
            "lhs_ratio": lhs_cd, "rel_gain_over_passive": (C_cd / C1_max) - 1.0,
        },
    }

    # ------------------------------------------------------------------
    # 5. K-branch qudits: E_N scaling & Bell-CHSH violations
    # ------------------------------------------------------------------
    print("[5/7] K-branch qudits (E_N, CHSH, exact 3D DP verification, CGLMP_3)...")
    # Verify exact 3D DP vs k_quad_rho for K = 5 (up to local diagonal phases)
    K5 = 5
    dx5 = 1e-4
    ys5 = (np.arange(K5) - 2.0) * dx5
    p1_5 = np.column_stack([np.zeros(K5), ys5, np.zeros(K5)])
    p2_5 = np.column_stack([np.full(K5, dx5), ys5, np.zeros(K5)])
    u5 = 0.8
    r3d_5 = exact_3d_dp_rho(p1_5, p2_5, u5 / (dx5**2 / (6.0 * math.sqrt(math.pi))), sigma=1.0)
    ph5 = np.exp(0.5j * u5 * (np.arange(K5) - 2.0)**2)
    U5 = np.kron(np.diag(ph5), np.diag(ph5))
    k5_match_err = float(np.max(np.abs(U5 @ r3d_5 @ U5.conj().T - k_quad_rho(K5, u5, 1.0, 1.0))))
    assert k5_match_err < 1e-8

    k_table = []
    for K in [2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24]:
        res_en = minimize_scalar(lambda lu: -log_negativity(k_quad_rho(K, math.exp(lu), 1.0, 1.0), K)[0],
                                 bounds=(math.log(0.05), math.log(4.0)), method="bounded", options={"xatol": 1e-4})
        bu_en = float(math.exp(res_en.x))
        bEN = float(-res_en.fun)
        us_ch = np.logspace(-1.1, 0.3, 12) if K <= 16 else np.array([0.08, 0.12, 0.18, 0.25, 0.35])
        bS1, bu_s1 = 0.0, 0.0
        for u in us_ch:
            rho_k = k_quad_rho(K, u, 1.0, 1.0)
            S_k, _ = see_saw_chsh(rho_k, K, n_starts=18 if K <= 12 else (10 if K <= 16 else 6), seed=K * 13, verify_ops=(K == 5))
            if S_k > bS1:
                bS1, bu_s1 = S_k, float(u)
        # Also gamma_D = 2.0 for K <= 20
        bS2 = None
        if K <= 20:
            bS2 = 0.0
            for u in np.array([0.15, 0.25, 0.38, 0.55, 0.8]):
                S_k2, _ = see_saw_chsh(k_quad_rho(K, u, 1.0, 2.0), K, n_starts=12 if K <= 12 else 8, seed=K * 17)
                bS2 = max(bS2, S_k2)
        k_table.append({
            "K": K, "E_N_max_g1": bEN, "u_EN_g1": bu_en,
            "CHSH_lb_g1": bS1, "u_CHSH_g1": bu_s1,
            "CHSH_lb_g2": bS2,
        })
        print(f"    K={K:2d}: E_N={bEN:.5f}, CHSH(g=1)>={bS1:.5f}, CHSH(g=2)>={bS2 if bS2 is None else round(bS2,5)}")

    # Exact 3D finite-d/sigma verified CHSH witnesses (K=5, 8, 12, non-overlapping collinear & transversal!)
    exact_3d_chsh = []
    for geom, K, d, span in [
        ("collinear", 5, 0.05, 0.02),
        ("collinear", 5, 0.10, 0.04),
        ("collinear", 8, 0.10, 0.04),
        ("collinear", 8, 0.20, 0.08),
        ("collinear", 12, 0.05, 0.02),
        ("transversal", 5, 0.01, 0.01),
        ("transversal", 5, 0.20, 0.05),
        ("transversal", 8, 0.01, 0.01),
        ("transversal", 8, 0.20, 0.05),
        ("transversal", 10, 0.01, 0.01),
    ]:
        arr = np.linspace(-0.5 * span, 0.5 * span, K)
        if geom == "collinear":
            p1 = np.column_stack([-0.5 * d + arr, np.zeros(K), np.zeros(K)])
            p2 = np.column_stack([+0.5 * d + arr, np.zeros(K), np.zeros(K)])
            d_min = d - span
        else:
            p1 = np.column_stack([np.zeros(K), arr, np.zeros(K)])
            p2 = np.column_stack([np.full(K, d), arr, np.zeros(K)])
            d_min = d
        dx = span / (K - 1)
        b_sc = dx**2 / (6.0 * math.sqrt(math.pi))
        bS, mev_b = 0.0, 0.0
        for mult in [0.5, 0.8, 1.2, 2.0]:
            rho = exact_3d_dp_rho(p1, p2, mult / b_sc, sigma=1.0, gamma=1.0)
            mev = assert_valid_state(rho, tol=1e-10)
            S, _ = see_saw_chsh(rho, K, n_starts=14, seed=K * 29 + int(mult * 10), verify_ops=True)
            if S > bS:
                bS, mev_b = S, mev
        assert bS > 2.005, f"Expected violation for {geom} K={K} d={d}: got {bS}"
        exact_3d_chsh.append({
            "geometry": geom, "K": K, "d_over_sigma": d, "span_over_sigma": span,
            "d_min_over_sigma": round(d_min, 6), "CHSH_verified": bS, "min_eig_rho": mev_b,
        })

    # Ultralocal CQ gravity D^loc(k) = D_l + 1/(4 D_l kappa^2 k^4) minimal quadratic ratio gamma_D^loc
    # alpha_D = int_0^inf k^4 e^{-R^2 k^2} D(k) dk / int_0^inf k^4 e^{-R^2 k^2} D_*(k) dk
    # With R = 1, kappa = 1: D_* = 1/k^2 -> I_* = int k^2 e^{-k^2} dk = sqrt(pi)/4.
    # I_0 = int k^4 e^{-k^2} dk = 3*sqrt(pi)/8; I_4 = int e^{-k^2} dk = sqrt(pi)/2.
    # D_l * I_0 + (1/(4 D_l)) * I_4 >= 2 sqrt(I_0 * I_4 / 4) = sqrt(3/16 * pi) = (sqrt(3)/4) sqrt(pi).
    # Ratio = sqrt(3)!
    kk_u = np.linspace(0.0, 12.0, 200000)
    I_star = float(np.trapezoid(kk_u**2 * np.exp(-kk_u**2), kk_u))
    I_0 = float(np.trapezoid(kk_u**4 * np.exp(-kk_u**2), kk_u))
    I_4 = float(np.trapezoid(np.exp(-kk_u**2), kk_u))
    gamma_ultralocal_min = math.sqrt(I_0 * I_4) / I_star
    assert abs(gamma_ultralocal_min - math.sqrt(3.0)) < 1e-10
    out["ultralocal_gamma_D_min"] = gamma_ultralocal_min

    # K=4 exact symmetric double-doublet & K=M^2 QFT-multiplet Tsirelson-bound theorem!
    th_dd = math.pi / 4.0
    p_th = np.array([np.exp(-1j * th_dd), np.exp(+1j * th_dd)]) / math.sqrt(2.0)
    m_th = np.array([np.exp(+1j * th_dd), np.exp(-1j * th_dd)]) / math.sqrt(2.0)
    UA_dd = np.column_stack([
        np.concatenate([m_th, [0, 0]]), np.concatenate([[0, 0], p_th]),
        np.concatenate([p_th, [0, 0]]), np.concatenate([[0, 0], m_th]),
    ])
    UB_dd = np.column_stack([
        np.concatenate([m_th, [0, 0]]), np.concatenate([[0, 0], p_th]),
        np.concatenate([[0, 0], m_th]), np.concatenate([p_th, [0, 0]]),
    ])
    sZ2 = np.diag([1.0, -1.0])
    sX2 = np.array([[0.0, 1.0], [1.0, 0.0]])
    A0_dd = UA_dd @ np.block([[np.eye(2), np.zeros((2, 2))], [np.zeros((2, 2)), sZ2]]) @ UA_dd.conj().T
    A1_dd = UA_dd @ np.block([[np.eye(2), np.zeros((2, 2))], [np.zeros((2, 2)), sX2]]) @ UA_dd.conj().T
    B0_dd = UB_dd @ np.block([[np.eye(2), np.zeros((2, 2))], [np.zeros((2, 2)), (sZ2 + sX2) / math.sqrt(2.0)]]) @ UB_dd.conj().T
    B1_dd = UB_dd @ np.block([[np.eye(2), np.zeros((2, 2))], [np.zeros((2, 2)), (sZ2 - sX2) / math.sqrt(2.0)]]) @ UB_dd.conj().T
    for op in [A0_dd, A1_dd, B0_dd, B1_dd]:
        assert np.max(np.abs(op @ op - np.eye(4))) < 1e-14
        assert np.max(np.abs(op - op.conj().T)) < 1e-14
    Bop_dd = np.kron(A0_dd, B0_dd + B1_dd) + np.kron(A1_dd, B0_dd - B1_dd)

    dd_gamma_scan = {}
    sv_dd = np.array([-1.0, -1.0, 1.0, 1.0])
    dv_dd = np.array([-1.0, 1.0, -1.0, 1.0])
    ai_dd = np.repeat(np.arange(4), 4)
    bi_dd = np.tile(np.arange(4), 4)
    for g_dd, eps_dd in [(1.0, 1e-4), (2.0, 1e-4), (10.0, 1e-4), (100.0, 1e-5)]:
        u_dd = math.pi / (4.0 * eps_dd)
        dx1_d = (sv_dd[ai_dd][:, None] - sv_dd[ai_dd][None, :]) + eps_dd * (dv_dd[ai_dd][:, None] - dv_dd[ai_dd][None, :])
        dx2_d = (sv_dd[bi_dd][:, None] - sv_dd[bi_dd][None, :]) + eps_dd * (dv_dd[bi_dd][:, None] - dv_dd[bi_dd][None, :])
        ph_d = (u_dd * (sv_dd[ai_dd] * sv_dd[bi_dd])) % (2 * math.pi) + (math.pi / 4.0) * (sv_dd[ai_dd] * dv_dd[bi_dd] + sv_dd[bi_dd] * dv_dd[ai_dd]) + (math.pi * eps_dd / 4.0) * (dv_dd[ai_dd] * dv_dd[bi_dd])
        r_dd = (1.0 / 16.0) * np.exp(-0.5 * g_dd * u_dd * (dx1_d + dx2_d)**2 + 1j * (ph_d[:, None] - ph_d[None, :]))
        S_dd = float(np.real(np.trace(r_dd @ Bop_dd)))
        assert abs(S_dd - (1.0 + math.sqrt(2.0))) < 5e-3
        dd_gamma_scan[str(g_dd)] = {"eps": eps_dd, "CHSH": S_dd}

    # Finite-eta threshold for K=4 double-doublet (gamma_D = 1)
    def k4_dd_chsh_eta(eta):
        best = 0.0
        for eps in np.logspace(-3, -0.5, 45):
            pos = np.array([-1.0 - eps, -1.0 + eps, 1.0 - eps, 1.0 + eps])
            u = math.pi / (4.0 * eps)
            r = k_quad_rho(4, u, eta=eta, gamma=1.0, pos=pos)
            best = max(best, float(np.real(np.trace(r @ Bop_dd))))
        return best

    eta_c_k4 = float(brentq(lambda e: k4_dd_chsh_eta(e) - 2.0, 1.001, 1.05, xtol=1e-7))
    dc_k4 = float(brentq(lambda d: eta_gaussian_small_L(d)[0] - eta_c_k4, 0.005, 1.0))
    dt_k4 = float(brentq(lambda d: eta_gaussian_small_L(d)[1] - eta_c_k4, 0.005, 1.5))

    # Exact 3D DP verification of K=4 double-doublet!
    k4_3d = []
    for geom, d, L, eps in [
        ("transversal", 0.01, 0.005, 0.01),
        ("transversal", 0.05, 0.01, 0.02),
        ("transversal", 0.10, 0.01, 0.04),
        ("transversal", 0.20, 0.02, 0.08),
        ("collinear", 0.02, 0.005, 0.01),
        ("collinear", 0.05, 0.01, 0.03),
        ("collinear", 0.10, 0.01, 0.06),
    ]:
        pos = np.array([-1.0 - eps, -1.0 + eps, 1.0 - eps, 1.0 + eps]) * L
        if geom == "transversal":
            p1 = np.column_stack([np.zeros(4), pos, np.zeros(4)])
            p2 = np.column_stack([np.full(4, d), pos, np.zeros(4)])
            d_min = d
        else:
            p1 = np.column_stack([-0.5 * d + pos, np.zeros(4), np.zeros(4)])
            p2 = np.column_stack([+0.5 * d + pos, np.zeros(4), np.zeros(4)])
            d_min = d - 2.0 * L * (1.0 + eps)
        ec, et = eta_gaussian_small_L(d)
        eta_loc = et if geom == "transversal" else ec
        b_rate = (L**2 / (6.0 * math.sqrt(math.pi))) / eta_loc
        r3 = exact_3d_dp_rho(p1, p2, (math.pi / (4.0 * eps)) / b_rate, sigma=1.0, gamma=1.0)
        mev = assert_valid_state(r3, tol=1e-10)
        # Strip local phases for analytic Bop_dd? Use verified see-saw directly!
        S3, _ = see_saw_chsh(r3, 4, n_starts=18, seed=19, verify_ops=True)
        assert S3 > 2.03
        k4_3d.append({"geometry": geom, "d": d, "L": L, "eps": eps, "d_min": round(d_min, 6), "CHSH": S3, "min_eig": mev})

    # Verify K = M^2 QFT-multiplet theorem for M = 2, 3, 4 (exact S_CHSH and E_N!)
    tsirelson_table = []
    for M in [2, 3, 4]:
        Km = M * M
        eps_m = 1e-4
        idx_s = np.repeat(np.arange(M), M)
        idx_r = np.tile(np.arange(M), M)
        am = np.repeat(np.arange(Km), Km)
        bm = np.tile(np.arange(Km), Km)
        s1m, r1m = idx_s[am], idx_r[am]
        s2m, r2m = idx_s[bm], idx_r[bm]
        um = 2.0 * math.pi / (M * eps_m)
        dxs = ((s1m + s2m)[:, None] - (s1m + s2m)[None, :]) + eps_m * ((r1m + r2m)[:, None] - (r1m + r2m)[None, :])
        phm = (0.5 * um * (s1m + s2m)**2) % (2 * math.pi) + (2.0 * math.pi / M) * (s1m * r2m + s2m * r1m) + (2.0 * math.pi * eps_m / M) * (r1m * r2m)
        rhom = (1.0 / Km**2) * np.exp(-0.5 * um * dxs**2 + 1j * (phm[:, None] - phm[None, :]))
        def qft_ket(s_i, k_i):
            v = np.zeros(Km, dtype=complex)
            for r_i in range(M):
                v[s_i * M + r_i] = np.exp(1j * 2.0 * math.pi * k_i * r_i / M) / math.sqrt(M)
            return v
        A0m = np.zeros((Km, Km), dtype=complex); A1m = np.zeros((Km, Km), dtype=complex)
        B0m = np.zeros((Km, Km), dtype=complex); B1m = np.zeros((Km, Km), dtype=complex)
        for St in range(2 * M - 1):
            pairs = [(s_i, St - s_i) for s_i in range(M) if 0 <= St - s_i < M]
            dS = len(pairs)
            for j in range(0, dS - 1, 2):
                p_, q_ = pairs[j], pairs[j + 1]
                ea, eb = qft_ket(p_[0], p_[1]), qft_ket(q_[0], q_[1])
                fa, fb = qft_ket(p_[1], p_[0]), qft_ket(q_[1], q_[0])
                A0m += np.outer(ea, ea.conj()) - np.outer(eb, eb.conj())
                A1m += np.outer(ea, eb.conj()) + np.outer(eb, ea.conj())
                B0m += ((np.outer(fa, fa.conj()) - np.outer(fb, fb.conj())) + (np.outer(fa, fb.conj()) + np.outer(fb, fa.conj()))) / math.sqrt(2.0)
                B1m += ((np.outer(fa, fa.conj()) - np.outer(fb, fb.conj())) - (np.outer(fa, fb.conj()) + np.outer(fb, fa.conj()))) / math.sqrt(2.0)
            if dS % 2 == 1:
                p_ = pairs[-1]
                ea, fa = qft_ket(p_[0], p_[1]), qft_ket(p_[1], p_[0])
                A0m += np.outer(ea, ea.conj()); A1m += np.outer(ea, ea.conj())
                B0m += np.outer(fa, fa.conj()); B1m += np.outer(fa, fa.conj())
        for op in [A0m, A1m, B0m, B1m]:
            assert np.max(np.abs(op @ op - np.eye(Km))) < 1e-13
        Sm = float(np.real(np.trace(rhom @ (np.kron(A0m, B0m + B1m) + np.kron(A1m, B0m - B1m)))))
        S_ex = 2.0 * math.sqrt(2.0) - 2.0 * (math.sqrt(2.0) - 1.0) / M
        enm, _ = log_negativity(rhom, Km)
        en_ex = math.log2((2 * M**2 + 1) / (3.0 * M))
        assert abs(Sm - S_ex) < 2e-3 and abs(enm - en_ex) < 2e-3
        tsirelson_table.append({"M": M, "K": Km, "S_CHSH_num": Sm, "S_CHSH_exact": S_ex, "E_N_num": enm, "E_N_exact": en_ex})

    bS4 = dd_gamma_scan["1.0"]["CHSH"]

    # Critical eta_c^CHSH = a/b for K=5, 6, 8, 12, 16 (and corresponding d_col, d_tr)
    eta_chsh = []
    for K in [5, 6, 8, 12, 16]:
        u_list = [0.4, 0.7, 1.0, 1.5] if K <= 6 else ([0.25, 0.45, 0.7, 1.0] if K <= 10 else [0.15, 0.25, 0.4, 0.6])
        emax = 1.0
        for eta in np.linspace(1.0, 1.08, 33):
            bS = max(see_saw_chsh(k_quad_rho(K, u, eta, 1.0), K, n_starts=10, seed=K)[0] for u in u_list)
            if bS > 2.0005:
                emax = float(eta)
        dc = float(brentq(lambda d: eta_gaussian_small_L(d)[0] - emax, 0.005, 1.0)) if emax > 1.0 else 0.0
        dt = float(brentq(lambda d: eta_gaussian_small_L(d)[1] - emax, 0.005, 1.5)) if emax > 1.0 else 0.0
        eta_chsh.append({"K": K, "eta_c_lb": emax, "d_col_lb": dc, "d_tr_lb": dt})

    # Wide-spacing Kronecker-delta limit (K = 2..12)
    kron_table = []
    for K in [2, 3, 4, 6, 8, 12]:
        bEN = max(log_negativity(k_kron_rho(K, u, 1.0, 1.0), K)[0] for u in np.logspace(-1, 0.8, 18))
        bS = max(see_saw_chsh(k_kron_rho(K, u, 1.0, 1.0), K, n_starts=10, seed=K)[0] for u in [0.2, 0.5, 1.0, 2.0, 4.0])
        kron_table.append({"K": K, "E_N_max": bEN, "CHSH_max": bS})

    out["k_branch"] = {
        "k5_exact_3d_match_err": k5_match_err,
        "quadratic_uniform": k_table,
        "k4_double_doublet": {
            "asymptotic_CHSH": 1.0 + math.sqrt(2.0),
            "asymptotic_EN": math.log2(1.5),
            "gamma_D_scan": dd_gamma_scan,
            "eta_c_gamma1": eta_c_k4,
            "d_col_c_gamma1": dc_k4,
            "d_tr_c_gamma1": dt_k4,
            "exact_3d_verified": k4_3d,
        },
        "two_scale_tsirelson": tsirelson_table,
        "exact_3d_verified_CHSH": exact_3d_chsh,
        "eta_c_CHSH_lower_bounds": eta_chsh,
        "kronecker_wide_spacing": kron_table,
    }

    # ------------------------------------------------------------------
    # 6. Two-mode Gaussian CV exact bounds & K -> inf consistency
    # ------------------------------------------------------------------
    print("[6/7] Two-mode Gaussian CV exact bounds & spatial thresholds...")
    # Verify K=24 Gaussian-weighted lattice matches static Gaussian at tau = 1.0
    pos_g = np.linspace(-4.0, 4.0, 24)
    wg = np.exp(-pos_g**2)
    en_k24, _ = log_negativity(k_quad_rho(24, 1.0, 1.0, 1.0, pos=pos_g, weights=wg), 24)
    _, en_g1, _ = gaussian_static(1.0, 1.0, 1.0)
    assert abs(en_k24 - en_g1) < 1e-4

    d_ent_col = float(brentq(lambda u: eta_gaussian_small_L(u)[0] - math.sqrt(2.0), 0.1, 2.0))
    d_ent_tr_small = float(brentq(lambda u: eta_gaussian_small_L(u)[1] - math.sqrt(2.0), 0.5, 4.0))
    d_ent_tr_inf = float(brentq(lambda u: u / (math.sqrt(math.pi) * erf(0.5 * u)) - math.sqrt(2.0), 0.5, 4.0))
    d_str_col = float(brentq(lambda u: eta_gaussian_small_L(u)[0] - math.sqrt(5.0) / 2.0, 0.1, 1.5))
    d_str_tr_small = float(brentq(lambda u: eta_gaussian_small_L(u)[1] - math.sqrt(5.0) / 2.0, 0.5, 3.0))

    # Verify asymptotic limits at eta = 1.05, 1.10, 1.20
    for eta_chk in [1.05, 1.10, 1.20]:
        _, en_num, gs_num = gaussian_static(1e5, eta_chk, 1.0)
        en_pred = max(0.0, -0.5 * math.log2(eta_chk**2 - 1.0))
        gs_pred = max(0.0, -0.5 * math.log2(4.0 * (eta_chk**2 - 1.0)))
        assert abs(en_num - en_pred) < 1e-3 and abs(gs_num - gs_pred) < 1e-3

    out["gaussian_cv"] = {
        "k24_vs_gaussian_tau1_err": abs(en_k24 - en_g1),
        "eta_ent_g1": math.sqrt(2.0),
        "eta_steer_g1": math.sqrt(5.0) / 2.0,
        "d_ent_col_over_sigma": d_ent_col,
        "d_ent_tr_smallL_over_sigma": d_ent_tr_small,
        "d_ent_tr_largeL_over_sigma": d_ent_tr_inf,
        "d_steer_col_over_sigma": d_str_col,
        "d_steer_tr_smallL_over_sigma": d_str_tr_small,
    }

    # ------------------------------------------------------------------
    # 7. Experimental benchmarks & publication figures
    # ------------------------------------------------------------------
    print("[7/7] Experimental benchmarks & generating publication figures...")
    rho_d, eps_d = 3510.0, 5.7
    pref_cp = (23.0 * HBAR * C_LIGHT / (4.0 * math.pi * G_N * (4.0 * math.pi / 3.0)**2 * rho_d**2)) * ((eps_d - 1.0) / (eps_d + 2.0))**2
    d_cp_10 = (pref_cp / 0.1)**(1.0 / 6.0)
    d_cp_1 = (pref_cp / 0.01)**(1.0 / 6.0)

    M_bmv, d_bmv, dx_bmv = 1e-14, 450e-6, 250e-6
    R_bmv = (3.0 * M_bmv / (4.0 * math.pi * rho_d))**(1.0 / 3.0)
    rate_bmv = (G_N * M_bmv**2 / HBAR) * (1.0 / (d_bmv - dx_bmv) + 1.0 / (d_bmv + dx_bmv) - 2.0 / d_bmv)
    dphi_20 = rate_bmv * 2.0
    dphi_25 = rate_bmv * 2.5
    s_req = math.asin(C1_max)
    tau_req = 2.0 * s_req / rate_bmv

    # K=5 physical timescale at d = 200 um, span = 100 um, sigma = 1.2 mm
    k5_times = {}
    for M_kg in [1e-14, 1e-12, 1e-11, 1e-10]:
        dx5_m = 25e-6
        sig_m = 1.2e-3
        b_r = (G_N * M_kg**2 / HBAR) * dx5_m**2 / (6.0 * math.sqrt(math.pi) * sig_m**3)
        k5_times[f"{M_kg:.0e}"] = {"b_s_inv": b_r, "t_CHSH_s": 0.8 / b_r}

    out["experimental"] = {
        "diamond_cp_dmin_10pct_um": d_cp_10 * 1e6,
        "diamond_cp_dmin_1pct_um": d_cp_1 * 1e6,
        "bmv_R_um": R_bmv * 1e6,
        "bmv_rate_rad_per_s": rate_bmv,
        "bmv_tau2.0_dphi": dphi_20,
        "bmv_tau2.0_QG_C": abs(math.sin(0.5 * dphi_20)),
        "bmv_tau2.0_QG_CHSH": 2.0 * math.sqrt(1.0 + math.sin(0.5 * dphi_20)**2),
        "bmv_tau2.5_dphi": dphi_25,
        "bmv_tau2.5_QG_C": abs(math.sin(0.5 * dphi_25)),
        "bmv_tau2.5_QG_CHSH": 2.0 * math.sqrt(1.0 + math.sin(0.5 * dphi_25)**2),
        "bmv_tau_req_to_beat_Cmax_s": tau_req,
        "bmv_dphi_req_to_beat_Cmax_rad": 2.0 * s_req,
        "k5_timescales_d200um_sig1.2mm": k5_times,
        "xenonnt_2026_R0_min_90CL_m": 4.9e-10,
        "braccini_2026_R0_max_m": 1.7e-3,
    }

    res_path = os.path.join(ROOT, "AUDITS", "cq-gravity-audit.json")
    os.makedirs(os.path.dirname(res_path), exist_ok=True)
    with open(res_path, "w") as f:
        json.dump(out, f, indent=2)

    # ------------------------------------------------------------------
    # Generate 4 crisp PRD-style figures
    # ------------------------------------------------------------------
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9,
        "axes.labelsize": 9.5,
        "axes.titlesize": 9.5,
        "legend.fontsize": 7.8,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.linewidth": 0.8,
        "lines.linewidth": 1.6,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.04,
    })

    # Figure 1: Two-branch ceilings vs gamma_D + phase diagram of correlation hierarchy
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    gs = np.linspace(0.05, 2.2, 220)
    Cs, Cnfs, Ss, Snfs, F3s, F3nfs = [], [], [], [], [], []
    ss_p = np.concatenate([np.logspace(-5, -2, 80), np.linspace(0.01, 4.0, 3000)])
    for g in gs:
        c = 0.25 * (1.0 - np.exp(-4 * g * ss_p))
        y = np.exp(-g * ss_p) * np.sin(ss_p)
        Cs.append(np.max(np.sqrt(c**2 + y**2) - c))
        Txx = 0.5 * (1.0 + np.exp(-4 * g * ss_p))
        Tyy = 2.0 * c
        up = (0.5 * (Tyy + np.sqrt(Tyy**2 + 4 * y**2)))**2
        um = (0.5 * (np.sqrt(Tyy**2 + 4 * y**2) - Tyy))**2
        Ss.append(2.0 * np.sqrt(np.max(np.maximum(Txx**2 + up, up + um))) / 2.0)
        F3s.append(np.sqrt(np.max(0.5 * (1.0 + np.exp(-8 * g * ss_p)) + 2 * y**2)))
        tx, ty, tz = nf_closed_form(ss_p, g)
        ts = np.sort(np.stack([tx, ty, tz], axis=-1), axis=-1)
        Cnfs.append(np.max(tz))
        Snfs.append(np.sqrt(np.max(ts[:, 1]**2 + ts[:, 2]**2)))
        F3nfs.append(np.sqrt(np.max(tx**2 + ty**2 + tz**2)))

    ax1.axvspan(1.0, 2.2, color="#E4E4E7", alpha=0.55, label=r"CQ gravity ($\gamma_D \geq 1$)")
    ax1.plot(gs, Cs, color="#18181B", label=r"Passive $C_{\max}$")
    ax1.plot(gs, Cnfs, color="#1D4ED8", ls="--", label=r"SLOCC-filtered $C_{\mathrm{NF},\max}$")
    ax1.axvline(1.0, color="#52525B", lw=0.9, ls=":")
    ax1.scatter([1.0], [C1_max], color="#18181B", s=24, zorder=5)
    ax1.scatter([1.0], [sym_table["1.0"]["C_NF_max"]], color="#1D4ED8", s=24, zorder=5)
    ax1.annotate(r"$0.1626$", (1.0, C1_max), xytext=(0.64, 0.08), fontsize=7.8,
                 arrowprops=dict(arrowstyle="-", color="#52525B", lw=0.6))
    ax1.annotate(r"$0.1848$", (1.0, sym_table["1.0"]["C_NF_max"]), xytext=(1.10, 0.25), fontsize=7.8, color="#1D4ED8",
                 arrowprops=dict(arrowstyle="-", color="#1D4ED8", lw=0.6))
    ax1.set_xlim(0.05, 2.2)
    ax1.set_ylim(0.0, 0.95)
    ax1.set_xlabel(r"Decoherence-to-phase ratio $\gamma_D$")
    ax1.set_ylabel(r"Maximal concurrence")
    ax1.legend(frameon=False, loc="upper right")
    ax1.set_title("(a) Entanglement ceiling")

    ax2.axvspan(1.0, 1.5, color="#E4E4E7", alpha=0.55, label=r"CQ gravity ($\gamma_D \geq 1$)")
    ax2.axhline(1.0, color="#B91C1C", lw=0.9, ls=":", label="Classical / LHS bound")
    ax2.plot(gs, Ss, color="#18181B", label=r"$S_{\mathrm{CHSH},\max}/2$")
    ax2.plot(gs, Snfs, color="#1D4ED8", ls="--", label=r"$S_{\mathrm{NF},\max}/2$")
    ax2.plot(gs, F3s, color="#047857", label=r"$F_{3,\max}$ (CJWR)")
    ax2.plot(gs, F3nfs, color="#B45309", ls="-.", label=r"$F_{3,\mathrm{NF},\max}$")
    ax2.axvline(g_hsteer, color="#7C3AED", lw=0.9, ls=":", label=r"$\gamma_D^{\mathrm{hSteer}}=0.930$")
    ax2.set_xlim(0.05, 1.5)
    ax2.set_ylim(0.75, 1.55)
    ax2.set_xlabel(r"Decoherence-to-phase ratio $\gamma_D$")
    ax2.set_ylabel(r"Normalized Bell / steering ratio")
    ax2.legend(frameon=False, loc="upper right", ncol=1)
    ax2.set_title("(b) Bell & steering thresholds")
    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig1_two_branch_ceilings.pdf"))
    fig.savefig(os.path.join(FIG_DIR, "fig1_two_branch_ceilings.png"))
    plt.close(fig)

    # Figure 2: Dynamics at gamma_D = 1 (passive vs filtered vs active driving vs QG) & finite d/sigma
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    ss_d = np.linspace(1e-4, 2.6, 500)
    c_d = 0.25 * (1.0 - np.exp(-4 * ss_d))
    y_d = np.exp(-ss_d) * np.sin(ss_d)
    C_pass = np.sqrt(c_d**2 + y_d**2) - c_d
    _, _, C_nf_d = nf_closed_form(ss_d, 1.0)
    C_qg = np.abs(np.sin(ss_d))
    # One-qubit X drive Omega=0.5
    v = v_pp.copy()
    E_d = expm(L_oneX * (ss_d[1] - ss_d[0]))
    C_drv = []
    for _ in ss_d:
        C_drv.append(two_qubit_metrics(v.reshape(4, 4))[0])
        v = E_d @ v
    ax1.plot(ss_d, C_qg, color="#71717A", ls=":", label=r"Unitary QG ($\gamma_D=0$)")
    ax1.plot(ss_d, C_pass, color="#18181B", label=r"Passive DP ($\gamma_D=1$)")
    ax1.plot(ss_d, C_nf_d, color="#1D4ED8", ls="--", label=r"SLOCC-filtered $C_{\mathrm{NF}}$")
    ax1.plot(ss_d, C_drv, color="#047857", ls="-.", label=r"Active drive ($\Omega X_1$, $\Omega=0.5$)")
    ax1.axhline(C1_max, color="#B91C1C", lw=0.8, ls=":")
    ax1.set_xlim(0.0, 2.6)
    ax1.set_ylim(0.0, 0.35)
    ax1.set_xlabel(r"Dimensionless phase $s = b t / 2$")
    ax1.set_ylabel(r"Concurrence $C$")
    ax1.legend(frameon=False, loc="upper right")
    ax1.set_title(r"(a) Two-branch evolution ($\gamma_D = 1$)")

    ds = np.linspace(1e-3, 2.25, 220)
    def C_max_eta(eta):
        if eta >= math.sqrt(2.0):
            return 0.0
        s_g = np.linspace(1e-5, 2.5, 4000)
        e1 = np.exp(-2.0 * eta * s_g)
        lam = 0.25 * (1.0 - e1 * np.cosh(2.0 * s_g) - np.sqrt(e1**2 * np.sinh(2.0 * s_g)**2 + 4 * e1 * np.sin(s_g)**2))
        return max(0.0, float(np.max(-2.0 * lam)))

    Cc = [C_max_eta(eta_gaussian_small_L(d)[0]) for d in ds]
    Ct0 = [C_max_eta(eta_gaussian_small_L(d)[1]) for d in ds]
    Cti = [C_max_eta(d / (math.sqrt(math.pi) * erf(0.5 * d))) for d in ds]
    ax2.plot(ds, Cc, color="#18181B", label=r"Collinear ($L \to 0$)")
    ax2.plot(ds, Ct0, color="#1D4ED8", ls="--", label=r"Transversal ($L \to 0$)")
    ax2.plot(ds, Cti, color="#047857", ls="-.", label=r"Transversal ($L \to \infty$)")
    ax2.axhline(C1_max, color="#B91C1C", lw=0.8, ls=":", label=r"Universal ceiling $0.1626$")
    ax2.axhline(abs(math.sin(0.5 * dphi_25)), color="#71717A", lw=0.8, ls="--", label=r"BMV QG ($\tau=2.5$ s): $0.1563$")
    ax2.set_xlim(0.0, 2.25)
    ax2.set_ylim(0.0, 0.19)
    ax2.set_xlabel(r"Separation $d / R_0$ (Gaussian smearing)")
    ax2.set_ylabel(r"Peak concurrence $C_{\max}(d/R_0)$")
    ax2.legend(frameon=True, facecolor="white", framealpha=0.95, edgecolor="#E4E4E7",
               loc="upper right", bbox_to_anchor=(0.99, 0.80), fontsize=7.1)
    ax2.set_title(r"(b) Finite-separation decay ($\gamma_D = 1$)")
    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig2_dynamics_and_separation.pdf"))
    fig.savefig(os.path.join(FIG_DIR, "fig2_dynamics_and_separation.png"))
    plt.close(fig)

    # Figure 3: K-branch qudits — E_N scaling and Bell-CHSH violation!
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    Ks = [row["K"] for row in k_table]
    ENs = [row["E_N_max_g1"] for row in k_table]
    S1s = [row["CHSH_lb_g1"] for row in k_table]
    Kk = [row["K"] for row in kron_table]
    ENk = [row["E_N_max"] for row in kron_table]
    ax1.plot(Ks, ENs, "o-", color="#18181B", ms=4, label=r"Quadratic ($L \ll R_0$)")
    ax1.plot(Ks, [0.5 * math.log2(k) - 0.37 for k in Ks], ":", color="#71717A", label=r"$\frac{1}{2}\log_2 K - 0.37$")
    ax1.plot(Kk, ENk, "s--", color="#1D4ED8", ms=4, label=r"Wide-spacing ($\Delta y \gg R_0$)")
    ax1.set_xscale("log", base=2)
    ax1.set_xticks([2, 4, 8, 16])
    ax1.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
    ax1.set_xlabel(r"Number of branches $K$")
    ax1.set_ylabel(r"Max log-negativity $E_N$ (ebits)")
    ax1.legend(frameon=False, loc="upper left")
    ax1.set_title(r"(a) Multi-branch entanglement ($\gamma_D = 1$)")

    ax2.axhline(2.0, color="#B91C1C", lw=0.9, ls=":", label=r"LHV ($S = 2$)")
    ax2.axhline(2.0 * math.sqrt(2.0), color="#52525B", lw=0.8, ls=":", label=r"Tsirelson ($2\sqrt{2}$)")
    ax2.plot(Ks, S1s, "o-", color="#18181B", ms=4, label=r"Uniform ($\gamma_D = 1$)")
    Ks2 = [row["K"] for row in k_table if row["CHSH_lb_g2"] is not None]
    S2s = [row["CHSH_lb_g2"] for row in k_table if row["CHSH_lb_g2"] is not None]
    ax2.plot(Ks2, S2s, "s--", color="#047857", ms=4, label=r"Uniform ($\gamma_D = 2$)")
    K_ts = [row["K"] for row in tsirelson_table] + [25, 36]
    S_ts = [row["S_CHSH_exact"] for row in tsirelson_table] + [2.0 * math.sqrt(2.0) - 2.0 * (math.sqrt(2.0) - 1.0) / m for m in [5, 6]]
    ax2.plot(K_ts, S_ts, "^-", color="#1D4ED8", ms=4.5, label=r"Two-scale $K=M^2$")
    ax2.set_xscale("log", base=2)
    ax2.set_xticks([2, 4, 8, 16, 32])
    ax2.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
    ax2.set_ylim(1.94, 3.18)
    ax2.set_xlabel(r"Number of branches $K$")
    ax2.set_ylabel(r"Verified CHSH value $S$")
    ax2.legend(frameon=False, loc="upper center", ncol=2, fontsize=6.5, columnspacing=0.9)
    ax2.set_title(r"(b) Bell violation for $K \geq 4$")
    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig3_kbranch_bell.pdf"))
    fig.savefig(os.path.join(FIG_DIR, "fig3_kbranch_bell.png"))
    plt.close(fig)

    # Figure 4: Two-mode Gaussian CV phase diagram (eta, tau) and (d/R_0) thresholds
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    taus = np.logspace(-0.5, 2.3, 250)
    for eta, col, ls in [(1.0, "#18181B", "-"), (1.02, "#1D4ED8", "--"), (1.08, "#047857", "-."), (1.20, "#B45309", ":")]:
        vals_en = [gaussian_static(t, eta, 1.0)[1] for t in taus]
        vals_gs = [gaussian_static(t, eta, 1.0)[2] for t in taus]
        ax1.plot(taus, vals_en, color=col, ls=ls, label=rf"$\eta = {eta:.2f}$ ($E_N$)")
    ax1.set_xscale("log")
    ax1.axhline(sym_table["1.0"]["EN_max"], color="#B91C1C", lw=0.8, ls=":", label=r"$K=2$ ceiling ($0.217$)")
    ax1.set_xlabel(r"Dimensionless interaction $\tau = b r_0 t$")
    ax1.set_ylabel(r"Log-negativity $E_N$ (ebits)")
    ax1.legend(frameon=False, loc="upper left", fontsize=7.5)
    ax1.set_title(r"(a) Gaussian CV entanglement ($\gamma_D=1$)")

    etas = np.linspace(1.001, 1.44, 300)
    en_inf = [max(0.0, -0.5 * math.log2(e**2 - 1.0)) if e < math.sqrt(2) else 0.0 for e in etas]
    gs_inf = [max(0.0, -0.5 * math.log2(4.0 * (e**2 - 1.0))) if e < math.sqrt(5) / 2 else 0.0 for e in etas]
    ax2.plot(etas, en_inf, color="#18181B", label=r"$E_N(\tau\to\infty)$")
    ax2.plot(etas, gs_inf, color="#1D4ED8", ls="--", label=r"Gaussian steering $\mathcal{G}(\tau\to\infty)$")
    ax2.axvline(math.sqrt(5) / 2, color="#1D4ED8", lw=0.8, ls=":")
    ax2.axvline(math.sqrt(2), color="#18181B", lw=0.8, ls=":")
    ax2.axvline(eta_chsh[-1]["eta_c_lb"], color="#B91C1C", lw=0.8, ls="-.", label=rf"$K=16$ CHSH ($\eta \leq {eta_chsh[-1]['eta_c_lb']:.4f}$)")
    ax2.annotate(r"$\sqrt{5}/2$", (math.sqrt(5) / 2, 1.35), xytext=(1.13, 1.35), fontsize=7.8, color="#1D4ED8")
    ax2.annotate(r"$\sqrt{2}$", (math.sqrt(2), 1.35), xytext=(1.365, 1.35), fontsize=7.8)
    ax2.set_xlim(1.0, 1.45)
    ax2.set_ylim(0.0, 3.0)
    ax2.set_xlabel(r"Decoherence-to-coupling ratio $\eta = a / |b|$")
    ax2.set_ylabel(r"Asymptotic quantum correlation (bits)")
    ax2.legend(frameon=False, loc="upper right", fontsize=7.4)
    ax2.set_title(r"(b) Correlation hierarchy vs $\eta$")
    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig4_gaussian_hierarchy.pdf"))
    fig.savefig(os.path.join(FIG_DIR, "fig4_gaussian_hierarchy.png"))
    plt.close(fig)

    elapsed = time.time() - t0
    print(f"\nALL CHECKS PASSED in {elapsed:.1f}s! Wrote {res_path} and 4 figures in {FIG_DIR}.")
    print(f"  K=2 gamma=1: C_max={C1_max:.10f}, N_max={0.5*C1_max:.10f}, E_N={math.log2(1+C1_max):.10f}")
    print(f"  K=2 gamma=1: C_NF_max={sym_table['1.0']['C_NF_max']:.10f}, S_NF_max={sym_table['1.0']['S_NF_max']:.10f}, F3_NF_max={sym_table['1.0']['F3_NF_max']:.10f}")
    print(f"  Thresholds: g_CHSH={g_chsh:.10f}, g_CJWR={g_cjwr:.10f}, g_hCHSH={g_hchsh:.10f}, g_hCJWR={g_hcjwr:.10f}, g_hSteer={g_hsteer:.6f}")
    print(f"  R_NV(rho_NF) min = {minR_1:.8f} at s={s_minR_1:.5f}")
    print(f"  Active K=2: oneX_0.5 C={C_ox:.6f} (S={S_ox:.4f}, LHS={lhs_ox:.4f}), best_const C={C_cd:.6f} (S={S_cd:.4f}, LHS={lhs_cd:.4f})")
    print(f"  K=4 double-doublet CHSH = {bS4:.6f} (exact 1+sqrt2={1+math.sqrt(2):.6f}); eta_c={eta_c_k4:.6f} (d_col={dc_k4:.4f}, d_tr={dt_k4:.4f})")
    print(f"  Exact 3D CHSH verified cases: {len(exact_3d_chsh)} (all > 2.005, max={max(x['CHSH_verified'] for x in exact_3d_chsh):.6f})")
    print(f"  BMV QG tau=2.5s C={abs(math.sin(0.5*dphi_25)):.6f}, tau_req={tau_req:.4f} s")


if __name__ == "__main__":
    main()
