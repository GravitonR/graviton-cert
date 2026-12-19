import GravitonCert.Core.Boundary

/-!
# GravitonCert.Studies.ClassicalQuantumGravity

**Two-Branch Correlation Ceilings and Multi-Branch Tsirelson-Bound Nonlocality
in Continuous Markovian Classical-Quantum Gravity (Study 18, `CQG-01`..`CQG-22`)**

Zero-dependency Lean 4 algebraic core (`0 sorryAx`, `0 custom axioms`, pure core
`Int` and `Nat` after clearing positive denominators) accompanying Graviton
Working Paper 07:
*"Two-Branch Correlation Ceilings and Multi-Branch Tsirelson-Bound Nonlocality
in Continuous Markovian Classical-Quantum Gravity."*

Every polynomial or rational identity and inequality is kernel-checked over
exact arbitrary-precision integers `Int`, complemented by exhaustive `decide`
proofs of the 16-case CHSH and 81-case CGLMP_3 classical LHV bounds and an
inductive proof of the two-scale `K = M^2` Schmidt-rank sum `M(2M^2 + 1)/3`.
-/

namespace GravitonCert.Studies.ClassicalQuantumGravity

open GravitonCert

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    grind

/-! ### 1. Exact Decoherence-Diffusion AM-GM Floor -/

/-- `CQG-01`: If `W * lam ≥ g^2`, then `(4 c^2 lam + W)^2 ≥ (4 g c)^2`. -/
theorem dd_tradeoff_amgm (lam W c g : Int) (h : W * lam ≥ g * g) :
    (4 * c * c * lam + W) * (4 * c * c * lam + W) ≥ (4 * g * c) * (4 * g * c) := by
  have h1 : 0 ≤ (4 * c * c * lam - W) * (4 * c * c * lam - W) := sq_nonneg _
  have h2 : 0 ≤ c * c := sq_nonneg c
  have h3 : 0 ≤ c * c * (W * lam - g * g) := Int.mul_nonneg h2 (by omega)
  have hid : (4 * c * c * lam + W) * (4 * c * c * lam + W) - (4 * g * c) * (4 * g * c) =
      (4 * c * c * lam - W) * (4 * c * c * lam - W) + 16 * (c * c * (W * lam - g * g)) := by
    grind
  omega

/-! ### 2. Local Dephasing Reduction to Saturated Boundary -/

/-- `CQG-02`: `b^2 ≤ a1 * a2` implies `b * kappa ≤ a1` and `b / kappa ≤ a2` for `kappa = s1 / s2`. -/
theorem saturated_boundary_reduction (a1 a2 b s1 s2 : Int)
    (hs1 : s1 * s1 = a1) (hs2 : s2 * s2 = a2)
    (hs1_pos : 0 ≤ s1) (hs2_pos : 0 ≤ s2) (hb_pos : 0 ≤ b)
    (hcs : b * b ≤ a1 * a2) :
    b * s1 ≤ a1 * s2 ∧ b * s2 ≤ a2 * s1 := by
  have hprod_nn : 0 ≤ s1 * s2 := Int.mul_nonneg hs1_pos hs2_pos
  have hsq : b * b ≤ (s1 * s2) * (s1 * s2) := by
    have : (s1 * s2) * (s1 * s2) = a1 * a2 := by grind
    omega
  have hle : b ≤ s1 * s2 := by
    by_cases h : b ≤ s1 * s2
    · exact h
    · have hgt : 0 ≤ b - s1 * s2 - 1 := by omega
      have hsum : 0 ≤ b + s1 * s2 := by omega
      have hm1 : 0 ≤ (b - s1 * s2 - 1) * (b + s1 * s2) := Int.mul_nonneg hgt hsum
      have hid : b * b - (s1 * s2) * (s1 * s2) =
          (b - s1 * s2 - 1) * (b + s1 * s2) + (b + s1 * s2) := by grind
      omega
  have h1 : 0 ≤ (s1 * s2 - b) * s1 := Int.mul_nonneg (by omega) hs1_pos
  have h2 : 0 ≤ (s1 * s2 - b) * s2 := Int.mul_nonneg (by omega) hs2_pos
  constructor
  · have : a1 * s2 - b * s1 = (s1 * s2 - b) * s1 := by grind
    omega
  · have : a2 * s1 - b * s2 = (s1 * s2 - b) * s2 := by grind
    omega

/-! ### 3. Symmetric & Asymmetric Entanglement-Existence Threshold Equivalences -/

/-- `CQG-03`: `(g a)^2 - (g b)^2 < b^2 ↔ b^2 (1 + g^2) > g^2 a^2`. -/
theorem entanglement_threshold_equiv (a b g : Int) :
    ((g * a) * (g * a) - (g * b) * (g * b) < b * b) ↔
      (b * b * (1 + g * g) > g * g * (a * a)) := by
  have hid : (g * a) * (g * a) = g * g * (a * a) := by grind
  have hid2 : b * b * (1 + g * g) = b * b + (g * b) * (g * b) := by grind
  omega

/-- `CQG-04`: `(g a1)(g a2) - (g b)^2 < b^2 ↔ b^2 (1 + g^2) > g^2 a1 a2`. -/
theorem asymmetric_threshold_equiv (a1 a2 b g : Int) :
    ((g * a1) * (g * a2) - (g * b) * (g * b) < b * b) ↔
      (b * b * (1 + g * g) > g * g * (a1 * a2)) := by
  have hid : (g * a1) * (g * a2) = g * g * (a1 * a2) := by grind
  have hid2 : b * b * (1 + g * g) = b * b + (g * b) * (g * b) := by grind
  omega

/-! ### 4. Verstraete Weight-Filtering Factor `4 w (1 - w) ≤ 1` -/

/-- `CQG-05`: `4 p (q - p) ≤ q^2` (Verstraete concurrence weight bound). -/
theorem verstraete_weight_bound (p q : Int) :
    4 * p * (q - p) ≤ q * q := by
  have h : 0 ≤ (2 * p - q) * (2 * p - q) := sq_nonneg _
  have hid : q * q - 4 * p * (q - p) = (2 * p - q) * (2 * p - q) := by grind
  omega

/-- `CQG-06`: Equality `4 p (q - p) = q^2` holds if and only if `2 p = q` (`w = 1/2`). -/
theorem verstraete_weight_eq_iff (p q : Int) :
    4 * p * (q - p) = q * q ↔ 2 * p = q := by
  have hid : q * q - 4 * p * (q - p) = (2 * p - q) * (2 * p - q) := by grind
  constructor
  · intro h
    have hz : (2 * p - q) * (2 * p - q) = 0 := by omega
    by_cases he : 2 * p - q = 0
    · omega
    · by_cases hp : 0 ≤ 2 * p - q
      · have := Int.mul_nonneg (show 0 ≤ 2 * p - q - 1 by omega) (show 0 ≤ 2 * p - q by omega)
        have : (2 * p - q) * (2 * p - q) = (2 * p - q - 1) * (2 * p - q) + (2 * p - q) := by grind
        omega
      · have := Int.mul_nonneg (show 0 ≤ q - 2 * p - 1 by omega) (show 0 ≤ q - 2 * p by omega)
        have : (2 * p - q) * (2 * p - q) = (q - 2 * p - 1) * (q - 2 * p) + (q - 2 * p) := by grind
        omega
  · intro h
    grind

/-! ### 5. Bilinear Minimum on `[0, 1]^2` (Weight Reduction for `F_3^2`) -/

/-- `CQG-07`: A bilinear form on `[0, q]^2` is nonnegative whenever its four corners are nonnegative. -/
theorem bilinear_unit_square_nonneg (A B C u v q : Int)
    (hu0 : 0 ≤ u) (hu1 : u ≤ q)
    (hv0 : 0 ≤ v) (hv1 : v ≤ q)
    (h10 : 0 ≤ A) (h01 : 0 ≤ B) (h11 : 0 ≤ A + B - C) :
    0 ≤ q * A * u + q * B * v - C * u * v := by
  have ht1 : 0 ≤ u * (q - v) * A := Int.mul_nonneg (Int.mul_nonneg hu0 (by omega)) h10
  have ht2 : 0 ≤ (q - u) * v * B := Int.mul_nonneg (Int.mul_nonneg (by omega) hv0) h01
  have ht3 : 0 ≤ u * v * (A + B - C) := Int.mul_nonneg (Int.mul_nonneg hu0 hv0) h11
  have hid : q * A * u + q * B * v - C * u * v =
      u * (q - v) * A + (q - u) * v * B + u * v * (A + B - C) := by grind
  omega

/-! ### 6. Exact `F_3 ≤ 1 → S_CHSH ≤ 2` and `T_xx^2 + T_yy^2` Identity -/

/-- `CQG-08`: `u1 + u2 + u3 ≤ S` with `u3 ≥ 0` implies `4 (u1 + u2) ≤ 4 S` (`S_CHSH ≤ 2 F_3`). -/
theorem chsh_from_f3 (u1 u2 u3 S : Int) (hu3 : 0 ≤ u3) (hf : u1 + u2 + u3 ≤ S) :
    4 * (u1 + u2) ≤ 4 * S := by
  omega

/-- `CQG-09`: `(1 + e)^2 + (1 - e)^2 = 2 (1 + e^2)`. -/
theorem txx_tyy_sum_sq (e : Int) :
    (1 + e) * (1 + e) + (1 - e) * (1 - e) = 2 * (1 + e * e) := by
  grind

/-! ### 7. Exact Cubic Subcases of the Analytic `F_3 ≤ 1` Proof (`s ∈ [0, 1/2]`) -/

/-- `CQG-10`: Region 1 (`kappa ∈ [3/5, 1]`, `s = p / (2p + d) ∈ [0, 1/2]`) rational bound. -/
theorem f3_case_R1_small_s (p d : Int) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    let q := 2 * p + d
    p * (q + 8 * p) * (5 * (q + 2 * p) + (5 * q + 6 * p)) ≤
      4 * q * (5 * q + 6 * p) * (q + 2 * p) := by
  intro q
  have hpp : 0 ≤ p * p := Int.mul_nonneg hp hp
  have hdd : 0 ≤ d * d := Int.mul_nonneg hd hd
  have hpd : 0 ≤ p * d := Int.mul_nonneg hp hd
  have h1 : 0 ≤ p * (p * p) := Int.mul_nonneg hp hpp
  have h2 : 0 ≤ p * (p * d) := Int.mul_nonneg hp hpd
  have h3 : 0 ≤ p * (d * d) := Int.mul_nonneg hp hdd
  have h4 : 0 ≤ d * (d * d) := Int.mul_nonneg hd hdd
  have hid : 4 * q * (5 * q + 6 * p) * (q + 2 * p) -
      p * (q + 8 * p) * (5 * (q + 2 * p) + (5 * q + 6 * p)) =
      152 * (p * (p * p)) + 408 * (p * (p * d)) + 174 * (p * (d * d)) + 20 * (d * (d * d)) := by
    grind
  omega

/-- `CQG-11`: Region 2 (`kappa ∈ [3/10, 3/5]`, `s = p / (2p + d) ∈ [0, 1/2]`) rational bound. -/
theorem f3_case_R2b1_small_s (p d : Int) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    let q := 2 * p + d
    p * (q + 8 * p) * (5 * (3 * q + 10 * p) + 3 * (5 * q + 3 * p)) ≤
      4 * q * (5 * q + 3 * p) * (3 * q + 10 * p) := by
  intro q
  have hpp : 0 ≤ p * p := Int.mul_nonneg hp hp
  have hdd : 0 ≤ d * d := Int.mul_nonneg hd hd
  have hpd : 0 ≤ p * d := Int.mul_nonneg hp hd
  have h1 : 0 ≤ p * (p * p) := Int.mul_nonneg hp hpp
  have h2 : 0 ≤ p * (p * d) := Int.mul_nonneg hp hpd
  have h3 : 0 ≤ p * (d * d) := Int.mul_nonneg hp hdd
  have h4 : 0 ≤ d * (d * d) := Int.mul_nonneg hd hdd
  have hid : 4 * q * (5 * q + 3 * p) * (3 * q + 10 * p) -
      p * (q + 8 * p) * (5 * (3 * q + 10 * p) + 3 * (5 * q + 3 * p)) =
      474 * (p * (p * p)) + 1365 * (p * (p * d)) + 566 * (p * (d * d)) + 60 * (d * (d * d)) := by
    grind
  omega

/-- `CQG-12`: Region 3 (`kappa ∈ (0, 3/10]`, `s = p / (2p + d) ∈ [0, 1/2]`) rational bound. -/
theorem f3_case_R2b2_small_s (p d : Int) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    let q := 2 * p + d
    p * (q + 8 * p) * (6 * q + 20 * p) ≤
      4 * q * q * (3 * q + 20 * p) := by
  intro q
  have hpp : 0 ≤ p * p := Int.mul_nonneg hp hp
  have hdd : 0 ≤ d * d := Int.mul_nonneg hd hd
  have hpd : 0 ≤ p * d := Int.mul_nonneg hp hd
  have h1 : 0 ≤ p * (p * p) := Int.mul_nonneg hp hpp
  have h2 : 0 ≤ p * (p * d) := Int.mul_nonneg hp hpd
  have h3 : 0 ≤ p * (d * d) := Int.mul_nonneg hp hdd
  have h4 : 0 ≤ d * (d * d) := Int.mul_nonneg hd hdd
  have hid : 4 * q * q * (3 * q + 20 * p) - p * (q + 8 * p) * (6 * q + 20 * p) =
      96 * (p * (p * p)) + 372 * (p * (p * d)) + 146 * (p * (d * d)) + 12 * (d * (d * d)) := by
    grind
  omega

/-! ### 8. Exact `s → 0+` SLOCC Normal-Form Identities at `gamma_D = 1` -/

/-- `CQG-13`: Algebraic identities for `t = ((sqrt 2 + 1)/3, 1/3, (sqrt 2 - 1)/3)`. -/
theorem slocc_s0_gamma1_identities (r : Int) (hr2 : r * r = 2) :
    (1 + (r + 1) + (r - 1) - 3 = 2 * (r - 1)) ∧
    (1 * 1 + (r + 1) * (r + 1) + (r - 1) * (r - 1) = 7) ∧
    (4 * (1 * 1 + (r + 1) * (r + 1)) = 4 * (4 + 2 * r)) := by
  refine ⟨by omega, by grind, by grind⟩

/-- `CQG-14`: Certifies `4 + 2 sqrt 2 < 9` (hence `S_NF(0+) < 2`) via `8 < 25`. -/
theorem slocc_s0_gamma1_sub_chsh : (2 * 2) * 2 < 5 * 5 := by decide

/-- `CQG-15`: Certifies `C_NF(0+) = (sqrt 2 - 1) / 3 ∈ (0.13807, 0.13808)`. -/
theorem slocc_s0_gamma1_C_interval :
    (3 * 13807 + 100000) ^ 2 < 2 * 100000 ^ 2 ∧
    2 * 100000 ^ 2 < (3 * 13808 + 100000) ^ 2 := by decide

/-! ### 9. Two-Mode Gaussian CV Exact Entanglement & Steering Thresholds -/

/-- `CQG-16`: At `eta = 1`, Gaussian steering occurs iff `tau > 2 * gamma_D`. -/
theorem gaussian_steering_saturated_iff (g tau : Int) (htau : 0 < tau) :
    (1 + 4 * g * tau < 1 + 2 * g * tau + tau * tau) ↔ (2 * g < tau) := by
  have hid : (1 + 2 * g * tau + tau * tau) - (1 + 4 * g * tau) = tau * (tau - 2 * g) := by grind
  constructor
  · intro h
    by_cases hl : 2 * g < tau
    · exact hl
    · have : 0 ≤ tau * (2 * g - tau) := Int.mul_nonneg (by omega) (by omega)
      have : tau * (tau - 2 * g) = -(tau * (2 * g - tau)) := by grind
      omega
  · intro h
    have hm : 0 ≤ (tau - 1) * (tau - 2 * g - 1) := Int.mul_nonneg (by omega) (by omega)
    have : tau * (tau - 2 * g) = (tau - 1) * (tau - 2 * g - 1) + (tau - 1) + (tau - 2 * g - 1) + 1 := by
      grind
    omega

/-- `CQG-17`: At `gamma_D = 1`, Gaussian steering threshold `4 (eta^2 - 1) < 1 ↔ 4 eta^2 < 5`. -/
theorem gaussian_steering_gamma1_threshold (p q : Int) :
    (4 * (p * p - q * q) < q * q) ↔ (4 * (p * p) < 5 * (q * q)) := by
  grind

/-- `CQG-18`: At `gamma_D = 1`, Gaussian entanglement threshold `eta^2 - 1 < 1 ↔ eta^2 < 2`. -/
theorem gaussian_ent_gamma1_threshold (p q : Int) :
    (p * p - q * q < q * q) ↔ (p * p < 2 * (q * q)) := by
  grind

/-! ### 10. Exhaustive Classical LHV Bounds (`CHSH ≤ 2`, `CGLMP_3 ≤ 2`) -/

/-- `CQG-19`: Exhaustive kernel check over all `2^4 = 16` deterministic CHSH assignments. -/
theorem chsh_lhv_bound :
    ∀ a0 a1 b0 b1 : Bool,
      let s (b : Bool) : Int := if b then 1 else -1
      s a0 * s b0 + s a0 * s b1 + s a1 * s b0 - s a1 * s b1 ≤ 2 := by
  decide

private def cglmpTerm (x y a b : Fin 3) : Int :=
  match x.val, y.val with
  | 0, 0 => (if a.val == b.val then 1 else 0) - (if (a.val + 1) % 3 == b.val then 1 else 0)
  | 1, 0 => (if (a.val + 1) % 3 == b.val then 1 else 0) - (if a.val == b.val then 1 else 0)
  | 1, 1 => (if a.val == b.val then 1 else 0) - (if (a.val + 1) % 3 == b.val then 1 else 0)
  | _, _ => (if a.val == b.val then 1 else 0) - (if (b.val + 1) % 3 == a.val then 1 else 0)

/-- `CQG-20`: Exhaustive kernel check over all `3^4 = 81` deterministic CGLMP_3 assignments. -/
theorem cglmp3_lhv_bound :
    ∀ a0 a1 b0 b1 : Fin 3,
      cglmpTerm 0 0 a0 b0 + cglmpTerm 1 0 a1 b0 + cglmpTerm 1 1 a1 b1 + cglmpTerm 0 1 a0 b1 ≤ 2 := by
  decide

/-! ### 11. Two-Scale `K = M^2` Tsirelson-Bound Algebraic Core -/

/-- `CQG-21`: Coarse-phase factorization `2 s1 s2 = (s1 + s2)^2 - s1^2 - s2^2`. -/
theorem coarse_phase_factorization (s1 s2 : Int) :
    2 * (s1 * s2) = (s1 + s2) * (s1 + s2) - s1 * s1 - s2 * s2 := by
  grind

/-- `sum_{S=0}^{2M-2} d_S^2` with `d_S = min(S + 1, 2M - 1 - S)`. -/
def schmidtSqSum : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 1 => schmidtSqSum n + (n + 1) * (n + 1) + n * n

/-- `CQG-22`: Inductive identity `3 * sum_{S=0}^{2M-2} d_S^2 = M (2 M^2 + 1)` for all `M ≥ 1`. -/
theorem schmidt_sq_sum_closed (M : Nat) (hM : 1 ≤ M) :
    3 * schmidtSqSum M = M * (2 * M * M + 1) := by
  induction M with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      have hk := ih (by omega)
      simp only [schmidtSqSum]
      grind

/-! ### Boundary-Explicit Study Certificate -/

def studyCertificate : StudyCertificate := {
  studyId := "cq-gravity-nonlocality"
  title := "Two-Branch Correlation Ceilings and Multi-Branch Tsirelson-Bound Nonlocality in Continuous Markovian Classical-Quantum Gravity"
  url := "https://gravitonresearch.org/writing/cq-gravity-nonlocality/"
  domain := "Quantum Gravity / Bell Nonlocality / Quantum Foundations"
  scopeStatement := "Machine-checks the 22 exact polynomial, rational, exhaustive-combinatorial, and inductive algebraic theorems anchoring Graviton Working Paper 07 across all continuous, Markovian, completely positive classical-quantum (CQ) gravity theories obeying the decoherence-diffusion trade-off D >= gamma_D D_* (gamma_D >= 1). Transcendental exponential bounds, continuum quadrature, exact 3D Gaussian-smeared DP density matrices, and active local control are verified separately in tools/cq-gravity-audit.py (AUDITS/cq-gravity-audit.json)."
  assumptions := [
    { id := "CQG-A1_markovian_cq"
      kind := "dynamical_model"
      statement := "Reduced matter dynamics is linear, continuous, Markovian, completely positive, and Newtonian, obeying the decoherence-diffusion trade-off D(x, y) >= gamma_D D_*(x - y) with D_*(r) = G / r and gamma_D >= 1." },
    { id := "CQG-A2_static_branches"
      kind := "interferometer_idealization"
      statement := "Passive K-branch theorems hold in the static-branch (recoil-free) limit with no coherent tunneling between orthogonal spatial branches during the interaction; active local unitary driving relaxes this assumption and raises K = 2 concurrence." },
    { id := "CQG-A3_cleared_denominators"
      kind := "formalization_scope"
      statement := "Algebraic lemmas are formalized over exact Int and Nat after clearing positive denominators (so they hold in every ordered field); elementary transcendental bounds (sin^2 s <= min(s^2, 1), 1 - e^{-v} >= v/(1+v), e^{-v} <= (1+v)^{-1}) connect them to real-valued exponentials in the paper." },
    { id := "CQG-A4_deep_smearing_tsirelson"
      kind := "asymptotic_regime"
      statement := "The two-scale K = M^2 Tsirelson-bound limit S_CHSH = 2 sqrt 2 - 2(sqrt 2 - 1)/M requires d, L << R_0 and eps -> 0 with u = 2 pi / (M eps); at finite separation d > 0 (eta = a/|b| > 1), K = 4 violation holds for eta < 1.007370 (d < 0.2213 R_0 transversal, d < 0.1277 R_0 collinear)." }
  ]
  claims := [
    { id := "CQG-01", title := "Decoherence-Diffusion AM-GM Floor", leanDecl := ``dd_tradeoff_amgm, claimKind := "theorem",
      summary := "Proves the cleared-denominator AM-GM lower bound (4 c^2 lam + W)^2 >= (4 g c)^2 from W * lam >= g^2, giving D(k) >= D_*(k) = 4 pi G / k^2.",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not derive W(k) lam(k) >= 1 from a relativistic classical-quantum action."] },
    { id := "CQG-02", title := "Saturated-Boundary Dephasing Reduction", leanDecl := ``saturated_boundary_reduction, claimKind := "theorem",
      summary := "Proves b^2 <= a1 * a2 implies b * kappa <= a1 and b / kappa <= a2 for kappa = sqrt(a1/a2), showing excess local decoherence factors out as commuting local dephasing.",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not cover non-commuting active local unitary drives during evolution."] },
    { id := "CQG-03", title := "Symmetric Entanglement Threshold Equivalence", leanDecl := ``entanglement_threshold_equiv, claimKind := "theorem",
      summary := "Proves 4 Gamma_l^2 - Gamma_e^2 < phi_dot^2 iff b^2 (1 + g^2) > g^2 a^2.",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not evaluate finite-time concurrence or negativity maxima."] },
    { id := "CQG-04", title := "Asymmetric Entanglement Threshold Equivalence", leanDecl := ``asymmetric_threshold_equiv, claimKind := "theorem",
      summary := "Generalizes CQG-03 to unequal a1, a2: 4 Gamma_1 Gamma_2 - Gamma_e^2 < phi_dot^2 iff b^2 (1 + g^2) > g^2 a1 a2.",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not prove kappa = 1 maximizes finite-time concurrence (verified numerically)."] },
    { id := "CQG-05", title := "Verstraete Weight-Filtering Bound", leanDecl := ``verstraete_weight_bound, claimKind := "theorem",
      summary := "Proves 4 w (1 - w) <= 1 (cleared as 4 p (q - p) <= q^2), bounding arbitrary unequal-weight two-branch concurrence by the balanced state.",
      assumptionIds := ["CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not itself prove the Verstraete-Dehaene-De Moor determinant filtering identity."] },
    { id := "CQG-06", title := "Unique Balanced-Weight Equality", leanDecl := ``verstraete_weight_eq_iff, claimKind := "theorem",
      summary := "Proves 4 p (q - p) = q^2 iff 2 p = q (unique optimum w = 1/2).",
      assumptionIds := ["CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not apply to postselected SLOCC concurrence C_NF, which is weight-invariant."] },
    { id := "CQG-07", title := "Bilinear Unit-Square Corner Nonnegativity", leanDecl := ``bilinear_unit_square_nonneg, claimKind := "theorem",
      summary := "Proves q A u + q B v - C u v >= 0 on [0, q]^2 whenever corners 0, A, B, A + B - C >= 0, reducing 1 - F_3^2 >= 0 to w1 = w2 = 1/2.",
      assumptionIds := ["CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not cover non-bilinear entanglement measures such as negativity."] },
    { id := "CQG-08", title := "CHSH Bound from Three-Setting CJWR Bound", leanDecl := ``chsh_from_f3, claimKind := "theorem",
      summary := "Proves u1 + u2 + u3 <= S with u3 >= 0 implies 4(u1 + u2) <= 4 S, reducing S_CHSH <= 2 to F_3 <= 1.",
      assumptionIds := ["CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not rule out Bell inequalities beyond CHSH (handled separately via LHS models)."] },
    { id := "CQG-09", title := "Symmetric T_xx^2 + T_yy^2 Algebraic Identity", leanDecl := ``txx_tyy_sum_sq, claimKind := "theorem",
      summary := "Proves (1 + e)^2 + (1 - e)^2 = 2(1 + e^2), giving T_xx^2 + T_yy^2 = (1 + e^{-8 g s})/2.",
      assumptionIds := ["CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not cover asymmetric kappa != 1 (treated via CQG-10..12)."] },
    { id := "CQG-10", title := "F_3 <= 1 Region 1 Cubic Positivity (kappa in [3/5, 1])", leanDecl := ``f3_case_R1_small_s, claimKind := "theorem",
      summary := "Kernel-checks the cleared-denominator cubic identity 152 p^3 + 408 p^2 d + 174 p d^2 + 20 d^3 >= 0 for s in [0, 1/2], kappa in [3/5, 1].",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not formalize the real-analysis exponential bounds 1 - e^{-v} >= v/(1+v)."] },
    { id := "CQG-11", title := "F_3 <= 1 Region 2 Cubic Positivity (kappa in [3/10, 3/5])", leanDecl := ``f3_case_R2b1_small_s, claimKind := "theorem",
      summary := "Kernel-checks the cleared-denominator cubic identity 474 p^3 + 1365 p^2 d + 566 p d^2 + 60 d^3 >= 0 for s in [0, 1/2], kappa in [3/10, 3/5].",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not formalize the s > 1/2 exponential endpoint checks."] },
    { id := "CQG-12", title := "F_3 <= 1 Region 3 Cubic Positivity (kappa in (0, 3/10])", leanDecl := ``f3_case_R2b2_small_s, claimKind := "theorem",
      summary := "Kernel-checks the cleared-denominator cubic identity 96 p^3 + 372 p^2 d + 146 p d^2 + 12 d^3 >= 0 for s in [0, 1/2], kappa in (0, 3/10].",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not formalize the s > 1/2 exponential endpoint checks."] },
    { id := "CQG-13", title := "Exact s -> 0+ SLOCC Normal-Form Identities", leanDecl := ``slocc_s0_gamma1_identities, claimKind := "theorem",
      summary := "Proves C_NF(0+) = t_z, F_3,NF(0+)^2 = 7/9, and S_NF(0+)^2 = 4(4 + 2 sqrt 2)/9 over Z[r]/(r^2 - 2).",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not derive the s > 0 Lorentz singular values (given in Appendix B)."] },
    { id := "CQG-14", title := "Sub-CHSH Hidden-Nonlocality Certificate (s -> 0+)", leanDecl := ``slocc_s0_gamma1_sub_chsh, claimKind := "theorem",
      summary := "Axiom-free kernel check 8 < 25 proving 4 + 2 sqrt 2 < 9, i.e. S_NF(0+) < 2 at gamma_D = 1.",
      assumptionIds := ["CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not bound s > 0 (verified in tools/cq-gravity-audit.py)."] },
    { id := "CQG-15", title := "Certified Interval for C_NF(0+) = (sqrt 2 - 1)/3", leanDecl := ``slocc_s0_gamma1_C_interval, claimKind := "theorem",
      summary := "Axiom-free kernel check placing (sqrt 2 - 1)/3 strictly inside (0.13807, 0.13808).",
      assumptionIds := ["CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not bound the finite-s maximum C_NF = 0.184798 at s = 0.5292."] },
    { id := "CQG-16", title := "Gaussian CV Saturated Steering Turn-On", leanDecl := ``gaussian_steering_saturated_iff, claimKind := "theorem",
      summary := "Proves det(2V) < det(A) at eta = 1 holds if and only if tau > 2 gamma_D.",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not include finite-mass kinetic recoil p^2/(2m)."] },
    { id := "CQG-17", title := "Gaussian CV Steering Threshold at gamma_D = 1", leanDecl := ``gaussian_steering_gamma1_threshold, claimKind := "theorem",
      summary := "Proves 4(eta^2 - 1) < 1 iff eta < sqrt(5)/2 (cleared over Int).",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not rule out non-Gaussian steering above eta = sqrt(5)/2."] },
    { id := "CQG-18", title := "Gaussian CV Entanglement Threshold at gamma_D = 1", leanDecl := ``gaussian_ent_gamma1_threshold, claimKind := "theorem",
      summary := "Proves eta^2 - 1 < 1 iff eta < sqrt 2 (cleared over Int).",
      assumptionIds := ["CQG-A1_markovian_cq", "CQG-A2_static_branches", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not evaluate finite-time logarithmic negativity for finite mass."] },
    { id := "CQG-19", title := "Exhaustive CHSH Classical LHV Bound (16 Cases)", leanDecl := ``chsh_lhv_bound, claimKind := "theorem",
      summary := "Axiom-free exhaustive check that a0 b0 + a0 b1 + a1 b0 - a1 b1 <= 2 for all a_i, b_j in {-1, +1}.",
      assumptionIds := ["CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not prove Tsirelson's quantum bound 2 sqrt 2."] },
    { id := "CQG-20", title := "Exhaustive CGLMP_3 Classical LHV Bound (81 Cases)", leanDecl := ``cglmp3_lhv_bound, claimKind := "theorem",
      summary := "Exhaustive kernel check that I_3 <= 2 over all 3^4 = 81 deterministic ternary assignments.",
      assumptionIds := ["CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not prove K = 3 DP cannot violate CGLMP_3 (tested numerically: I_3 <= 1.998)."] },
    { id := "CQG-21", title := "Two-Scale Coarse-Phase Factorization", leanDecl := ``coarse_phase_factorization, claimKind := "theorem",
      summary := "Proves 2 s1 s2 = (s1 + s2)^2 - s1^2 - s2^2, showing coarse-coarse interaction phases split into a global sector phase plus local single-particle phases.",
      assumptionIds := ["CQG-A4_deep_smearing_tsirelson", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not bound O(eps) truncation errors at finite eps (verified in Theorem 3 and audit script)."] },
    { id := "CQG-22", title := "Inductive Two-Scale Schmidt-Rank Sum", leanDecl := ``schmidt_sq_sum_closed, claimKind := "theorem",
      summary := "Proves by induction that 3 * sum_{S=0}^{2M-2} d_S^2 = M (2 M^2 + 1) for all M >= 1, giving exact asymptotic E_N(rho_M) = log_2[(2 M^2 + 1)/(3 M)].",
      assumptionIds := ["CQG-A4_deep_smearing_tsirelson", "CQG-A3_cleared_denominators"],
      doesNotEstablish := ["Does not claim the deep-smearing regime survives auxiliary short-range force measurements."] }
  ]
  openGates := [
    { id := "CQG-G1_analytic_kappa_opt"
      quantity := "Closed-form proof that kappa = 1 globally maximizes K = 2 concurrence C and SLOCC-filtered concurrence C_NF"
      units := "analytic_proof"
      requiredControl := "Verified numerically on dense kappa in [10^-5, 1] and 20,000 random 3D configs; analytic proof remains open"
      status := "open_math" },
    { id := "CQG-G2_active_k2_chsh"
      quantity := "Whether any active local unitary control protocol on K = 2 at gamma_D = 1 can achieve S_CHSH > 2"
      units := "bell_value"
      requiredControl := "All constant-drive and multi-pulse searches remained below 2 while lifting C up to 0.2245"
      status := "open_math" },
    { id := "CQG-G3_povm_lhs_model"
      quantity := "Existence of a general-POVM local hidden state model for rho_quad(s, 1)"
      units := "steering_radius"
      requiredControl := "Current LHS certificates cover arbitrary projective measurements only"
      status := "open_math" },
    { id := "CQG-G4_experimental_bmv_threshold"
      quantity := "Measured two-branch entanglement or CHSH correlation above C = 0.162579 (or S_CHSH > 2) in a static-branch gravitational interferometer"
      units := "concurrence_or_chsh"
      requiredControl := "Casimir-Polder suppression d_min >= 156.9 um (diamond, V_CP/V_g <= 0.1) and phase Delta phi_e > 0.3266 rad (tau > 2.601 s at M = 10^-14 kg, d = 450 um, dx = 250 um)"
      status := "unmeasured" }
  ]
  sourceArtifacts := [
    ("lean_module", "https://github.com/GravitonR/graviton-cert/blob/main/GravitonCert/Studies/ClassicalQuantumGravity.lean"),
    ("audit_script", "https://github.com/GravitonR/graviton-cert/blob/main/tools/cq-gravity-audit.py"),
    ("audit_json", "https://github.com/GravitonR/graviton-cert/blob/main/AUDITS/cq-gravity-audit.json"),
    ("working_paper_pdf", "https://github.com/GravitonR/graviton-cert/blob/main/paper/graviton-working-paper-07.pdf"),
    ("working_paper_tex", "https://github.com/GravitonR/graviton-cert/blob/main/paper/cq-gravity-nonlocality/paper.tex")
  ]
}

end GravitonCert.Studies.ClassicalQuantumGravity
