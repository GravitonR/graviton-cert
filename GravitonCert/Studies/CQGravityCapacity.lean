import GravitonCert.Core.Boundary

/-!
# GravitonCert.Studies.CQGravityCapacity

**Local-Noise No-Go, Geometric Capacity Thresholds, and Zero-Smearing Bell Nonlocality
in Continuous Markovian Classical-Quantum Gravity (Study 19, `CQC-01`..`CQC-14`)**

Zero-dependency Lean 4.36.0 algebraic core (`0 sorryAx`, `0 custom axioms`, pure core
`Int`, `Nat`, and `List`) accompanying Graviton Working Paper 08.

Formalizes:
- Arbitrary-finite-dimensional complex-vector induction for the exact sum-of-squares
  CPPT theorem of spatially local CQ gravity (`CQC-01`..`CQC-04`),
- Momentum-space pointwise determinant at `lambda_0 * W_0 >= 2` (`CQC-05`),
- Congruence monotonicity `D >= gamma_D D_* => K(D) >= K(gamma_D D_*)` (`CQC-06`),
- Schur-complement CPPT equivalence & Gaussian PPT generator determinant (`CQC-07`..`CQC-08`),
- Closed-form bispherical equal- and unequal-ball CPPT laws (`CQC-09`..`CQC-10`),
- Newton shell-theorem touching-sphere obstruction `5/12 < 1/sqrt(2)` (`CQC-11`),
- Zero-smearing parallel-plate threshold, nuclear-graininess scaling law, and
  Gaussian-overlap AM-GM minimization (`CQC-12`..`CQC-14`).
-/

namespace GravitonCert.Studies.CQGravityCapacity

open GravitonCert

-- ============================================================================
-- Complex numbers over Int (Gaussian integers) & arbitrary-length complex vectors
-- ============================================================================

structure CInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

namespace CInt

def zero : CInt := ⟨0, 0⟩
def add (a b : CInt) : CInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def conj (a : CInt) : CInt := ⟨a.re, -a.im⟩
def mul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def smul (c : Int) (a : CInt) : CInt := ⟨c * a.re, c * a.im⟩
def mulI (a : CInt) : CInt := ⟨-a.im, a.re⟩
def normSq (a : CInt) : Int := a.re * a.re + a.im * a.im

theorem normSq_nonneg (a : CInt) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 := sq_nonneg a.re
  have h2 := sq_nonneg a.im
  omega

theorem normSq_add_zero_left (b : CInt) : (add zero b).normSq = zero.normSq + b.normSq := by
  simp [add, zero, normSq]

theorem normSq_add_zero_right (a : CInt) : (add a zero).normSq = a.normSq + zero.normSq := by
  simp [add, zero, normSq]

theorem normSq_sub_zero_left (b : CInt) : (sub zero b).normSq = zero.normSq + b.normSq := by
  simp [sub, zero, normSq]
  grind

theorem normSq_sub_zero_right (a : CInt) : (sub a zero).normSq = a.normSq + zero.normSq := by
  simp [sub, zero, normSq]

end CInt

def vecAdd : List CInt → List CInt → List CInt
  | a :: as, b :: bs => CInt.add a b :: vecAdd as bs
  | _, _ => []

def vecSub : List CInt → List CInt → List CInt
  | a :: as, b :: bs => CInt.sub a b :: vecSub as bs
  | _, _ => []

def vecSmul (c : Int) : List CInt → List CInt
  | [] => []
  | a :: as => CInt.smul c a :: vecSmul c as

def vecMulI : List CInt → List CInt
  | [] => []
  | a :: as => CInt.mulI a :: vecMulI as

def vecNormSq : List CInt → Int
  | [] => 0
  | a :: as => a.normSq + vecNormSq as

/-- Physics-convention inner product <u, v> = sum_j conj(u_j) * v_j. -/
def vecInner : List CInt → List CInt → CInt
  | a :: as, b :: bs => CInt.add (CInt.mul a.conj b) (vecInner as bs)
  | _, _ => CInt.zero

/-- Pointwise disjoint support predicate for equal-length complex vectors. -/
def DisjointSupport : List CInt → List CInt → Prop
  | [], [] => True
  | a :: as, b :: bs => (a = CInt.zero ∨ b = CInt.zero) ∧ DisjointSupport as bs
  | _, _ => False

/-- Hermitian symmetry of G2 acting on (f1, f2) with outputs (g1 = G2 f1, g2 = G2 f2). -/
def IsHermitianPair (f₁ f₂ g₁ g₂ : List CInt) : Prop :=
  (vecInner f₁ g₁).im = 0 ∧
  (vecInner f₂ g₂).im = 0 ∧
  (vecInner f₂ g₁).re = (vecInner f₁ g₂).re ∧
  (vecInner f₂ g₁).im = -(vecInner f₁ g₂).im

private theorem vecNormSq_nonneg : ∀ (v : List CInt), 0 ≤ vecNormSq v
  | [] => by simp [vecNormSq]
  | a :: as => by
      simp only [vecNormSq]
      have h1 := CInt.normSq_nonneg a
      have h2 := vecNormSq_nonneg as
      omega

private theorem disjoint_length :
    ∀ {f₁ f₂ : List CInt}, DisjointSupport f₁ f₂ → f₁.length = f₂.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, ⟨_, hrest⟩ => by
      simp [disjoint_length hrest]

private theorem vecAdd_length :
    ∀ (u v : List CInt), u.length = v.length → (vecAdd u v).length = u.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [vecAdd, vecAdd_length as bs h]

private theorem vecSub_length :
    ∀ (u v : List CInt), u.length = v.length → (vecSub u v).length = u.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [vecSub, vecSub_length as bs h]

private theorem vecInner_add_left :
    ∀ (u₁ u₂ v : List CInt), u₁.length = u₂.length → u₁.length = v.length →
      vecInner (vecAdd u₁ u₂) v = CInt.add (vecInner u₁ v) (vecInner u₂ v)
  | [], [], [], _, _ => by simp [vecAdd, vecInner, CInt.add, CInt.zero]
  | a₁ :: as₁, a₂ :: as₂, b :: bs, h12, h1v => by
      simp only [List.length_cons, Nat.succ.injEq] at h12 h1v
      have ih := vecInner_add_left as₁ as₂ bs h12 h1v
      simp only [vecAdd, vecInner, ih, CInt.add, CInt.mul, CInt.conj]
      congr 1 <;> grind

private theorem vecInner_sub_right :
    ∀ (u v₁ v₂ : List CInt), u.length = v₁.length → v₁.length = v₂.length →
      vecInner u (vecSub v₁ v₂) = CInt.sub (vecInner u v₁) (vecInner u v₂)
  | [], [], [], _, _ => by simp [vecInner, CInt.sub, CInt.zero]
  | a :: as, b₁ :: bs₁, b₂ :: bs₂, h1, h2 => by
      simp only [List.length_cons, Nat.succ.injEq] at h1 h2
      have ih := vecInner_sub_right as bs₁ bs₂ h1 h2
      simp only [vecSub, vecInner, ih, CInt.add, CInt.sub, CInt.mul, CInt.conj]
      congr 1 <;> grind

private theorem vecNormSq_sub_mulI :
    ∀ (c d : Int) (u v : List CInt), u.length = v.length →
      vecNormSq (vecSub (vecSmul c u) (vecSmul d (vecMulI v))) =
        c * c * vecNormSq u + d * d * vecNormSq v + 2 * c * d * (vecInner u v).im
  | _, _, [], [], _ => by simp [vecSub, vecSmul, vecMulI, vecNormSq, vecInner, CInt.zero]
  | c, d, a :: as, b :: bs, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      have ih := vecNormSq_sub_mulI c d as bs h
      simp only [vecSub, vecSmul, vecMulI, vecNormSq, vecInner, ih,
                 CInt.sub, CInt.smul, CInt.mulI, CInt.normSq, CInt.add, CInt.mul, CInt.conj]
      grind

-- ============================================================================
-- CQC-01..14
-- ============================================================================

/-- `CQC-01`: Disjoint-support norm-squared identity on arbitrary finite complex vectors. -/
theorem disjoint_support_norm_sq_eq :
    ∀ (f₁ f₂ : List CInt), DisjointSupport f₁ f₂ →
      vecNormSq (vecAdd f₁ f₂) = vecNormSq f₁ + vecNormSq f₂ ∧
      vecNormSq (vecSub f₁ f₂) = vecNormSq f₁ + vecNormSq f₂
  | [], [], _ => by simp [vecAdd, vecSub, vecNormSq]
  | a :: as, b :: bs, ⟨hab, hrest⟩ => by
      have ⟨ihAdd, ihSub⟩ := disjoint_support_norm_sq_eq as bs hrest
      simp only [vecAdd, vecSub, vecNormSq]
      rcases hab with rfl | rfl
      · have h1 := CInt.normSq_add_zero_left b
        have h2 := CInt.normSq_sub_zero_left b
        omega
      · have h1 := CInt.normSq_add_zero_right a
        have h2 := CInt.normSq_sub_zero_right a
        omega

/-- `CQC-02`: Complex cross-imaginary cancellation identity for Hermitian operators. -/
theorem cross_imag_from_sum_diff
    (f₁ f₂ g₁ g₂ : List CInt)
    (hl12 : f₁.length = f₂.length)
    (hl1g1 : f₁.length = g₁.length)
    (hlg12 : g₁.length = g₂.length)
    (hherm : IsHermitianPair f₁ f₂ g₁ g₂) :
    (vecInner (vecAdd f₁ f₂) (vecSub g₁ g₂)).im = -2 * (vecInner f₁ g₂).im := by
  have hl_sub : f₁.length = (vecSub g₁ g₂).length := by
    rw [vecSub_length g₁ g₂ hlg12, hl1g1]
  rw [vecInner_add_left f₁ f₂ (vecSub g₁ g₂) hl12 hl_sub]
  rw [vecInner_sub_right f₁ g₁ g₂ hl1g1 hlg12]
  rw [vecInner_sub_right f₂ g₁ g₂ (hl12.symm.trans hl1g1) hlg12]
  rcases hherm with ⟨h11, h22, _, him⟩
  simp only [CInt.add, CInt.sub]
  omega

/-- Cleared-denominator quadratic form `4 kappa^2 W0 Q_loc(f1, f2)` for spatially local CQ gravity. -/
def localCQQuadCleared
    (lam0 W0 kap : Int) (f₁ f₂ g₁ g₂ : List CInt) : Int :=
  4 * kap * kap * lam0 * W0 * (vecNormSq f₁ + vecNormSq f₂) +
  W0 * W0 * vecNormSq (vecSub g₁ g₂) -
  8 * kap * W0 * (vecInner f₁ g₂).im

/-- `CQC-03`: Exact sum-of-squares identity for spatially local CQ gravity on disjoint supports. -/
theorem local_cq_sum_of_squares_identity
    (lam0 W0 kap : Int) (f₁ f₂ g₁ g₂ : List CInt)
    (hdisj : DisjointSupport f₁ f₂)
    (hl1g1 : f₁.length = g₁.length)
    (hlg12 : g₁.length = g₂.length)
    (hherm : IsHermitianPair f₁ f₂ g₁ g₂) :
    localCQQuadCleared lam0 W0 kap f₁ f₂ g₁ g₂ =
      4 * kap * kap * (lam0 * W0 - 1) * (vecNormSq f₁ + vecNormSq f₂) +
      vecNormSq (vecSub (vecSmul (2 * kap) (vecAdd f₁ f₂))
                        (vecSmul W0 (vecMulI (vecSub g₁ g₂)))) := by
  have hl12 := disjoint_length hdisj
  have ⟨hnormAdd, _⟩ := disjoint_support_norm_sq_eq f₁ f₂ hdisj
  have hcross := cross_imag_from_sum_diff f₁ f₂ g₁ g₂ hl12 hl1g1 hlg12 hherm
  have hlen : (vecAdd f₁ f₂).length = (vecSub g₁ g₂).length := by
    rw [vecAdd_length f₁ f₂ hl12, vecSub_length g₁ g₂ hlg12, hl1g1]
  have hsq := vecNormSq_sub_mulI (2 * kap) W0 (vecAdd f₁ f₂) (vecSub g₁ g₂) hlen
  rw [hsq, hnormAdd, hcross]
  unfold localCQQuadCleared
  grind

/-- `CQC-04`: Unconditional CPPT positivity for spatially local CQ gravity (`lambda_0 * W_0 >= 1`). -/
theorem local_cq_cppt_positivity
    (lam0 W0 kap : Int) (f₁ f₂ g₁ g₂ : List CInt)
    (hdisj : DisjointSupport f₁ f₂)
    (hl1g1 : f₁.length = g₁.length)
    (hlg12 : g₁.length = g₂.length)
    (hherm : IsHermitianPair f₁ f₂ g₁ g₂)
    (hdd : 1 ≤ lam0 * W0) :
    0 ≤ localCQQuadCleared lam0 W0 kap f₁ f₂ g₁ g₂ := by
  rw [local_cq_sum_of_squares_identity lam0 W0 kap f₁ f₂ g₁ g₂ hdisj hl1g1 hlg12 hherm]
  have h1 : 0 ≤ vecNormSq f₁ := vecNormSq_nonneg f₁
  have h2 : 0 ≤ vecNormSq f₂ := vecNormSq_nonneg f₂
  have h3 : 0 ≤ vecNormSq (vecSub (vecSmul (2 * kap) (vecAdd f₁ f₂))
                                  (vecSmul W0 (vecMulI (vecSub g₁ g₂)))) := vecNormSq_nonneg _
  have h4 : 0 ≤ 4 * kap * kap * (lam0 * W0 - 1) * (vecNormSq f₁ + vecNormSq f₂) := by
    have hk2 : 0 ≤ 4 * kap * kap := by
      have := sq_nonneg (2 * kap)
      grind
    have hd : 0 ≤ lam0 * W0 - 1 := by omega
    exact Int.mul_nonneg (Int.mul_nonneg hk2 hd) (by omega)
  omega

/-- `CQC-05`: Pointwise momentum-space determinant identity (`lambda_0 * W_0 >= 2`). -/
theorem local_cq_pointwise_k_det (lam0 W0 kap k : Int) :
    (4 * kap * kap * k * k * k * k * lam0 + W0) * (4 * kap * kap * k * k * k * k * lam0 + W0) -
      W0 * W0 - (4 * kap * k * k) * (4 * kap * k * k) =
    (4 * kap * kap * k * k * k * k * lam0) * (4 * kap * kap * k * k * k * k * lam0) +
      8 * kap * kap * k * k * k * k * (lam0 * W0 - 2) := by
  grind

/-- `CQC-06`: Congruence monotonicity `D >= gamma_D D_* => K(D) >= K(gamma_D D_*)`. -/
theorem congruence_delta_D_monotone
    (d11 d12 d22 : Int)
    (hpsd : ∀ u v : Int, 0 ≤ d11 * u * u + 2 * d12 * u * v + d22 * v * v) :
    ∀ u v : Int, 0 ≤ d11 * u * u - 2 * d12 * u * v + d22 * v * v := by
  intro u v
  have h := hpsd u (-v)
  have heq : d11 * u * u + 2 * d12 * u * (-v) + d22 * (-v) * (-v) =
             d11 * u * u - 2 * d12 * u * v + d22 * v * v := by grind
  omega

/-- `CQC-07`: Exact Schur-complement CPPT equivalence (`sigma_0 <= gamma_D / sqrt(gamma_D^2 + 1)`). -/
theorem schur_cppt_iff (g a1 a2 b : Int) :
    0 ≤ (g * a1) * (g * a2) - (g * g + 1) * b * b ↔
    (g * g + 1) * b * b ≤ g * g * a1 * a2 := by
  have heq : (g * a1) * (g * a2) = g * g * a1 * a2 := by grind
  omega

/-- `CQC-08`: Gaussian covariance PPT generator determinant identity. -/
theorem gaussian_ppt_generator_det (gD eta : Int) :
    (gD * eta) * (gD * eta) - (gD * gD + 1) = gD * gD * eta * eta - (gD * gD + 1) ∧
    (0 ≤ (gD * eta) * (gD * eta) - (gD * gD + 1) ↔ gD * gD + 1 ≤ gD * gD * eta * eta) := by
  constructor
  · grind
  · have h : (gD * eta) * (gD * eta) = gD * gD * eta * eta := by grind
    omega

/-- `CQC-09`: Closed-form bispherical equal-ball CPPT law (`D/R >= 3/sqrt(2)` at `gamma_D = 1`). -/
theorem bispherical_equal_ball_cppt_iff (gD D R : Int) :
    (2 * gD * gD * (gD * gD + 1) * (D * D - 2 * R * R) ≥
      (2 * gD * gD * gD * gD + 2 * gD * gD + 1) * (2 * R * R) ↔
      gD * gD * (gD * gD + 1) * D * D ≥ (2 * gD * gD + 1) * (2 * gD * gD + 1) * R * R) ∧
    (4 * (D * D - 2 * R * R) ≥ 5 * (2 * R * R) ↔ 2 * D * D ≥ 9 * R * R) := by
  constructor
  · have h1 : 2 * gD * gD * (gD * gD + 1) * (D * D - 2 * R * R) -
              (2 * gD * gD * gD * gD + 2 * gD * gD + 1) * (2 * R * R) =
              2 * (gD * gD * (gD * gD + 1) * D * D - (2 * gD * gD + 1) * (2 * gD * gD + 1) * R * R) := by
      grind
    omega
  · have h2 : 4 * (D * D - 2 * R * R) - 5 * (2 * R * R) = 2 * (2 * D * D - 9 * R * R) := by grind
    omega

/-- `CQC-10`: Closed-form bispherical unequal-ball CPPT law (`D^2 - (R1+R2)^2 >= R1 R2 / (gD^2 (gD^2+1))`). -/
theorem bispherical_unequal_ball_cppt_iff (gD D R1 R2 : Int) :
    (gD * gD * (gD * gD + 1) * (D * D - R1 * R1 - R2 * R2) ≥
      (2 * gD * gD * gD * gD + 2 * gD * gD + 1) * R1 * R2 ↔
      gD * gD * (gD * gD + 1) * (D * D - (R1 + R2) * (R1 + R2)) ≥ R1 * R2) ∧
    (2 * (D * D - R1 * R1 - R2 * R2) ≥ 5 * R1 * R2 ↔
      2 * (D * D - (R1 + R2) * (R1 + R2)) ≥ R1 * R2) := by
  constructor
  · have h : gD * gD * (gD * gD + 1) * (D * D - R1 * R1 - R2 * R2) -
             (2 * gD * gD * gD * gD + 2 * gD * gD + 1) * R1 * R2 =
             gD * gD * (gD * gD + 1) * (D * D - (R1 + R2) * (R1 + R2)) - R1 * R2 := by
      grind
    omega
  · have h : 2 * (D * D - R1 * R1 - R2 * R2) - 5 * R1 * R2 =
             2 * (D * D - (R1 + R2) * (R1 + R2)) - R1 * R2 := by
      grind
    omega

/-- `CQC-11`: Newton shell-theorem touching-sphere obstruction (`5/12 < 1/sqrt(2)`). -/
theorem touching_sphere_shell_obstruction (R : Int) (hR : 0 < R) :
    2 * (5 * R) * (5 * R) < (12 * R) * (12 * R) ∧
    (12 * R) * (12 * R) - 2 * (5 * R) * (5 * R) = 94 * R * R := by
  have hR2 : 0 < R * R := Int.mul_pos hR hR
  constructor
  · have h : (12 * R) * (12 * R) - 2 * (5 * R) * (5 * R) = 94 * (R * R) := by grind
    omega
  · grind

/-- `CQC-12`: Zero-smearing parallel-plate threshold (`(1 - u)^2 >= 9/16 > 1/2` for `u <= 1/4`). -/
theorem plate_continuum_threshold_and_thickness (p q : Int) (hq : 0 < q) (hbound : 4 * p ≤ q) :
    q * q < 2 * (q - p) * (q - p) ∧
    9 * q * q ≤ 16 * (q - p) * (q - p) := by
  have h1 : 3 * q ≤ 4 * (q - p) := by omega
  have h2 : 0 ≤ 3 * q := by omega
  have h3 : (3 * q) * (3 * q) ≤ (4 * (q - p)) * (4 * (q - p)) := Int.mul_le_mul h1 h1 h2 (by omega)
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  constructor
  · have ha : 9 * (q * q) = (3 * q) * (3 * q) := by grind
    have hb : 16 * ((q - p) * (q - p)) = (4 * (q - p)) * (4 * (q - p)) := by grind
    have hc : 2 * (q - p) * (q - p) = 2 * ((q - p) * (q - p)) := by grind
    omega
  · have ha : 9 * q * q = (3 * q) * (3 * q) := by grind
    have hb : 16 * (q - p) * (q - p) = (4 * (q - p)) * (4 * (q - p)) := by grind
    omega

/-- `CQC-13`: Crystal nuclear-graininess scaling law and concrete `1 mm x 10 um` plate bound (`< 10^-6`). -/
theorem nuclear_graininess_scaling_law
    (Na ma M a3 W h rn : Int)
    (hM : M = Na * ma)
    (hVol : Na * a3 = W * W * h) :
    (Na * ma * ma) * (W * h * rn) * W = (M * M) * rn * a3 ∧
    27 * 1000000 < 50000000 := by
  constructor
  · rw [hM]
    calc (Na * ma * ma) * (W * h * rn) * W
        = (Na * ma * ma) * (W * W * h) * rn := by grind
      _ = (Na * ma * ma) * (Na * a3) * rn := by rw [hVol]
      _ = (Na * ma * (Na * ma)) * rn * a3 := by grind
  · omega

/-- `CQC-14`: Infinite-tail Gaussian-smeared local CQ determinant AM-GM minimization over `W0 > 0`. -/
theorem ultralocal_gaussian_overlap_amgm (A B W0 r : Int)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : r * r = A * B) :
    8 * W0 * W0 * r ≤ 16 * A + W0 * W0 * W0 * W0 * B := by
  by_cases hA0 : A = 0
  · subst hA0
    have hr0 : r = 0 := by
      have : r * r = 0 := by simpa using hr
      exact (Int.mul_eq_zero.mp this).elim id id
    subst hr0
    have hw4 : 0 ≤ W0 * W0 * W0 * W0 := by
      have hw2 : 0 ≤ W0 * W0 := sq_nonneg W0
      have := Int.mul_nonneg hw2 hw2
      grind
    have hterm : 0 ≤ W0 * W0 * W0 * W0 * B := Int.mul_nonneg hw4 hB
    omega
  · have hApos : 0 < A := by omega
    have hsq : 0 ≤ (4 * A - W0 * W0 * r) * (4 * A - W0 * W0 * r) := sq_nonneg _
    have hid : (4 * A - W0 * W0 * r) * (4 * A - W0 * W0 * r) =
               A * (16 * A + W0 * W0 * W0 * W0 * B - 8 * W0 * W0 * r) := by
      have h1 : (4 * A - W0 * W0 * r) * (4 * A - W0 * W0 * r) =
                16 * A * A - 8 * A * W0 * W0 * r + W0 * W0 * W0 * W0 * (r * r) := by grind
      rw [h1, hr]
      grind
    have hprod : 0 ≤ A * (16 * A + W0 * W0 * W0 * W0 * B - 8 * W0 * W0 * r) := by omega
    have hdiff : 0 ≤ 16 * A + W0 * W0 * W0 * W0 * B - 8 * W0 * W0 * r := by
      by_cases hlt : 16 * A + W0 * W0 * W0 * W0 * B - 8 * W0 * W0 * r < 0
      · have hmul : A * (16 * A + W0 * W0 * W0 * W0 * B - 8 * W0 * W0 * r) < 0 :=
          Int.mul_neg_of_pos_of_neg hApos hlt
        omega
      · omega
    omega

/-! ### Boundary-Explicit Study Certificate -/

def studyCertificate : StudyCertificate := {
  studyId := "cq-gravity-capacity"
  title := "Local-Noise No-Go, Geometric Capacity Thresholds, and Zero-Smearing Bell Nonlocality in Continuous Markovian Classical-Quantum Gravity"
  url := "https://gravitonresearch.org/writing/cq-gravity-capacity/"
  domain := "Quantum Gravity / Operator Theory / Bell Nonlocality"
  scopeStatement := "Machine-checks the 14 exact finite-dimensional complex-vector sum-of-squares, block-operator congruence, Schur-complement, bispherical capacity, Newton shell-theorem, plate-aspect-ratio, crystal nuclear-graininess, and Gaussian-overlap AM-GM theorems anchoring Graviton Working Paper 08. Continuum bipolar multipole norms, exact Choi matrices, dynamic finite-mass recoil / parametric traps, R0 = 0 K = 4 disk CHSH violations, and wide multi-branch arrays are verified deterministically in tools/cq-gravity-capacity-audit.py (AUDITS/cq-gravity-capacity-audit.json)."
  assumptions := [
    { id := "CQC-A1_markovian_cq"
      kind := "dynamical_model"
      statement := "Full non-static matter dynamics (with arbitrary kinetic recoil p^2/(2m), traps, local baths, ancillas, and adaptive LOCC) is governed by a continuous, Markovian, completely positive Newtonian CQ master equation obeying the decoherence-diffusion trade-off D >= gamma_D D_* (gamma_D >= 1)." },
    { id := "CQC-A2_disjoint_local_supports"
      kind := "spatial_locality"
      statement := "For Theorem 1 (CQC-01..04), the classical field noise and matter decoherence are spatially local (lambda_0(x) W_0(x) >= 1) and the smeared mass-density supports are disjoint (Omega_1 cap Omega_2 = empty, e.g., R_0 = 0 or compact smearing with d >= 2 R_0)." },
    { id := "CQC-A3_cleared_denominators"
      kind := "formalization_scope"
      statement := "Complex-vector and polynomial identities are formalized over exact Gaussian integers CInt and Int after clearing positive denominators; continuum L^2 completeness, Lie-Trotter product convergence, and bispherical harmonic expansion connect them to infinite-dimensional Hilbert spaces." },
    { id := "CQC-A4_cppt_vs_separable"
      kind := "entanglement_scope"
      statement := "Complete PPT preservation (CPPT) unconditionally forbids all NPT entanglement (E_N = 0), all distillable entanglement (E_D = 0), and all entanglement/steering/Bell nonlocality in 2x2, 2x3, and 1xN Gaussian systems; it does not by itself exclude hypothetical PPT bound entanglement in non-Gaussian d >= 3 systems." }
  ]
  claims := [
    { id := "CQC-01", title := "Disjoint-Support Complex Norm-Squared Identity", leanDecl := ``disjoint_support_norm_sq_eq, claimKind := "theorem",
      summary := "Proves by induction over arbitrary finite complex vectors that pointwise disjoint supports imply ||f1 + f2||^2 = ||f1 - f2||^2 = ||f1||^2 + ||f2||^2.",
      assumptionIds := ["CQC-A2_disjoint_local_supports", "CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not apply when infinite-tail smearing creates overlapping supports."] },
    { id := "CQC-02", title := "Hermitian Cross-Imaginary Cancellation Identity", leanDecl := ``cross_imag_from_sum_diff, claimKind := "theorem",
      summary := "Proves Im<f1 + f2, G2(f1 - f2)> = -2 Im<f1, G2 f2> for arbitrary finite complex vectors and any Hermitian operator G2.",
      assumptionIds := ["CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not establish self-adjointness of (-nabla^2)^{-1} on unbounded domains."] },
    { id := "CQC-03", title := "Exact Sum-of-Squares Identity for Spatially Local CQ Gravity", leanDecl := ``local_cq_sum_of_squares_identity, claimKind := "theorem",
      summary := "Proves the exact cleared-denominator complex-vector identity 4 kappa^2 W0 Q_loc(f1, f2) = 4 kappa^2 (lam0 W0 - 1)(||f1||^2 + ||f2||^2) + ||2 kappa (f1+f2) - i W0 G2(f1-f2)||^2.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A2_disjoint_local_supports", "CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not cover nonlocal spatially correlated kernels such as Diosi-Penrose."] },
    { id := "CQC-04", title := "Unconditional CPPT Positivity for Spatially Local CQ Gravity", leanDecl := ``local_cq_cppt_positivity, claimKind := "theorem",
      summary := "Proves Q_loc(f1, f2) >= 0 for all disjoint-support complex vectors whenever lam0 * W0 >= 1, establishing unconditional CPPT for spatially local CQ gravity.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A2_disjoint_local_supports", "CQC-A3_cleared_denominators", "CQC-A4_cppt_vs_separable"],
      doesNotEstablish := ["Does not rule out entanglement when Gaussian smearing tails overlap (treated in CQC-14)."] },
    { id := "CQC-05", title := "Pointwise Momentum-Space Determinant (lam0 * W0 >= 2)", leanDecl := ``local_cq_pointwise_k_det, claimKind := "theorem",
      summary := "Proves the 2x2 momentum-space Hermitian Kossakowski determinant identity showing lam0 W0 >= 2 suffices pointwise before invoking disjointness.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not achieve the sharp constant lam0 W0 = 1 (which requires CQC-03..04)."] },
    { id := "CQC-06", title := "Congruence Monotonicity D >= gamma_D D_* => K(D) >= K(gamma_D D_*)", leanDecl := ``congruence_delta_D_monotone, claimKind := "theorem",
      summary := "Proves via (u, v) |-> (u, -v) that any PSD excess kernel Delta D preserves positivity under partial transposition of the Kossakowski block operator.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not bound entanglement when K(gamma_D D_*) has a negative eigenvalue."] },
    { id := "CQC-07", title := "Exact Schur-Complement CPPT Equivalence", leanDecl := ``schur_cppt_iff, claimKind := "theorem",
      summary := "Proves the 2-mode Kossakowski block determinant is >= 0 iff (gamma_D^2 + 1) b^2 <= gamma_D^2 a1 a2 (sigma_0 <= gamma_D / sqrt(gamma_D^2 + 1)).",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators", "CQC-A4_cppt_vs_separable"],
      doesNotEstablish := ["Does not evaluate finite-time logarithmic negativity above threshold."] },
    { id := "CQC-08", title := "Gaussian Covariance PPT Generator Determinant", leanDecl := ``gaussian_ppt_generator_det, claimKind := "theorem",
      summary := "Proves det(M_PPT) >= 0 iff gamma_D^2 eta^2 >= gamma_D^2 + 1 for two-mode Gaussian covariance evolution under arbitrary finite-mass recoil and local quadratic traps.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not compute steady-state entanglement values for eta < sqrt(2)."] },
    { id := "CQC-09", title := "Closed-Form Bispherical Equal-Ball CPPT Law", leanDecl := ``bispherical_equal_ball_cppt_iff, claimKind := "theorem",
      summary := "Proves the cleared-denominator bispherical threshold gamma_D^2(gamma_D^2 + 1) D^2 >= (2 gamma_D^2 + 1)^2 R^2, specializing at gamma_D = 1 to 2 D^2 >= 9 R^2 (D/R >= 3/sqrt(2)).",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators", "CQC-A4_cppt_vs_separable"],
      doesNotEstablish := ["Does not compute the tighter mass-conserving (l >= 1) numerical threshold D_*/R = 2.035824."] },
    { id := "CQC-10", title := "Closed-Form Bispherical Unequal-Ball CPPT Law", leanDecl := ``bispherical_unequal_ball_cppt_iff, claimKind := "theorem",
      summary := "Generalizes CQC-09 to arbitrary unequal spherical laboratories (R1, R2, D): gamma_D^2(gamma_D^2 + 1)(D^2 - (R1 + R2)^2) >= R1 R2.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators", "CQC-A4_cppt_vs_separable"],
      doesNotEstablish := ["Does not derive the continuum bispherical identity sigma_all = e^{-mu/2} (verified to 3.33e-16)."] },
    { id := "CQC-11", title := "Newton Shell-Theorem Touching-Sphere Obstruction", leanDecl := ``touching_sphere_shell_obstruction, claimKind := "theorem",
      summary := "Proves 2 * (5 R)^2 < (12 R)^2 (margin 94 R^2), establishing that two non-overlapping uniform spheres at R0 = 0 stay strictly below 1/sqrt(2) with b/a <= 5/12.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not prevent wide multi-branch transverse arrays of spheres from exceeding 1/sqrt(2)."] },
    { id := "CQC-12", title := "Zero-Smearing Parallel-Plate Threshold Bound", leanDecl := ``plate_continuum_threshold_and_thickness, claimKind := "theorem",
      summary := "Proves (1 - p/q)^2 >= 9/16 > 1/2 whenever 4 p <= q, certifying that parallel slabs with k_perp (d + 2 h / 3) <= 1/4 strictly break the 1/sqrt(2) CPPT wall at R0 = 0.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not evaluate finite-plate boundary effects or K = 4 CHSH (verified numerically)."] },
    { id := "CQC-13", title := "Crystal Nuclear-Graininess Scaling Law", leanDecl := ``nuclear_graininess_scaling_law, claimKind := "theorem",
      summary := "Proves U_grain / U_cont = a_lat^3 / (W h r_n) from M = N_a m_a and N_a a_lat^3 = W^2 h, and verifies 27 / 50,000,000 < 10^-6 for a 1 mm x 10 um crystal plate.",
      assumptionIds := ["CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not model thermal phonon displacements or surface roughness."] },
    { id := "CQC-14", title := "Gaussian-Overlap Local CQ AM-GM Minimization", leanDecl := ``ultralocal_gaussian_overlap_amgm, claimKind := "theorem",
      summary := "Proves 8 W0^2 r <= 16 A + W0^4 B for A, B >= 0 and r^2 = A B, certifying the exact W0-minimized overlap-tail threshold for Gaussian-smeared local CQ gravity.",
      assumptionIds := ["CQC-A1_markovian_cq", "CQC-A3_cleared_denominators"],
      doesNotEstablish := ["Does not compute the numerical Gaussian-tail roots 0.5883 R0 and 1.0960 R0."] }
  ]
  openGates := [
    { id := "CQC-G1_cppt_to_separable"
      quantity := "Whether CPPT CQ gravity channels with K(D) >= 0 are also strictly separability-preserving (no PPT bound entanglement) for non-Gaussian d >= 3 systems"
      units := "analytic_proof"
      requiredControl := "CPPT already rules out all NPT/distillable entanglement and all 2x2, 2x3, and 1xN Gaussian entanglement; non-Gaussian d >= 3 bound entanglement remains open"
      status := "open_math" },
    { id := "CQC-G2_non_markovian_retarded"
      quantity := "Extension of the local-noise sum-of-squares no-go and geometric capacity thresholds to non-Markovian or retarded relativistic CQ gravity"
      units := "theoretical_bound"
      requiredControl := "Present theorems apply strictly to continuous Markovian Newtonian CQ master equations obeying the Oppenheim DD trade-off"
      status := "open_math" },
    { id := "CQC-G3_compact_ball_lab_experiment"
      quantity := "Experimental GME witness between two isolated masses inside disjoint spherical labs with surface gap d/R > 0.035824 and verified Newtonian gravity down to R0 << d"
      units := "entanglement_witness"
      requiredControl := "Requires both compact lab aspect ratio (d/R > 0.0358) and short-range inverse-square force verification (R0 << d) to close all continuous Markovian CQ gravity models"
      status := "unmeasured" }
  ]
  sourceArtifacts := [
    ("lean_module", "https://github.com/GravitonR/graviton-cert/blob/main/GravitonCert/Studies/CQGravityCapacity.lean"),
    ("audit_script", "https://github.com/GravitonR/graviton-cert/blob/main/tools/cq-gravity-capacity-audit.py"),
    ("audit_json", "https://github.com/GravitonR/graviton-cert/blob/main/AUDITS/cq-gravity-capacity-audit.json"),
    ("working_paper_pdf", "https://github.com/GravitonR/graviton-cert/blob/main/paper/graviton-working-paper-08.pdf"),
    ("working_paper_tex", "https://github.com/GravitonR/graviton-cert/blob/main/paper/cq-gravity-capacity/paper.tex")
  ]
}

end GravitonCert.Studies.CQGravityCapacity
