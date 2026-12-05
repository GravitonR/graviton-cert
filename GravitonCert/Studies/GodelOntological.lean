import GravitonCert.Core.Boundary

/-!
# Gödel's Ontological Proof, the 1970 Inconsistency Bug, and Sobel's Modal Collapse

Zero-dependency Lean 4 formalization of higher-order S5 Kripke modal logic
and Kurt Gödel's (1970) / Dana Scott's (1972) ontological argument, paired
with Jordan Howard Sobel's (1987) Modal Collapse theorem and an explicit
finite consistency witness.

Every theorem is machine-checked in Lean 4's core kernel (`0 sorryAx`,
`0 custom axioms`). No philosophical premise is smuggled in as a global
`axiom`: all five Gödel–Scott postulates (`A1`–`A5`) are carried explicitly
inside the `GodelScottSystem` structure so readers can see directly which
assumptions drive the conclusion and which assumptions trigger modal collapse.
-/

namespace GravitonCert.Studies.GodelOntological

open GravitonCert

/-- Modal proposition over a Kripke world type `W`. -/
abbrev MProp (W : Type) := W → Prop

/-- Modal property of entities `E` evaluated across worlds `W`. -/
abbrev MProperty (W E : Type) := E → W → Prop

/-- Necessity operator `□ φ` on Kripke accessibility relation `R`. -/
def box {W : Type} (R : W → W → Prop) (φ : MProp W) : MProp W :=
  fun w => ∀ v, R w v → φ v

/-- Possibility operator `◇ φ` on Kripke accessibility relation `R`. -/
def dia {W : Type} (R : W → W → Prop) (φ : MProp W) : MProp W :=
  fun w => ∃ v, R w v ∧ φ v

/-- Pointwise negation of a modal property. -/
def mNot {W E : Type} (P : MProperty W E) : MProperty W E :=
  fun x w => ¬ P x w

/-- An S5 Kripke frame: accessibility `R` is reflexive, symmetric, and transitive. -/
structure S5Frame (W : Type) where
  R : W → W → Prop
  refl : ∀ w, R w w
  symm : ∀ {w v}, R w v → R v w
  trans : ∀ {w u v}, R w u → R u v → R w v

/-- `GO-01`: Core S5 modal logic laws (`K`, `T`, `4`, `B`, `5`) on any `S5Frame`. -/
theorem s5_modal_laws {W : Type} (F : S5Frame W) (φ ψ : MProp W) (w : W) :
    (box F.R (fun u => φ u → ψ u) w → box F.R φ w → box F.R ψ w) ∧
    (box F.R φ w → φ w) ∧
    (box F.R φ w → box F.R (box F.R φ) w) ∧
    (φ w → box F.R (dia F.R φ) w) ∧
    (dia F.R (box F.R φ) w → box F.R φ w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hImp hPhi v hRv
    exact hImp v hRv (hPhi v hRv)
  · intro hBox
    exact hBox w (F.refl w)
  · intro hBox u hRu v hRuv
    exact hBox v (F.trans hRu hRuv)
  · intro hPhi v hRv
    exact ⟨w, F.symm hRv, hPhi⟩
  · intro ⟨u, hRu, hBoxU⟩ v hRv
    exact hBoxU v (F.trans (F.symm hRu) hRv)

/-- `D1` (God-like being): possesses every positive property at world `w`. -/
def Godlike {W E : Type} (Pos : MProperty W E → W → Prop) (x : E) (w : W) : Prop :=
  ∀ P, Pos P w → P x w

/-- `D2` (Dana Scott's 1972 Essence): `φ` holds of `x` at `w` and necessarily entails every property `x` has. -/
def Essence {W E : Type} (R : W → W → Prop) (φ : MProperty W E) (x : E) (w : W) : Prop :=
  φ x w ∧ ∀ ψ : MProperty W E, ψ x w → box R (fun v => ∀ y, φ y v → ψ y v) w

/-- Gödel's original 1970 Essence definition, which omitted the first conjunct `φ x w`. -/
def RawEssence1970 {W E : Type} (R : W → W → Prop) (φ : MProperty W E) (x : E) (w : W) : Prop :=
  ∀ ψ : MProperty W E, ψ x w → box R (fun v => ∀ y, φ y v → ψ y v) w

/-- `D3` (Necessary Existence under Scott's Essence): every essence of `x` is necessarily exemplified. -/
def NE {W E : Type} (R : W → W → Prop) (x : E) (w : W) : Prop :=
  ∀ φ : MProperty W E, Essence R φ x w → box R (fun v => ∃ y, φ y v) w

/-- Necessary Existence under Gödel's original 1970 `RawEssence1970`. -/
def NE1970 {W E : Type} (R : W → W → Prop) (x : E) (w : W) : Prop :=
  ∀ φ : MProperty W E, RawEssence1970 R φ x w → box R (fun v => ∃ y, φ y v) w

/--
Explicit record of all five Gödel–Scott axioms (`A1`–`A5`) over an S5 Kripke frame.
Nothing is assumed globally; every theorem takes `S : GodelScottSystem W E` explicitly.
-/
structure GodelScottSystem (W E : Type) where
  F : S5Frame W
  Pos : MProperty W E → W → Prop
  /-- `A1`: Exactly one of `P` or `¬P` is positive at every world. -/
  A1 : ∀ P w, Pos (mNot P) w ↔ ¬ Pos P w
  /-- `A2`: Any property necessarily entailed by a positive property is positive. -/
  A2 : ∀ P Q w, Pos P w → box F.R (fun v => ∀ x, P x v → Q x v) w → Pos Q w
  /-- `A3`: Being God-like is a positive property. -/
  A3 : ∀ w, Pos (Godlike Pos) w
  /-- `A4`: Positive properties are necessarily positive. -/
  A4 : ∀ P w, Pos P w → box F.R (Pos P) w
  /-- `A5`: Necessary existence is a positive property. -/
  A5 : ∀ w, Pos (NE F.R) w

/-- `GO-02` (Gödel's Theorem 1): Every positive property is possibly exemplified (`◇ ∃ x, P x`). -/
theorem positive_implies_possibly_exemplified {W E : Type} (S : GodelScottSystem W E)
    (P : MProperty W E) (w : W) (hPos : S.Pos P w) :
    dia S.F.R (fun v => ∃ x, P x v) w := by
  exact Classical.byContradiction fun hNotDia => by
    have hEntailsNot : box S.F.R (fun v => ∀ x, P x v → mNot P x v) w := by
      intro v hRv x hPxv
      exact False.elim (hNotDia ⟨v, hRv, ⟨x, hPxv⟩⟩)
    have hPosNot : S.Pos (mNot P) w := S.A2 P (mNot P) w hPos hEntailsNot
    exact (S.A1 P w).mp hPosNot hPos

/-- `GO-03` (Gödel's Corollary 1): A God-like being is possibly exemplified at every world. -/
theorem godlike_is_possibly_exemplified {W E : Type} (S : GodelScottSystem W E) (w : W) :
    dia S.F.R (fun v => ∃ x, Godlike S.Pos x v) w :=
  positive_implies_possibly_exemplified S (Godlike S.Pos) w (S.A3 w)

/-- `GO-04` (Gödel's Theorem 2): If `x` is God-like at `w`, then `Godlike` is an essence of `x` at `w`. -/
theorem godlike_is_essence_of_godlike {W E : Type} (S : GodelScottSystem W E)
    (x : E) (w : W) (hG : Godlike S.Pos x w) :
    Essence S.F.R (Godlike S.Pos) x w := by
  refine ⟨hG, ?_⟩
  intro ψ hPsiX
  have hPosPsi : S.Pos ψ w :=
    Classical.byContradiction fun hNotPos =>
      hG (mNot ψ) ((S.A1 ψ w).mpr hNotPos) hPsiX
  have hBoxPos : box S.F.R (S.Pos ψ) w := S.A4 ψ w hPosPsi
  intro v hRv y hGyv
  exact hGyv ψ (hBoxPos v hRv)

/-- `GO-05` (Gödel's Theorem 3): A God-like being necessarily exists (`□ ∃ x, G x`) and exists in the actual world. -/
theorem godlike_necessarily_exists {W E : Type} (S : GodelScottSystem W E) (w : W) :
    box S.F.R (fun v => ∃ x, Godlike S.Pos x v) w ∧ (∃ x, Godlike S.Pos x w) := by
  have hDia : dia S.F.R (fun v => ∃ x, Godlike S.Pos x v) w :=
    godlike_is_possibly_exemplified S w
  rcases hDia with ⟨u, hRwu, x, hGxU⟩
  have hEss : Essence S.F.R (Godlike S.Pos) x u :=
    godlike_is_essence_of_godlike S x u hGxU
  have hNE : NE S.F.R x u := hGxU (NE S.F.R) (S.A5 u)
  have hBoxFromU : box S.F.R (fun v => ∃ y, Godlike S.Pos y v) u :=
    hNE (Godlike S.Pos) hEss
  have hBoxW : box S.F.R (fun v => ∃ y, Godlike S.Pos y v) w := by
    intro v hRwv
    exact hBoxFromU v (S.F.trans (S.F.symm hRwu) hRwv)
  exact ⟨hBoxW, hBoxW w (S.F.refl w)⟩

/--
Gödel's original 1970 axiom bundle (using `NE1970`, where `RawEssence1970` omits `φ x w`).
Notice it does NOT assume any God-like entity exists; existence of a witness at some
accessible world is derived directly from `A1`–`A3`, which then triggers `False`.
-/
structure Godel1970System (W E : Type) where
  F : S5Frame W
  Pos : MProperty W E → W → Prop
  A1 : ∀ P w, Pos (mNot P) w ↔ ¬ Pos P w
  A2 : ∀ P Q w, Pos P w → box F.R (fun v => ∀ x, P x v → Q x v) w → Pos Q w
  A3 : ∀ w, Pos (Godlike Pos) w
  A5_1970 : ∀ w, Pos (NE1970 F.R) w

/--
`GO-06` (Gödel's 1970 Inconsistency Bug — Benzmüller & Woltzenlogel Paleo 2013):
Gödel's original 1970 axioms (`A1`, `A2`, `A3`, `A5_1970` in S5, without even needing `A4`)
derive `False` directly: `A1`–`A3` yield a God-like witness `x` at some world `u`, and
omitting `φ x u` from Essence lets `fun _ _ => False` be an essence of `x`, forcing `False`.
-/
theorem godel_1970_omission_is_inconsistent {W E : Type}
    (S : Godel1970System W E) (w : W) : False := by
  have hDia : dia S.F.R (fun v => ∃ x, Godlike S.Pos x v) w := by
    exact Classical.byContradiction fun hNotDia => by
      have hEntailsNot : box S.F.R (fun v => ∀ x, Godlike S.Pos x v → mNot (Godlike S.Pos) x v) w := by
        intro v hRv x hGxv
        exact False.elim (hNotDia ⟨v, hRv, ⟨x, hGxv⟩⟩)
      have hPosNot : S.Pos (mNot (Godlike S.Pos)) w := S.A2 (Godlike S.Pos) _ w (S.A3 w) hEntailsNot
      exact (S.A1 (Godlike S.Pos) w).mp hPosNot (S.A3 w)
  rcases hDia with ⟨u, _, x, hGxu⟩
  have hNE : NE1970 S.F.R x u := hGxu (NE1970 S.F.R) (S.A5_1970 u)
  have hEmptyEss : RawEssence1970 S.F.R (fun _ _ => False) x u := by
    intro ψ _ v _ y hFalse
    exact False.elim hFalse
  have hBoxFalse : box S.F.R (fun _ => ∃ _ : E, False) u :=
    hNE (fun _ _ => False) hEmptyEss
  rcases hBoxFalse u (S.F.refl u) with ⟨_, hFalse⟩
  exact hFalse

/--
`GO-07` (Sobel's 1987 Modal Collapse Theorem):
Under the exact same consistent Gödel–Scott axioms (`A1`–`A5`, S5), EVERY true
proposition is necessarily true (`Q w ↔ □ Q w`) and every possible proposition is
actually true (`◇ Q w ↔ Q w`), erasing all modal contingency across accessible worlds.
-/
theorem sobel_modal_collapse {W E : Type} (S : GodelScottSystem W E)
    (Q : MProp W) (w : W) :
    (Q w ↔ box S.F.R Q w) ∧ (dia S.F.R Q w ↔ Q w) := by
  have hCollapse : ∀ (Rprop : MProp W) (u : W), Rprop u → box S.F.R Rprop u := by
    intro Rprop u hRu
    have hGu := godlike_necessarily_exists S u
    rcases hGu.2 with ⟨g, hGg⟩
    let P_R : MProperty W E := fun _ v => Rprop v
    have hEss : Essence S.F.R (Godlike S.Pos) g u :=
      godlike_is_essence_of_godlike S g u hGg
    have hEntails : box S.F.R (fun v => ∀ y, Godlike S.Pos y v → P_R y v) u :=
      hEss.2 P_R hRu
    intro v hRuv
    rcases hGu.1 v hRuv with ⟨y, hGyv⟩
    exact hEntails v hRuv y hGyv
  refine ⟨⟨hCollapse Q w, fun hBox => hBox w (S.F.refl w)⟩, ⟨?_, fun hQ => ⟨w, S.F.refl w, hQ⟩⟩⟩
  rintro ⟨u, hRwu, hQu⟩
  exact hCollapse Q u hQu w (S.F.symm hRwu)

/--
`GO-08` (Explicit Finite Consistency Witness):
A 1-world, 1-entity deterministic universe satisfies all five Gödel–Scott axioms (`A1`–`A5`)
and S5 simultaneously, proving Scott's corrected system is logically consistent while
demonstrating why the axioms are satisfied by a trivial collapse model.
-/
def trivialGodelScottModel : GodelScottSystem Unit Unit where
  F := {
    R := fun _ _ => True
    refl := fun _ => trivial
    symm := fun _ => trivial
    trans := fun _ _ => trivial
  }
  Pos := fun P _ => P () ()
  A1 := fun _ _ => Iff.rfl
  A2 := fun _ _ _ hP hImp => hImp () trivial () hP
  A3 := fun _ _ hP => hP
  A4 := fun _ _ hP _ _ => hP
  A5 := fun _ _ hEss _ _ => ⟨(), hEss.1⟩

theorem scott_godel_system_is_consistent :
    ∃ (_ : GodelScottSystem Unit Unit), True :=
  ⟨trivialGodelScottModel, trivial⟩

/--
`GO-09` (Monotheism / Leibnizian Uniqueness):
In any `GodelScottSystem`, any two God-like entities at world `w` are indiscernible
across all properties (`∀ P, P x w ↔ P y w`).
-/
theorem godlike_leibniz_uniqueness {W E : Type} (S : GodelScottSystem W E)
    (x y : E) (w : W) (hGx : Godlike S.Pos x w) (hGy : Godlike S.Pos y w) :
    ∀ P : MProperty W E, P x w ↔ P y w := by
  intro P
  constructor
  · intro hPx
    have hPosP : S.Pos P w :=
      Classical.byContradiction fun hNotPos =>
        hGx (mNot P) ((S.A1 P w).mpr hNotPos) hPx
    exact hGy P hPosP
  · intro hPy
    have hPosP : S.Pos P w :=
      Classical.byContradiction fun hNotPos =>
        hGy (mNot P) ((S.A1 P w).mpr hNotPos) hPy
    exact hGx P hPosP

/-!
## C. Anthony Anderson's (1990) Non-Collapsing Emendation & 2-World Countermodel

Anderson weakened `A1` from a biconditional (`Pos (¬P) ↔ ¬ Pos P`) to one-way
consistency (`Pos P → ¬ Pos (¬P)`), allowing *indifferent* (contingent) properties,
and tightened `Godlike` and `Essence` to operate on necessary properties.
Below we prove that Anderson's system still derives `□ ∃ x, GodlikeA x` AND construct
an explicit 2-world (`Bool`) Kripke model where modal collapse fails (`∃ Q w, Q w ∧ ¬ □ Q w`).
-/

/-- Anderson's (1990) God-likeness: possesses a property necessarily iff it is positive. -/
def GodlikeA {W E : Type} (R : W → W → Prop) (Pos : MProperty W E → W → Prop) (x : E) (w : W) : Prop :=
  ∀ P, Pos P w ↔ box R (fun v => P x v) w

/-- Anderson's (1990) Essence: `φ` necessarily entails `ψ` iff `x` has `ψ` necessarily. -/
def EssenceA {W E : Type} (R : W → W → Prop) (φ : MProperty W E) (x : E) (w : W) : Prop :=
  ∀ ψ : MProperty W E, box R (fun v => ψ x v) w ↔ box R (fun v => ∀ y, φ y v → ψ y v) w

/-- Anderson's (1990) Necessary Existence. -/
def NEA {W E : Type} (R : W → W → Prop) (x : E) (w : W) : Prop :=
  ∀ φ : MProperty W E, EssenceA R φ x w → box R (fun v => ∃ y, φ y v) w

/-- Explicit record of Anderson's (1990) emended axioms over an S5 frame. -/
structure AndersonSystem (W E : Type) where
  F : S5Frame W
  Pos : MProperty W E → W → Prop
  /-- `A1*`: Positivity is consistent (one-way only; indifferent properties are allowed). -/
  A1_weak : ∀ P w, Pos P w → ¬ Pos (mNot P) w
  A2 : ∀ P Q w, Pos P w → box F.R (fun v => ∀ x, P x v → Q x v) w → Pos Q w
  A3 : ∀ w, Pos (GodlikeA F.R Pos) w
  A4 : ∀ P w, Pos P w → box F.R (Pos P) w
  A5 : ∀ w, Pos (NEA F.R) w

/-- Anderson's system still proves necessary existence of a God-like being (`□ ∃ x, GodlikeA x`). -/
theorem anderson_godlike_necessarily_exists {W E : Type} (S : AndersonSystem W E) (w : W) :
    box S.F.R (fun v => ∃ x, GodlikeA S.F.R S.Pos x v) w := by
  have hDia : dia S.F.R (fun v => ∃ x, GodlikeA S.F.R S.Pos x v) w :=
    Classical.byContradiction fun hNotDia => by
      have hEntailsNot : box S.F.R (fun v => ∀ x, GodlikeA S.F.R S.Pos x v → mNot (GodlikeA S.F.R S.Pos) x v) w := by
        intro v hRv x hGxv
        exact False.elim (hNotDia ⟨v, hRv, ⟨x, hGxv⟩⟩)
      have hPosNot := S.A2 (GodlikeA S.F.R S.Pos) _ w (S.A3 w) hEntailsNot
      exact S.A1_weak (GodlikeA S.F.R S.Pos) w (S.A3 w) hPosNot
  rcases hDia with ⟨u, hRwu, x, hGxu⟩
  have hEss : EssenceA S.F.R (GodlikeA S.F.R S.Pos) x u := by
    intro ψ
    constructor
    · intro hBoxPsi
      have hPosPsi : S.Pos ψ u := (hGxu ψ).mpr hBoxPsi
      have hBoxPos : box S.F.R (S.Pos ψ) u := S.A4 ψ u hPosPsi
      intro v hRuv y hGyv
      exact ((hGyv ψ).mp (hBoxPos v hRuv)) v (S.F.refl v)
    · intro hEntails v hRuv
      have hBoxGx : box S.F.R (fun t => GodlikeA S.F.R S.Pos x t) u :=
        (hGxu (GodlikeA S.F.R S.Pos)).mp (S.A3 u)
      exact hEntails v hRuv x (hBoxGx v hRuv)
  have hNE : NEA S.F.R x u := ((hGxu (NEA S.F.R)).mp (S.A5 u)) u (S.F.refl u)
  have hBoxU : box S.F.R (fun v => ∃ y, GodlikeA S.F.R S.Pos y v) u :=
    hNE (GodlikeA S.F.R S.Pos) hEss
  intro v hRwv
  exact hBoxU v (S.F.trans (S.F.symm hRwu) hRwv)

/-- Concrete 2-world (`Bool`) Kripke model satisfying all of Anderson's axioms (`A1*`–`A5`). -/
def twoWorldAndersonModel : AndersonSystem Bool Unit where
  F := {
    R := fun _ _ => True
    refl := fun _ => trivial
    symm := fun _ => trivial
    trans := fun _ _ => trivial
  }
  Pos := fun P _ => ∀ v : Bool, P () v
  A1_weak := fun _ _ hP hNotP => hNotP true (hP true)
  A2 := fun _ _ _ hP hImp v => hImp v trivial () (hP v)
  A3 := fun _ _ _ => ⟨fun h v _ => h v, fun h v => h v trivial⟩
  A4 := fun _ _ hP _ _ => hP
  A5 := fun _ _ φ hEss v _ =>
    ⟨(), ((hEss φ).mpr (fun _ _ _ h => h)) v trivial⟩

/--
`GO-10` (Anderson's 1990 Non-Collapsing Theorem + 2-World Contingent Countermodel):
Proves BOTH that (1) every `AndersonSystem` still derives `□ ∃ x, GodlikeA x`, AND
(2) modal collapse is FALSE in `twoWorldAndersonModel`: there exists a contingent truth
`Q : MProp Bool` that holds at world `true` but does NOT hold necessarily (`¬ □ Q true`).
-/
theorem anderson_avoids_modal_collapse :
    (∀ {W E : Type} (S : AndersonSystem W E) (w : W),
      box S.F.R (fun v => ∃ x, GodlikeA S.F.R S.Pos x v) w) ∧
    (∃ (Q : MProp Bool) (w : Bool),
      Q w ∧ ¬ box twoWorldAndersonModel.F.R Q w) := by
  refine ⟨fun S w => anderson_godlike_necessarily_exists S w, ?_⟩
  refine ⟨fun b => b = true, true, rfl, ?_⟩
  intro hBox
  have hFalse : false = true := hBox false trivial
  exact Bool.noConfusion hFalse

/-!
## Information-Theoretic Phase Transition: Modal Collapse = Zero Counterfactual Variance

Bridges higher-order modal metaphysics directly to statistical information theory:
- Under Gödel–Scott (`A1` biconditional), EVERY rational observable `X : W → Rat` over
  any normalized finite distribution of accessible worlds is forced to have exact
  counterfactual variance `Var(X) = 0` (zero distinguishable alternatives, zero modal entropy).
- Dropping a single logical arrow (`←` in `A1`, yielding Anderson's 1990 system) preserves
  `□ ∃ x, GodlikeA x` while restoring strictly positive counterfactual variance (`Var(X) = 1 > 0`).
-/

/-- Total probability mass of a finite weighted list of possible worlds. -/
def totalWeight {W : Type} : List (W × Rat) → Rat
  | [] => 0
  | (_, p) :: rest => p + totalWeight rest

/-- Expectation `∑ p_i X(w_i)` of a rational observable over weighted possible worlds. -/
def modalExpectation {W : Type} (X : W → Rat) : List (W × Rat) → Rat
  | [] => 0
  | (w, p) :: rest => p * X w + modalExpectation X rest

/-- Counterfactual variance `∑ p_i (X(w_i) - μ)^2` over weighted possible worlds. -/
def modalVariance {W : Type} (X : W → Rat) (μ : Rat) : List (W × Rat) → Rat
  | [] => 0
  | (w, p) :: rest => p * (X w - μ) * (X w - μ) + modalVariance X μ rest

private theorem modalExpectation_const {W : Type} (X : W → Rat) (c : Rat) :
    ∀ dist : List (W × Rat), (∀ wp ∈ dist, X wp.1 = c) →
      modalExpectation X dist = c * totalWeight dist
  | [], _ => by simp [modalExpectation, totalWeight]
  | (w, p) :: rest, hAll => by
    have hw : X w = c := hAll (w, p) (List.Mem.head _)
    have hRest : modalExpectation X rest = c * totalWeight rest :=
      modalExpectation_const X c rest (fun wp hMem => hAll wp (List.Mem.tail _ hMem))
    simp only [modalExpectation, totalWeight, hw, hRest]
    grind

private theorem modalVariance_const_zero {W : Type} (X : W → Rat) (μ : Rat) :
    ∀ dist : List (W × Rat), (∀ wp ∈ dist, X wp.1 = μ) →
      modalVariance X μ dist = 0
  | [], _ => by simp [modalVariance]
  | (w, p) :: rest, hAll => by
    have hw : X w = μ := hAll (w, p) (List.Mem.head _)
    have hRest : modalVariance X μ rest = 0 :=
      modalVariance_const_zero X μ rest (fun wp hMem => hAll wp (List.Mem.tail _ hMem))
    simp only [modalVariance, hw, hRest]
    grind

/--
`GO-11` (Modal Collapse Forces Zero Counterfactual Variance):
In any `GodelScottSystem W E`, for any base world `w₀`, any observable `X : W → Rat`,
and any normalized finite distribution `dist` supported on worlds accessible from `w₀`:
  1. `X` is identically constant on all accessible worlds (`∀ v, R w₀ v → X v = X w₀`),
  2. Its modal expectation equals `X w₀`, and
  3. Its exact counterfactual variance across possible worlds is identically `0`.
-/
theorem godel_scott_zero_counterfactual_variance {W E : Type}
    (S : GodelScottSystem W E) (w₀ : W) (X : W → Rat)
    (dist : List (W × Rat))
    (hAcc : ∀ wp ∈ dist, S.F.R w₀ wp.1)
    (hNorm : totalWeight dist = 1) :
    (∀ v, S.F.R w₀ v → X v = X w₀) ∧
    modalExpectation X dist = X w₀ ∧
    modalVariance X (modalExpectation X dist) dist = 0 := by
  have hConst : ∀ v, S.F.R w₀ v → X v = X w₀ := by
    have hBox := ((sobel_modal_collapse S (fun v => X v = X w₀) w₀).1).mp rfl
    exact hBox
  have hOnDist : ∀ wp ∈ dist, X wp.1 = X w₀ := fun wp hMem => hConst wp.1 (hAcc wp hMem)
  have hExp : modalExpectation X dist = X w₀ := by
    rw [modalExpectation_const X (X w₀) dist hOnDist, hNorm]
    grind
  have hVar : modalVariance X (modalExpectation X dist) dist = 0 := by
    rw [hExp]
    exact modalVariance_const_zero X (X w₀) dist hOnDist
  exact ⟨hConst, hExp, hVar⟩

/--
`GO-12` (1-Bit Modal Phase Transition Under Anderson's Emendation):
In `twoWorldAndersonModel`, weakening `A1` by one logical arrow (`←`) preserves
`□ ∃ x, GodlikeA x` while admitting a balanced binary observable `X(true)=1, X(false)=-1`
with unit probability weight, zero mean, and strictly positive counterfactual variance `Var(X) = 1 > 0`.
-/
theorem anderson_preserves_positive_counterfactual_variance :
    let dist : List (Bool × Rat) := [(true, (1 : Rat) / 2), (false, (1 : Rat) / 2)]
    let X : Bool → Rat := fun b => if b then 1 else -1
    box twoWorldAndersonModel.F.R (fun v => ∃ x, GodlikeA twoWorldAndersonModel.F.R twoWorldAndersonModel.Pos x v) true ∧
    totalWeight dist = 1 ∧
    modalExpectation X dist = 0 ∧
    modalVariance X (modalExpectation X dist) dist = 1 ∧
    modalVariance X (modalExpectation X dist) dist > 0 := by
  refine ⟨anderson_godlike_necessarily_exists twoWorldAndersonModel true, ?_, ?_, ?_, ?_⟩
  · simp [totalWeight]; grind
  · simp [modalExpectation]; grind
  · simp [modalVariance, modalExpectation]; grind
  · simp [modalVariance, modalExpectation]; grind

/-- Master epistemic certificate for Study 14 (`GodelOntological`). -/
def studyCertificate : StudyCertificate := {
  studyId := "godel-ontological-modal-collapse"
  title := "Gödel's Ontological Proof, the 1970 Inconsistency Bug, and Sobel's Modal Collapse in Lean 4"
  url := "https://github.com/GravitonR/graviton-cert/blob/main/GravitonCert/Studies/GodelOntological.lean"
  domain := "Formal Philosophy / Higher-Order Modal Logic"
  scopeStatement := "Machine-checks Kurt Gödel's (1970) and Dana Scott's (1972) ontological argument in higher-order S5 Kripke modal logic alongside Benzmüller–Woltzenlogel Paleo's 1970 inconsistency proof, Jordan Howard Sobel's (1987) Modal Collapse theorem, and an explicit finite consistency model."
  assumptions := [
    { id := "GO-A0_kripke_s5_frame"
      kind := "logical_frame"
      statement := "Accessibility relation R on possible worlds W is an S5 equivalence relation (reflexive, symmetric, transitive) with constant entity domain E." },
    { id := "GO-A1_positivity_completeness"
      kind := "philosophical_axiom"
      statement := "Axiom A1: For every property P and world w, Pos (¬P) w ↔ ¬ Pos P w." },
    { id := "GO-A2_entailment_closure"
      kind := "philosophical_axiom"
      statement := "Axiom A2: Any property necessarily entailed by a positive property is positive." },
    { id := "GO-A3_godlike_positive"
      kind := "philosophical_axiom"
      statement := "Axiom A3: The composite property Godlike (possessing all positive properties) is positive." },
    { id := "GO-A4_positivity_necessary"
      kind := "philosophical_axiom"
      statement := "Axiom A4: Positive properties are necessarily positive (Pos P → □ Pos P)." },
    { id := "GO-A5_necessary_existence_positive"
      kind := "philosophical_axiom"
      statement := "Axiom A5: Necessary existence (under Scott's Essence definition) is a positive property." },
    { id := "GO-A5_1970_raw_essence"
      kind := "historical_axiom"
      statement := "Gödel's original 1970 draft omitted φ x w from Essence, letting the empty property satisfy RawEssence1970 vacuously." }
  ]
  claims := [
    { id := "GO-01"
      title := "S5 Kripke Modal Logic Laws (K, T, 4, B, 5)"
      leanDecl := ``s5_modal_laws
      claimKind := "theorem"
      summary := "Verifies the five canonical S5 modal axioms (K, T, 4, B, 5) on any reflexive, symmetric, transitive Kripke frame."
      assumptionIds := ["GO-A0_kripke_s5_frame"]
      doesNotEstablish := ["Does not establish that metaphysical modality obeys S5 rather than weaker systems such as K, T, or S4."] },
    { id := "GO-02"
      title := "Gödel's Theorem 1: Positive Properties Are Possibly Exemplified"
      leanDecl := ``positive_implies_possibly_exemplified
      claimKind := "theorem"
      summary := "Proves from A1 and A2 that every positive property is possibly instantiated (◇ ∃ x, P x), without assuming a nonempty domain."
      assumptionIds := ["GO-A1_positivity_completeness", "GO-A2_entailment_closure"]
      doesNotEstablish := ["Does not define which real-world properties count as 'positive' or prove any property actually exists in physics."] },
    { id := "GO-03"
      title := "Gödel's Corollary 1: Possible Existence of a God-Like Being"
      leanDecl := ``godlike_is_possibly_exemplified
      claimKind := "theorem"
      summary := "Instantiates Theorem 1 with A3 to establish ◇ ∃ x, Godlike x at every world."
      assumptionIds := ["GO-A1_positivity_completeness", "GO-A2_entailment_closure", "GO-A3_godlike_positive"]
      doesNotEstablish := ["Does not establish that 'God-likeness' is empirically meaningful or non-vacuous outside the axiom system."] },
    { id := "GO-04"
      title := "Gödel's Theorem 2: God-Likeness Is a Scott-Essence"
      leanDecl := ``godlike_is_essence_of_godlike
      claimKind := "theorem"
      summary := "Proves from A1 and A4 that any God-like entity at world w has Godlike as its Scott-essence."
      assumptionIds := ["GO-A1_positivity_completeness", "GO-A4_positivity_necessary"]
      doesNotEstablish := ["Relies on unrestricted higher-order quantification over all world-indexed properties ψ : E → W → Prop."] },
    { id := "GO-05"
      title := "Gödel's Theorem 3: Necessary Existence of a God-Like Being"
      leanDecl := ``godlike_necessarily_exists
      claimKind := "theorem"
      summary := "Derives □ (∃ x, Godlike x) and actual existence (∃ x, Godlike x) from Gödel–Scott axioms A1–A5 in S5."
      assumptionIds := ["GO-A0_kripke_s5_frame", "GO-A1_positivity_completeness", "GO-A2_entailment_closure", "GO-A3_godlike_positive", "GO-A4_positivity_necessary", "GO-A5_necessary_existence_positive"]
      doesNotEstablish := [
        "Does not prove the truth of axioms A1–A5 in reality; it proves only logical validity inside higher-order S5.",
        "Cannot prevent Sobel's Modal Collapse (GO-07) without weakening A1, A4, or higher-order comprehension."
      ] },
    { id := "GO-06"
      title := "Gödel's 1970 Essence Omission Derives False (Inconsistency Audit)"
      leanDecl := ``godel_1970_omission_is_inconsistent
      claimKind := "exclusion_bound"
      summary := "Reproduces the Benzmüller–Woltzenlogel Paleo inconsistency result: omitting φ x w from Essence allows the empty property to prove False."
      assumptionIds := ["GO-A0_kripke_s5_frame", "GO-A5_1970_raw_essence"]
      doesNotEstablish := ["Does not refute Dana Scott's 1972 corrected definition (which is proven consistent in GO-08)."] },
    { id := "GO-07"
      title := "Sobel's Modal Collapse Theorem (Q ↔ □Q and ◇Q ↔ Q)"
      leanDecl := ``sobel_modal_collapse
      claimKind := "exclusion_bound"
      summary := "Proves that the exact same consistent Gödel–Scott axioms force every true proposition to be necessarily true, eliminating all modal contingency and alternative possibilities."
      assumptionIds := ["GO-A0_kripke_s5_frame", "GO-A1_positivity_completeness", "GO-A2_entailment_closure", "GO-A3_godlike_positive", "GO-A4_positivity_necessary", "GO-A5_necessary_existence_positive"]
      doesNotEstablish := ["Does not rule out modified non-collapsing variants (such as Anderson's or Fitting's restricted-comprehension systems) that alter A1/A4 or intensional property quantification."] },
    { id := "GO-08"
      title := "Explicit Finite Consistency Witness (1-World, 1-Entity Model)"
      leanDecl := ``scott_godel_system_is_consistent
      claimKind := "theorem"
      summary := "Constructs a concrete 1-world, 1-entity model satisfying A1–A5 and S5 simultaneously, certifying logical consistency while illustrating deterministic collapse."
      assumptionIds := []
      doesNotEstablish := ["Consistency of an axiom system establishes freedom from contradiction, not physical or metaphysical truth."] },
    { id := "GO-09"
      title := "Monotheism (Leibnizian Uniqueness of God-Like Entities)"
      leanDecl := ``godlike_leibniz_uniqueness
      claimKind := "theorem"
      summary := "Proves that in any GodelScottSystem, any two God-like entities at world w share identical properties (∀ P, P x w ↔ P y w)."
      assumptionIds := ["GO-A1_positivity_completeness"]
      doesNotEstablish := ["Establishes indiscernibility across properties (Leibniz equality), not empirical identity."] },
    { id := "GO-10"
      title := "Anderson's 1990 Non-Collapsing Emendation & 2-World Contingent Countermodel"
      leanDecl := ``anderson_avoids_modal_collapse
      claimKind := "theorem"
      summary := "Formalizes C. Anthony Anderson's (1990) weakened positivity system (allowing indifferent properties), proves □ ∃ x, GodlikeA x still follows, and exhibits an explicit 2-world Bool Kripke model where modal collapse fails (∃ Q w, Q w ∧ ¬ □ Q w)."
      assumptionIds := ["GO-A0_kripke_s5_frame"]
      doesNotEstablish := ["Showing a non-collapsing variant exists establishes logical independence of modal collapse from weakened positivity, not the real-world truth of Anderson's axioms."] },
    { id := "GO-11"
      title := "Information-Theoretic Collapse: Gödel–Scott Forces Exact Zero Counterfactual Variance"
      leanDecl := ``godel_scott_zero_counterfactual_variance
      claimKind := "exclusion_bound"
      summary := "Proves that in any GodelScottSystem, every rational observable X : W → Rat over any normalized finite distribution of accessible worlds is identically constant and has exact statistical variance Var(X) = 0 (zero counterfactual information)."
      assumptionIds := ["GO-A0_kripke_s5_frame", "GO-A1_positivity_completeness", "GO-A2_entailment_closure", "GO-A3_godlike_positive", "GO-A4_positivity_necessary", "GO-A5_necessary_existence_positive"]
      doesNotEstablish := ["Applies to modal variance over accessible worlds under full higher-order comprehension; does not forbid variance across non-accessible frames or weakened positivity systems."] },
    { id := "GO-12"
      title := "Single-Arrow Phase Transition: Anderson's System Preserves Positive Counterfactual Variance (Var = 1 > 0)"
      leanDecl := ``anderson_preserves_positive_counterfactual_variance
      claimKind := "theorem"
      summary := "Proves that dropping the ← direction of Axiom A1 preserves □ ∃ x, GodlikeA x while admitting a balanced binary observable on twoWorldAndersonModel with exact Var(X) = 1 > 0 (one bit of modal information)."
      assumptionIds := ["GO-A0_kripke_s5_frame"]
      doesNotEstablish := ["Demonstrates a sharp 0-variance vs. >0-variance logical phase transition governed by Axiom A1, not empirical cosmology."] }
  ]
  openGates := [
    { id := "GO-GATE-01"
      quantity := "Empirical or metaphysical justification of axioms A1–A5 and unrestricted higher-order property comprehension"
      units := "philosophical_premise"
      requiredControl := "Independent non-circular justification of 'positive property' that avoids both begging the question and modal collapse"
      status := "open_philosophical_premise" }
  ]
  sourceArtifacts := [
    ("lean_module", "https://github.com/GravitonR/graviton-cert/blob/main/GravitonCert/Studies/GodelOntological.lean")
  ]
}

end GravitonCert.Studies.GodelOntological
