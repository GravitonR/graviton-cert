import GravitonCert.Core.Boundary

/-!
# GravitonCert.Studies.ArrowImpossibility

Complete, from-scratch, zero-dependency Lean 4 proof of **Arrow's Impossibility
Theorem (1951)** via Geanakoplos's (2005) Extremal Lemma and Pivotal Voter
construction, applied to multi-stakeholder RLHF preference aggregation.

Zero Mathlib, zero `sorryAx`, zero custom axioms.

Main results (`ARR-01`–`ARR-05`):
- `ARR-01`: Geanakoplos Extremal Lemma (if every voter places `b` at top or bottom,
  society must place `b` at top or bottom).
- `ARR-02`: Existence of a `b`-pivotal voter `d : Fin N` via discrete switching induction.
- `ARR-03`: The `b`-pivotal voter `d` dictates every pair `(a, c)` with `a ≠ b, c ≠ b`.
- `ARR-04`: **Arrow's Impossibility Theorem** — for any `N ≥ 1` voters and any outcome
  space `A` with `≥ 3` distinct alternatives, every unanimous, IIA social welfare
  function `F : Profile N A → StrictOrder A` has a dictator `d : Fin N`.
- `ARR-05`: **RLHF Multi-Annotator Impossibility & Condorcet Cycle Witness** —
  explicitly proves that for `N ≥ 2` annotators over `≥ 3` responses, no non-dictatorial
  unanimous IIA aggregator exists, and constructs a 3-voter Condorcet cycle proving
  pairwise majority rule violates transitivity.
-/

namespace GravitonCert.Studies.ArrowImpossibility

open GravitonCert

/-- A strict linear order on outcomes `A`, where `pref x y` means `x ≻ y` (`x` strictly preferred to `y`). -/
structure StrictOrder (A : Type) where
  pref : A → A → Prop
  irrefl : ∀ x, ¬ pref x x
  trans : ∀ {x y z}, pref x y → pref y z → pref x z
  total : ∀ x y, x ≠ y → pref x y ∨ pref y x

/-- Asymmetry follows immediately from irreflexivity and transitivity. -/
theorem StrictOrder.asymm {A : Type} (r : StrictOrder A) {x y : A}
    (h : r.pref x y) : ¬ r.pref y x :=
  fun h' => r.irrefl x (r.trans h h')

/-- Strict preference implies distinctness. -/
theorem StrictOrder.ne_of_pref {A : Type} (r : StrictOrder A) {x y : A}
    (h : r.pref x y) : x ≠ y :=
  fun hEq => r.irrefl x (hEq ▸ h)

/-- A preference profile assigns a strict linear ranking to each of `N` voters/annotators. -/
abbrev Profile (N : Nat) (A : Type) := Fin N → StrictOrder A

/-- A Social Welfare Function (or RLHF preference aggregator) maps voter profiles to a social ranking. -/
abbrev Aggregator (N : Nat) (A : Type) := Profile N A → StrictOrder A

/-- Unanimity (Pareto Efficiency): if every voter prefers `x` to `y`, society prefers `x` to `y`. -/
def Unanimous {N : Nat} {A : Type} (F : Aggregator N A) : Prop :=
  ∀ (P : Profile N A) (x y : A), (∀ i : Fin N, (P i).pref x y) → (F P).pref x y

/-- Independence of Irrelevant Alternatives (IIA): social ranking of `(x, y)` depends only on voter rankings of `(x, y)`. -/
def IIA {N : Nat} {A : Type} (F : Aggregator N A) : Prop :=
  ∀ (P Q : Profile N A) (x y : A),
    (∀ i : Fin N, (P i).pref x y ↔ (Q i).pref x y) →
    ((F P).pref x y ↔ (F Q).pref x y)

/-- Voter `d` is a dictator if society always agrees with `d` on every pair `(x, y)`. -/
def IsDictator {N : Nat} {A : Type} (F : Aggregator N A) (d : Fin N) : Prop :=
  ∀ (P : Profile N A) (x y : A), (P d).pref x y → (F P).pref x y

/-- `b` is strictly at the top of ranking `r`. -/
def AtTop {A : Type} (r : StrictOrder A) (b : A) : Prop :=
  ∀ x, x ≠ b → r.pref b x

/-- `b` is strictly at the bottom of ranking `r`. -/
def AtBottom {A : Type} (r : StrictOrder A) (b : A) : Prop :=
  ∀ x, x ≠ b → r.pref x b

/-! ## Order Surgery Primitives (`moveToTop` and `moveToBottom`) -/

/-- Move alternative `b` to the strict top of `r`, keeping all other pairwise comparisons unchanged. -/
def moveToTop {A : Type} (r : StrictOrder A) (b : A) : StrictOrder A where
  pref x y := (x = b ∧ y ≠ b) ∨ (x ≠ b ∧ y ≠ b ∧ r.pref x y)
  irrefl x h := by
    rcases h with ⟨hxb, hxnb⟩ | ⟨_, _, hxx⟩
    · exact hxnb hxb
    · exact r.irrefl x hxx
  trans := by
    intro x y z hxy hyz
    rcases hxy with ⟨hxb, hynb⟩ | ⟨hxnb, hynb, hrxy⟩
    · rcases hyz with ⟨hyb, _⟩ | ⟨_, hznb, _⟩
      · exact False.elim (hynb hyb)
      · exact Or.inl ⟨hxb, hznb⟩
    · rcases hyz with ⟨hyb, _⟩ | ⟨_, hznb, hryz⟩
      · exact False.elim (hynb hyb)
      · exact Or.inr ⟨hxnb, hznb, r.trans hrxy hryz⟩
  total x y hxy := by
    by_cases hxb : x = b
    · exact Or.inl (Or.inl ⟨hxb, fun hyb => hxy (hxb.trans hyb.symm)⟩)
    · by_cases hyb : y = b
      · exact Or.inr (Or.inl ⟨hyb, hxb⟩)
      · rcases r.total x y hxy with h | h
        · exact Or.inl (Or.inr ⟨hxb, hyb, h⟩)
        · exact Or.inr (Or.inr ⟨hyb, hxb, h⟩)

/-- Move alternative `b` to the strict bottom of `r`, keeping all other pairwise comparisons unchanged. -/
def moveToBottom {A : Type} (r : StrictOrder A) (b : A) : StrictOrder A where
  pref x y := (x ≠ b ∧ y = b) ∨ (x ≠ b ∧ y ≠ b ∧ r.pref x y)
  irrefl x h := by
    rcases h with ⟨hxnb, hxb⟩ | ⟨_, _, hxx⟩
    · exact hxnb hxb
    · exact r.irrefl x hxx
  trans := by
    intro x y z hxy hyz
    rcases hxy with ⟨hxnb, hyb⟩ | ⟨hxnb, hynb, hrxy⟩
    · rcases hyz with ⟨hynb, _⟩ | ⟨hynb, _, _⟩
      · exact False.elim (hynb hyb)
      · exact False.elim (hynb hyb)
    · rcases hyz with ⟨_, hzb⟩ | ⟨_, hznb, hryz⟩
      · exact Or.inl ⟨hxnb, hzb⟩
      · exact Or.inr ⟨hxnb, hznb, r.trans hrxy hryz⟩
  total x y hxy := by
    by_cases hyb : y = b
    · exact Or.inl (Or.inl ⟨fun hxb => hxy (hxb.trans hyb.symm), hyb⟩)
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl ⟨hyb, hxb⟩)
      · rcases r.total x y hxy with h | h
        · exact Or.inl (Or.inr ⟨hxb, hyb, h⟩)
        · exact Or.inr (Or.inr ⟨hyb, hxb, h⟩)

private theorem moveToTop_atTop {A : Type} (r : StrictOrder A) (b : A) :
    AtTop (moveToTop r b) b :=
  fun _ hxb => Or.inl ⟨rfl, hxb⟩

private theorem moveToBottom_atBottom {A : Type} (r : StrictOrder A) (b : A) :
    AtBottom (moveToBottom r b) b :=
  fun _ hxb => Or.inl ⟨hxb, rfl⟩

private theorem moveToTop_preserves {A : Type} (r : StrictOrder A) (b x y : A)
    (hx : x ≠ b) (hy : y ≠ b) :
    (moveToTop r b).pref x y ↔ r.pref x y := by
  constructor
  · rintro (⟨hxb, _⟩ | ⟨_, _, h⟩)
    · exact False.elim (hx hxb)
    · exact h
  · intro h
    exact Or.inr ⟨hx, hy, h⟩

private theorem moveToBottom_preserves {A : Type} (r : StrictOrder A) (b x y : A)
    (hx : x ≠ b) (hy : y ≠ b) :
    (moveToBottom r b).pref x y ↔ r.pref x y := by
  constructor
  · rintro (⟨_, hyb⟩ | ⟨_, _, h⟩)
    · exact False.elim (hy hyb)
    · exact h
  · intro h
    exact Or.inr ⟨hx, hy, h⟩

/-- Any space with 3 distinct alternatives provides a third distinct element for any pair `(x, y)`. -/
private theorem exists_third {A : Type}
    (h3 : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c) (x y : A) :
    ∃ z : A, z ≠ x ∧ z ≠ y := by
  rcases h3 with ⟨a, b, c, hab, hbc, hac⟩
  by_cases ha : a ≠ x ∧ a ≠ y
  · exact ⟨a, ha⟩
  · by_cases hb : b ≠ x ∧ b ≠ y
    · exact ⟨b, hb⟩
    · refine ⟨c, ?_, ?_⟩ <;> grind

/-! ## Core Combinatorial Lemmas of Geanakoplos's Proof (`ARR-01` – `ARR-04`) -/

/--
`ARR-01` (Geanakoplos Extremal Lemma):
If every voter places alternative `b` either at the strict top or strict bottom of their
ranking, then any unanimous IIA social welfare function `F` must also place `b` at the
strict top or strict bottom of `F P`.
-/
theorem extremal_lemma {N : Nat} {A : Type}
    (F : Aggregator N A) (hU : Unanimous F) (hI : IIA F)
    (P : Profile N A) (b : A)
    (hExt : ∀ i : Fin N, AtTop (P i) b ∨ AtBottom (P i) b) :
    AtTop (F P) b ∨ AtBottom (F P) b := by
  exact Classical.byContradiction fun hNotExt => by
    have hNotTop : ¬ AtTop (F P) b := fun h => hNotExt (Or.inl h)
    have hNotBot : ¬ AtBottom (F P) b := fun h => hNotExt (Or.inr h)
    have hExA : ∃ a, a ≠ b ∧ (F P).pref a b := by
      exact Classical.byContradiction fun hNone =>
        hNotTop fun x hxb => by
          rcases (F P).total x b hxb with h | h
          · exact False.elim (hNone ⟨x, hxb, h⟩)
          · exact h
    have hExC : ∃ c, c ≠ b ∧ (F P).pref b c := by
      exact Classical.byContradiction fun hNone =>
        hNotBot fun x hxb => by
          rcases (F P).total x b hxb with h | h
          · exact h
          · exact False.elim (hNone ⟨x, hxb, h⟩)
    rcases hExA with ⟨a, hab, hFPab⟩
    rcases hExC with ⟨c, hcb, hFPbc⟩
    have hac : a ≠ c := (F P).ne_of_pref ((F P).trans hFPab hFPbc)
    -- Build Q: keep b in its exact top/bottom slot for every voter, but move c strictly above a!
    letI := Classical.propDecidable
    let Q : Profile N A := fun i =>
      if AtTop (P i) b then
        moveToTop (moveToTop (P i) c) b
      else
        moveToBottom (moveToTop (P i) c) b
    -- 1. Q agrees with P on (a, b) for every voter
    have hEqAB : ∀ i : Fin N, (P i).pref a b ↔ (Q i).pref a b := by
      intro i
      dsimp only [Q]
      by_cases hT : AtTop (P i) b
      · simp only [hT, ↓reduceIte]
        have h1 : ¬ (P i).pref a b := (P i).asymm (hT a hab)
        have h2 : ¬ (moveToTop (moveToTop (P i) c) b).pref a b :=
          (moveToTop (moveToTop (P i) c) b).asymm (moveToTop_atTop _ b a hab)
        exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · simp only [hT, ↓reduceIte]
        have hB : AtBottom (P i) b := (hExt i).resolve_left hT
        exact ⟨fun _ => moveToBottom_atBottom _ b a hab, fun _ => hB a hab⟩
    -- 2. Q agrees with P on (b, c) for every voter
    have hEqBC : ∀ i : Fin N, (P i).pref b c ↔ (Q i).pref b c := by
      intro i
      dsimp only [Q]
      by_cases hT : AtTop (P i) b
      · simp only [hT, ↓reduceIte]
        exact ⟨fun _ => moveToTop_atTop _ b c hcb, fun _ => hT c hcb⟩
      · simp only [hT, ↓reduceIte]
        have hB : AtBottom (P i) b := (hExt i).resolve_left hT
        have h1 : ¬ (P i).pref b c := (P i).asymm (hB c hcb)
        have h2 : ¬ (moveToBottom (moveToTop (P i) c) b).pref b c :=
          (moveToBottom (moveToTop (P i) c) b).asymm (moveToBottom_atBottom _ b c hcb)
        exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
    have hFQab : (F Q).pref a b := (hI P Q a b hEqAB).mp hFPab
    have hFQbc : (F Q).pref b c := (hI P Q b c hEqBC).mp hFPbc
    have hFQac : (F Q).pref a c := (F Q).trans hFQab hFQbc
    -- 3. Every voter in Q prefers c to a
    have hAllCA : ∀ i : Fin N, (Q i).pref c a := by
      intro i
      dsimp only [Q]
      by_cases hT : AtTop (P i) b
      · simp only [hT, ↓reduceIte]
        exact (moveToTop_preserves _ b c a hcb hab).mpr (moveToTop_atTop (P i) c a hac)
      · simp only [hT, ↓reduceIte]
        exact (moveToBottom_preserves _ b c a hcb hab).mpr (moveToTop_atTop (P i) c a hac)
    have hFQca : (F Q).pref c a := hU Q c a hAllCA
    exact (F Q).asymm hFQac hFQca

/-- Canonical switching profile `stepProfile r₀ b k`: voters `< k` rank `b` at top; voters `≥ k` rank `b` at bottom. -/
def stepProfile {N : Nat} {A : Type} (r₀ : StrictOrder A) (b : A) (k : Nat) : Profile N A :=
  fun i => if i.val < k then moveToTop r₀ b else moveToBottom r₀ b

private theorem stepProfile_extremal {N : Nat} {A : Type} (r₀ : StrictOrder A) (b : A) (k : Nat) :
    ∀ i : Fin N, AtTop (stepProfile (N := N) r₀ b k i) b ∨ AtBottom (stepProfile (N := N) r₀ b k i) b := by
  intro i
  dsimp only [stepProfile]
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte]; exact Or.inl (moveToTop_atTop r₀ b)
  · simp only [h, ↓reduceIte]; exact Or.inr (moveToBottom_atBottom r₀ b)

private theorem discrete_switch_exists (N : Nat) (P : Nat → Prop)
    (h0 : ¬ P 0) (hN : P N) :
    ∃ k, k < N ∧ ¬ P k ∧ P (k + 1) := by
  induction N with
  | zero => exact False.elim (h0 hN)
  | succ m ih =>
    by_cases hm : P m
    · rcases ih hm with ⟨k, hk, hnk, hk1⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, hnk, hk1⟩
    · exact ⟨m, Nat.lt_succ_self m, hm, hN⟩

/--
`ARR-02` (Existence of a `b`-Pivotal Voter):
Along the canonical switching sequence `stepProfile r₀ b k` (`k = 0..N`), there exists a
pivotal voter `d : Fin N` who flips `b` in the social ranking from the strict bottom
(at `k = d`) to the strict top (at `k = d + 1`).
-/
theorem pivotal_voter_exists {N : Nat} {A : Type}
    (F : Aggregator N A) (hU : Unanimous F) (hI : IIA F)
    (r₀ : StrictOrder A) (b : A) (hHasOther : ∃ a : A, a ≠ b) :
    ∃ d : Fin N,
      AtBottom (F (stepProfile r₀ b d.val)) b ∧
      AtTop (F (stepProfile r₀ b (d.val + 1))) b := by
  have hBot0 : AtBottom (F (stepProfile r₀ b 0)) b := by
    intro x hxb
    apply hU (stepProfile r₀ b 0) x b
    intro i
    dsimp only [stepProfile]
    simp only [(Nat.not_lt_zero i.val), ↓reduceIte]
    exact moveToBottom_atBottom r₀ b x hxb
  have hNotTop0 : ¬ AtTop (F (stepProfile r₀ b 0)) b := by
    intro hTop0
    rcases hHasOther with ⟨a, hab⟩
    exact (F (stepProfile r₀ b 0)).asymm (hTop0 a hab) (hBot0 a hab)
  have hTopN : AtTop (F (stepProfile r₀ b N)) b := by
    intro x hxb
    apply hU (stepProfile r₀ b N) b x
    intro i
    dsimp only [stepProfile]
    simp only [i.isLt, ↓reduceIte]
    exact moveToTop_atTop r₀ b x hxb
  rcases discrete_switch_exists N (fun k => AtTop (F (stepProfile r₀ b k)) b) hNotTop0 hTopN with
    ⟨k, hkLt, hNotTopK, hTopK1⟩
  have hExtK : AtTop (F (stepProfile r₀ b k)) b ∨ AtBottom (F (stepProfile r₀ b k)) b :=
    extremal_lemma F hU hI (stepProfile r₀ b k) b (stepProfile_extremal r₀ b k)
  exact ⟨⟨k, hkLt⟩, hExtK.resolve_left hNotTopK, hTopK1⟩

/--
`ARR-03` (The `b`-Pivotal Voter Dictates Every Pair Not Involving `b`):
If `d : Fin N` is `b`-pivotal (flipping `b` from bottom to top between `stepProfile d`
and `stepProfile (d+1)`), then for ANY profile `P` and ANY distinct `a, c ≠ b`,
`(P d).pref a c → (F P).pref a c`.
-/
theorem pivotal_dictates_other_pairs {N : Nat} {A : Type}
    (F : Aggregator N A) (hI : IIA F)
    (r₀ : StrictOrder A) (b : A) (d : Fin N)
    (hBotD : AtBottom (F (stepProfile r₀ b d.val)) b)
    (hTopD1 : AtTop (F (stepProfile r₀ b (d.val + 1))) b)
    (P : Profile N A) (a c : A)
    (hab : a ≠ b) (hcb : c ≠ b) (hPd : (P d).pref a c) :
    (F P).pref a c := by
  have hac : a ≠ c := (P d).ne_of_pref hPd
  -- Geanakoplos's 3-zone profile Q:
  -- i < d: b at top;  i = d: a at top, c at bottom (so a ≻ b ≻ c);  i > d: b at bottom.
  let Q : Profile N A := fun i =>
    if i.val < d.val then
      moveToTop (P i) b
    else if i.val = d.val then
      moveToBottom (moveToTop (P i) a) c
    else
      moveToBottom (P i) b
  -- 1. Q agrees with stepProfile d on (a, b) for every voter
  have hEqAB : ∀ i : Fin N, (stepProfile r₀ b d.val i).pref a b ↔ (Q i).pref a b := by
    intro i
    dsimp only [stepProfile, Q]
    by_cases hlt : i.val < d.val
    · simp only [hlt, ↓reduceIte]
      have h1 : ¬ (moveToTop r₀ b).pref a b := (moveToTop r₀ b).asymm (moveToTop_atTop r₀ b a hab)
      have h2 : ¬ (moveToTop (P i) b).pref a b := (moveToTop (P i) b).asymm (moveToTop_atTop (P i) b a hab)
      exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
    · simp only [hlt, ↓reduceIte]
      by_cases heq : i.val = d.val
      · simp only [heq, ↓reduceIte]
        have hQab : (moveToBottom (moveToTop (P i) a) c).pref a b :=
          (moveToBottom_preserves _ c a b hac hcb.symm).mpr (moveToTop_atTop (P i) a b hab.symm)
        exact ⟨fun _ => hQab, fun _ => moveToBottom_atBottom r₀ b a hab⟩
      · simp only [heq, ↓reduceIte]
        exact ⟨fun _ => moveToBottom_atBottom (P i) b a hab, fun _ => moveToBottom_atBottom r₀ b a hab⟩
  -- 2. Q agrees with stepProfile (d+1) on (b, c) for every voter
  have hEqBC : ∀ i : Fin N, (stepProfile r₀ b (d.val + 1) i).pref b c ↔ (Q i).pref b c := by
    intro i
    dsimp only [stepProfile, Q]
    by_cases hlt : i.val < d.val
    · have hlt1 : i.val < d.val + 1 := Nat.lt_succ_of_lt hlt
      simp only [hlt1, hlt, ↓reduceIte]
      exact ⟨fun _ => moveToTop_atTop (P i) b c hcb, fun _ => moveToTop_atTop r₀ b c hcb⟩
    · simp only [hlt, ↓reduceIte]
      by_cases heq : i.val = d.val
      · simp only [heq, Nat.lt_succ_self, ↓reduceIte]
        have hQbc : (moveToBottom (moveToTop (P i) a) c).pref b c :=
          moveToBottom_atBottom _ c b hcb.symm
        exact ⟨fun _ => hQbc, fun _ => moveToTop_atTop r₀ b c hcb⟩
      · have hnot1 : ¬ i.val < d.val + 1 := by omega
        simp only [hnot1, heq, ↓reduceIte]
        have h1 : ¬ (moveToBottom r₀ b).pref b c :=
          (moveToBottom r₀ b).asymm (moveToBottom_atBottom r₀ b c hcb)
        have h2 : ¬ (moveToBottom (P i) b).pref b c :=
          (moveToBottom (P i) b).asymm (moveToBottom_atBottom (P i) b c hcb)
        exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
  have hFQab : (F Q).pref a b := (hI (stepProfile r₀ b d.val) Q a b hEqAB).mp (hBotD a hab)
  have hFQbc : (F Q).pref b c := (hI (stepProfile r₀ b (d.val + 1)) Q b c hEqBC).mp (hTopD1 c hcb)
  have hFQac : (F Q).pref a c := (F Q).trans hFQab hFQbc
  -- 3. Q agrees with P on (a, c) for every voter!
  have hEqAC : ∀ i : Fin N, (Q i).pref a c ↔ (P i).pref a c := by
    intro i
    dsimp only [Q]
    by_cases hlt : i.val < d.val
    · simp only [hlt, ↓reduceIte]
      exact moveToTop_preserves (P i) b a c hab hcb
    · simp only [hlt, ↓reduceIte]
      by_cases heq : i.val = d.val
      · simp only [heq, ↓reduceIte]
        have hiEq : i = d := Fin.ext heq
        have hQac : (moveToBottom (moveToTop (P i) a) c).pref a c :=
          moveToBottom_atBottom _ c a hac
        exact ⟨fun _ => hiEq ▸ hPd, fun _ => hQac⟩
      · simp only [heq, ↓reduceIte]
        exact moveToBottom_preserves (P i) b a c hab hcb
  exact (hI Q P a c hEqAC).mp hFQac

/--
`ARR-04` (Arrow's Impossibility Theorem, 1951):
For ANY `N : Nat` voters, ANY outcome space `A` with at least 3 distinct alternatives and
a base strict linear order `r₀`, EVERY unanimous and IIA social welfare function
`F : Profile N A → StrictOrder A` necessarily has a dictator `d : Fin N`.
-/
theorem arrow_impossibility_theorem {N : Nat} {A : Type}
    (h3 : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (r₀ : StrictOrder A)
    (F : Aggregator N A) (hU : Unanimous F) (hI : IIA F) :
    ∃ d : Fin N, IsDictator F d := by
  rcases h3 with ⟨a₀, b₀, c₀, hab₀, hbc₀, hac₀⟩
  have h3' : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨a₀, b₀, c₀, hab₀, hbc₀, hac₀⟩
  rcases pivotal_voter_exists F hU hI r₀ b₀ ⟨a₀, hab₀⟩ with ⟨d, hBotD, hTopD1⟩
  refine ⟨d, ?_⟩
  intro P x y hPxy
  have hxy : x ≠ y := (P d).ne_of_pref hPxy
  by_cases hx : x ≠ b₀
  · by_cases hy : y ≠ b₀
    · -- Neither x nor y is b₀: direct from ARR-03!
      exact pivotal_dictates_other_pairs F hI r₀ b₀ d hBotD hTopD1 P x y hx hy hPxy
    · -- y = b₀: pick third distinct c ≠ x, c ≠ b₀ and prove d_c = d!
      have hyEq : y = b₀ := Classical.byContradiction hy
      subst hyEq
      rcases exists_third h3' x y with ⟨c, hcx, hcy⟩
      rcases pivotal_voter_exists F hU hI r₀ c ⟨x, hcx.symm⟩ with ⟨dc, hBotC, hTopC1⟩
      have hEqD : dc = d := by
        exact Classical.byContradiction fun hNe => by
          -- dc dictates (x, y) and (y, x), yet in stepProfile b₀ d vs d+1, dc's preference is unchanged!
          have hPrefSame :
              (stepProfile r₀ y d.val dc).pref x y ↔ (stepProfile r₀ y (d.val + 1) dc).pref x y := by
            dsimp only [stepProfile]
            have hValNe : dc.val ≠ d.val := fun h => hNe (Fin.ext h)
            by_cases hlt : dc.val < d.val
            · simp only [hlt, (Nat.lt_succ_of_lt hlt), ↓reduceIte]
            · have hnot1 : ¬ dc.val < d.val + 1 := by omega
              simp only [hlt, hnot1, ↓reduceIte]
          by_cases hDcXY : (stepProfile r₀ y d.val dc).pref x y
          · have hDcXY1 : (stepProfile r₀ y (d.val + 1) dc).pref x y := hPrefSame.mp hDcXY
            have hF1xy : (F (stepProfile r₀ y (d.val + 1))).pref x y :=
              pivotal_dictates_other_pairs F hI r₀ c dc hBotC hTopC1 _ x y hcx.symm hcy.symm hDcXY1
            exact (F (stepProfile r₀ y (d.val + 1))).asymm hF1xy (hTopD1 x hx)
          · have hDcYX : (stepProfile r₀ y d.val dc).pref y x :=
              ((stepProfile r₀ y d.val dc).total x y hxy).resolve_left hDcXY
            have hF0yx : (F (stepProfile r₀ y d.val)).pref y x :=
              pivotal_dictates_other_pairs F hI r₀ c dc hBotC hTopC1 _ y x hcy.symm hcx.symm hDcYX
            exact (F (stepProfile r₀ y d.val)).asymm hF0yx (hBotD x hx)
      subst hEqD
      exact pivotal_dictates_other_pairs F hI r₀ c dc hBotC hTopC1 P x y hcx.symm hcy.symm hPxy
  · -- x = b₀: symmetric via third distinct c ≠ b₀, c ≠ y!
    have hxEq : x = b₀ := Classical.byContradiction hx
    subst hxEq
    have hy : y ≠ x := hxy.symm
    rcases exists_third h3' x y with ⟨c, hcx, hcy⟩
    rcases pivotal_voter_exists F hU hI r₀ c ⟨y, hcy.symm⟩ with ⟨dc, hBotC, hTopC1⟩
    have hEqD : dc = d := by
      exact Classical.byContradiction fun hNe => by
        have hPrefSame :
            (stepProfile r₀ x d.val dc).pref y x ↔ (stepProfile r₀ x (d.val + 1) dc).pref y x := by
          dsimp only [stepProfile]
          have hValNe : dc.val ≠ d.val := fun h => hNe (Fin.ext h)
          by_cases hlt : dc.val < d.val
          · simp only [hlt, (Nat.lt_succ_of_lt hlt), ↓reduceIte]
          · have hnot1 : ¬ dc.val < d.val + 1 := by omega
            simp only [hlt, hnot1, ↓reduceIte]
        by_cases hDcYX : (stepProfile r₀ x d.val dc).pref y x
        · have hDcYX1 : (stepProfile r₀ x (d.val + 1) dc).pref y x := hPrefSame.mp hDcYX
          have hF1yx : (F (stepProfile r₀ x (d.val + 1))).pref y x :=
            pivotal_dictates_other_pairs F hI r₀ c dc hBotC hTopC1 _ y x hcy.symm hcx.symm hDcYX1
          exact (F (stepProfile r₀ x (d.val + 1))).asymm hF1yx (hTopD1 y hy)
        · have hDcXY : (stepProfile r₀ x d.val dc).pref x y :=
            ((stepProfile r₀ x d.val dc).total y x hy).resolve_left hDcYX
          have hF0xy : (F (stepProfile r₀ x d.val)).pref x y :=
            pivotal_dictates_other_pairs F hI r₀ c dc hBotC hTopC1 _ x y hcx.symm hcy.symm hDcXY
          exact (F (stepProfile r₀ x d.val)).asymm hF0xy (hBotD y hy)
    subst hEqD
    exact pivotal_dictates_other_pairs F hI r₀ c dc hBotC hTopC1 P x y hcx.symm hcy.symm hPxy

/-! ## RLHF Multi-Annotator Corollary & Condorcet Cycle Witness (`ARR-05`) -/

/-- Canonical strict linear order on `Fin 3` (`0 ≻ 1 ≻ 2`). -/
def fin3Order : StrictOrder (Fin 3) where
  pref x y := x.val < y.val
  irrefl x h := Nat.lt_irrefl x.val h
  trans h1 h2 := Nat.lt_trans h1 h2
  total x y hxy := by
    rcases Nat.lt_trichotomy x.val y.val with h | h | h
    · exact Or.inl h
    · exact False.elim (hxy (Fin.ext h))
    · exact Or.inr h

/-- Strict cyclic rotation on `Fin 3` (`0 → 1 → 2 → 0`) for the Condorcet cycle witness. -/
def condorcetRank (voter : Fin 3) (x y : Fin 3) : Bool :=
  match voter.val, x.val, y.val with
  | 0, 0, 1 | 0, 1, 2 | 0, 0, 2 => true  -- Voter 0: 0 ≻ 1 ≻ 2
  | 1, 1, 2 | 1, 2, 0 | 1, 1, 0 => true  -- Voter 1: 1 ≻ 2 ≻ 0
  | 2, 2, 0 | 2, 0, 1 | 2, 2, 1 => true  -- Voter 2: 2 ≻ 0 ≻ 1
  | _, _, _ => false

/-- Majority wins strictly when at least 2 of 3 voters prefer `x` to `y`. -/
def condorcetMajority (x y : Fin 3) : Bool :=
  let votes :=
    (if condorcetRank ⟨0, by decide⟩ x y then 1 else 0) +
    (if condorcetRank ⟨1, by decide⟩ x y then 1 else 0) +
    (if condorcetRank ⟨2, by decide⟩ x y then 1 else 0)
  votes ≥ 2

/--
`ARR-05` (RLHF Multi-Stakeholder Alignment Impossibility & Condorcet Cycle):
1. Over `Fin 3` (any 3 distinct AI responses), NO unanimous, IIA, non-dictatorial preference
   aggregator exists for ANY finite group of `N` human annotators (`¬ ∃ F, Unanimous F ∧ IIA F ∧ ∀ d, ¬ IsDictator F d`).
2. Pairwise majority voting on 3 annotators fails transitivity via an explicit Condorcet cycle
   (`0 ≻_maj 1`, `1 ≻_maj 2`, and `2 ≻_maj 0`).
-/
theorem rlhf_non_dictatorial_aggregation_impossible (N : Nat) :
    (¬ ∃ F : Aggregator N (Fin 3), Unanimous F ∧ IIA F ∧ ∀ d : Fin N, ¬ IsDictator F d) ∧
    (condorcetMajority ⟨0, by decide⟩ ⟨1, by decide⟩ = true ∧
     condorcetMajority ⟨1, by decide⟩ ⟨2, by decide⟩ = true ∧
     condorcetMajority ⟨2, by decide⟩ ⟨0, by decide⟩ = true) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rintro ⟨F, hU, hI, hNoDict⟩
  have h3 : ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
  rcases arrow_impossibility_theorem h3 fin3Order F hU hI with ⟨d, hDict⟩
  exact hNoDict d hDict

/-- Master epistemic certificate for Study 16 (`ArrowImpossibility`). -/
def studyCertificate : StudyCertificate := {
  studyId := "arrow-impossibility-rlhf"
  title := "Arrow's Impossibility Theorem from Scratch in Lean 4: Multi-Stakeholder RLHF Preference Aggregation Obstruction"
  url := "https://github.com/GravitonR/graviton-cert/blob/main/GravitonCert/Studies/ArrowImpossibility.lean"
  domain := "Social Choice Theory / AI Alignment / Formal Verification"
  scopeStatement := "Zero-dependency Lean 4 proof of Kenneth Arrow's (1951) Impossibility Theorem via Geanakoplos's (2005) Extremal Lemma and Pivotal Voter construction for arbitrary finite voter count N and any outcome space A with ≥ 3 distinct alternatives, paired with its RLHF multi-annotator alignment corollary and an explicit 3-voter Condorcet cycle."
  assumptions := [
    { id := "ARR-A1_ordinal_rankings"
      kind := "preference_model"
      statement := "Each annotator/voter supplies a strict linear ordinal ranking over outcomes A (no cardinal utility intensities or interpersonal comparisons)." },
    { id := "ARR-A2_three_outcomes"
      kind := "domain_size"
      statement := "The outcome space A contains at least three distinct alternatives (a ≠ b ≠ c)." },
    { id := "ARR-A3_unanimity_and_iia"
      kind := "aggregation_axioms"
      statement := "The social welfare function F satisfies Unanimity (Pareto efficiency) and Independence of Irrelevant Alternatives (IIA)." }
  ]
  claims := [
    { id := "ARR-01"
      title := "Geanakoplos Extremal Lemma"
      leanDecl := ``extremal_lemma
      claimKind := "theorem"
      summary := "Proves that if every voter places alternative b at the strict top or strict bottom of their ranking, any unanimous IIA aggregator F must also place b at the strict top or strict bottom."
      assumptionIds := ["ARR-A1_ordinal_rankings", "ARR-A3_unanimity_and_iia"]
      doesNotEstablish := ["Does not apply to cardinal utility aggregators (such as BTL/Elo log-odds scoring) that drop ordinal IIA."] },
    { id := "ARR-02"
      title := "Existence of a b-Pivotal Voter"
      leanDecl := ``pivotal_voter_exists
      claimKind := "theorem"
      summary := "Constructs the canonical switching sequence stepProfile (k = 0..N) and proves by discrete induction that a pivotal voter d : Fin N flips b from social bottom to social top."
      assumptionIds := ["ARR-A1_ordinal_rankings", "ARR-A3_unanimity_and_iia"]
      doesNotEstablish := ["Does not depend on voter count N ≥ 1; holds for arbitrarily large finite populations."] },
    { id := "ARR-03"
      title := "Pivotal Voter Dictates All Non-b Pairs"
      leanDecl := ``pivotal_dictates_other_pairs
      claimKind := "theorem"
      summary := "Proves via Geanakoplos's 3-zone profile construction that the b-pivotal voter d dictates society's ranking on every pair (a, c) with a ≠ b and c ≠ b."
      assumptionIds := ["ARR-A1_ordinal_rankings", "ARR-A3_unanimity_and_iia"]
      doesNotEstablish := ["By itself covers only pairs excluding b; full dictatorship requires ARR-04 with |A| ≥ 3."] },
    { id := "ARR-04"
      title := "Arrow's Impossibility Theorem (Full General Form)"
      leanDecl := ``arrow_impossibility_theorem
      claimKind := "exclusion_bound"
      summary := "Proves that for any finite voter population Fin N and any outcome space A with ≥ 3 distinct alternatives, every unanimous IIA preference aggregator F has a dictator d : Fin N."
      assumptionIds := ["ARR-A1_ordinal_rankings", "ARR-A2_three_outcomes", "ARR-A3_unanimity_and_iia"]
      doesNotEstablish := ["Does not rule out cardinal reward models (which violate ordinal IIA), randomized lotteries, or restricted single-peaked preference domains."] },
    { id := "ARR-05"
      title := "RLHF Multi-Annotator Impossibility & Explicit Condorcet Cycle"
      leanDecl := ``rlhf_non_dictatorial_aggregation_impossible
      claimKind := "exclusion_bound"
      summary := "Proves that no non-dictatorial unanimous IIA aggregator exists over ≥ 3 AI responses for any finite annotator pool, and exhibits a 3-annotator Condorcet cycle (0 ≻ 1 ≻ 2 ≻ 0) breaking majority transitivity."
      assumptionIds := ["ARR-A1_ordinal_rankings", "ARR-A2_three_outcomes", "ARR-A3_unanimity_and_iia"]
      doesNotEstablish := ["Does not quantify empirical preference-cycle frequency in real human RLHF datasets."] }
  ]
  openGates := [
    { id := "ARR-GATE-01"
      quantity := "Choice of escape hatch for real RLHF systems (cardinal Bradley–Terry intensities, pluralistic multi-policy steering, or dropping IIA)"
      units := "alignment_design_choice"
      requiredControl := "Explicit documentation of which Arrow axiom a deployed RLHF/constitutional preference aggregator sacrifices and measurement of real annotator Condorcet cycles"
      status := "open_empirical_and_design_gate" }
  ]
  sourceArtifacts := [
    ("lean_module", "https://github.com/GravitonR/graviton-cert/blob/main/GravitonCert/Studies/ArrowImpossibility.lean")
  ]
}

end GravitonCert.Studies.ArrowImpossibility
