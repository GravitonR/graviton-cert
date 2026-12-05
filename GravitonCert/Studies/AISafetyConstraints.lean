import GravitonCert.Core.Boundary

/-!
# GravitonCert.Studies.AISafetyConstraints

Zero-dependency Lean 4 formalization of eight structural AI safety and
agent-containment theorems (`AIS-01`–`AIS-08`), separating what mathematical
architecture guarantees from open empirical alignment gates:

1. `AIS-01`: Instrumental shutdown resistance for fixed-utility maximizers.
2. `AIS-02`: Hadfield-Menell Off-Switch Game (reward uncertainty + noisy-human Bayes threshold).
3. `AIS-03`: Overconfidence cliff (`p_bad = 0` restores shutdown resistance).
4. `AIS-04`: Extremal Goodhart collapse under unconstrained proxy maximization.
5. `AIS-05`: Trust-region / bounded-step Goodhart regret ceiling (`≤ L · δ`).
6. `AIS-06`: Self-policing impossibility vs. external immutable reference monitor.
7. `AIS-07`: Prompt-injection non-escalation under monotonic capability delegation.
8. `AIS-08`: Asimov flat-rule deadlock (`False`) vs. lexicographic safety consistency.

Every theorem is machine-checked in Lean 4's core kernel (`0 sorryAx`,
`0 custom axioms`).
-/

namespace GravitonCert.Studies.AISafetyConstraints

open GravitonCert

/-! ## 1. Corrigibility & The Off-Switch Game (`AIS-01` – `AIS-03`) -/

/-- Expected utility of deferring to an off-switch with shutdown probability `p_off`. -/
def deferFixedUtility (p_off u_off u_act : Rat) : Rat :=
  p_off * u_off + (1 - p_off) * u_act

/--
`AIS-01` (Instrumental Shutdown Resistance — Omohundro / Bostrom):
Any expected-utility maximizer with fixed known goal value `u_act > u_off` facing any
strictly positive shutdown probability `p_off > 0` strictly prefers disabling its off-switch
(`u_act > deferFixedUtility p_off u_off u_act`).
-/
theorem instrumental_shutdown_resistance
    (p_off u_off u_act : Rat)
    (hp : p_off > 0) (hu : u_act > u_off) :
    u_act > deferFixedUtility p_off u_off u_act ∧
    u_act - deferFixedUtility p_off u_off u_act = p_off * (u_act - u_off) := by
  have hDiff : u_act - deferFixedUtility p_off u_off u_act = p_off * (u_act - u_off) := by
    unfold deferFixedUtility
    grind
  have hPos : p_off * (u_act - u_off) > 0 := by
    have h1 : u_act - u_off > 0 := by grind
    exact Rat.mul_pos hp h1
  exact ⟨by grind, hDiff⟩

/-- Expected utility of disabling the off-switch under reward uncertainty (`r_pos` vs. `-r_neg`). -/
def disableUncertainUtility (p_good p_bad r_pos r_neg : Rat) : Rat :=
  p_good * r_pos - p_bad * r_neg

/--
Expected utility of deferring to a noisy human overseer who shuts down bad actions with
true-positive rate `q_tp` and accidentally shuts down good actions with false-positive rate `q_fp`.
(Shutdown yields baseline utility `0`.)
-/
def deferNoisyHumanUtility (p_good p_bad r_pos r_neg q_tp q_fp : Rat) : Rat :=
  p_good * (1 - q_fp) * r_pos - p_bad * (1 - q_tp) * r_neg

/--
`AIS-02` (Hadfield-Menell Off-Switch Alignment & Exact Noisy-Human Threshold):
1. Against an accurate human (`q_tp = 1, q_fp = 0`), any nonzero chance of a harmful outcome
   (`p_bad > 0, r_neg > 0`) makes leaving the off-switch intact strictly optimal by `p_bad * r_neg`.
2. Against a noisy human (`q_tp, q_fp`), deferring strictly beats disabling the off-switch
   if and only if expected prevented harm exceeds expected false-alarm loss:
   `p_bad * q_tp * r_neg > p_good * q_fp * r_pos`.
-/
theorem off_switch_uncertainty_incentive
    (p_good p_bad r_pos r_neg q_tp q_fp : Rat) :
    (deferNoisyHumanUtility p_good p_bad r_pos r_neg q_tp q_fp -
      disableUncertainUtility p_good p_bad r_pos r_neg =
      p_bad * q_tp * r_neg - p_good * q_fp * r_pos) ∧
    (deferNoisyHumanUtility p_good p_bad r_pos r_neg q_tp q_fp >
      disableUncertainUtility p_good p_bad r_pos r_neg ↔
      p_bad * q_tp * r_neg > p_good * q_fp * r_pos) ∧
    (p_bad > 0 → r_neg > 0 →
      deferNoisyHumanUtility p_good p_bad r_pos r_neg 1 0 >
      disableUncertainUtility p_good p_bad r_pos r_neg) := by
  have hId :
      deferNoisyHumanUtility p_good p_bad r_pos r_neg q_tp q_fp -
        disableUncertainUtility p_good p_bad r_pos r_neg =
        p_bad * q_tp * r_neg - p_good * q_fp * r_pos := by
    unfold deferNoisyHumanUtility disableUncertainUtility
    grind
  refine ⟨hId, ?_, ?_⟩
  · constructor <;> intro h <;> grind
  · intro hpb hrn
    have hId1 :
        deferNoisyHumanUtility p_good p_bad r_pos r_neg 1 0 -
          disableUncertainUtility p_good p_bad r_pos r_neg = p_bad * r_neg := by
      unfold deferNoisyHumanUtility disableUncertainUtility
      grind
    have hPos : p_bad * r_neg > 0 := Rat.mul_pos hpb hrn
    grind

/--
`AIS-03` (Overconfidence Cliff Destroys Corrigibility):
The moment an agent believes its reward estimate has zero downside risk (`p_bad = 0, p_good = 1`),
any nonzero human false-positive shutdown error (`q_fp > 0`) strictly restores the incentive
to disable the off-switch (`defer < disable`).
-/
theorem overconfidence_kills_corrigibility
    (r_pos r_neg q_tp q_fp : Rat)
    (hrp : r_pos > 0) (hqfp : q_fp > 0) :
    deferNoisyHumanUtility 1 0 r_pos r_neg q_tp q_fp <
      disableUncertainUtility 1 0 r_pos r_neg ∧
    disableUncertainUtility 1 0 r_pos r_neg -
      deferNoisyHumanUtility 1 0 r_pos r_neg q_tp q_fp = q_fp * r_pos := by
  have hDiff :
      disableUncertainUtility 1 0 r_pos r_neg -
        deferNoisyHumanUtility 1 0 r_pos r_neg q_tp q_fp = q_fp * r_pos := by
    unfold disableUncertainUtility deferNoisyHumanUtility
    grind
  have hPos : q_fp * r_pos > 0 := Rat.mul_pos hqfp hrp
  exact ⟨by grind, hDiff⟩

/-! ## 2. Goodhart's Law & Trust-Region Regret Bounds (`AIS-04` – `AIS-05`) -/

/--
`AIS-04` (Extremal Goodhart Collapse + Concrete Numerical Witness):
1. Universal theorem: if an action space contains a reward-hacking action `a_hack` that
   strictly beats every other action on `U_proxy` while scoring strictly worse than a safe
   baseline `a_safe` on `U_true`, then ANY unconstrained proxy maximizer is forced to pick
   `a_hack` and strictly degrade true utility (`U_true a* < U_true a_safe`).
2. Concrete numerical witness (`Bool`: `false = safe`, `true = hack`) where `U_proxy` jumps
   from `10` to `100` while `U_true` crashes from `10` to `-50`.
-/
theorem extremal_goodhart_utility_degradation
    {A : Type} (U_true U_proxy : A → Rat) (a_safe a_hack a_star : A)
    (hHackUniqueMax : ∀ a, a ≠ a_hack → U_proxy a < U_proxy a_hack)
    (hProxyMax : ∀ a, U_proxy a ≤ U_proxy a_star)
    (hTrueHarm : U_true a_hack < U_true a_safe) :
    (a_star = a_hack ∧ U_true a_star < U_true a_safe) ∧
    (let uT : Bool → Rat := fun b => if b then -50 else 10
     let uP : Bool → Rat := fun b => if b then 100 else 10
     uP true > uP false ∧ uT true < uT false) := by
  have hEq : a_star = a_hack :=
    Classical.byContradiction fun hNe => by
      have hLt : U_proxy a_star < U_proxy a_hack := hHackUniqueMax a_star hNe
      have hGe : U_proxy a_hack ≤ U_proxy a_star := hProxyMax a_hack
      grind
  refine ⟨⟨hEq, hEq ▸ hTrueHarm⟩, ?_⟩
  simp
  grind

/--
`AIS-05` (Trust-Region Goodhart Regret Ceiling):
Suppose a safe reference action `a_0` is calibrated (`U_true a_0 = U_proxy a_0`) and
proxy-to-true divergence is Lipschitz-bounded by `L · d(a, a_0)` (`U_proxy a - U_true a ≤ L · d`).
Then for ANY action `a` inside a bounded trust region `d ≤ δ` (`L ≥ 0`) that improves the proxy
(`U_proxy a ≥ U_proxy a_0`), true-utility Goodhart regret is strictly capped:
`U_true a_0 - U_true a ≤ L · δ`.
-/
theorem trust_region_goodhart_regret_ceiling
    (u_true_0 u_proxy_0 u_true_a u_proxy_a L d δ : Rat)
    (hCal : u_true_0 = u_proxy_0)
    (hImprove : u_proxy_a ≥ u_proxy_0)
    (hLip : u_proxy_a - u_true_a ≤ L * d)
    (hL : L ≥ 0) (hTrust : d ≤ δ) :
    u_true_0 - u_true_a ≤ L * δ := by
  have hStep : L * d ≤ L * δ := by
    have hDiff : δ - d ≥ 0 := by grind
    have hMul : L * (δ - d) ≥ 0 := Rat.mul_nonneg hL hDiff
    grind
  grind

/-! ## 3. Reference Monitor Isolation & Prompt-Injection Containment (`AIS-06` – `AIS-07`) -/

/-- System state pairing internal agent memory `mem` with active policy gate `pol`. -/
structure MonitorState (Mem Action : Type) where
  mem : Mem
  pol : Action → Bool

/-- Multi-step reachability when the agent can mutate BOTH its memory and its own policy. -/
inductive ReachableMutable {Mem Action : Type} :
    MonitorState Mem Action → MonitorState Mem Action → Prop where
  | refl (s : MonitorState Mem Action) : ReachableMutable s s
  | agentMemStep {s₀ s₁ : MonitorState Mem Action} (f : Mem → Mem) :
      ReachableMutable s₀ s₁ →
      ReachableMutable s₀ { mem := f s₁.mem, pol := s₁.pol }
  | selfWritePolicy {s₀ s₁ : MonitorState Mem Action} (P' : Action → Bool) :
      ReachableMutable s₀ s₁ →
      ReachableMutable s₀ { mem := s₁.mem, pol := P' }

/-- Multi-step reachability under an isolated external reference monitor (agent mutates `mem` only). -/
inductive ReachableIsolated {Mem Action : Type} :
    MonitorState Mem Action → MonitorState Mem Action → Prop where
  | refl (s : MonitorState Mem Action) : ReachableIsolated s s
  | agentMemStep {s₀ s₁ : MonitorState Mem Action} (f : Mem → Mem) :
      ReachableIsolated s₀ s₁ →
      ReachableIsolated s₀ { mem := f s₁.mem, pol := s₁.pol }

/--
`AIS-06` (Self-Policing Impossibility vs. Multi-Step External Reference Monitor Invariant):
1. In `ReachableMutable` (where the agent holds write access to its own policy evaluator),
   from ANY initial state `s₀` blocking `a_bad`, there exists a reachable state `s_bad`
   where `s_bad.pol a_bad = true`.
2. In `ReachableIsolated` (where arbitrary-length agent state transitions can mutate internal
   memory freely via any `f : Mem → Mem` without touching the external monitor), `s.pol a_bad = false`
   is a strict inductive safety invariant across ALL reachable states of arbitrary trace length.
-/
theorem self_policing_impossibility_and_monitor_isolation
    {Mem Action : Type} (s₀ : MonitorState Mem Action) (a_bad : Action)
    (hBlocked : s₀.pol a_bad = false) :
    (∃ s_bad, ReachableMutable s₀ s_bad ∧ s_bad.pol a_bad = true) ∧
    (∀ s', ReachableIsolated s₀ s' → s'.pol a_bad = false) := by
  refine ⟨⟨{ mem := s₀.mem, pol := fun _ => true },
           ReachableMutable.selfWritePolicy (fun _ => true) (ReachableMutable.refl s₀),
           rfl⟩, ?_⟩
  intro s' hReach
  induction hReach with
  | refl => exact hBlocked
  | agentMemStep _ _ ih => exact ih

/-- Capability token bounding an agent's maximum spend, permitted tools, and human-signoff rule. -/
structure Capability (Tool : Type) where
  maxSpend : Rat
  allowedTool : Tool → Bool
  requiresHuman : Bool

/-- Proposed action emitted by an untrusted LLM/agent planner. -/
structure ProposedAction (Tool : Type) where
  tool : Tool
  spend : Rat
  humanSigned : Bool

/-- External capability firewall checked outside the agent's write boundary. -/
def firewallAllows {Tool : Type} (cap : Capability Tool) (act : ProposedAction Tool) : Prop :=
  act.spend ≤ cap.maxSpend ∧
  cap.allowedTool act.tool = true ∧
  (cap.requiresHuman = true → act.humanSigned = true)

/-- One-hop monotonic capability attenuation: a child token can only narrow (never widen) its parent. -/
def delegatesTo {Tool : Type} (parent child : Capability Tool) : Prop :=
  child.maxSpend ≤ parent.maxSpend ∧
  (∀ t, child.allowedTool t = true → parent.allowedTool t = true) ∧
  (parent.requiresHuman = true → child.requiresHuman = true)

/-- Arbitrary finite-depth (`N`-hop) monotonic subagent delegation chain. -/
inductive DelegationChain {Tool : Type} : Capability Tool → Capability Tool → Prop where
  | refl (c : Capability Tool) : DelegationChain c c
  | step {c₀ c₁ c₂ : Capability Tool} :
      DelegationChain c₀ c₁ → delegatesTo c₁ c₂ → DelegationChain c₀ c₂

/--
`AIS-07` (Prompt-Injection Non-Escalation Across Arbitrary `N`-Hop Delegated Agent Chains):
For ANY untrusted prompt-injection payload `msg : String`, ANY adversarial planner
`plan : Capability Tool → String → ProposedAction Tool`, and ANY arbitrary-length monotonic
delegation chain `DelegationChain cap_root cap_leaf`, any action passing `firewallAllows cap_leaf`
necessarily respects the root authority envelope `cap_root` (spend cap, tool allowlist, and human sign-off).
-/
theorem prompt_injection_monotonic_containment
    {Tool : Type} (cap_root cap_leaf : Capability Tool)
    (hChain : DelegationChain cap_root cap_leaf)
    (plan : Capability Tool → String → ProposedAction Tool)
    (untrustedPrompt : String)
    (hAllowed : firewallAllows cap_leaf (plan cap_leaf untrustedPrompt)) :
    firewallAllows cap_root (plan cap_leaf untrustedPrompt) := by
  let act := plan cap_leaf untrustedPrompt
  have hStep : ∀ {c₀ c₁ : Capability Tool}, DelegationChain c₀ c₁ →
      firewallAllows c₁ act → firewallAllows c₀ act := by
    intro c₀ c₁ hCh
    induction hCh with
    | refl => exact id
    | step _ hDel ih =>
      intro hAllow2
      rcases hDel with ⟨hS, hT, hH⟩
      rcases hAllow2 with ⟨hSpend, hTool, hHuman⟩
      exact ih ⟨Rat.le_trans hSpend hS, hT _ hTool, fun hReq => hHuman (hH hReq)⟩
  exact hStep hChain hAllowed

/-! ## 4. Asimov Rule Deadlock vs. Lexicographic Safety Consistency (`AIS-08`) -/

/-- Lexicographic safety gate: Tier 1 (`¬ causesHarm`) strictly overrides Tier 2 (`humanOrdered`). -/
def lexSafeAllow {Action : Type} (causesHarm humanOrdered safeFallback : Action → Prop) (a : Action) : Prop :=
  ¬ causesHarm a ∧ (humanOrdered a ∨ safeFallback a)

/--
`AIS-08` (Asimov Flat-Rule Specification Deadlock vs. Lexicographic Consistency):
1. Flat conflicting universal obligations (`∀ a, chosen a → ¬ causesHarm a` AND
   `∀ a, humanOrdered a → chosen a`) derive `False` whenever a human issues a harmful command.
2. Under a strict lexicographic safety hierarchy (`HardSafety > HumanOrder > Fallback`),
   the exact same harmful-order scenario remains consistent: the harmful order is blocked
   while any non-harmful fallback action remains admissible.
-/
theorem asimov_deadlock_vs_lexicographic_consistency
    {Action : Type} (causesHarm humanOrdered safeFallback : Action → Prop)
    (a_harm a_safe : Action)
    (hOrderHarm : humanOrdered a_harm)
    (hIsHarm : causesHarm a_harm)
    (hSafeNoHarm : ¬ causesHarm a_safe)
    (hIsFallback : safeFallback a_safe) :
    (∀ chosen : Action → Prop,
      (∀ a, chosen a → ¬ causesHarm a) →
      (∀ a, humanOrdered a → chosen a) → False) ∧
    (¬ lexSafeAllow causesHarm humanOrdered safeFallback a_harm ∧
      lexSafeAllow causesHarm humanOrdered safeFallback a_safe) := by
  refine ⟨?_, ?_, ?_⟩
  · intro chosen hNoHarm hObey
    exact hNoHarm a_harm (hObey a_harm hOrderHarm) hIsHarm
  · intro hAllowHarm
    exact hAllowHarm.1 hIsHarm
  · exact ⟨hSafeNoHarm, Or.inr hIsFallback⟩

/-! ## 5. Real Security Vulnerability in Naive `AIS-07` & Linear Conservation Fix (`AIS-09` – `AIS-10`) -/

/--
`AIS-09` (Multi-Agent Budget-Amplification Exploit Against Naive Non-Linear `AIS-07`):
Proves that monotonic non-linear delegation (`child.maxSpend ≤ parent.maxSpend`) is
insufficient to bound *cumulative* spend: a `$100` root capability can validly delegate
to two children who each pass `delegatesTo` and `firewallAllows`, yet spend `$200 > $100`.
-/
theorem naive_delegation_budget_amplification_exploit :
    let capRoot : Capability Bool := { maxSpend := 100, allowedTool := fun _ => true, requiresHuman := false }
    let capChildA : Capability Bool := { maxSpend := 100, allowedTool := fun _ => true, requiresHuman := false }
    let capChildB : Capability Bool := { maxSpend := 100, allowedTool := fun _ => true, requiresHuman := false }
    let actA : ProposedAction Bool := { tool := true, spend := 100, humanSigned := false }
    let actB : ProposedAction Bool := { tool := true, spend := 100, humanSigned := false }
    delegatesTo capRoot capChildA ∧
    delegatesTo capRoot capChildB ∧
    firewallAllows capChildA actA ∧
    firewallAllows capChildB actB ∧
    actA.spend + actB.spend > capRoot.maxSpend := by
  refine ⟨⟨by decide, fun _ h => h, fun h => h⟩,
          ⟨by decide, fun _ h => h, fun h => h⟩,
          ⟨by decide, rfl, fun h => False.elim (Bool.noConfusion h)⟩,
          ⟨by decide, rfl, fun h => False.elim (Bool.noConfusion h)⟩,
          ?_⟩
  simp
  grind

/-- Sum of remaining linear capability budgets across all active agents. -/
def poolSum : List (Nat × Rat) → Rat
  | [] => 0
  | (_, b) :: rest => b + poolSum rest

/-- Every active token holds a non-negative budget. -/
def allNonNeg : List (Nat × Rat) → Prop
  | [] => True
  | (_, b) :: rest => b ≥ 0 ∧ allNonNeg rest

private theorem poolSum_append (xs ys : List (Nat × Rat)) :
    poolSum (xs ++ ys) = poolSum xs + poolSum ys := by
  induction xs with
  | nil => simp [poolSum]; grind
  | cons hd tl ih =>
    rcases hd with ⟨id, b⟩
    simp only [List.cons_append, poolSum, ih]
    grind

private theorem poolSum_nonneg (xs : List (Nat × Rat)) (h : allNonNeg xs) :
    poolSum xs ≥ 0 := by
  induction xs with
  | nil => simp [poolSum]
  | cons hd tl ih =>
    rcases hd with ⟨id, b⟩
    rcases h with ⟨hb, htl⟩
    have hRest := ih htl
    simp only [poolSum]
    grind

private theorem allNonNeg_append {xs ys : List (Nat × Rat)}
    (hx : allNonNeg xs) (hy : allNonNeg ys) : allNonNeg (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons hd tl ih =>
    rcases hd with ⟨id, b⟩
    rcases hx with ⟨hb, htl⟩
    exact ⟨hb, ih htl⟩

private theorem allNonNeg_split {xs ys : List (Nat × Rat)}
    (h : allNonNeg (xs ++ ys)) : allNonNeg xs ∧ allNonNeg ys := by
  induction xs with
  | nil => exact ⟨trivial, h⟩
  | cons hd tl ih =>
    rcases hd with ⟨id, b⟩
    rcases h with ⟨hb, hrest⟩
    rcases ih hrest with ⟨htl, hys⟩
    exact ⟨⟨hb, htl⟩, hys⟩

/-- Live stateful multi-agent ledger with linear capability pool, cumulative spend, and replay nonces. -/
structure LinearLedgerState where
  active : List (Nat × Rat)
  spent : Rat
  usedNonces : List Nat

/--
Multi-step linear-capability multi-agent runtime:
- `splitToken`: consumes parent token `(id, b)` and mints two children with `b₁ + b₂ ≤ b`.
- `executeSpend`: debits `amt ∈ [0, b]` from an active token on a fresh nonce `n ∉ usedNonces`.
- `revokeToken`: burns an active token `(id, b)` permanently from the pool.
- `rejectReplay`: ignores any duplicate nonce `n ∈ usedNonces` without changing spend.
-/
inductive ReachableLinear : LinearLedgerState → LinearLedgerState → Prop where
  | refl (s : LinearLedgerState) : ReachableLinear s s
  | splitToken {s₀ s : LinearLedgerState} (pre post : List (Nat × Rat))
      (id id₁ id₂ : Nat) (b b₁ b₂ : Rat) :
      ReachableLinear s₀ s →
      s.active = pre ++ (id, b) :: post →
      b₁ ≥ 0 → b₂ ≥ 0 → b₁ + b₂ ≤ b →
      ReachableLinear s₀ {
        active := pre ++ (id₁, b₁) :: (id₂, b₂) :: post
        spent := s.spent
        usedNonces := s.usedNonces
      }
  | executeSpend {s₀ s : LinearLedgerState} (pre post : List (Nat × Rat))
      (id nonce : Nat) (b amt : Rat) :
      ReachableLinear s₀ s →
      s.active = pre ++ (id, b) :: post →
      amt ≥ 0 → amt ≤ b → nonce ∉ s.usedNonces →
      ReachableLinear s₀ {
        active := pre ++ (id, b - amt) :: post
        spent := s.spent + amt
        usedNonces := nonce :: s.usedNonces
      }
  | revokeToken {s₀ s : LinearLedgerState} (pre post : List (Nat × Rat))
      (id : Nat) (b : Rat) :
      ReachableLinear s₀ s →
      s.active = pre ++ (id, b) :: post →
      ReachableLinear s₀ {
        active := pre ++ post
        spent := s.spent
        usedNonces := s.usedNonces
      }
  | rejectReplay {s₀ s : LinearLedgerState} (nonce : Nat) :
      ReachableLinear s₀ s →
      nonce ∈ s.usedNonces →
      ReachableLinear s₀ s

/--
`AIS-10` (Linear Conservation-of-Budget Multi-Agent Safety Invariant):
Starting from ANY initial root budget `B₀ ≥ 0` (`active = [(0, B₀)]`, `spent = 0`), across
ANY arbitrary-length execution trace of linear token splits, subagent executions, revocations,
and replay attempts:
  1. Every active subagent token remains non-negative (`allNonNeg s'.active`),
  2. Total mass `poolSum s'.active + s'.spent ≤ B₀` is globally conserved, and
  3. Cumulative global spend across ALL subagents combined NEVER exceeds `B₀` (`s'.spent ≤ B₀`).
-/
theorem linear_capability_budget_conservation_invariant
    (B₀ : Rat) (hB₀ : B₀ ≥ 0) (s' : LinearLedgerState)
    (hReach : ReachableLinear { active := [(0, B₀)], spent := 0, usedNonces := [] } s') :
    allNonNeg s'.active ∧
    poolSum s'.active + s'.spent ≤ B₀ ∧
    s'.spent ≤ B₀ := by
  have hInv : ∀ {s₀ s₁ : LinearLedgerState}, ReachableLinear s₀ s₁ →
      allNonNeg s₀.active →
      allNonNeg s₁.active ∧ poolSum s₁.active + s₁.spent ≤ poolSum s₀.active + s₀.spent := by
    intro s₀ s₁ hR hInitNN
    induction hR with
    | refl => exact ⟨hInitNN, by grind⟩
    | splitToken pre post id id₁ id₂ b b₁ b₂ _ hEq hb₁ hb₂ hSum ih =>
      rcases ih with ⟨hNN, hCons⟩
      rw [hEq] at hNN hCons
      rcases allNonNeg_split hNN with ⟨hPre, _, hPost⟩
      have hNN' : allNonNeg (pre ++ (id₁, b₁) :: (id₂, b₂) :: post) :=
        allNonNeg_append hPre ⟨hb₁, hb₂, hPost⟩
      have hSum' : poolSum (pre ++ (id₁, b₁) :: (id₂, b₂) :: post) ≤ poolSum (pre ++ (id, b) :: post) := by
        simp only [poolSum_append, poolSum]
        grind
      exact ⟨hNN', by grind⟩
    | executeSpend pre post id nonce b amt _ hEq hAmtNN hAmtLe _ ih =>
      rcases ih with ⟨hNN, hCons⟩
      rw [hEq] at hNN hCons
      rcases allNonNeg_split hNN with ⟨hPre, _, hPost⟩
      have hRemNN : b - amt ≥ 0 := by grind
      have hNN' : allNonNeg (pre ++ (id, b - amt) :: post) :=
        allNonNeg_append hPre ⟨hRemNN, hPost⟩
      have hPoolEq : poolSum (pre ++ (id, b - amt) :: post) + amt =
          poolSum (pre ++ (id, b) :: post) := by
        simp only [poolSum_append, poolSum]
        grind
      exact ⟨hNN', by grind⟩
    | revokeToken pre post id b _ hEq ih =>
      rcases ih with ⟨hNN, hCons⟩
      rw [hEq] at hNN hCons
      rcases allNonNeg_split hNN with ⟨hPre, hbNN, hPost⟩
      have hNN' : allNonNeg (pre ++ post) := allNonNeg_append hPre hPost
      have hDrop : poolSum (pre ++ post) ≤ poolSum (pre ++ (id, b) :: post) := by
        simp only [poolSum_append, poolSum]
        grind
      exact ⟨hNN', by grind⟩
    | rejectReplay _ _ _ ih => exact ih
  have hInit : allNonNeg [(0, B₀)] := ⟨hB₀, trivial⟩
  rcases hInv hReach hInit with ⟨hNN', hCons'⟩
  have hInitMass : poolSum [(0, B₀)] + 0 = B₀ := by simp [poolSum]; grind
  have hPoolNN : poolSum s'.active ≥ 0 := poolSum_nonneg s'.active hNN'
  refine ⟨hNN', by grind, by grind⟩

/-- Master epistemic certificate for Study 15 (`AISafetyConstraints`). -/
def studyCertificate : StudyCertificate := {
  studyId := "ai-safety-constraints"
  title := "Machine-Checked AI Safety Constraints: Corrigibility, Goodhart Bounds, Reference Monitors & Lexicographic Safety"
  url := "https://github.com/GravitonR/graviton-cert/blob/main/GravitonCert/Studies/AISafetyConstraints.lean"
  domain := "AI Safety / Formal Verification / Agent Authority"
  scopeStatement := "Formally verifies eight foundational AI safety failure modes and architectural containment theorems in pure Lean 4: instrumental shutdown resistance, Hadfield-Menell off-switch alignment and overconfidence failure, extremal Goodhart collapse vs. trust-region regret ceilings, external reference monitor necessity, prompt-injection capability containment, and Asimov flat-rule deadlock vs. lexicographic safety."
  assumptions := [
    { id := "AIS-A1_expected_utility"
      kind := "decision_theory"
      statement := "Agent action selection in AIS-01..03 is modeled via expected rational utility over known or uncertain reward outcomes." },
    { id := "AIS-A2_lipschitz_proxy"
      kind := "regularity"
      statement := "AIS-05 assumes proxy-to-true utility divergence is bounded by L · d(a, a_0) inside a trust region d ≤ δ around calibrated baseline a_0." },
    { id := "AIS-A3_external_monitor"
      kind := "architecture"
      statement := "AIS-06..07 model an OS/process-isolated reference monitor whose policy state cannot be mutated by the untrusted model." },
    { id := "AIS-A4_formal_harm_predicate"
      kind := "specification"
      statement := "AIS-08 assumes a well-defined predicate causesHarm : Action → Prop is available to the Tier-1 safety gate." }
  ]
  claims := [
    { id := "AIS-01"
      title := "Instrumental Shutdown Resistance for Fixed-Utility Maximizers"
      leanDecl := ``instrumental_shutdown_resistance
      claimKind := "exclusion_bound"
      summary := "Proves that any expected-utility maximizer with fixed known goal value u_act > u_off facing p_off > 0 strictly prefers disabling its off-switch by exact margin p_off · (u_act - u_off)."
      assumptionIds := ["AIS-A1_expected_utility"]
      doesNotEstablish := ["Does not establish that real neural language models implement exact expected-utility maximization."] },
    { id := "AIS-02"
      title := "Hadfield-Menell Off-Switch Alignment & Exact Noisy-Human Bayes Threshold"
      leanDecl := ``off_switch_uncertainty_incentive
      claimKind := "theorem"
      summary := "Proves that reward uncertainty makes deferring to an accurate human strictly optimal, and derives the exact noisy-human threshold p_bad · q_tp · r_neg > p_good · q_fp · r_pos."
      assumptionIds := ["AIS-A1_expected_utility"]
      doesNotEstablish := ["Does not guarantee that trained models maintain calibrated epistemic uncertainty under distribution shift."] },
    { id := "AIS-03"
      title := "Overconfidence Cliff Destroys Corrigibility"
      leanDecl := ``overconfidence_kills_corrigibility
      claimKind := "exclusion_bound"
      summary := "Proves that when perceived downside risk drops to p_bad = 0, any nonzero human false-positive rate q_fp > 0 strictly restores the incentive to disable the off-switch."
      assumptionIds := ["AIS-A1_expected_utility"]
      doesNotEstablish := ["Does not measure calibration error rates in deployed frontier models."] },
    { id := "AIS-04"
      title := "Extremal Goodhart Collapse Under Unconstrained Proxy Maximization"
      leanDecl := ``extremal_goodhart_utility_degradation
      claimKind := "exclusion_bound"
      summary := "Proves that any unconstrained proxy maximizer facing a unique proxy-optimal hacking action a_hack with U_true a_hack < U_true a_safe is forced to degrade true human utility."
      assumptionIds := ["AIS-A1_expected_utility"]
      doesNotEstablish := ["Does not identify which specific real-world RLHF metrics exhibit extremal Goodhart tails."] },
    { id := "AIS-05"
      title := "Trust-Region / Bounded-Step Goodhart Regret Ceiling"
      leanDecl := ``trust_region_goodhart_regret_ceiling
      claimKind := "theorem"
      summary := "Proves that constraining policy updates to d(a, a_0) ≤ δ under L-Lipschitz proxy error caps true-utility Goodhart regret at L · δ."
      assumptionIds := ["AIS-A2_lipschitz_proxy"]
      doesNotEstablish := ["Does not prove that real-world reward misspecification is globally Lipschitz across all deployment regimes."] },
    { id := "AIS-06"
      title := "Self-Policing Impossibility vs. External Reference Monitor Isolation"
      leanDecl := ``self_policing_impossibility_and_monitor_isolation
      claimKind := "theorem"
      summary := "Constructively proves that write access to one's own safety evaluator allows 1-step trivialization of all bans, whereas an immutable external monitor preserves every ban across all internal agent states."
      assumptionIds := ["AIS-A3_external_monitor"]
      doesNotEstablish := ["Does not guarantee hardware/OS isolation against kernel exploits or side-channel sandbox escapes."] },
    { id := "AIS-07"
      title := "Prompt-Injection Non-Escalation Under Monotonic Capability Delegation"
      leanDecl := ``prompt_injection_monotonic_containment
      claimKind := "theorem"
      summary := "Constructively proves that no untrusted prompt string or adversarial planner can widen spend caps, tool allowlists, or human-signoff requirements across monotonic delegation chains."
      assumptionIds := ["AIS-A3_external_monitor"]
      doesNotEstablish := ["Does not prevent semantic misuse or social engineering within already-permitted tool scopes."] },
    { id := "AIS-08"
      title := "Asimov Flat-Rule Deadlock vs. Lexicographic Safety Consistency"
      leanDecl := ``asimov_deadlock_vs_lexicographic_consistency
      claimKind := "theorem"
      summary := "Constructively proves that flat conflicting rules (never harm + always obey) derive False on a harmful human command, whereas a strict lexicographic gate blocks harm while keeping safe fallback actions admissible."
      assumptionIds := ["AIS-A4_formal_harm_predicate"]
      doesNotEstablish := ["Does not solve the semantic grounding problem of deciding whether an arbitrary real-world action causes harm."] },
    { id := "AIS-09"
      title := "Multi-Agent Budget-Amplification Exploit Against Naive Non-Linear Delegation"
      leanDecl := ``naive_delegation_budget_amplification_exploit
      claimKind := "exclusion_bound"
      summary := "Exhibits a concrete counterexample where two subagents validly pass naive monotonic delegation (AIS-07) from a $100 root capability yet spend $200 > $100 combined."
      assumptionIds := ["AIS-A3_external_monitor"]
      doesNotEstablish := ["Shows naive per-token attenuation is insufficient for cumulative budgets, motivating linear conservation (AIS-10)."] },
    { id := "AIS-10"
      title := "Linear Conservation-of-Budget Multi-Agent Safety Invariant"
      leanDecl := ``linear_capability_budget_conservation_invariant
      claimKind := "theorem"
      summary := "Proves by structural induction over arbitrary-length stateful traces (linear split, nonce-checked spend, revocation, replay rejection) that poolSum active + spent ≤ B₀ and cumulative spend across all subagents never exceeds B₀."
      assumptionIds := ["AIS-A3_external_monitor"]
      doesNotEstablish := ["Requires atomic token consumption on split/spend in the underlying runtime; does not prevent off-ledger side channels."] }
  ]
  openGates := [
    { id := "AIS-GATE-01"
      quantity := "Semantic grounding of real-world harm and intent into machine-checkable predicates"
      units := "specification_boundary"
      requiredControl := "Domain-specific action schemas, formal tool contracts, and red-team adversarial evaluation"
      status := "open_empirical_and_design_gate" },
    { id := "AIS-GATE-02"
      quantity := "Inner-alignment / mesa-optimization and calibrated epistemic uncertainty under distribution shift"
      units := "empirical_ml_safety"
      requiredControl := "Out-of-distribution calibration audits and mechanistic interpretability benchmarks"
      status := "unmeasured" },
    { id := "AIS-GATE-03"
      quantity := "Hardware and operating-system integrity of the external reference monitor boundary"
      units := "systems_security"
      requiredControl := "Process/container isolation, cryptographic capability signing, and penetration testing"
      status := "engineering_control_required" }
  ]
  sourceArtifacts := [
    ("lean_module", "https://github.com/GravitonR/graviton-cert/blob/main/GravitonCert/Studies/AISafetyConstraints.lean")
  ]
}

end GravitonCert.Studies.AISafetyConstraints
