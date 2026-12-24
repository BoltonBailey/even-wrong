/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic

/-!
# What fraction of Turing machines halt?

Questions from the blog post
[What fraction of Turing Machines halt?](https://thequantummilkman.substack.com/p/what-fraction-of-turing-machines):
as the number of states of a Turing machine grows, what fraction of machines halt?

The answer depends on the model (see [this Math StackExchange
thread](https://math.stackexchange.com/questions/73187/density-of-halting-turing-machines) for
models where it is `0` or `1`). Throughout, the tape alphabet is binary, the tape is infinite in
both directions and initially all `0`, and machines have `n` non-halting states, with start state
`0`. The post considers four uniform measures:

* **Model A** (`MachineAIndex`): each (state, symbol) pair gives a next state *or halt*, together
  with a symbol to write and a direction to move, even when halting. There are
  `(4 (n + 1)) ^ (2 n)` machines.
* **Model B** (`MachineBIndex`): each (state, symbol) pair gives *either* halt *or* a next state, a
  symbol to write and a direction. There are `(4 n + 1) ^ (2 n)` machines.
* **Models A′ and B′**: the same, restricted to machines in which every state is reachable from the
  start state in the state digraph (as done by bbchallenge.org).

## Relation to cslib

Execution uses cslib's `Cslib.Turing.SingleTapeTM`. Its type of machines bundles the state type,
so it cannot itself carry the uniform measure; instead `MachineAIndex n` and `MachineBIndex n` are
plain finite types of transition tables, and `MachineAIndex.toTM` / `MachineBIndex.toTM` turn them
into `SingleTapeTM Unit`s with state type `Fin n`. The cslib tape alphabet is `Option Unit`, with
the blank `none` playing the role of `0` and `some ()` the role of `1`. cslib machines may also
write a blank or stay in place; the machines in the image of `toTM` always write and always move.

cslib transitions return a tape action even when halting, so cslib machines are natively Model A.
A Model B machine is run by choosing an arbitrary action (`MachineBIndex.toA`) for its halting
transitions, which does not affect halting.

Open-ended questions from the post that are not formalized here: finding more general
parametrizable families of models containing these four, and finding the asymptotic *rate* of
convergence if a limit is `0` or `1`.
-/

@[expose] public section

/-! ## Halting and the state digraph for cslib machines -/

namespace Cslib.Turing.SingleTapeTM

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- `tm` halts when started on the input `l`. -/
def HaltsOn (tm : SingleTapeTM Symbol) (l : List Symbol) : Prop :=
  ∃ c : tm.Cfg, Relation.ReflTransGen tm.TransitionRelation (tm.initCfg l) c ∧ c.state = none

/-- The state digraph of `tm`: an edge `p → q` when some transition out of `p` goes to `q`. -/
def Edge (tm : SingleTapeTM Symbol) (p q : tm.State) : Prop :=
  ∃ a, (tm.tr p a).2 = some q

/-- Every state of `tm` is reachable from the start state in the state digraph. -/
def AllReachable (tm : SingleTapeTM Symbol) : Prop :=
  ∀ q, Relation.ReflTransGen tm.Edge tm.q₀ q

/-- `tm` has a strongly connected set of at least `m` states. -/
def HasSCCOfSize (tm : SingleTapeTM Symbol) (m : ℕ) : Prop :=
  ∃ S : Finset tm.State, m ≤ S.card ∧ ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen tm.Edge p q

end Cslib.Turing.SingleTapeTM

namespace HaltingDensity

open Filter Topology Cslib.Turing

/-! ## Indexing the machines -/

/-- Index type for Model A machines with `n` non-halting states: each (state, read symbol) pair maps
to a next state (`none` meaning halt), a symbol to write, and a direction (`true` = right), even
when halting. -/
abbrev MachineAIndex (n : ℕ) : Type := Fin n × Bool → Option (Fin n) × Bool × Bool

/-- Index type for Model B machines with `n` non-halting states: each (state, read symbol) pair maps
to `none` (halt) or to `some (next state, symbol to write, move right?)`. -/
abbrev MachineBIndex (n : ℕ) : Type := Fin n × Bool → Option (Fin n × Bool × Bool)

/-- Sanity check on the counting in the post: there are `(4 (n + 1)) ^ (2 n)` Model A machines. -/
theorem card_machineAIndex (n : ℕ) : Nat.card (MachineAIndex n) = (4 * (n + 1)) ^ (2 * n) := by
  rw [Nat.card_eq_fintype_card]; simp; ring

/-- Sanity check on the counting in the post: there are `(4 n + 1) ^ (2 n)` Model B machines. -/
theorem card_machineBIndex (n : ℕ) : Nat.card (MachineBIndex n) = (4 * n + 1) ^ (2 * n) := by
  rw [Nat.card_eq_fintype_card]; simp; ring

/-- A binary symbol as a cslib tape cell: `false` is the blank. -/
def cell (b : Bool) : Option Unit :=
  if b then some () else none

/-- The cslib machine described by a Model A index, with start state `0`. -/
def MachineAIndex.toTM {n : ℕ} [NeZero n] (M : MachineAIndex n) : SingleTapeTM Unit where
  State := Fin n
  q₀ := 0
  tr q a :=
    let (q', w, d) := M (q, a.isSome)
    (⟨cell w, some (if d then .right else .left)⟩, q')

/-- View a Model B index as a Model A index, choosing to write `0` and move left on halting
transitions. -/
def MachineBIndex.toA {n : ℕ} (M : MachineBIndex n) : MachineAIndex n := fun x =>
  match M x with
  | some (q, w, d) => (some q, w, d)
  | none => (none, false, false)

/-- The cslib machine described by a Model B index, with start state `0`. -/
def MachineBIndex.toTM {n : ℕ} [NeZero n] (M : MachineBIndex n) : SingleTapeTM Unit :=
  M.toA.toTM

/-! ## Halting and reachability

A machine with no non-halting states starts in the halting state, so it halts, and (vacuously)
all of its states are reachable. -/

/-- A Model A machine halts on the blank tape. -/
def MachineAIndex.Halts : {n : ℕ} → MachineAIndex n → Prop
  | 0, _ => True
  | _ + 1, M => M.toTM.HaltsOn []

/-- A Model B machine halts on the blank tape. -/
def MachineBIndex.Halts : {n : ℕ} → MachineBIndex n → Prop
  | 0, _ => True
  | _ + 1, M => M.toTM.HaltsOn []

/-- Every state of a Model A machine is reachable from the start state. -/
def MachineAIndex.AllReachable : {n : ℕ} → MachineAIndex n → Prop
  | 0, _ => True
  | _ + 1, M => M.toTM.AllReachable

/-- Every state of a Model B machine is reachable from the start state. -/
def MachineBIndex.AllReachable : {n : ℕ} → MachineBIndex n → Prop
  | 0, _ => True
  | _ + 1, M => M.toTM.AllReachable

/-! ## Densities -/

/-- The fraction of elements of a finite type `α` satisfying `P`. -/
noncomputable def frac (α : Type) (P : α → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Nat.card α

/-- The fraction of elements of `α` satisfying `Q` among those satisfying `P`. -/
noncomputable def condFrac (α : Type) (P Q : α → Prop) : ℝ :=
  (Nat.card {x // P x ∧ Q x} : ℝ) / Nat.card {x // P x}

/-- Model A: the fraction of `n`-state machines that halt. -/
noncomputable def haltFracA (n : ℕ) : ℝ :=
  frac (MachineAIndex n) MachineAIndex.Halts

/-- Model B: the fraction of `n`-state machines that halt. -/
noncomputable def haltFracB (n : ℕ) : ℝ :=
  frac (MachineBIndex n) MachineBIndex.Halts

/-- Model A′: the fraction of halting machines among `n`-state Model A machines whose states are
all reachable. -/
noncomputable def haltFracA' (n : ℕ) : ℝ :=
  condFrac (MachineAIndex n) MachineAIndex.AllReachable MachineAIndex.Halts

/-- Model B′: the fraction of halting machines among `n`-state Model B machines whose states are
all reachable. -/
noncomputable def haltFracB' (n : ℕ) : ℝ :=
  condFrac (MachineBIndex n) MachineBIndex.AllReachable MachineBIndex.Halts

/-- Sanity check: running a Model B machine through `toA` does not change whether it halts. -/
theorem MachineBIndex.halts_toA {n : ℕ} (M : MachineBIndex n) : M.toA.Halts ↔ M.Halts := by
  cases n <;> rfl

/-- Sanity check: the one-state Model B machine that always halts does halt. -/
example : MachineBIndex.Halts (n := 1) fun _ => none :=
  ⟨_, .single rfl, rfl⟩

/-- Sanity check: the one-state Model B machine that loops forever (moving right and writing `0`)
does not halt. -/
example : ¬ MachineBIndex.Halts (n := 1) fun _ => some (0, false, true) := by
  set tm : SingleTapeTM Unit := MachineBIndex.toTM (n := 1) fun _ => some (0, false, true)
  rintro ⟨c, h, hc⟩
  suffices key : ∀ d : tm.Cfg,
      Relation.ReflTransGen tm.TransitionRelation (tm.initCfg []) d → d.state.isSome by
    simpa [hc] using key c h
  intro d hd
  induction hd with
  | refl => rfl
  | @tail b d _ hs ih =>
    obtain ⟨_ | q, t⟩ := b
    · simp at ih
    · simp only [tm, SingleTapeTM.TransitionRelation, SingleTapeTM.step, MachineBIndex.toTM,
        MachineAIndex.toTM, MachineBIndex.toA] at hs
      rw [← Option.some.inj hs]
      rfl

/-! ## Does the limit exist? -/

/-- Does the halting fraction converge in Model A? -/
theorem exists_tendsto_haltFracA : ∃ L, Tendsto haltFracA atTop (𝓝 L) := by
  sorry

/-- Does the halting fraction converge in Model B? -/
theorem exists_tendsto_haltFracB : ∃ L, Tendsto haltFracB atTop (𝓝 L) := by
  sorry

/-- Does the halting fraction converge in Model A′? -/
theorem exists_tendsto_haltFracA' : ∃ L, Tendsto haltFracA' atTop (𝓝 L) := by
  sorry

/-- Does the halting fraction converge in Model B′? -/
theorem exists_tendsto_haltFracB' : ∃ L, Tendsto haltFracB' atTop (𝓝 L) := by
  sorry

/-! ## Relations between the models -/

/-- Model B halts less often than Model A. The post's heuristic: forgetting the action of halting
transitions maps Model A onto Model B, preserving halting, and its fibres are larger over machines
with more halting transitions, which should correlate with halting. -/
theorem haltFracB_le_haltFracA (n : ℕ) : haltFracB n ≤ haltFracA n := by
  sorry

/-- Restricting to machines with all states reachable does not change the asymptotics in Model A.
The post's heuristic: the start state quickly reaches a giant strongly connected component, which
governs the behaviour. -/
theorem tendsto_haltFracA'_sub_haltFracA :
    Tendsto (fun n => haltFracA' n - haltFracA n) atTop (𝓝 0) := by
  sorry

/-- Restricting to machines with all states reachable does not change the asymptotics in
Model B. -/
theorem tendsto_haltFracB'_sub_haltFracB :
    Tendsto (fun n => haltFracB' n - haltFracB n) atTop (𝓝 0) := by
  sorry

/-! ## Lower bounds on non-halting -/

/-- The [Hamkins–Miasnikov](https://arxiv.org/abs/math/0504351) argument: with probability tending
to `1 / e ^ 2`, no transition of a Model A machine goes to the halting state, so at least that
fraction of machines does not halt. -/
theorem limsup_haltFracA_le : limsup haltFracA atTop ≤ 1 - Real.exp (-2) := by
  sorry

/-- The Hamkins–Miasnikov argument adapted to Model B gives a non-halting fraction of at least
`1 / √e`. -/
theorem limsup_haltFracB_le : limsup haltFracB atTop ≤ 1 - Real.exp (-1 / 2) := by
  sorry

/-- The `n`-th generation size distribution of a Galton–Watson process with `Poisson(k)`
offspring, started from one individual. In the post, the individuals are states and the
"offspring" of a state are the states with a transition into it. -/
noncomputable def poissonGW (k : NNReal) : ℕ → MeasureTheory.Measure ℕ
  | 0 => MeasureTheory.Measure.dirac 1
  | m + 1 => (poissonGW k m).bind fun z => ProbabilityTheory.poissonMeasure (k * z)

/-- The probability that the `Poisson(k)` Galton–Watson tree is finite (dies out). -/
noncomputable def extinctionProb (k : NNReal) : ℝ :=
  ⨆ m, (poissonGW k m {0}).toReal

/-- **Question** from the post: is there a closed form for the probability that a `Poisson(k)`
Galton–Watson tree is finite? The classical answer is the least solution in `[0, 1]` of
`q = exp (k (q - 1))` (equivalently `q = -W(-k e^{-k}) / k` with `W` the Lambert W function). -/
theorem extinctionProb_isLeast (k : NNReal) :
    IsLeast {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ q = Real.exp (k * (q - 1))} (extinctionProb k) := by
  sorry

/-- Backtracking further: the halting state is unreachable from the start state whenever its tree
of incoming transitions is finite. Each state has about `Poisson(2)` incoming transitions in
Model A, which improves the `1 / e ^ 2 ≈ 13.5%` non-halting lower bound to about `20%`. -/
theorem limsup_haltFracA_le_extinction :
    limsup haltFracA atTop ≤ 1 - extinctionProb 2 := by
  sorry

/-- A statistical estimate from the post (ruling out halting trajectories whose written and read
symbols conflict) suggests that at least `0.26` of Model A machines do not halt. This is a
numerical guess, not a proven bound. -/
theorem limsup_haltFracA_le_estimate : limsup haltFracA atTop ≤ 0.74 := by
  sorry

/-- A statistical estimate from the post suggests that at least `0.71` of Model B machines do not
halt. This is a numerical guess, not a proven bound. -/
theorem limsup_haltFracB_le_estimate : limsup haltFracB atTop ≤ 0.29 := by
  sorry

/-! ## The giant strongly connected component -/

/-- **Question** from the post: does the state digraph of a random Model A machine have a strongly
connected component containing a constant fraction of the states, with probability tending to
`1`? -/
theorem exists_giant_scc :
    ∃ c > (0 : ℝ), Tendsto
      (fun n => frac (MachineAIndex (n + 1)) fun M => M.toTM.HasSCCOfSize ⌈c * (n + 1)⌉₊)
      atTop (𝓝 1) := by
  sorry

/-! ## Lower bounds on halting -/

/-- A birthday-paradox argument: treating the halting state as an ordinary state, the run visits
about `√n` distinct uniformly random states before repeating one, so a Model A machine halts with
probability at least on the order of `1 / √n`. -/
theorem exists_haltFracA_ge_inv_sqrt :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → c / Real.sqrt n ≤ haltFracA n := by
  sorry

/-- Can we do better than the birthday bound? The post sketches a heuristic in which, after each
repeated state, the run escapes into about `√n` fresh states. Is the halting fraction in Model A
bounded away from `0`? -/
theorem liminf_haltFracA_pos : 0 < liminf haltFracA atTop := by
  sorry

end HaltingDensity
