/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!

# Reaching a stable marriage by repeatedly switching unstable pairs

Start from a random assignment of marriages and, while an unstable (blocking) pair exists, choose
one and let them switch. Does this terminate, and how quickly?

The answer depends on what happens to the two abandoned partners, so both models appear here:

* **Interchange**: the abandoned partners marry each other, so everyone stays married. This is
  Knuth's procedure, and the most literal reading of "switching". The dynamics can cycle
  (`exists_infiniteRun`), and worse, it can get permanently stuck: on some instances no sequence of
  switches reaches a stable matching (`not_trapFree_trapPrefs`, a phenomenon due to Tamura). So a
  uniformly random choice of pair need not terminate almost surely, and the worst-case expected time
  is infinite for `n ≥ 4`.
* **Singles**: the abandoned partners become single. Here termination is almost sure (Roth and
  Vande Vate), but the expected time can be exponential (Ackermann et al.).

## References

* D. E. Knuth, *Mariages stables*, 1976.
* A. E. Roth and J. H. Vande Vate, *Random paths to stability in two-sided matching*,
  Econometrica 58, 1990.
* A. Tamura, *Transformation from arbitrary matchings to stable matchings*, JCTA 62, 1993.
* H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin and B. Vöcking,
  *Uncoordinated two-sided matching markets*, SIAM J. Comput. 40, 2011.

-/

@[expose] public section

namespace StableMarriage

open Equiv Filter Topology
open scoped ENNReal NNReal

/-! ## Preferences -/

/-- Complete strict preferences for `n` men and `n` women: `P.man m w` is the rank that man `m`
gives woman `w`, and `P.woman w m` the rank that woman `w` gives man `m`. Lower ranks are better. -/
structure Prefs (n : ℕ) where
  /-- The rank that each man gives each woman. -/
  man : Fin n → Perm (Fin n)
  /-- The rank that each woman gives each man. -/
  woman : Fin n → Perm (Fin n)
  deriving Fintype

/-! ## Random dynamics, in either model -/

section Chain

variable {α ι : Type*} (pairs : α → Finset ι) (next : α → ι → α)

/-- The probability of having stopped within `k` steps from `a`, when each step picks an element of
`pairs a` uniformly at random and moves to `next a i`, stopping when `pairs a` is empty. -/
noncomputable def stopWithin : ℕ → α → ℝ≥0∞
  | 0, a => if (pairs a).card = 0 then 1 else 0
  | k + 1, a =>
    if (pairs a).card = 0 then 1
    else (∑ i ∈ pairs a, stopWithin k (next a i)) / (pairs a).card

/-- The probability of ever stopping from `a`. -/
noncomputable def haltProb (a : α) : ℝ≥0∞ :=
  ⨆ k, stopWithin pairs next k a

/-- The expected number of steps before stopping from `a`, via `𝔼[T] = ∑ₖ ℙ(T > k)`. This is `⊤`
whenever the probability of stopping is less than `1`. -/
noncomputable def expectedSteps (a : α) : ℝ≥0∞ :=
  ∑' k, (1 - stopWithin pairs next k a)

end Chain

/-! ## The interchange model

A matching is a permutation, sending each man to his wife. -/

section Interchange

variable {n : ℕ}

/-- Man `m` and woman `w` each prefer the other to their spouse under `M`. -/
def Blocks (P : Prefs n) (M : Perm (Fin n)) (m w : Fin n) : Prop :=
  P.man m w < P.man m (M m) ∧ P.woman w m < P.woman w (M.symm w)

instance (P : Prefs n) (M : Perm (Fin n)) (m w : Fin n) : Decidable (Blocks P M m w) := by
  unfold Blocks
  infer_instance

/-- The blocking pairs of `M`. -/
def blockingPairs (P : Prefs n) (M : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => Blocks P M p.1 p.2

/-- A matching is stable when it has no blocking pair. -/
def IsStable (P : Prefs n) (M : Perm (Fin n)) : Prop :=
  ∀ m w, ¬Blocks P M m w

/-- Marry `m` to `w`, and marry their abandoned spouses to each other. -/
def interchange (M : Perm (Fin n)) (m w : Fin n) : Perm (Fin n) :=
  (swap m (M.symm w)).trans M

/-- `N` results from `M` by switching one blocking pair. -/
def Step (P : Prefs n) (M N : Perm (Fin n)) : Prop :=
  ∃ m w, Blocks P M m w ∧ N = interchange M m w

/-- `N` results from `M` by switching a sequence of blocking pairs. -/
def Reaches (P : Prefs n) : Perm (Fin n) → Perm (Fin n) → Prop :=
  Relation.ReflTransGen (Step P)

/-- Some sequence of switches goes on forever. -/
def HasInfiniteRun (P : Prefs n) : Prop :=
  ∃ run : ℕ → Perm (Fin n), ∀ k, Step P (run k) (run (k + 1))

/-- From every matching, some sequence of switches reaches a stable matching. -/
def TrapFree (P : Prefs n) : Prop :=
  ∀ M, ∃ N, Reaches P M N ∧ IsStable P N

/-- The probability that switching uniformly random blocking pairs from `M` terminates. -/
noncomputable def interchangeHaltProb (P : Prefs n) (M : Perm (Fin n)) : ℝ≥0∞ :=
  haltProb (blockingPairs P) (fun M p => interchange M p.1 p.2) M

/-- The expected number of switches from `M`, when choosing blocking pairs uniformly at random. -/
noncomputable def interchangeSteps (P : Prefs n) (M : Perm (Fin n)) : ℝ≥0∞ :=
  expectedSteps (blockingPairs P) (fun M p => interchange M p.1 p.2) M

/-- `interchangeHaltProb` when the initial marriages are also uniformly random. -/
noncomputable def uniformHaltProb (P : Prefs n) : ℝ≥0∞ :=
  (∑ M, interchangeHaltProb P M) / Fintype.card (Perm (Fin n))

/-- The expected number of switches, for the worst preferences and initial marriages. -/
noncomputable def worstSteps (n : ℕ) : ℝ≥0∞ :=
  ⨆ (P : Prefs n) (M : Perm (Fin n)), interchangeSteps P M

/-- `worstSteps`, restricted to preferences where the dynamics cannot get stuck. -/
noncomputable def worstTrapFreeSteps (n : ℕ) : ℝ≥0∞ :=
  ⨆ (P : Prefs n) (_ : TrapFree P) (M : Perm (Fin n)), interchangeSteps P M

open Classical in
/-- The proportion of preference profiles on which the dynamics can get stuck. -/
noncomputable def trapFraction (n : ℕ) : ℝ :=
  ((Finset.univ.filter fun P : Prefs n => ¬TrapFree P).card : ℝ) / Fintype.card (Prefs n)

end Interchange

/-! ## Interchange: is termination guaranteed? -/

/-- A profile on which the interchange dynamics can cycle. -/
def cyclePrefs : Prefs 3 where
  man := ![1, 1, ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩]
  woman := ![⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, 1]

/-- The cycle of matchings on `cyclePrefs`. -/
def cycleRun : Fin 4 → Perm (Fin 3) :=
  ![1, ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩,
    ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩,
    ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩]

/-- **Termination is not guaranteed**: with three couples, switching can go on forever. -/
theorem exists_infiniteRun : HasInfiniteRun cyclePrefs := by
  have h : ∀ i : Fin 4, Step cyclePrefs (cycleRun i) (cycleRun (i + 1)) := by
    intro i
    fin_cases i
    · exact ⟨2, 0, by decide +kernel, by decide +kernel⟩
    · exact ⟨2, 1, by decide +kernel, by decide +kernel⟩
    · exact ⟨0, 1, by decide +kernel, by decide +kernel⟩
    · exact ⟨0, 0, by decide +kernel, by decide +kernel⟩
  refine ⟨fun k => cycleRun (Fin.ofNat 4 k), fun k => ?_⟩
  have hk : Fin.ofNat 4 (k + 1) = Fin.ofNat 4 k + 1 := by
    ext
    simp [Fin.ofNat, Fin.val_add]
  simpa only [hk] using h (Fin.ofNat 4 k)

/-- Three couples are needed for a cycle. -/
theorem not_hasInfiniteRun {n : ℕ} (hn : n ≤ 2) (P : Prefs n) : ¬HasInfiniteRun P := by
  sorry

/-! ## Interchange: does it terminate with high probability? -/

/-- A profile with four couples on which the interchange dynamics can get stuck. -/
def trapPrefs : Prefs 4 where
  man := ![⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
    ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
    ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
    ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩]
  woman := ![⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩, 1,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩]

/-- The sixteen of the twenty-four matchings for `trapPrefs` that cannot reach a stable matching:
all those whose wives are not listed here. -/
def IsTrapped (M : Perm (Fin 4)) : Prop :=
  [M 0, M 1, M 2, M 3] ∉ ([[0, 2, 1, 3], [0, 2, 3, 1], [1, 3, 0, 2], [1, 3, 2, 0],
    [2, 0, 1, 3], [2, 0, 3, 1], [3, 1, 0, 2], [3, 1, 2, 0]] : List (List (Fin 4)))

instance (M : Perm (Fin 4)) : Decidable (IsTrapped M) := by
  unfold IsTrapped
  infer_instance

/-- **The dynamics can get stuck**: on `trapPrefs`, no sequence of switches from the identity
matching reaches a stable matching, so `trapPrefs` is not trap-free. -/
theorem not_trapFree_trapPrefs : ¬TrapFree trapPrefs := by
  have hclosed : ∀ M, IsTrapped M → ∀ m w, Blocks trapPrefs M m w →
      IsTrapped (interchange M m w) := by
    decide +kernel
  have hunstable : ∀ M, IsTrapped M → ∃ m w, Blocks trapPrefs M m w := by
    decide +kernel
  have hreach : ∀ {M N}, Reaches trapPrefs M N → IsTrapped M → IsTrapped N := by
    intro M N h hM
    induction h with
    | refl => exact hM
    | tail _ hstep ih =>
      obtain ⟨m, w, hb, rfl⟩ := hstep
      exact hclosed _ ih m w hb
  intro h
  obtain ⟨N, hN, hs⟩ := h 1
  obtain ⟨m, w, hb⟩ := hunstable N (hreach hN (by decide +kernel))
  exact hs m w hb

/-- For up to three couples the dynamics cannot get stuck. -/
theorem trapFree_of_le_three {n : ℕ} (hn : n ≤ 3) (P : Prefs n) : TrapFree P := by
  sorry

/-- With four or more couples, the dynamics can get stuck: add couples who rank each other first
and are ranked last by everyone else to `trapPrefs`. -/
theorem exists_not_trapFree {n : ℕ} (hn : 4 ≤ n) : ∃ P : Prefs n, ¬TrapFree P := by
  sorry

/-- Random switching terminates almost surely exactly when the matching can reach stability. -/
theorem interchangeHaltProb_eq_one_iff {n : ℕ} (P : Prefs n) :
    (∀ M, interchangeHaltProb P M = 1) ↔ TrapFree P := by
  sorry

/-- **Termination does not hold with high probability**: even with uniformly random initial
marriages, the switching dynamics on `trapPrefs` terminates with probability only `1 / 3`. -/
theorem uniformHaltProb_trapPrefs : uniformHaltProb trapPrefs = 1 / 3 := by
  sorry

/-- **Question.** Traps are rare for uniformly random preferences: is their proportion vanishing?
Random sampling suggests a proportion of order `10⁻⁶` for `n = 4, 5, 6`, not visibly decreasing. -/
theorem tendsto_trapFraction : Tendsto trapFraction atTop (𝓝 0) := by
  sorry

/-- **Question.** The negation of `tendsto_trapFraction`. -/
theorem not_tendsto_trapFraction : ¬Tendsto trapFraction atTop (𝓝 0) := by
  sorry

/-! ## Interchange: how long does it take? -/

/-- With two couples, at most one switch is ever needed. -/
theorem worstSteps_two : worstSteps 2 = 1 := by
  sorry

/-- With three couples, the worst-case expected number of switches is `7 / 2`. -/
theorem worstSteps_three : worstSteps 3 = 7 / 2 := by
  sorry

/-- Once traps exist, the worst-case expected time is infinite, so the worst-case question is only
meaningful on trap-free preferences. -/
theorem worstSteps_eq_top {n : ℕ} (hn : 4 ≤ n) : worstSteps n = ⊤ := by
  sorry

/-- **Question.** On trap-free preferences, is the worst-case expected time polynomial? -/
theorem worstTrapFreeSteps_le_pow : ∃ C : ℕ, ∀ n, worstTrapFreeSteps n ≤ (n + 1 : ℝ≥0∞) ^ C := by
  sorry

/-- **Question.** On trap-free preferences, is the worst-case expected time exponential? -/
theorem pow_le_worstTrapFreeSteps :
    ∃ c : ℝ≥0, 1 < c ∧ ∀ᶠ n in atTop, (c : ℝ≥0∞) ^ n ≤ worstTrapFreeSteps n := by
  sorry

/-! ## The singles model -/

section Singles

variable {n : ℕ}

/-- A matching that may leave people single: `M.partner m` is the wife of man `m`, if any. -/
structure PartialMatching (n : ℕ) where
  /-- The wife of each man, if any. -/
  partner : Fin n → Option (Fin n)
  /-- A woman has at most one husband. -/
  inj : ∀ a b w, partner a = some w → partner b = some w → a = b

/-- The matching with everyone single. -/
def PartialMatching.empty : PartialMatching n where
  partner _ := none
  inj := by simp

/-- Man `m` and woman `w` each prefer the other to their current situation, where any partner is
preferred to being single. -/
def SinglesBlocks (P : Prefs n) (M : PartialMatching n) (m w : Fin n) : Prop :=
  (∀ v, M.partner m = some v → P.man m w < P.man m v) ∧
    ∀ x, M.partner x = some w → P.woman w m < P.woman w x

instance (P : Prefs n) (M : PartialMatching n) (m w : Fin n) :
    Decidable (SinglesBlocks P M m w) := by
  unfold SinglesBlocks
  infer_instance

/-- The blocking pairs of `M` in the singles model. -/
def singlesBlockingPairs (P : Prefs n) (M : PartialMatching n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => SinglesBlocks P M p.1 p.2

/-- A matching with no blocking pair in the singles model. -/
def SinglesStable (P : Prefs n) (M : PartialMatching n) : Prop :=
  ∀ m w, ¬SinglesBlocks P M m w

/-- Marry `m` to `w`, leaving their previous partners single. -/
def marry (M : PartialMatching n) (m w : Fin n) : PartialMatching n where
  partner x := if x = m then some w else if M.partner x = some w then none else M.partner x
  inj a b v ha hb := by
    have := M.inj a b v
    grind

/-- `N` results from `M` by switching one blocking pair, in the singles model. -/
def SinglesStep (P : Prefs n) (M N : PartialMatching n) : Prop :=
  ∃ m w, SinglesBlocks P M m w ∧ N = marry M m w

/-- The probability that random switching from `M` terminates, in the singles model. -/
noncomputable def singlesHaltProb (P : Prefs n) (M : PartialMatching n) : ℝ≥0∞ :=
  haltProb (singlesBlockingPairs P) (fun M p => marry M p.1 p.2) M

/-- The expected number of switches from `M`, in the singles model. -/
noncomputable def singlesSteps (P : Prefs n) (M : PartialMatching n) : ℝ≥0∞ :=
  expectedSteps (singlesBlockingPairs P) (fun M p => marry M p.1 p.2) M

/-- The expected number of switches for the worst preferences and initial matching. -/
noncomputable def worstSinglesSteps (n : ℕ) : ℝ≥0∞ :=
  ⨆ (P : Prefs n) (M : PartialMatching n), singlesSteps P M

/-- The expected number of switches starting from everyone single, for uniformly random
preferences. -/
noncomputable def averageSinglesSteps (n : ℕ) : ℝ≥0∞ :=
  (∑ P : Prefs n, singlesSteps P PartialMatching.empty) / Fintype.card (Prefs n)

end Singles

/-! ## Singles: termination and time -/

/-- Roth and Vande Vate: from every matching, some sequence of switches reaches stability. -/
theorem exists_singlesReaches_stable {n : ℕ} (P : Prefs n) (M : PartialMatching n) :
    ∃ N, Relation.ReflTransGen (SinglesStep P) M N ∧ SinglesStable P N := by
  sorry

/-- Roth and Vande Vate: random switching terminates almost surely. -/
theorem singlesHaltProb_eq_one {n : ℕ} (P : Prefs n) (M : PartialMatching n) :
    singlesHaltProb P M = 1 := by
  sorry

/-- Ackermann et al.: the worst-case expected time is at least exponential in `n`. -/
theorem pow_le_worstSinglesSteps :
    ∃ c : ℝ≥0, 1 < c ∧ ∀ᶠ n in atTop, (c : ℝ≥0∞) ^ n ≤ worstSinglesSteps n := by
  sorry

/-- The worst-case expected time is at most exponential in a polynomial in `n`, since a
polynomial-length path to stability exists from every matching. -/
theorem worstSinglesSteps_le : ∃ C : ℕ, ∀ n, worstSinglesSteps n ≤ 2 ^ (n + 1) ^ C := by
  sorry

/-- **Question.** Is the worst-case expected time singly exponential in `n`, matching
`pow_le_worstSinglesSteps`? -/
theorem worstSinglesSteps_le_exp : ∃ C : ℕ, ∀ n, worstSinglesSteps n ≤ 2 ^ (C * (n + 1)) := by
  sorry

/-- **Question.** Is the expected time polynomial for uniformly random preferences? -/
theorem averageSinglesSteps_le_pow :
    ∃ C : ℕ, ∀ n, averageSinglesSteps n ≤ (n + 1 : ℝ≥0∞) ^ C := by
  sorry

/-- **Question.** The negation of `averageSinglesSteps_le_pow`. -/
theorem not_averageSinglesSteps_le_pow :
    ¬∃ C : ℕ, ∀ n, averageSinglesSteps n ≤ (n + 1 : ℝ≥0∞) ^ C := by
  sorry

end StableMarriage
