/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!

# Fair coin from biased coin

[Von Neumann's fair coin flips from biased coin flips](https://en.wikipedia.org/wiki/Fair_coin#Fair_results_from_a_biased_coin)

This file lists some questions
about the optimality of the recursive extension of Von Neumann's procedure.

-/

@[expose] public section

namespace VonNeumannCoin

open scoped List ENNReal NNReal

/-! ## Procedures -/

/-- A deterministic procedure: given the flips seen so far (`true` = heads), either return the fair
bit it has decided on, or `none`, meaning "flip again". -/
def Strategy : Type := List Bool → Option Bool

/--
A strategy is only valid, if when it returns a value on some word,
it returns that value on all extensions of that word.
-/
def Strategy.valid (s : Strategy) : Prop :=
  ∀ w b, s w = some b → ∀ v, w <+: v → s v = some b

/-! ## Probabilities and costs -/

/-- The probability that a coin of bias `p` (probability `p` of `true`) produces exactly the word
`w`, i.e. `p ^ (#heads) * (1 - p) ^ (#tails)`. -/
noncomputable def weight (p : ℝ) (w : List Bool) : ℝ :=
  p ^ w.count true * (1 - p) ^ w.count false

/-- Reordering a word does not change its probability: only the head and tail counts matter. -/
theorem weight_of_perm {p : ℝ} {v w : List Bool} (h : v ~ w) : weight p v = weight p w := by
  simp only [weight, h.count_eq]

/-- The probability that `s` has answered `b` after exactly `n` flips of a coin of bias `p`. For a
valid strategy this is nondecreasing in `n`, since answers are never retracted. -/
noncomputable def outputProbAt (s : Strategy) (p : ℝ) (b : Bool) (n : ℕ) : ℝ :=
  ∑ x : Fin n → Bool, if s (List.ofFn x) = some b then weight p (List.ofFn x) else 0

/-- The probability that `s`, run against a coin of bias `p`, eventually answers `b`: the limit of
`outputProbAt` as the number of flips goes to infinity. -/
noncomputable def outputProb (s : Strategy) (p : ℝ) (b : Bool) : ℝ :=
  Filter.limUnder Filter.atTop (outputProbAt s p b)

/-- The probability that `s`, run against a coin of bias `p`, has answered within `n` flips. -/
noncomputable def haltWithinProb (s : Strategy) (p : ℝ) (n : ℕ) : ℝ :=
  ∑ x : Fin n → Bool, if (s (List.ofFn x)).isSome then weight p (List.ofFn x) else 0

/-- The probability that `s`, run against a coin of bias `p`, answers at all. -/
noncomputable def haltProb (s : Strategy) (p : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (haltWithinProb s p)

/-- The probability that `s`, run against a coin of bias `p`, answers on flip `n` exactly: the
distribution of the number of flips used. -/
noncomputable def haltAtProb (s : Strategy) (p : ℝ) : ℕ → ℝ
  | 0 => haltWithinProb s p 0
  | n + 1 => haltWithinProb s p (n + 1) - haltWithinProb s p n

/-- The expected value of `f` applied to the number of flips that `s` uses against a coin of bias
`p`, where `f` is a nonnegative cost function. This is `⊤` when the sum diverges. Only halting runs
are counted, which is harmless for fair procedures, since they halt almost surely. -/
noncomputable def expectedCost (s : Strategy) (p : ℝ) (f : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' n : ℕ, (f n : ℝ≥0∞) * ENNReal.ofReal (haltAtProb s p n)

/-- The expected number of flips that `s` uses against a coin of bias `p`. -/
noncomputable def expectedFlips (s : Strategy) (p : ℝ) : ℝ≥0∞ :=
  expectedCost s p (fun n => (n : ℝ≥0))

/-- A procedure is *fair* when, for **every** bias `p ∈ (0, 1)`, it halts almost surely and its
output is an unbiased bit. The bias is unknown, so fairness is required uniformly in `p`. -/
def Fair (s : Strategy) : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, outputProb s p true = 1 / 2 ∧ outputProb s p false = 1 / 2

/-- The binary entropy of `p`, in bits. -/
noncomputable def binEnt (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-! ## Von Neumann's procedure and its extensions -/

/-- Von Neumann's procedure: read the flips in pairs, halt on the first pair whose two flips
differ, and output the first flip of that pair. -/
def vonNeumann : List Bool → Option Bool
  | a :: b :: rest => if a == b then vonNeumann rest else some a
  | _ => none

/-- The literal "any multiple of 2" reading: read the flips in blocks of `2 * k`, halt on the first
block that is `k` copies of some `a` followed by `k` copies of `!a`, and output `a`. Fair for every
`k ≥ 1`, and equal to `vonNeumann` at `k = 1`. -/
def blockVonNeumann (k : ℕ) (w : List Bool) : Option Bool :=
  if h : 0 < k ∧ 2 * k ≤ w.length then
    if w.take (2 * k) = List.replicate k true ++ List.replicate k false then some true
    else if w.take (2 * k) = List.replicate k false ++ List.replicate k true then some false
    else blockVonNeumann k (w.drop (2 * k))
  else none
termination_by w.length
decreasing_by
  obtain ⟨hk, hw⟩ := h
  simp only [List.length_drop]
  omega

/-- The state of the extended procedure: `st[i]` is the value of the pending block of `2 ^ i`
flips, if one is currently held at level `i`. Levels hold at most one block each, so the state
after `n` flips has a block exactly at the set bits of `n`. -/
abbrev State : Type := List (Option Bool)

/-- One step of the extended procedure: either the new state, or the fair bit it halted with. -/
inductive Step where
  /-- The procedure is still running, in state `st`. -/
  | running (st : State) : Step
  /-- The procedure halted with the fair bit `b`. -/
  | halted (b : Bool) : Step
  deriving Repr

/-- Carry a block of value `b` into level `0` of the state, merging upwards like a binary counter.
Two blocks of the same size that agree merge into a block of twice the size; two that disagree are
the `HH…TT…` pattern, and the procedure halts with the value of the *earlier* block. -/
def carry (b : Bool) : State → Step
  | [] => Step.running [some b]
  | none :: st => Step.running (some b :: st)
  | some a :: st =>
    if a == b then
      match carry b st with
      | Step.running st' => Step.running (none :: st')
      | Step.halted c => Step.halted c
    else
      Step.halted a

/-- Feed a whole word to the extended procedure. -/
def run (w : List Bool) : Step :=
  w.foldl (fun step b =>
    match step with
    | Step.running st => carry b st
    | Step.halted c => Step.halted c) (Step.running [])

/-- The recursive (power-of-two) extension of von Neumann's procedure: a matched pair `HH` is one
flip of a derived coin, so run von Neumann's trick on the derived flips, and on *their* matched
pairs, and so on. Halts on `HT`, `TH`, `HHTT`, `TTHH`, `HHHHTTTT`, … -/
def extendedVonNeumann (w : List Bool) : Option Bool :=
  match run w with
  | Step.halted b => some b
  | Step.running _ => none

/-! ## Sanity checks -/

section Examples

/-- `vonNeumann` halts on `HT` with `H`. -/
example : vonNeumann [true, false] = some true := by decide

/-- `vonNeumann` does not halt on `HH`. -/
example : vonNeumann [true, true] = none := by decide

/-- `extendedVonNeumann` agrees with `vonNeumann` on the first pair. -/
example : extendedVonNeumann [false, true] = some false := by decide

/-- `extendedVonNeumann` halts on `HHTT`, outputting the first result. -/
example : extendedVonNeumann [true, true, false, false] = some true := by decide

/-- `extendedVonNeumann` does not halt on `HHHH`; it is holding one block of size `4`. -/
example : extendedVonNeumann [true, true, true, true] = none := by decide

/-- `extendedVonNeumann` halts on `HHHHTTTT`, where `vonNeumann` is still flipping. -/
example :
    extendedVonNeumann [true, true, true, true, false, false, false, false] = some true := by
  decide

end Examples

/-- Among all fair procedures, the power-of-two extension minimises the
expected number of flips, simultaneously for every bias. -/
theorem extendedVonNeumann_optimal (s : Strategy) (hv : s.valid) (hs : Fair s) (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    expectedFlips extendedVonNeumann p ≤ expectedFlips s p := by
  sorry

/-- The negation of `extendedVonNeumann_optimal`. -/
theorem exists_fair_expectedFlips_lt :
    ∃ s : Strategy, s.valid ∧ Fair s ∧ ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      expectedFlips s p < expectedFlips extendedVonNeumann p := by
  sorry

/--
Is there any fair procedure that gets optimal expected flips for *all* biases at once?
-/
theorem exists_uniformly_optimal :
    ∃ s : Strategy, s.valid ∧ Fair s ∧ ∀ t : Strategy, t.valid → Fair t →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, expectedFlips s p ≤ expectedFlips t p := by
  sorry

/-- Is there a finite set of strategies such that, for each bias,
there is an optimal procedure within the set? -/
theorem exists_finite_optimal_set :
    ∃ (S : Finset Strategy), ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∃ s ∈ S, s.valid ∧ Fair s ∧
      ∀ t : Strategy, t.valid → Fair t → expectedFlips s p ≤ expectedFlips t p := by
  sorry

/-- Is there a finite set of strategies such that, for any bias and any nondecreasing nonnegative
cost function on the number of flips, there is an optimal procedure for minimizing the expected cost
within the set? -/
theorem exists_finite_optimal_set_cost :
    ∃ (S : Finset Strategy), ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ f : ℕ → ℝ≥0, Monotone f →
      ∃ s ∈ S, s.valid ∧ Fair s ∧ ∀ t : Strategy, t.valid → Fair t →
        expectedCost s p f ≤ expectedCost t p f := by
  sorry

end VonNeumannCoin
