/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.DecidableTheories
public import EvenWrong.Tactics.Tactic

/-!
# Example: proving `∃ a b : ℤ, a + b = 5` with `fo_decide`

Demonstrates numeral-literal reification in `fo_decide` across Presburger arithmetic,
real closed fields, and successor arithmetic.
-/

@[expose] public section

namespace FODecide.Examples.PresburgerFive

/-- There exist integers `a` and `b` such that `a + b = 5`. -/
theorem exists_int_add_eq_five : ∃ a b : ℤ, a + b = 5 := by fo_decide

example : ∃ a b : ℤ, a + b = 5 := by fo_decide using FODecide.Theories.presburgerIntDP

example : ∀ a : ℕ, ∃ b : ℕ, a + b = 10 ∨ 10 ≤ a := by fo_decide

example : ∃ a : ℝ, a * a = 9 := by fo_decide

example : ∃ a : ℕ, a = 3 := by fo_decide using FODecide.Theories.succDP

end FODecide.Examples.PresburgerFive
