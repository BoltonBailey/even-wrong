/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.DecidableTheories
public import EvenWrong.Tactics.Tactic

/-!
# Tests of the decision procedures of `NotWrong.Tactics.DecidableTheories`

Each filled procedure is run by `fo_decide` on a few goals of its theory.
-/

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Pure equality -/

example : ∃ a b : ℕ, a ≠ b := by fo_decide using pureEqualityDP

example : ∀ a b : ℕ, ∃ c : ℕ, c ≠ a ∧ c ≠ b := by fo_decide using pureEqualityDP

example : ¬∃ a : ℕ, ∀ b : ℕ, a = b := by fo_decide using pureEqualityDP

example : ∀ a b c : ℕ, a = b → b = c → a = c := by fo_decide using pureEqualityDP

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

end FODecide.Examples.Theories

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Dense linear orders -/

example : ∀ a b : ℚ, a ≤ b ∨ b ≤ a := by fo_decide using dloDP

example : ∀ a b : ℚ, ¬ b ≤ a → ∃ c : ℚ, ¬ c ≤ a ∧ ¬ b ≤ c := by fo_decide using dloDP

example : ¬∃ a : ℚ, ∀ b : ℚ, a ≤ b := by fo_decide

example : ∀ a b c : ℚ, a ≤ b → b ≤ c → a ≤ c := by fo_decide

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

end FODecide.Examples.Theories

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories FODecide.RandomGraph

/-! ### The random graph (the BIT graph on `ℕ`) -/

attribute [local instance] bitStructure

@[fo_interp] theorem relMap_adj_bit (a b : ℕ) :
    Structure.RelMap (L := Language.graph) Language.adj ![a, b] ↔ bitGraph.Adj a b := Iff.rfl

example : ∀ a b : ℕ, a ≠ b → ∃ c : ℕ, bitGraph.Adj c a ∧ ¬bitGraph.Adj c b := by
  fo_decide using RandomGraph.dp

example : ¬∀ a b : ℕ, bitGraph.Adj a b := by fo_decide using RandomGraph.dp

example : ∀ a b : ℕ, bitGraph.Adj a b → bitGraph.Adj b a := by fo_decide using RandomGraph.dp

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

end FODecide.Examples.Theories

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Discrete orders -/

example : ∃ a : ℕ, ∀ b : ℕ, a ≤ b := by fo_decide using natOrderDP

example : ¬∃ a : ℤ, ∀ b : ℤ, a ≤ b := by fo_decide using intOrderDP

-- every element has an immediate successor
example : ∀ a : ℤ, ∃ b : ℤ, ¬b ≤ a ∧ ∀ c : ℤ, ¬c ≤ a → b ≤ c := by fo_decide using intOrderDP

-- not dense
example : ¬∀ a b : ℕ, ¬b ≤ a → ∃ c : ℕ, ¬c ≤ a ∧ ¬b ≤ c := by fo_decide

-- every nonzero element of `ℕ` has an immediate predecessor
example : ∀ a : ℕ, (∃ z : ℕ, ¬a ≤ z) → ∃ p : ℕ, ¬a ≤ p ∧ ∀ c : ℕ, ¬a ≤ c → c ≤ p := by
  fo_decide

example : ∀ a b c : ℤ, a ≤ b → b ≤ c → a ≤ c := by fo_decide

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

end FODecide.Examples.Theories

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Successor -/

example : ∀ a : ℕ, a + 1 ≠ 0 := by fo_decide using succDP

example : ∀ a : ℕ, a ≠ 0 → ∃ b : ℕ, b + 1 = a := by fo_decide using succDP

example : ∀ a b : ℕ, a + 1 = b + 1 → a = b := by fo_decide

example : ¬∃ a : ℕ, a + 1 + 1 = a := by fo_decide

example : ∃ a b : ℕ, a ≠ b + 1 + 1 ∧ b ≠ a + 1 + 1 ∧ a ≠ b := by fo_decide

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

end FODecide.Examples.Theories

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Linear real arithmetic -/

example : ∀ a b : ℝ, a ≤ b ∨ b ≤ a := by fo_decide using linearRealDP

example : ∀ a : ℝ, ∃ b : ℝ, b + b = a := by fo_decide using linearRealDP

example : ∀ a b : ℝ, ¬b ≤ a → ∃ c : ℝ, ¬c ≤ a ∧ ¬b ≤ c := by fo_decide

example : ¬∀ a : ℝ, a + 1 ≤ a := by fo_decide

example : ∀ a b : ℝ, a ≤ b → a + 1 ≤ b + 1 := by fo_decide

/-! ### `(ℚ, +)` -/

example : ∀ a : ℚ, ∃ b : ℚ, b + b + b = a := by fo_decide using ratAddDP

example : ∀ a : ℚ, a + a = 0 → a = 0 := by fo_decide

example : ∃ a : ℚ, a ≠ 0 ∧ -a ≠ a := by fo_decide

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

end FODecide.Examples.Theories

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Presburger arithmetic -/

example : ∃ a b : ℤ, a + b = 1 + 1 + 1 + 1 + 1 := by fo_decide using presburgerIntDP

example : ∀ a : ℤ, ∃ b : ℤ, a = b + b ∨ a = b + b + 1 := by fo_decide using presburgerIntDP

example : ¬∃ a : ℤ, a + a = 1 := by fo_decide

example : ∀ a : ℕ, 0 ≤ a := by fo_decide using presburgerNatDP

example : ∀ a : ℕ, a ≠ 0 → ∃ b : ℕ, b + 1 = a := by fo_decide

example : ∀ a : ℕ, ∃ b : ℕ, a = b + b ∨ a = b + b + 1 := by fo_decide

example : ∀ a b : ℤ, ∃ c : ℤ, a + c = b := by fo_decide using intAddDP

example : ¬∀ a : ℤ, ∃ b : ℤ, b + b = a := by fo_decide

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

end FODecide.Examples.Theories

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Algebraically closed fields: `(ℂ, 0, 1, +, ×, -)` -/

example : ∃ a : ℂ, a * a + 1 = 0 := by fo_decide using complexDP

example : ∀ a b : ℂ, ∃ c : ℂ, c * c + a * c + b = 0 := by fo_decide

example : ∀ a : ℂ, a * a = 0 → a = 0 := by fo_decide

example : ¬∃ a : ℂ, a * a = a ∧ a ≠ 0 ∧ a ≠ 1 := by fo_decide

example : (1 : ℂ) + 1 ≠ 0 := by fo_decide

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

end FODecide.Examples.Theories

namespace FODecide.Examples.Theories

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Mixed integer-real arithmetic -/

example : ∀ a : ℝ, (∃ k : ℤ, a = k) → ∃ k : ℤ, a + 1 = k := by
  fo_decide using mixedIntRealDP

example : ¬∃ a : ℝ, (∃ k : ℤ, a + a = k) ∧ (∃ k : ℤ, a = k) ∧ ¬(∃ k : ℤ, a + 1 = k) := by
  fo_decide using mixedIntRealDP

example : ∃ a : ℝ, (∃ k : ℤ, a + a = k) ∧ ¬∃ k : ℤ, a = k := by
  fo_decide using mixedIntRealDP

/-! ### Real closed fields: `(ℝ, 0, 1, +, ×, -)` -/

example : ¬∃ a : ℝ, a * a + 1 = 0 := by fo_decide using realClosedFieldDP

example : ∃ a : ℝ, a * a = 1 + 1 := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a : ℝ, ∃ b : ℝ, b * b = a * a := by fo_decide using realClosedFieldDP

example : ¬∀ a : ℝ, ∃ b : ℝ, b * b = a := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * b = 0 → a = 0 ∨ b = 0 := by fo_decide using realClosedFieldDP

example : ∀ a b : ℝ, a * a + b * b = 0 → a = 0 := by fo_decide using realClosedFieldDP

/-! ### Euclidean plane geometry: betweenness and equidistance -/

example : ∀ x : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x x x := by fo_decide using euclideanGeometryDP

example : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y := by fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = dist y x := by
  fo_decide using euclideanGeometryDP

example : ∀ x y : EuclideanSpace ℝ (Fin 2), Wbtw ℝ x y x → x = y := by
  fo_decide using euclideanGeometryDP

/-! ### Modules over `ZMod n`

The theory of a class is not the theory of one structure, so `fo_decide` does not apply. The
procedure is run directly on sentences. -/

section Modules

/-- `∀ x, x + x = 0`. -/
def twoTorsion (n : ℕ) : (moduleLang n).Sentence :=
  ∀' ((Term.func ModuleFunc.add ![&0, &0]).bdEqual (Term.func ModuleFunc.zero ![]))

/-- `∀ x, ∃ y, y + y = x`. -/
def halves (n : ℕ) : (moduleLang n).Sentence :=
  ∀' ∃' ((Term.func ModuleFunc.add ![&1, &1]).bdEqual &0)

example (A : Type) [AddCommGroup A] [Module (ZMod 2) A] : A ⊨ twoTorsion 2 :=
  ((modulesDP 2).sound _ true (by decide +kernel)).2 rfl A

example : ¬∀ (A : Type) [AddCommGroup A] [Module (ZMod 4) A], A ⊨ twoTorsion 4 :=
  fun h => by simpa using ((modulesDP 4).sound _ false (by decide +kernel)).1 h

example (A : Type) [AddCommGroup A] [Module (ZMod 3) A] : A ⊨ halves 3 :=
  ((modulesDP 3).sound _ true (by decide +kernel)).2 rfl A

example : ¬∀ (A : Type) [AddCommGroup A] [Module (ZMod 2) A], A ⊨ halves 2 :=
  fun h => by simpa using ((modulesDP 2).sound _ false (by decide +kernel)).1 h

end Modules

/-! ### Büchi arithmetic in base 2

The structure `(ℕ, 0, 1, +, V₂)` is not an instance, so it is introduced locally. -/

example : ∀ x : ℕ, x + 0 = x := by
  let _ := addUnaryStructure (2 ^ padicValNat 2 ·); fo_decide using buchiDP 2

example : 2 ^ padicValNat 2 0 = 1 := by
  let _ := addUnaryStructure (2 ^ padicValNat 2 ·); fo_decide using buchiDP 2

example : ∀ x : ℕ, 2 ^ padicValNat 2 x ≠ 0 := by
  let _ := addUnaryStructure (2 ^ padicValNat 2 ·); fo_decide using buchiDP 2

/-! ### S1S -/

example : ∃ X : Set ℕ, X ⊆ X := by fo_decide using s1sDP

example : ∃ X Y : Set ℕ, ∃ n, X = {n} ∧ Y = {n + 1} := by fo_decide using s1sDP

example : ∀ X : Set ℕ, X ⊆ X := by fo_decide using s1sDP

/-! ### S2S -/

example : ∃ X : Set (List Bool), X ⊆ X := by fo_decide using s2sDP

example : ∃ X Y : Set (List Bool), ∃ w, X = {w} ∧ Y = {w ++ [false]} := by fo_decide using s2sDP

example : ∀ X : Set (List Bool), X ⊆ X := by fo_decide using s2sDP

/-! ### Boolean algebras -/

section BooleanAlgebras

/-- `∀ x, x ⊔ xᶜ = ⊤`. -/
def baSupCompl : boolAlgLang.Sentence :=
  ∀' ((Term.func BAFunc.sup ![&0, (Term.func BAFunc.compl ![&0])]).bdEqual (Term.func BAFunc.top ![]))

/-- `∀ x, x = ⊥ ∨ x = ⊤`. -/
def baTwoElem : boolAlgLang.Sentence :=
  ∀' ((Term.bdEqual &0 (Term.func BAFunc.bot ![])) ⊔ (Term.bdEqual &0 (Term.func BAFunc.top ![])))

example (B : Type) [BooleanAlgebra B] : B ⊨ baSupCompl :=
  (booleanAlgebraDP.sound _ true (by decide +kernel)).2 rfl B

example : ¬∀ (B : Type) [BooleanAlgebra B], B ⊨ baTwoElem :=
  fun h => by simpa using (booleanAlgebraDP.sound _ false (by decide +kernel)).1 h

end BooleanAlgebras

/-! ### Skolem arithmetic: `(ℕ, ×)` -/

example : ∀ a b : ℕ, a * b = b * a := by fo_decide using skolemDP

example : ∃ a : ℕ, ∀ b : ℕ, a * b = b := by fo_decide using skolemDP

example : ∃ a : ℕ, ∀ b : ℕ, a * b = a := by fo_decide using skolemDP

example : ¬∀ a : ℕ, ∃ b : ℕ, b * b = a := by fo_decide using skolemDP

/-! ### Abelian groups (Szmielew / Baur–Monk) -/

section AbelianGroups

/-- `∀ x y, x + y = y + x`. -/
def agComm : addGroupLang.Sentence :=
  ∀' ∀' ((Term.func AddGroupFunc.add ![&0, &1]).bdEqual (Term.func AddGroupFunc.add ![&1, &0]))

/-- `∀ x, x + x = 0`. -/
def agExpTwo : addGroupLang.Sentence :=
  ∀' ((Term.func AddGroupFunc.add ![&0, &0]).bdEqual (Term.func AddGroupFunc.zero ![]))

/-- `¬((∀ x, ∃ y, y + y = x) ∧ (∃ x, x ≠ 0 ∧ x + x = 0))` (true in all finite abelian groups,
    falsified by the Prüfer 2-group `ℤ(2^∞)`). -/
def agNotPrufer : addGroupLang.Sentence :=
  ∼((∀' (∃' ((Term.func AddGroupFunc.add ![&1, &1]).bdEqual &0))) ⊓
    (∃' (∼((Term.bdEqual &0 (Term.func AddGroupFunc.zero ![]))) ⊓
      ((Term.func AddGroupFunc.add ![&0, &0]).bdEqual (Term.func AddGroupFunc.zero ![])))))

example (A : Type) [AddCommGroup A] : A ⊨ agComm :=
  (abelianGroupsDP.sound _ true (by decide +kernel)).2 rfl A

example : ¬∀ (A : Type) [AddCommGroup A], A ⊨ agExpTwo :=
  fun h => by simpa using (abelianGroupsDP.sound _ false (by decide +kernel)).1 h

example : ¬∀ (A : Type) [AddCommGroup A], A ⊨ agNotPrufer :=
  fun h => by simpa using (abelianGroupsDP.sound _ false (by decide +kernel)).1 h

end AbelianGroups

/-! ### Ordered abelian groups (Gurevich / Schmitt / Cluckers–Halupczok) -/

section OrderedAbelianGroups

/-- `∀ x, x ≤ x`. -/
def oagRefl : orderedAddGroupLang.Sentence :=
  ∀' (Relations.boundedFormula LERel.le ![&0, &0])

/-- `∀ x, x + (-x) = 0`. -/
def oagNegCancel : orderedAddGroupLang.Sentence :=
  ∀' ((Term.func AddGroupFunc.add ![&0, (Term.func AddGroupFunc.neg ![&0])]).bdEqual
    (Term.func AddGroupFunc.zero ![]))

/-- `∃ x, x ≠ 0` (false in the trivial ordered abelian group `{0}`). -/
def oagNontrivial : orderedAddGroupLang.Sentence :=
  ∃' (∼((&0).bdEqual (Term.func AddGroupFunc.zero ![])))

example (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] : A ⊨ oagRefl :=
  (orderedAbelianGroupsDP.sound _ true (by decide +kernel)).2 rfl A

example (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] : A ⊨ oagNegCancel :=
  (orderedAbelianGroupsDP.sound _ true (by decide +kernel)).2 rfl A

example : ¬∀ (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A], A ⊨ oagNontrivial :=
  fun h => by simpa using (orderedAbelianGroupsDP.sound _ false (by decide +kernel)).1 h

end OrderedAbelianGroups

/-! ### p-adic fields `ℚ_[p]` (Ax–Kochen–Ershov / Cohen–Denef–Macintyre) -/

section PadicFields

/-- `0 ≠ 1` in `ℚ_[p]`. -/
def padicZeroNeOne : valuedFieldLang.Sentence :=
  ∼((Term.func RingFunc.zero ![]).bdEqual (Term.func RingFunc.one ![]))

/-- `∃ x, x + 1 = 0` in `ℚ_[p]`. -/
def padicExNegOne : valuedFieldLang.Sentence :=
  ∃' ((Term.func RingFunc.add ![&0, (Term.func RingFunc.one ![])]).bdEqual
    (Term.func RingFunc.zero ![]))

/-- `∀ x, x ∣ x` in `ℚ_[p]`. -/
def padicDivRefl : valuedFieldLang.Sentence :=
  ∀' (Relations.boundedFormula DvdRel.dvd ![&0, &0])

example : ℚ_[2] ⊨ padicZeroNeOne :=
  ((padicDP 2).sound _ true (by decide +kernel)).2 rfl

example : ℚ_[3] ⊨ padicExNegOne :=
  ((padicDP 3).sound _ true (by decide +kernel)).2 rfl

example : ℚ_[2] ⊨ padicDivRefl :=
  ((padicDP 2).sound _ true (by decide +kernel)).2 rfl

end PadicFields

/-! ### Semenov arithmetic `(ℕ, 0, 1, +, 2^·)` -/

section Semenov

/-- `2^0 = 1`. -/
def semTwoPowZero : addUnaryLang.Sentence :=
  (Term.func AddUnaryFunc.f ![Term.func AddUnaryFunc.zero ![] ]).bdEqual
    (Term.func AddUnaryFunc.one ![])

/-- `∃ x, 2^x = 1 + 1 + 1 + 1`. -/
def semExFour : addUnaryLang.Sentence :=
  let one : addUnaryLang.Term (Empty ⊕ Fin 1) := Term.func AddUnaryFunc.one ![]
  let two := Term.func AddUnaryFunc.add ![one, one]
  let four := Term.func AddUnaryFunc.add ![two, two]
  ∃' ((Term.func AddUnaryFunc.f ![&0]).bdEqual four)

/-- `∀ x, 2^x ≠ 0`. -/
def semPowNeZero : addUnaryLang.Sentence :=
  ∀' ∼((Term.func AddUnaryFunc.f ![&0]).bdEqual (Term.func AddUnaryFunc.zero ![]))

/-- `∃ x, 2^x = 1 + 1 + 1` (false). -/
def semExThree : addUnaryLang.Sentence :=
  let one : addUnaryLang.Term (Empty ⊕ Fin 1) := Term.func AddUnaryFunc.one ![]
  let two := Term.func AddUnaryFunc.add ![one, one]
  let three := Term.func AddUnaryFunc.add ![two, one]
  ∃' ((Term.func AddUnaryFunc.f ![&0]).bdEqual three)

example : letI := addUnaryStructure (2 ^ ·); ℕ ⊨ semTwoPowZero := by
  letI := addUnaryStructure (2 ^ ·)
  exact (semenovDP.sound semTwoPowZero true (by decide +kernel)).2 rfl

example : letI := addUnaryStructure (2 ^ ·); ℕ ⊨ semExFour := by
  letI := addUnaryStructure (2 ^ ·)
  exact (semenovDP.sound semExFour true (by decide +kernel)).2 rfl

example : letI := addUnaryStructure (2 ^ ·); ℕ ⊨ semPowNeZero := by
  letI := addUnaryStructure (2 ^ ·)
  exact (semenovDP.sound semPowNeZero true (by decide +kernel)).2 rfl

example : letI := addUnaryStructure (2 ^ ·); ¬ (ℕ ⊨ semExThree) := by
  letI := addUnaryStructure (2 ^ ·)
  intro h
  simpa using (semenovDP.sound semExThree false (by decide +kernel)).1 h

end Semenov

/-! ### Real exponential field `(ℝ, 0, 1, +, ×, -, exp)` (Macintyre–Wilkie) -/

section RealExp

/-- `exp 0 = 1`. -/
def realExpZeroEqOne : ringUnaryLang.Sentence :=
  (Term.func RingUnaryFunc.f ![Term.func RingUnaryFunc.zero ![] ]).bdEqual
    (Term.func RingUnaryFunc.one ![])

/-- `exp (1 + (-1)) = 1`. -/
def realExpOneSubOne : ringUnaryLang.Sentence :=
  let one : ringUnaryLang.Term (Empty ⊕ Fin 0) := Term.func RingUnaryFunc.one ![]
  let negOne := Term.func RingUnaryFunc.neg ![one]
  (Term.func RingUnaryFunc.f ![Term.func RingUnaryFunc.add ![one, negOne] ]).bdEqual one

/-- `exp 0 + exp 0 = 1 + 1`. -/
def realExpTwo : ringUnaryLang.Sentence :=
  let e0 : ringUnaryLang.Term (Empty ⊕ Fin 0) :=
    Term.func RingUnaryFunc.f ![Term.func RingUnaryFunc.zero ![] ]
  let one : ringUnaryLang.Term (Empty ⊕ Fin 0) := Term.func RingUnaryFunc.one ![]
  (Term.func RingUnaryFunc.add ![e0, e0]).bdEqual (Term.func RingUnaryFunc.add ![one, one])

/-- `exp 0 = 0` (false). -/
def realExpZeroEqZero : ringUnaryLang.Sentence :=
  (Term.func RingUnaryFunc.f ![Term.func RingUnaryFunc.zero ![] ]).bdEqual
    (Term.func RingUnaryFunc.zero ![])

example : letI := ringUnaryStructure ℝ Real.exp; ℝ ⊨ realExpZeroEqOne := by
  letI := ringUnaryStructure ℝ Real.exp
  exact ((realExpDP 10).sound realExpZeroEqOne true (by decide +kernel)).2 rfl

example : letI := ringUnaryStructure ℝ Real.exp; ℝ ⊨ realExpOneSubOne := by
  letI := ringUnaryStructure ℝ Real.exp
  exact ((realExpDP 10).sound realExpOneSubOne true (by decide +kernel)).2 rfl

example : letI := ringUnaryStructure ℝ Real.exp; ℝ ⊨ realExpTwo := by
  letI := ringUnaryStructure ℝ Real.exp
  exact ((realExpDP 10).sound realExpTwo true (by decide +kernel)).2 rfl

example : letI := ringUnaryStructure ℝ Real.exp; ¬ (ℝ ⊨ realExpZeroEqZero) := by
  letI := ringUnaryStructure ℝ Real.exp
  intro h
  simpa using ((realExpDP 10).sound realExpZeroEqZero false (by decide +kernel)).1 h

end RealExp

/-! ### Finite fields (Ax 1968) -/

section FinFields

open FirstOrder.Ring

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- `0 + 1 = 1` in every finite field. -/
def finFieldsZeroAddOne : Language.ring.Sentence :=
  (Term.func ringFunc.add ![Term.func ringFunc.zero ![], Term.func ringFunc.one ![] ]).bdEqual
    (Term.func ringFunc.one ![])

/-- `1 = 0` (false in every finite field). -/
def finFieldsOneEqZero : Language.ring.Sentence :=
  (Term.func ringFunc.one ![]).bdEqual (Term.func ringFunc.zero ![])

/-- `∀ x, x + 0 = x` in every finite field. -/
def finFieldsAllAddZero : Language.ring.Sentence :=
  BoundedFormula.all <|
    (Term.func ringFunc.add ![Term.var (Sum.inr 0), Term.func ringFunc.zero ![] ]).bdEqual
      (Term.var (Sum.inr 0))

/-- `∀ x, x + x = 0` (false in finite fields of odd characteristic). -/
def finFieldsAllCharTwo : Language.ring.Sentence :=
  BoundedFormula.all <|
    (Term.func ringFunc.add ![Term.var (Sum.inr 0), Term.var (Sum.inr 0)]).bdEqual
      (Term.func ringFunc.zero ![])

example : ∀ (K : Type) [Field K] [Finite K], K ⊨ finFieldsZeroAddOne := by
  exact (finiteFieldsDP.sound finFieldsZeroAddOne true (by decide +kernel)).2 rfl

example : ¬ ∀ (K : Type) [Field K] [Finite K], K ⊨ finFieldsOneEqZero := by
  intro h
  simpa using (finiteFieldsDP.sound finFieldsOneEqZero false (by decide +kernel)).1 h

example : ∀ (K : Type) [Field K] [Finite K], K ⊨ finFieldsAllAddZero := by
  exact (finiteFieldsDP.sound finFieldsAllAddZero true (by decide +kernel)).2 rfl

example : ¬ ∀ (K : Type) [Field K] [Finite K], K ⊨ finFieldsAllCharTwo := by
  intro h
  simpa using (finiteFieldsDP.sound finFieldsAllCharTwo false (by decide +kernel)).1 h

end FinFields

/-! ### Free groups (`FreeGroup (Fin 2)`) -/

section FreeGroup

/-- `∀ x, x * 1 = x` in `FreeGroup (Fin 2)`. -/
def fgMulOne : groupLang.Sentence :=
  BoundedFormula.all <|
    (Term.func GroupFunc.mul ![Term.var (Sum.inr 0), Term.func GroupFunc.one ![] ]).bdEqual
      (Term.var (Sum.inr 0))

/-- `∀ x, x * x⁻¹ = 1` in `FreeGroup (Fin 2)`. -/
def fgMulInv : groupLang.Sentence :=
  BoundedFormula.all <|
    (Term.func GroupFunc.mul
      ![Term.var (Sum.inr 0), Term.func GroupFunc.inv ![Term.var (Sum.inr 0)] ]).bdEqual
      (Term.func GroupFunc.one ![])

/-- `∀ x y, (x * y)⁻¹ = y⁻¹ * x⁻¹` in `FreeGroup (Fin 2)`. -/
def fgInvMul : groupLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (Term.func GroupFunc.inv
      ![Term.func GroupFunc.mul ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] ]).bdEqual
      (Term.func GroupFunc.mul
        ![Term.func GroupFunc.inv ![Term.var (Sum.inr 1)],
          Term.func GroupFunc.inv ![Term.var (Sum.inr 0)] ])

/-- `∀ x y, x * y = y * x` (false in `FreeGroup (Fin 2)`). -/
def fgAbelian : groupLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (Term.func GroupFunc.mul ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]).bdEqual
      (Term.func GroupFunc.mul ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)])

example : FreeGroup (Fin 2) ⊨ fgMulOne := by
  exact (freeGroupDP.sound fgMulOne true (by decide +kernel)).2 rfl

example : FreeGroup (Fin 2) ⊨ fgMulInv := by
  exact (freeGroupDP.sound fgMulInv true (by decide +kernel)).2 rfl

example : FreeGroup (Fin 2) ⊨ fgInvMul := by
  exact (freeGroupDP.sound fgInvMul true (by decide +kernel)).2 rfl

example : ¬ (FreeGroup (Fin 2) ⊨ fgAbelian) := by
  intro h
  simpa using (freeGroupDP.sound fgAbelian false (by decide +kernel)).1 h

end FreeGroup

end FODecide.Examples.Theories
