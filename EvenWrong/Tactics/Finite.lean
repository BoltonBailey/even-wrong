/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import EvenWrong.Tactics.DecisionProcedure

/-!
# Brute-force decision procedure for finite structures

If `M` is finite (given as a list `elems` containing every element), has decidable equality
and decidable relations, then evaluating a sentence directly, with quantifiers ranging over
`elems`, is a complete decision procedure. This is the baseline example of a
`FODecide.DecisionProcedure`; it is exponential in the quantifier depth.
-/

@[expose] public section

namespace FODecide

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [DecidableEq M]
  [∀ n (R : L.Relations n) (xs : Fin n → M), Decidable (Structure.RelMap R xs)]

namespace Finite

/-- Evaluate a bounded formula (with no free variables) by brute force, quantifiers ranging over
`elems`. -/
def eval (elems : List M) : ∀ {n}, L.BoundedFormula Empty n → (Fin n → M) → Bool
  | _, .falsum, _ => false
  | _, .equal t₁ t₂, xs =>
    decide (t₁.realize (Sum.elim default xs) = t₂.realize (Sum.elim default xs))
  | _, .rel R ts, xs => decide (Structure.RelMap R fun i => (ts i).realize (Sum.elim default xs))
  | _, .imp φ ψ, xs => !eval elems φ xs || eval elems ψ xs
  | _, .all φ, xs => elems.all fun a => eval elems φ (Fin.snoc xs a)

theorem eval_iff (elems : List M) (h : ∀ a, a ∈ elems) :
    ∀ {n} (φ : L.BoundedFormula Empty n) (xs : Fin n → M),
      eval elems φ xs = true ↔ φ.Realize default xs
  | _, .falsum, _ => by simp [eval, BoundedFormula.Realize]
  | _, .equal _ _, _ => by simp [eval, BoundedFormula.Realize]
  | _, .rel _ _, _ => by simp [eval, BoundedFormula.Realize]
  | _, .imp φ ψ, xs => by
    simp only [eval, BoundedFormula.Realize, Bool.or_eq_true, Bool.not_eq_true',
      ← eval_iff elems h φ, ← eval_iff elems h ψ]
    cases eval elems φ xs <;> simp
  | _, .all φ, xs => by
    simp [eval, BoundedFormula.Realize, List.all_eq_true, eval_iff elems h φ, h]

end Finite

/-- The brute-force decision procedure for a finite structure whose elements are all in
`elems`. -/
def finite (elems : List M) (h : ∀ a, a ∈ elems) : DecisionProcedure L M :=
  .ofBool (fun φ => Finite.eval elems φ default) fun φ =>
    (Finite.eval_iff elems h φ default).symm

end FODecide
