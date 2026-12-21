/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib.ModelTheory.Semantics

/-!
# Decision procedures for first-order theories

A `FODecide.DecisionProcedure L M` is a pure Lean function from `L.Sentence` to `Option Bool`,
bundled with a proof that every verdict it gives is correct in the `L`-structure `M`.
Returning `none` means the procedure gave up, so incomplete procedures fit the same interface;
`DecisionProcedure.IsComplete` says it never gives up.

This is the specification that the `fo_decide` tactic (`EvenWrong.Tactics.Tactic`) consumes:
improving a decision procedure means producing another term of the same type that runs faster.
-/

@[expose] public section

namespace FODecide

open FirstOrder FirstOrder.Language

universe u v w

/-- A sound, possibly incomplete, decision procedure for the first-order theory of the
`L`-structure `M`. `run φ = some b` claims that `φ` holds in `M` exactly when `b = true`;
`run φ = none` means the procedure could not decide `φ`. -/
structure DecisionProcedure (L : Language.{u, v}) (M : Type w) [L.Structure M] where
  /-- Run the procedure on a sentence. -/
  run : L.Sentence → Option Bool
  /-- Every verdict the procedure gives is correct. -/
  sound : ∀ φ b, run φ = some b → (M ⊨ φ ↔ b = true)

namespace DecisionProcedure

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A decision procedure is complete if it decides every sentence. -/
def IsComplete (dp : DecisionProcedure L M) : Prop :=
  ∀ φ, (dp.run φ).isSome

theorem realize_of_run_eq_true (dp : DecisionProcedure L M) {φ : L.Sentence}
    (h : dp.run φ = some true) : M ⊨ φ :=
  (dp.sound φ true h).2 rfl

theorem not_realize_of_run_eq_false (dp : DecisionProcedure L M) {φ : L.Sentence}
    (h : dp.run φ = some false) : ¬M ⊨ φ :=
  fun hφ => Bool.false_ne_true ((dp.sound φ false h).1 hφ)

/-- A complete decision procedure given by a `Bool`-valued function. -/
def ofBool (f : L.Sentence → Bool) (h : ∀ φ : L.Sentence, M ⊨ φ ↔ f φ = true) :
    DecisionProcedure L M where
  run φ := some (f φ)
  sound φ b hb := by
    cases hb
    exact h φ

theorem ofBool_isComplete (f : L.Sentence → Bool) (h : ∀ φ : L.Sentence, M ⊨ φ ↔ f φ = true) :
    (ofBool f h).IsComplete :=
  fun _ => rfl

end DecisionProcedure

end FODecide
