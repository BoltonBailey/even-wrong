/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.Tactics.DecisionProcedure

/-!
# Decision procedures for sets of sentences

`FODecide.DecisionProcedure L M` decides the theory of one structure `M`. The theory of a class of
structures (all Boolean algebras, the consequences of `ACF p`, …) is a set of sentences that need
not be the theory of any one structure; `SetDecisionProcedure S` decides membership in a set `S`.
-/

@[expose] public section

namespace FODecide.Theories

open FirstOrder FirstOrder.Language

universe u v w

/-! ## Decision procedures for sets of sentences -/

/-- A sound, possibly incomplete, decision procedure for membership in a set `S` of sentences:
`run φ = some b` claims that `φ ∈ S` exactly when `b = true`, and `run φ = none` means the
procedure gave up. A `FODecide.DecisionProcedure L M` is the case `S = L.completeTheory M`. -/
structure SetDecisionProcedure {L : FirstOrder.Language.{u, v}} (S : Set L.Sentence) where
  /-- Run the procedure on a sentence. -/
  run : L.Sentence → Option Bool
  /-- Every verdict the procedure gives is correct. -/
  sound : ∀ φ b, run φ = some b → (φ ∈ S ↔ b = true)

namespace SetDecisionProcedure

variable {L : FirstOrder.Language.{u, v}} {S S' : Set L.Sentence}

/-- A decision procedure is complete if it decides every sentence. -/
def IsComplete (dp : SetDecisionProcedure S) : Prop :=
  ∀ φ, (dp.run φ).isSome

/-- The same procedure decides a set with the same members. Only the proof changes, so `run` still
reduces. -/
def congr (dp : SetDecisionProcedure S) (h : ∀ φ, φ ∈ S ↔ φ ∈ S') : SetDecisionProcedure S' where
  run := dp.run
  sound φ b hb := (h φ).symm.trans (dp.sound φ b hb)

/-- A procedure for the theory of `M` is a `FODecide.DecisionProcedure`. -/
def toDecisionProcedure {M : Type w} [L.Structure M]
    (dp : SetDecisionProcedure (L.completeTheory M)) : DecisionProcedure L M where
  run := dp.run
  sound φ b hb := mem_completeTheory.symm.trans (dp.sound φ b hb)

theorem toDecisionProcedure_isComplete {M : Type w} [L.Structure M]
    {dp : SetDecisionProcedure (L.completeTheory M)} (h : dp.IsComplete) :
    dp.toDecisionProcedure.IsComplete :=
  h

end SetDecisionProcedure

end FODecide.Theories
