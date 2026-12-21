/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.Tactics.Languages

/-!
# Undecidable first-order theories (challenge statements)

For contrast with `EvenWrong.Tactics.DecidableTheories`: theories with no decision procedure.
"There is no complete `DecisionProcedure`" would be false (classically one always exists), so
undecidability is stated with computability: a set `S` of sentences is `IsDecidable` when some
computable predicate on Gödel numbers agrees with `S`. Sentences are numbered by Mathlib's
`BoundedFormula.listEncode`, after numbering the symbols of the language; all languages here have
finitely many symbols, so the numbering of the symbols does not matter and is made with
`Encodable.ofCountable`.

The `sorry`-free proofs live in `NotWrong.Tactics.Undecidable` (paired by
`comparator/Undecidable.json`).
-/

@[expose] public section

namespace FODecide.Theories

open FirstOrder FirstOrder.Language Structure

universe u v

attribute [local instance] Ring.compatibleRingOfRing

/-! ## Decidability of a set of sentences -/

/-- A sigma type over `ℕ` is finite if a list contains all of its elements. -/
theorem finite_sigma_of_mem {F : ℕ → Type*} (l : List (Σ n, F n)) (h : ∀ x, x ∈ l) :
    Finite (Σ n, F n) :=
  Finite.of_surjective (fun i : Fin l.length => l.get i) fun x => List.mem_iff_get.1 (h x)

instance (priority := low) {L : FirstOrder.Language.{u, v}} [Finite L.Symbols] :
    Finite (Σ n, L.Functions n) :=
  Finite.of_injective (Sum.inl : (Σ n, L.Functions n) → L.Symbols) Sum.inl_injective

instance (priority := low) {L : FirstOrder.Language.{u, v}} [Finite L.Symbols] :
    Finite (Σ n, L.Relations n) :=
  Finite.of_injective (Sum.inr : (Σ n, L.Relations n) → L.Symbols) Sum.inr_injective

section Decidability

variable {L : FirstOrder.Language.{u, v}} [Finite (Σ n, L.Functions n)]
  [Finite (Σ n, L.Relations n)]

/-- The Gödel number of a sentence of a language with finitely many symbols. -/
noncomputable def sentenceCode (φ : L.Sentence) : ℕ :=
  letI : Encodable (Σ n, L.Functions n) := Encodable.ofCountable _
  letI : Encodable (Σ n, L.Relations n) := Encodable.ofCountable _
  Encodable.encode (BoundedFormula.listEncode φ)

/-- A set of sentences is decidable if a computable predicate on Gödel numbers agrees with it. -/
def IsDecidable (S : Set L.Sentence) : Prop :=
  ∃ p : ℕ → Prop, ComputablePred p ∧ ∀ φ : L.Sentence, p (sentenceCode φ) ↔ φ ∈ S

/-- `S` is decidable on the sentences in `T`: some computable predicate agrees with `S` on `T`. -/
def IsDecidableOn (T S : Set L.Sentence) : Prop :=
  ∃ p : ℕ → Prop, ComputablePred p ∧ ∀ φ ∈ T, (p (sentenceCode φ) ↔ φ ∈ S)

end Decidability

instance : Finite (Σ n, semiringLang.Functions n) :=
  finite_sigma_of_mem [⟨_, SemiringFunc.zero⟩, ⟨_, SemiringFunc.one⟩, ⟨_, SemiringFunc.add⟩,
    ⟨_, SemiringFunc.mul⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, semiringLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

instance : Finite (Σ n, ringUnaryLang.Functions n) :=
  finite_sigma_of_mem [⟨_, RingUnaryFunc.zero⟩, ⟨_, RingUnaryFunc.one⟩, ⟨_, RingUnaryFunc.add⟩,
    ⟨_, RingUnaryFunc.mul⟩, ⟨_, RingUnaryFunc.neg⟩, ⟨_, RingUnaryFunc.f⟩]
    (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, ringUnaryLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

/-! ## Undecidable theories -/

/-- `Th(ℕ, 0, 1, +, ×)` is undecidable (Gödel, Church, Turing). -/
theorem natArith_undecidable : ¬IsDecidable (semiringLang.completeTheory ℕ) := by
  sorry

/-- `Th(ℤ, 0, 1, +, ×, -)` is undecidable. -/
theorem intRing_undecidable : ¬IsDecidable (Language.ring.completeTheory ℤ) := by
  sorry

/-- Even the existential sentences true in `ℤ` are undecidable (Hilbert's tenth problem:
Matiyasevich, Robinson, Davis, Putnam). -/
theorem intRing_existential_undecidable :
    ¬IsDecidableOn {φ : Language.ring.Sentence | BoundedFormula.IsExistential φ}
      (Language.ring.completeTheory ℤ) := by
  sorry

/-- `Th(ℚ, 0, 1, +, ×, -)` is undecidable (Julia Robinson). -/
theorem ratField_undecidable : ¬IsDecidable (Language.ring.completeTheory ℚ) := by
  sorry

/-- `Th(ℂ, +, ×, -, exp)` is undecidable: `ℤ` is definable as
`{z | ∀ w, exp w = 1 → exp (z * w) = 1}`. -/
theorem complexExp_undecidable :
    ¬IsDecidable (letI := ringUnaryStructure ℂ Complex.exp; ringUnaryLang.completeTheory ℂ) := by
  sorry

/-- `Th(ℝ, +, ×, -, sin)` is undecidable: `ℤ` is definable via the zeros of `sin`. -/
theorem realSin_undecidable :
    ¬IsDecidable (letI := ringUnaryStructure ℝ Real.sin; ringUnaryLang.completeTheory ℝ) := by
  sorry

end FODecide.Theories
