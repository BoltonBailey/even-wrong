/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElim
public import EvenWrong.Tactics.SetDecisionProcedure
public import Mathlib.ModelTheory.Algebra.Ring.Basic
import NotWrong.Tactics.Procedures.FinFieldsTowerStratProof

/-!
# Decision Procedure for the Theory of Finite Fields (Ax 1968)

Translates `FirstOrder.Language.ring.Sentence` into `RingForm` and connects
`decideFinFieldsTower'` (purely computable, structurally recursive) with
`decideFinFieldsTower'_iff` to produce `FODecide.FinFields.dp` and
`FODecide.FinFields.dp_isComplete`.
-/

@[expose] public section

namespace FODecide.FinFields

open FirstOrder FirstOrder.Language FirstOrder.Ring

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Translate a `Language.ring.Term (Empty ⊕ Fin n)` into a `RingTerm` using
de Bruijn index `n - 1 - i` for bound variable `i : Fin n`. -/
def ringTermOfTerm {n : ℕ} : Language.ring.Term (Empty ⊕ Fin n) → RingTerm
  | .var (.inl e) => e.elim
  | .var (.inr i) => .var (n - 1 - i.val)
  | .func .add ts => .add (ringTermOfTerm (ts 0)) (ringTermOfTerm (ts 1))
  | .func .mul ts => .mul (ringTermOfTerm (ts 0)) (ringTermOfTerm (ts 1))
  | .func .neg ts => .neg (ringTermOfTerm (ts 0))
  | .func .zero _ => .zero
  | .func .one _ => .one

/-- Translate a `Language.ring.BoundedFormula Empty n` into a `RingForm`. -/
def ringFormOfBoundedFormula : {n : ℕ} → Language.ring.BoundedFormula Empty n → RingForm
  | _, .falsum => .bot
  | _, .equal t₁ t₂ => .eq (ringTermOfTerm t₁) (ringTermOfTerm t₂)
  | _, .rel R _ => R.elim
  | _, .imp φ ψ => .or (.not (ringFormOfBoundedFormula φ)) (ringFormOfBoundedFormula ψ)
  | _, .all φ => .all (ringFormOfBoundedFormula φ)

private def envOf {K : Type*} [Zero K] {n : ℕ} (xs : Fin n → K) (i : ℕ) : K :=
  if h : i < n then xs ⟨n - 1 - i, by omega⟩ else 0

private lemma envOf_zero {K : Type*} [Zero K] (xs : Fin 0 → K) :
    envOf xs = fun _ => 0 := by
  funext i; simp [envOf]

private lemma consEnv_envOf {K : Type*} [Zero K] {n : ℕ} (a : K) (xs : Fin n → K) :
    consEnv a (envOf xs) = envOf (Fin.snoc xs a) := by
  funext i
  cases i with
  | zero =>
      simp only [consEnv, envOf, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_zero]
      exact (Fin.snoc_last (α := fun _ => K) a xs).symm
  | succ i =>
      simp only [consEnv, envOf]
      split_ifs with h1 h2
      · have hlt : n - 1 - i < n := by omega
        have heq : (⟨n + 1 - 1 - (i + 1), by omega⟩ : Fin (n + 1)) =
            (⟨n - 1 - i, hlt⟩ : Fin n).castSucc := by
          ext; simp only [Fin.val_castSucc]; omega
        rw [heq, Fin.snoc_castSucc]
      · omega
      · omega
      · rfl

private theorem ringTermOfTerm_evalK {K : Type*} [CommRing K] {n : ℕ}
    (t : Language.ring.Term (Empty ⊕ Fin n)) (xs : Fin n → K) :
    (ringTermOfTerm t).evalK (envOf xs) = t.realize (Sum.elim Empty.elim xs) := by
  induction t with
  | var v =>
      rcases v with e | i
      · exact e.elim
      · simp only [ringTermOfTerm, RingTerm.evalK, envOf, Term.realize, Sum.elim_inr]
        have hlt : n - 1 - i.val < n := by omega
        rw [dite_eq_left hlt]
        congr 1; ext; dsimp only; omega
  | func f ts ih =>
      cases f with
      | add =>
          simp only [ringTermOfTerm, RingTerm.evalK, ih, Term.realize]
          exact (CompatibleRing.funMap_add (R := K) fun i => (ts i).realize (Sum.elim Empty.elim xs)).symm
      | mul =>
          simp only [ringTermOfTerm, RingTerm.evalK, ih, Term.realize]
          exact (CompatibleRing.funMap_mul (R := K) fun i => (ts i).realize (Sum.elim Empty.elim xs)).symm
      | neg =>
          simp only [ringTermOfTerm, RingTerm.evalK, ih, Term.realize]
          exact (CompatibleRing.funMap_neg (R := K) fun i => (ts i).realize (Sum.elim Empty.elim xs)).symm
      | zero =>
          simp only [ringTermOfTerm, RingTerm.evalK, Term.realize]
          exact (CompatibleRing.funMap_zero (R := K) _).symm
      | one =>
          simp only [ringTermOfTerm, RingTerm.evalK, Term.realize]
          exact (CompatibleRing.funMap_one (R := K) _).symm

private theorem ringFormOfBoundedFormula_eval_iff {K : Type*} [CommRing K] {n : ℕ}
    (φ : Language.ring.BoundedFormula Empty n) (xs : Fin n → K) :
    (ringFormOfBoundedFormula φ).eval (envOf xs) ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum =>
      simp [ringFormOfBoundedFormula, RingForm.eval, BoundedFormula.Realize]
  | equal t₁ t₂ =>
      simp only [ringFormOfBoundedFormula, RingForm.eval, ringTermOfTerm_evalK]
      rfl
  | rel R _ =>
      exact R.elim
  | imp φ ψ ihφ ihψ =>
      simp only [ringFormOfBoundedFormula, RingForm.eval, ihφ, ihψ, BoundedFormula.realize_imp]
      tauto
  | all φ ih =>
      simp only [ringFormOfBoundedFormula, RingForm.eval, BoundedFormula.realize_all,
        consEnv_envOf, ih]

private theorem ringFormOfSentence_eval_iff {K : Type*} [CommRing K] (φ : Language.ring.Sentence) :
    (ringFormOfBoundedFormula φ).eval (K := K) (fun _ => 0) ↔ K ⊨ φ := by
  rw [← envOf_zero (K := K) default, ringFormOfBoundedFormula_eval_iff]
  change BoundedFormula.Realize φ Empty.elim default ↔ BoundedFormula.Realize φ default default
  rw [Subsingleton.elim (default : Empty → K) Empty.elim]

/-- Computable decision procedure for the theory of all finite fields (Ax 1968). -/
def dp : Theories.SetDecisionProcedure
    {φ : Language.ring.Sentence | ∀ (K : Type) [Field K] [Finite K], K ⊨ φ} where
  run φ := some (decideFinFieldsTower' (ringFormOfBoundedFormula φ))
  sound φ b hb := by
    cases hb
    simp only [Set.mem_ofPred_eq]
    rw [decideFinFieldsTower'_iff]
    constructor
    · intro h K _ _
      exact (ringFormOfSentence_eval_iff φ).mpr (h K)
    · intro h K _ _
      let _ : Fintype K := Fintype.ofFinite K
      exact (ringFormOfSentence_eval_iff φ).mp (h K)

theorem dp_isComplete : dp.IsComplete := fun _ => rfl

end FODecide.FinFields
