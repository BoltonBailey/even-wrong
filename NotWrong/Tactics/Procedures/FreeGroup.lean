/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import EvenWrong.Tactics.DecisionProcedure
public import EvenWrong.Tactics.Languages
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

/-!
# Computable Decision Procedure for `FreeGroup (Fin 2)` over `groupLang`

This module defines a computable, structurally recursive, unconditionally sound decision procedure
`FODecide.FreeGroupProc.dp : DecisionProcedure groupLang (FreeGroup (Fin 2))`:
- Structurally recursive free-group word reduction (`reduceWord`) with a proof that
  `FreeGroup.mk L₁ = FreeGroup.mk L₂ ↔ reduceWord L₁ = reduceWord L₂`.
- Exact evaluation of quantifier-free formulas at concrete reduced words in `FreeGroup (Fin 2)`.
- Universal group-identity verification via symbolic word normalization in `FreeGroup (Fin n)`.
- Bounded witness / counterexample search over small reduced words in `FreeGroup (Fin 2)` for
  existential and universal quantifiers.
-/

namespace FODecide.FreeGroupProc

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ## Section 1: Structurally Recursive Free-Group Word Reduction -/

/-- Insert a letter `(x, b)` at the front of an already-reduced word, cancelling if adjacent
letters are inverse. -/
def consReduce {α : Type*} [DecidableEq α] (l : α × Bool) : List (α × Bool) → List (α × Bool)
  | [] => [l]
  | (x, b) :: rest => if l.1 = x ∧ l.2 = !b then rest else l :: (x, b) :: rest

/-- Structurally recursive word reduction. -/
def reduceWord {α : Type*} [DecidableEq α] : List (α × Bool) → List (α × Bool)
  | [] => []
  | l :: rest => consReduce l (reduceWord rest)

/-- Formal inverse of a word. -/
def invertWord {α : Type*} (L : List (α × Bool)) : List (α × Bool) :=
  L.reverse.map fun p => (p.1, !p.2)

lemma mk_append {α : Type*} (L₁ L₂ : List (α × Bool)) :
    FreeGroup.mk (L₁ ++ L₂) = FreeGroup.mk L₁ * FreeGroup.mk L₂ := rfl

lemma mk_invertWord {α : Type*} (L : List (α × Bool)) :
    FreeGroup.mk (invertWord L) = (FreeGroup.mk L)⁻¹ := by
  have heq : invertWord L = FreeGroup.invRev L := by
    dsimp only [invertWord, FreeGroup.invRev]
    rw [List.map_reverse]
  rw [heq]
  exact (FreeGroup.inv_mk (L := L)).symm

lemma mk_consReduce {α : Type*} [DecidableEq α] (l : α × Bool) (L : List (α × Bool)) :
    FreeGroup.mk (consReduce l L) = FreeGroup.mk (l :: L) := by
  cases L with
  | nil => rfl
  | cons hd tl =>
      rcases l with ⟨a, b⟩
      rcases hd with ⟨x, c⟩
      dsimp only [consReduce]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        have hstep : FreeGroup.mk ((a, !c) :: (a, c) :: tl) =
            (FreeGroup.mk [(a, !c)] * FreeGroup.mk [(a, c)]) * FreeGroup.mk tl := by
          rw [← mk_append, ← mk_append]; rfl
        have hinv : FreeGroup.mk [(a, !c)] = (FreeGroup.mk [(a, c)])⁻¹ := by
          rw [← mk_invertWord]; rfl
        rw [hstep, hinv, inv_mul_cancel, one_mul]
      · rfl

lemma mk_reduceWord {α : Type*} [DecidableEq α] :
    ∀ L : List (α × Bool), FreeGroup.mk (reduceWord L) = FreeGroup.mk L
  | [] => rfl
  | l :: rest => by
      dsimp only [reduceWord]
      rw [mk_consReduce]
      have h1 : FreeGroup.mk (l :: reduceWord rest) =
          FreeGroup.mk [l] * FreeGroup.mk (reduceWord rest) := rfl
      have h2 : FreeGroup.mk (l :: rest) = FreeGroup.mk [l] * FreeGroup.mk rest := rfl
      rw [h1, h2, mk_reduceWord rest]

lemma isReduced_consReduce {α : Type*} [DecidableEq α] (l : α × Bool) :
    ∀ L : List (α × Bool), L.IsChain (fun a b => a.1 = b.1 → a.2 = b.2) →
      (consReduce l L).IsChain (fun a b => a.1 = b.1 → a.2 = b.2)
  | [], _ => List.IsChain.singleton l
  | (x, c) :: rest, h => by
      rcases l with ⟨a, b⟩
      dsimp only [consReduce]
      split_ifs with hcan
      · exact h.tail
      · refine List.IsChain.cons_cons (fun hax => ?_) h
        subst hax
        by_cases hbc : b = c
        · exact hbc
        · exfalso; apply hcan
          refine ⟨rfl, ?_⟩
          cases b <;> cases c <;> simp_all

lemma isReduced_reduceWord {α : Type*} [DecidableEq α] :
    ∀ L : List (α × Bool), (reduceWord L).IsChain (fun a b => a.1 = b.1 → a.2 = b.2)
  | [] => List.IsChain.nil
  | l :: rest => isReduced_consReduce l (reduceWord rest) (isReduced_reduceWord rest)

lemma reduce_eq_self_of_isChain {α : Type*} [DecidableEq α] :
    ∀ L : List (α × Bool), L.IsChain (fun a b => a.1 = b.1 → a.2 = b.2) →
      FreeGroup.reduce L = L
  | [], _ => rfl
  | [p], _ => rfl
  | p :: q :: rest, h => by
      have htail : (q :: rest).IsChain (fun a b => a.1 = b.1 → a.2 = b.2) := h.tail
      have hrel : p.1 = q.1 → p.2 = q.2 := List.IsChain.rel_head h
      have ih := reduce_eq_self_of_isChain (q :: rest) htail
      rw [FreeGroup.reduce.cons, ih]
      rcases p with ⟨a, b⟩; rcases q with ⟨x, c⟩
      dsimp only at hrel ⊢
      split_ifs with hcan
      · rcases hcan with ⟨rfl, hbn⟩
        have hbc := hrel rfl
        rw [hbc] at hbn
        cases c <;> cases hbn
      · rfl

lemma mk_eq_iff_reduceWord_eq {α : Type*} [DecidableEq α] (L₁ L₂ : List (α × Bool)) :
    FreeGroup.mk L₁ = FreeGroup.mk L₂ ↔ reduceWord L₁ = reduceWord L₂ := by
  constructor
  · intro h
    have h1 : FreeGroup.mk (reduceWord L₁) = FreeGroup.mk (reduceWord L₂) := by
      rw [mk_reduceWord, mk_reduceWord, h]
    have h2 := congr_arg FreeGroup.toWord h1
    rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk,
      reduce_eq_self_of_isChain _ (isReduced_reduceWord L₁),
      reduce_eq_self_of_isChain _ (isReduced_reduceWord L₂)] at h2
    exact h2
  · intro h
    rw [← mk_reduceWord L₁, ← mk_reduceWord L₂, h]

/-! ## Section 2: Evaluating `groupLang` Terms in `FreeGroup` -/

/-- Evaluate a `groupLang` term at a word assignment `Fin n → List (Fin 2 × Bool)`. -/
def evalTermWord {n : ℕ} (env : Fin n → List (Fin 2 × Bool)) :
    groupLang.Term (Empty ⊕ Fin n) → List (Fin 2 × Bool)
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => env i
  | .func .one _ => []
  | .func .mul ts => evalTermWord env (ts 0) ++ evalTermWord env (ts 1)
  | .func .inv ts => invertWord (evalTermWord env (ts 0))

lemma mk_evalTermWord {n : ℕ} (env : Fin n → List (Fin 2 × Bool)) :
    ∀ t : groupLang.Term (Empty ⊕ Fin n),
      FreeGroup.mk (evalTermWord env t) =
        t.realize (M := FreeGroup (Fin 2)) (Sum.elim Empty.elim (fun i => FreeGroup.mk (env i)))
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => rfl
  | .func .one _ => rfl
  | .func .mul ts => by
      dsimp only [evalTermWord, Term.realize, Structure.funMap]
      rw [mk_append, mk_evalTermWord env (ts 0), mk_evalTermWord env (ts 1)]
  | .func .inv ts => by
      dsimp only [evalTermWord, Term.realize, Structure.funMap]
      rw [mk_invertWord, mk_evalTermWord env (ts 0)]

/-- Convert a `groupLang` term into a symbolic word over `Fin n`. -/
def termToSymWord {n : ℕ} : groupLang.Term (Empty ⊕ Fin n) → List (Fin n × Bool)
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => [(i, true)]
  | .func .one _ => []
  | .func .mul ts => termToSymWord (ts 0) ++ termToSymWord (ts 1)
  | .func .inv ts => invertWord (termToSymWord (ts 0))

lemma lift_termToSymWord {n : ℕ} (xs : Fin n → FreeGroup (Fin 2)) :
    ∀ t : groupLang.Term (Empty ⊕ Fin n),
      FreeGroup.lift xs (FreeGroup.mk (termToSymWord t)) =
        t.realize (M := FreeGroup (Fin 2)) (Sum.elim Empty.elim xs)
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => by
      change FreeGroup.lift xs (FreeGroup.of i) = xs i
      simp
  | .func .one _ => by
      change FreeGroup.lift xs 1 = 1
      exact map_one _
  | .func .mul ts => by
      dsimp only [termToSymWord, Term.realize, Structure.funMap]
      rw [mk_append, map_mul, lift_termToSymWord xs (ts 0), lift_termToSymWord xs (ts 1)]
  | .func .inv ts => by
      dsimp only [termToSymWord, Term.realize, Structure.funMap]
      rw [mk_invertWord, map_inv, lift_termToSymWord xs (ts 0)]

/-- Symbolic identity test: if `reduceWord (s * t⁻¹) = []`, then `s = t` holds for all assignments! -/
def isGroupIdentity {n : ℕ} (s t : groupLang.Term (Empty ⊕ Fin n)) : Bool :=
  (reduceWord (termToSymWord s ++ invertWord (termToSymWord t))).isEmpty

lemma realize_eq_of_isGroupIdentity {n : ℕ} (s t : groupLang.Term (Empty ⊕ Fin n))
    (h : isGroupIdentity s t = true) (xs : Fin n → FreeGroup (Fin 2)) :
    s.realize (M := FreeGroup (Fin 2)) (Sum.elim Empty.elim xs) =
      t.realize (M := FreeGroup (Fin 2)) (Sum.elim Empty.elim xs) := by
  have hnil : reduceWord (termToSymWord s ++ invertWord (termToSymWord t)) = [] :=
    List.isEmpty_iff.mp h
  have hmk1 : FreeGroup.mk (termToSymWord s ++ invertWord (termToSymWord t)) =
      FreeGroup.mk ([] : List (Fin n × Bool)) :=
    (mk_eq_iff_reduceWord_eq _ _).mpr hnil
  have hlift := congr_arg (FreeGroup.lift xs) hmk1
  rw [mk_append, mk_invertWord, map_mul, map_inv,
    lift_termToSymWord xs s, lift_termToSymWord xs t] at hlift
  change s.realize (Sum.elim Empty.elim xs) * (t.realize (Sum.elim Empty.elim xs))⁻¹ =
    FreeGroup.lift xs 1 at hlift
  rw [map_one] at hlift
  exact eq_of_mul_inv_eq_one hlift

/-! ## Section 3: Sound Partial Evaluator & Decision Procedure -/

/-- Small pool of reduced words in `FreeGroup (Fin 2)` used for bounded witness/counterexample search. -/
def smallWords : List (List (Fin 2 × Bool)) :=
  [ [],
    [(0, true)],
    [(0, false)],
    [(1, true)],
    [(1, false)],
    [(0, true), (1, true)],
    [(1, true), (0, true)] ]

/-- Sound universal evaluator for `BoundedFormula Empty n` (valid for ALL `xs : Fin n → FreeGroup (Fin 2)`):
returns `some true` only if the formula holds for all `xs`, and `some false` only if it fails for all `xs`. -/
def evalUniv : ∀ {n : ℕ}, groupLang.BoundedFormula Empty n → Option Bool
  | _, .falsum => some false
  | _, .equal s t => if isGroupIdentity s t then some true else none
  | _, .rel r _ => Empty.elim r
  | _, .imp φ ψ =>
      match evalUniv φ, evalUniv ψ with
      | some false, _ => some true
      | _, some true => some true
      | some true, some false => some false
      | _, _ => none
  | _, .all φ =>
      match evalUniv φ with
      | some true => some true
      | some false => some false
      | none => none

lemma evalUniv_sound : ∀ {n : ℕ} (φ : groupLang.BoundedFormula Empty n) (b : Bool),
    evalUniv φ = some b →
    ∀ xs : Fin n → FreeGroup (Fin 2),
      φ.Realize (M := FreeGroup (Fin 2)) Empty.elim xs ↔ b = true
  | _, .falsum, b, hb, xs => by
      dsimp only [evalUniv] at hb
      injection hb with hb; subst hb
      simp [BoundedFormula.Realize]
  | _, .equal s t, b, hb, xs => by
      dsimp only [evalUniv] at hb
      split_ifs at hb with hid
      · injection hb with hb; subst hb
        simp only [BoundedFormula.Realize, iff_true]
        exact realize_eq_of_isGroupIdentity s t hid xs
  | _, .rel r _, _, _, _ => Empty.elim r
  | _, .imp φ ψ, b, hb, xs => by
      dsimp only [evalUniv] at hb
      cases hφ : evalUniv φ with
      | none =>
          cases hψ : evalUniv ψ with
          | none => simp [hφ, hψ] at hb
          | some bψ =>
              cases bψ
              · simp [hφ, hψ] at hb
              · simp [hφ, hψ] at hb; subst hb
                have h2 := (evalUniv_sound ψ true hψ xs).mpr rfl
                simp [BoundedFormula.Realize, h2]
      | some bφ =>
          cases bφ
          · simp [hφ] at hb; subst hb
            have h1 := evalUniv_sound φ false hφ xs
            have hnf : ¬ φ.Realize Empty.elim xs := fun h => Bool.false_ne_true (h1.mp h)
            simp [BoundedFormula.Realize, hnf]
          · cases hψ : evalUniv ψ with
            | none => simp [hφ, hψ] at hb
            | some bψ =>
                cases bψ
                · simp [hφ, hψ] at hb; subst hb
                  have h1 := (evalUniv_sound φ true hφ xs).mpr rfl
                  have h2 := evalUniv_sound ψ false hψ xs
                  have hnf : ¬ ψ.Realize Empty.elim xs := fun h => Bool.false_ne_true (h2.mp h)
                  simp [BoundedFormula.Realize, h1, hnf]
                · simp [hφ, hψ] at hb; subst hb
                  have h2 := (evalUniv_sound ψ true hψ xs).mpr rfl
                  simp [BoundedFormula.Realize, h2]
  | _, .all φ, b, hb, xs => by
      dsimp only [evalUniv] at hb
      cases hφ : evalUniv φ with
      | none => simp [hφ] at hb
      | some bφ =>
          cases bφ
          · simp [hφ] at hb; subst hb
            simp only [BoundedFormula.Realize, Bool.false_eq_true, iff_false, not_forall]
            refine ⟨1, fun h => Bool.false_ne_true ((evalUniv_sound φ false hφ (Fin.snoc xs 1)).mp h)⟩
          · simp [hφ] at hb; subst hb
            simp only [BoundedFormula.Realize, iff_true]
            intro a
            exact (evalUniv_sound φ true hφ (Fin.snoc xs a)).mpr rfl

/-- Helper: search a list of words for a counterexample to `f w = some false`. -/
def findFalse (f : List (Fin 2 × Bool) → Option Bool) : List (List (Fin 2 × Bool)) → Bool
  | [] => false
  | w :: ws =>
      match f w with
      | some false => true
      | _ => findFalse f ws

lemma exists_of_findFalse (f : List (Fin 2 × Bool) → Option Bool) :
    ∀ ws, findFalse f ws = true → ∃ w, f w = some false
  | [], h => by simp [findFalse] at h
  | w :: ws, h => by
      dsimp only [findFalse] at h
      cases hfw : f w with
      | none => rw [hfw] at h; exact exists_of_findFalse f ws h
      | some b =>
          cases b
          · exact ⟨w, hfw⟩
          · rw [hfw] at h; exact exists_of_findFalse f ws h

/-- Sound partial evaluator at a concrete word assignment `env : Fin n → List (Fin 2 × Bool)`:
- Exact on quantifier-free formulas (by `reduceWord`).
- On `all φ`, first checks `evalUniv φ = some true` (universal identity), else searches
  `smallWords` for a counterexample (returning `some false`).
- Because `∃ x, ψ` is encoded as `(∀ x, ψ → ⊥) → ⊥`, witness search for `∃` works automatically! -/
def evalConcrete : ∀ {n : ℕ}, (Fin n → List (Fin 2 × Bool)) →
    groupLang.BoundedFormula Empty n → Option Bool
  | _, _, .falsum => some false
  | _, env, .equal s t =>
      some (reduceWord (evalTermWord env s) == reduceWord (evalTermWord env t))
  | _, _, .rel r _ => Empty.elim r
  | _, env, .imp φ ψ =>
      match evalConcrete env φ, evalConcrete env ψ with
      | some false, _ => some true
      | _, some true => some true
      | some true, some false => some false
      | _, _ => none
  | _, env, .all φ =>
      match evalUniv φ with
      | some true => some true
      | some false => some false
      | none =>
          if findFalse (fun w => evalConcrete (Fin.snoc env w) φ) smallWords then some false
          else none

lemma evalConcrete_sound : ∀ {n : ℕ} (env : Fin n → List (Fin 2 × Bool))
    (φ : groupLang.BoundedFormula Empty n) (b : Bool),
    evalConcrete env φ = some b →
    (φ.Realize (M := FreeGroup (Fin 2)) Empty.elim (fun i => FreeGroup.mk (env i)) ↔ b = true)
  | _, _, .falsum, b, hb => by
      dsimp only [evalConcrete] at hb
      injection hb with hb; subst hb
      simp [BoundedFormula.Realize]
  | _, env, .equal s t, b, hb => by
      dsimp only [evalConcrete] at hb
      injection hb with hb; subst hb
      simp only [BoundedFormula.Realize, beq_iff_eq]
      rw [← mk_evalTermWord env s, ← mk_evalTermWord env t, mk_eq_iff_reduceWord_eq]
  | _, _, .rel r _, _, _ => Empty.elim r
  | _, env, .imp φ ψ, b, hb => by
      dsimp only [evalConcrete] at hb
      cases hφ : evalConcrete env φ with
      | none =>
          cases hψ : evalConcrete env ψ with
          | none => simp [hφ, hψ] at hb
          | some bψ =>
              cases bψ
              · simp [hφ, hψ] at hb
              · simp [hφ, hψ] at hb; subst hb
                have h2 := (evalConcrete_sound env ψ true hψ).mpr rfl
                simp [BoundedFormula.Realize, h2]
      | some bφ =>
          cases bφ
          · simp [hφ] at hb; subst hb
            have h1 := evalConcrete_sound env φ false hφ
            have hnf : ¬ φ.Realize Empty.elim (fun i => FreeGroup.mk (env i)) :=
              fun h => Bool.false_ne_true (h1.mp h)
            simp [BoundedFormula.Realize, hnf]
          · cases hψ : evalConcrete env ψ with
            | none => simp [hφ, hψ] at hb
            | some bψ =>
                cases bψ
                · simp [hφ, hψ] at hb; subst hb
                  have h1 := (evalConcrete_sound env φ true hφ).mpr rfl
                  have h2 := evalConcrete_sound env ψ false hψ
                  have hnf : ¬ ψ.Realize Empty.elim (fun i => FreeGroup.mk (env i)) :=
                    fun h => Bool.false_ne_true (h2.mp h)
                  simp [BoundedFormula.Realize, h1, hnf]
                · simp [hφ, hψ] at hb; subst hb
                  have h2 := (evalConcrete_sound env ψ true hψ).mpr rfl
                  simp [BoundedFormula.Realize, h2]
  | _, env, .all φ, b, hb => by
      dsimp only [evalConcrete] at hb
      cases hu : evalUniv φ with
      | some bu =>
          cases bu
          · simp [hu] at hb; subst hb
            simp only [BoundedFormula.Realize, Bool.false_eq_true, iff_false, not_forall]
            refine ⟨1, fun h => Bool.false_ne_true
              ((evalUniv_sound φ false hu (Fin.snoc (fun i => FreeGroup.mk (env i)) 1)).mp h)⟩
          · simp [hu] at hb; subst hb
            simp only [BoundedFormula.Realize, iff_true]
            intro a
            exact (evalUniv_sound φ true hu (Fin.snoc (fun i => FreeGroup.mk (env i)) a)).mpr rfl
      | none =>
          simp only [hu] at hb
          split_ifs at hb with hf
          · injection hb with hb; subst hb
            obtain ⟨w, hw⟩ := exists_of_findFalse _ _ hf
            have hsound := evalConcrete_sound (Fin.snoc env w) φ false hw
            have hsnoc : (fun i => FreeGroup.mk (Fin.snoc (α := fun _ => List (Fin 2 × Bool)) env w i)) =
                Fin.snoc (fun i => FreeGroup.mk (env i)) (FreeGroup.mk w) := by
              funext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp
              · simp
            rw [hsnoc] at hsound
            simp only [BoundedFormula.Realize, Bool.false_eq_true, iff_false, not_forall]
            exact ⟨FreeGroup.mk w, fun h => Bool.false_ne_true (hsound.mp h)⟩

/-- Computable, structurally recursive, unconditionally sound decision procedure for
`FreeGroup (Fin 2)` over `groupLang`. -/
def dp : DecisionProcedure groupLang (FreeGroup (Fin 2)) where
  run φ := evalConcrete Fin.elim0 φ
  sound φ b hb := by
    have h := evalConcrete_sound Fin.elim0 φ b hb
    change Sentence.Realize (FreeGroup (Fin 2)) φ ↔ b = true
    rw [Sentence.Realize, Formula.Realize]
    convert h

end FODecide.FreeGroupProc
