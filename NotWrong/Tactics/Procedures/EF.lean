/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Back-and-forth systems and finite structures

* `EF.agree`: if two structures are related by a back-and-forth system of depth `k` (an
  Ehrenfeucht–Fraïssé game that the duplicator wins in `k` rounds), they satisfy the same formulas
  of quantifier depth at most `k`.
* `EF.decRealize`: in a finite structure with decidable equality and relations, whether a formula
  holds is decided by a computable function.
-/

@[expose] public section

namespace FODecide.EF

open FirstOrder FirstOrder.Language Structure

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-- The quantifier depth of a formula. -/
def depth {α : Type*} : {n : ℕ} → L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (depth φ) (depth ψ)
  | _, .all φ => depth φ + 1

variable {M N : Type*} [L.Structure M] [L.Structure N]

/-- A back-and-forth system of tuples: related tuples satisfy the same atomic formulas, and at
depth `k + 1` each new element on one side can be matched on the other, staying related at depth
`k`. -/
structure BackForth (R : ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop) : Prop where
  term : ∀ {k n} {xs : Fin n → M} {ys : Fin n → N}, R k xs ys →
    ∀ t₁ t₂ : L.Term (Empty ⊕ Fin n),
      (t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) ↔
        t₁.realize (Sum.elim Empty.elim ys) = t₂.realize (Sum.elim Empty.elim ys))
  rel : ∀ {k n} {xs : Fin n → M} {ys : Fin n → N}, R k xs ys →
    ∀ {l} (r : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)),
      (RelMap r (fun i => (ts i).realize (Sum.elim Empty.elim xs)) ↔
        RelMap r (fun i => (ts i).realize (Sum.elim Empty.elim ys)))
  forth : ∀ {k n} {xs : Fin n → M} {ys : Fin n → N}, R (k + 1) xs ys →
    ∀ x, ∃ y, R k (Fin.snoc xs x) (Fin.snoc ys y)
  back : ∀ {k n} {xs : Fin n → M} {ys : Fin n → N}, R (k + 1) xs ys →
    ∀ y, ∃ x, R k (Fin.snoc xs x) (Fin.snoc ys y)

theorem BackForth.agree {R : ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop}
    (hR : BackForth (L := L) R) {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ {k} {xs : Fin n → M} {ys : Fin n → N}, depth φ ≤ k → R k xs ys →
      (φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys) := by
  induction φ with
  | falsum => intros; exact Iff.rfl
  | equal t₁ t₂ => intro k xs ys _ h; exact hR.term h t₁ t₂
  | rel r ts => intro k xs ys _ h; exact hR.rel h r ts
  | imp φ ψ ihφ ihψ =>
    intro k xs ys hd h
    simp only [depth, max_le_iff] at hd
    simp only [BoundedFormula.realize_imp]
    rw [ihφ hd.1 h, ihψ hd.2 h]
  | all φ ih =>
    intro k xs ys hd h
    simp only [depth] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hx y
      obtain ⟨x, hxy⟩ := hR.back h y
      exact (ih (by omega) hxy).1 (hx x)
    · intro hy x
      obtain ⟨y, hxy⟩ := hR.forth h x
      exact (ih (by omega) hxy).2 (hy y)

theorem BackForth.agree_sentence {R : ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop}
    (hR : BackForth (L := L) R) (φ : L.Sentence) {k : ℕ} (hd : depth φ ≤ k)
    (h : R k (default : Fin 0 → M) (default : Fin 0 → N)) : M ⊨ φ ↔ N ⊨ φ := by
  have := hR.agree φ hd h
  change BoundedFormula.Realize φ default default ↔ BoundedFormula.Realize φ default default
  rwa [Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Empty → N) Empty.elim]

/-! ### Finite structures -/

/-- Whether a formula holds in a finite structure, decided by recursion on the formula. -/
def decRealize [Fintype M] [DecidableEq M] [∀ l (r : L.Relations l) (xs : Fin l → M), Decidable (RelMap r xs)]
    {α : Type*} (v : α → M) : {n : ℕ} → (φ : L.BoundedFormula α n) → (xs : Fin n → M) →
    Decidable (φ.Realize v xs)
  | _, .falsum, _ => isFalse fun h => h
  | _, .equal t₁ t₂, xs =>
    decidable_of_iff (t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)) Iff.rfl
  | _, .rel r ts, xs =>
    decidable_of_iff (RelMap r fun i => (ts i).realize (Sum.elim v xs)) Iff.rfl
  | _, .imp φ ψ, xs =>
    haveI := decRealize v φ xs
    haveI := decRealize v ψ xs
    decidable_of_iff (φ.Realize v xs → ψ.Realize v xs) Iff.rfl
  | _, .all φ, xs =>
    haveI := fun x => decRealize v φ (Fin.snoc xs x)
    decidable_of_iff (∀ x, φ.Realize v (Fin.snoc xs x)) Iff.rfl

/-- Whether a sentence holds in a finite structure. -/
def evalSentence (M : Type*) [L.Structure M] [Fintype M] [DecidableEq M]
    [∀ l (r : L.Relations l) (xs : Fin l → M), Decidable (RelMap r xs)] (φ : L.Sentence) : Bool :=
  @decide _ (decRealize (Empty.elim : Empty → M) φ default)

theorem evalSentence_iff [Fintype M] [DecidableEq M]
    [∀ l (r : L.Relations l) (xs : Fin l → M), Decidable (RelMap r xs)] (φ : L.Sentence) :
    evalSentence M φ = true ↔ M ⊨ φ := by
  rw [evalSentence, @decide_eq_true_iff _ (decRealize _ _ _)]
  change _ ↔ BoundedFormula.Realize φ default default
  rw [Subsingleton.elim (default : Empty → M) Empty.elim]

end FODecide.EF
