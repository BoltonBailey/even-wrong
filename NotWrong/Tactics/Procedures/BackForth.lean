/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.Tactics.DecisionProcedure

/-!
# Deciding structures with back-and-forth systems

A *back-and-forth system* between `L`-structures `M` and `N` is a family of relations `E k` between
`n`-tuples of `M` and of `N` (the positions after which `k` rounds of the Ehrenfeucht–Fraïssé game
can still be survived) such that related tuples satisfy the same atomic formulas and every move
in one structure can be answered in the other. Related tuples then satisfy the same formulas of
quantifier depth at most `k` (`BackForth.realize_iff`).

If moreover every new element `x` of `M` can be answered, in a back-and-forth system from `M` to
itself, by an element of a computable finite list of candidates, then evaluating sentences with
quantifiers ranging over the candidates decides `M` (`DecisionProcedure.ofBackForth`).
-/

@[expose] public section

namespace FODecide

open FirstOrder FirstOrder.Language Structure

universe u v w w'

variable {L : FirstOrder.Language.{u, v}}

/-- The quantifier depth of a formula. -/
def qdepth {α : Type*} : ∀ {n}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (qdepth φ) (qdepth ψ)
  | _, .all φ => qdepth φ + 1

/-- The value of a term with no free variables other than the bound ones `xs`. -/
abbrev tval {M : Type*} [L.Structure M] {n : ℕ} (xs : Fin n → M) (t : L.Term (Empty ⊕ Fin n)) :
    M :=
  t.realize (Sum.elim Empty.elim xs)

/-- A back-and-forth system between `M` and `N`. -/
structure BackForth (L : FirstOrder.Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] where
  /-- `E k n xs ys`: the tuples `xs` and `ys` survive `k` more rounds. -/
  E : ℕ → ∀ n, (Fin n → M) → (Fin n → N) → Prop
  eq_iff : ∀ k n xs ys, E k n xs ys → ∀ t₁ t₂ : L.Term (Empty ⊕ Fin n),
    tval xs t₁ = tval xs t₂ ↔ tval ys t₁ = tval ys t₂
  rel_iff : ∀ k n xs ys, E k n xs ys →
    ∀ l (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)),
    RelMap R (fun i => tval xs (ts i)) ↔ RelMap R (fun i => tval ys (ts i))
  forth : ∀ k n xs ys, E (k + 1) n xs ys → ∀ x, ∃ y, E k (n + 1) (Fin.snoc xs x) (Fin.snoc ys y)
  back : ∀ k n xs ys, E (k + 1) n xs ys → ∀ y, ∃ x, E k (n + 1) (Fin.snoc xs x) (Fin.snoc ys y)

namespace BackForth

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Tuples related by `E k` satisfy the same formulas of quantifier depth at most `k`. -/
theorem realize_iff (bf : BackForth L M N) (v : Empty → M) (w : Empty → N) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (k : ℕ) (xs : Fin n → M) (ys : Fin n → N)
    (hk : qdepth φ ≤ k) (h : bf.E k n xs ys) : φ.Realize v xs ↔ φ.Realize w ys := by
  have hv : v = Empty.elim := funext fun e => e.elim
  have hw : w = Empty.elim := funext fun e => e.elim
  subst hv hw
  induction φ generalizing k with
  | falsum => rfl
  | equal t₁ t₂ => exact bf.eq_iff k _ xs ys h t₁ t₂
  | rel R ts => exact bf.rel_iff k _ xs ys h _ R ts
  | imp φ ψ ihφ ihψ =>
    simp only [qdepth, max_le_iff] at hk
    simp only [BoundedFormula.realize_imp]
    exact imp_congr (ihφ k xs ys hk.1 h) (ihψ k xs ys hk.2 h)
  | all φ ih =>
    simp only [qdepth] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hx y
      obtain ⟨x, hxy⟩ := bf.back k _ xs ys h y
      exact (ih k _ _ (by omega) hxy).1 (hx x)
    · intro hy x
      obtain ⟨y, hxy⟩ := bf.forth k _ xs ys h x
      exact (ih k _ _ (by omega) hxy).2 (hy y)

/-- Structures with a back-and-forth system relating the empty tuples are elementarily
equivalent. -/
theorem realize_sentence_iff (bf : BackForth L M N) (h : ∀ k, bf.E k 0 default default)
    (φ : L.Sentence) : M ⊨ φ ↔ N ⊨ φ :=
  bf.realize_iff default default φ _ default default le_rfl (h _)

end BackForth

variable {M : Type w} [L.Structure M] [DecidableEq M]

/-- Evaluate a formula with the quantifier `∀ x` over a body of depth `k` ranging over
`cand k n xs`, where `xs` are the values of the earlier variables. `rel` decides the relation
symbols. -/
def evalBF (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ℕ → ∀ n, (Fin n → M) → List M) : ∀ {n}, L.BoundedFormula Empty n → (Fin n → M) → Bool
  | _, .falsum, _ => false
  | _, .equal t₁ t₂, xs => decide (tval xs t₁ = tval xs t₂)
  | _, .rel R ts, xs => rel R fun i => tval xs (ts i)
  | _, .imp φ ψ, xs => !evalBF rel cand φ xs || evalBF rel cand ψ xs
  | n, .all φ, xs => (cand (qdepth φ) n xs).all fun x => evalBF rel cand φ (Fin.snoc xs x)

theorem evalBF_iff (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ℕ → ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ RelMap R xs)
    (bf : BackForth L M M)
    (hcand : ∀ k n (xs : Fin n → M) x, ∃ y ∈ cand k n xs,
      bf.E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y))
    (v : Empty → M) {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → M) :
    evalBF rel cand φ xs = true ↔ φ.Realize v xs := by
  have hv : v = Empty.elim := funext fun e => e.elim
  subst hv
  induction φ with
  | falsum => simp [evalBF, BoundedFormula.Realize]
  | equal t₁ t₂ => simp [evalBF, BoundedFormula.Realize]
  | rel R ts => simp [evalBF, BoundedFormula.Realize, hrel]
  | imp φ ψ ihφ ihψ =>
    simp only [evalBF, BoundedFormula.realize_imp, ← ihφ xs, ← ihψ xs]
    cases evalBF rel cand φ xs <;> simp
  | @all n φ ih =>
    simp only [evalBF, List.all_eq_true, BoundedFormula.realize_all]
    constructor
    · intro h x
      obtain ⟨y, hy, hxy⟩ := hcand (qdepth φ) n xs x
      exact (bf.realize_iff _ _ φ _ _ _ le_rfl hxy).2 ((ih _).1 (h y hy))
    · intro h x _
      exact (ih _).2 (h x)

/-- The decision procedure evaluating sentences with quantifiers ranging over candidates, justified
by a back-and-forth system. -/
def DecisionProcedure.ofBackForth (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ℕ → ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ RelMap R xs)
    (bf : BackForth L M M)
    (hcand : ∀ k n (xs : Fin n → M) x, ∃ y ∈ cand k n xs,
      bf.E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y)) :
    DecisionProcedure L M :=
  DecisionProcedure.ofBool (fun φ => evalBF rel cand φ default) fun φ =>
    (evalBF_iff rel cand hrel bf hcand default φ default).symm

theorem DecisionProcedure.ofBackForth_isComplete
    (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool) (cand : ℕ → ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ RelMap R xs)
    (bf : BackForth L M M)
    (hcand : ∀ k n (xs : Fin n → M) x, ∃ y ∈ cand k n xs,
      bf.E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y)) :
    (DecisionProcedure.ofBackForth rel cand hrel bf hcand).IsComplete :=
  DecisionProcedure.ofBool_isComplete _ _

/-! ### Systems that only respect small terms

In a language with function symbols the relations `E k` usually only preserve atomic formulas whose
terms are small (in `(ℕ, S, 0)`, tuples whose differences agree up to `2 ^ k` cannot tell
`x = S^m y` apart for large `m`). Such systems still decide the formulas whose terms are small. -/

/-- The depth of a term. -/
def tdepth {α : Type*} : L.Term α → ℕ
  | .var _ => 0
  | .func _ ts => (List.ofFn fun i => tdepth (ts i)).foldr max 0 + 1

/-- The largest depth of a term in a formula. -/
def fdepth {α : Type*} : ∀ {n}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => max (tdepth t₁) (tdepth t₂)
  | _, .rel _ ts => (List.ofFn fun i => tdepth (ts i)).foldr max 0
  | _, .imp φ ψ => max (fdepth φ) (fdepth ψ)
  | _, .all φ => fdepth φ

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem tdepth_le_of_func {α : Type*} {l : ℕ} {f : L.Functions l} {ts : Fin l → L.Term α}
    (i : Fin l) : tdepth (ts i) < tdepth (.func f ts) := by
  rw [tdepth]
  exact Nat.lt_succ_of_le (le_foldr_max (List.mem_ofFn.2 ⟨i, rfl⟩))

/-- A back-and-forth system between `M` and `N` respecting the terms of depth at most `m`. -/
structure BackForthBelow (L : FirstOrder.Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] (m : ℕ) where
  /-- `E k n xs ys`: the tuples `xs` and `ys` survive `k` more rounds. -/
  E : ℕ → ∀ n, (Fin n → M) → (Fin n → N) → Prop
  eq_iff : ∀ k n xs ys, E k n xs ys → ∀ t₁ t₂ : L.Term (Empty ⊕ Fin n),
    tdepth t₁ ≤ m → tdepth t₂ ≤ m → (tval xs t₁ = tval xs t₂ ↔ tval ys t₁ = tval ys t₂)
  rel_iff : ∀ k n xs ys, E k n xs ys →
    ∀ l (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)), (∀ i, tdepth (ts i) ≤ m) →
    (RelMap R (fun i => tval xs (ts i)) ↔ RelMap R (fun i => tval ys (ts i)))
  forth : ∀ k n xs ys, E (k + 1) n xs ys → ∀ x, ∃ y, E k (n + 1) (Fin.snoc xs x) (Fin.snoc ys y)
  back : ∀ k n xs ys, E (k + 1) n xs ys → ∀ y, ∃ x, E k (n + 1) (Fin.snoc xs x) (Fin.snoc ys y)

namespace BackForthBelow

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {m : ℕ}

/-- Tuples related by `E k` satisfy the same formulas of quantifier depth at most `k` with terms
of depth at most `m`. -/
theorem realize_iff (bf : BackForthBelow L M N m) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (hm : fdepth φ ≤ m) (k : ℕ) (xs : Fin n → M) (ys : Fin n → N)
    (hk : qdepth φ ≤ k) (h : bf.E k n xs ys) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys := by
  induction φ generalizing k with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [fdepth, max_le_iff] at hm
    exact bf.eq_iff k _ xs ys h t₁ t₂ hm.1 hm.2
  | rel R ts =>
    simp only [fdepth] at hm
    exact bf.rel_iff k _ xs ys h _ R ts fun i =>
      (le_foldr_max (List.mem_ofFn.2 ⟨i, rfl⟩)).trans hm
  | imp φ ψ ihφ ihψ =>
    simp only [qdepth, max_le_iff] at hk
    simp only [fdepth, max_le_iff] at hm
    simp only [BoundedFormula.realize_imp]
    exact imp_congr (ihφ hm.1 k xs ys hk.1 h) (ihψ hm.2 k xs ys hk.2 h)
  | all φ ih =>
    simp only [qdepth] at hk
    simp only [fdepth] at hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hx y
      obtain ⟨x, hxy⟩ := bf.back k _ xs ys h y
      exact (ih hm k _ _ (by omega) hxy).1 (hx x)
    · intro hy x
      obtain ⟨y, hxy⟩ := bf.forth k _ xs ys h x
      exact (ih hm k _ _ (by omega) hxy).2 (hy y)

end BackForthBelow

theorem evalBF_iff_below (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ℕ → ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ RelMap R xs)
    {m : ℕ} (bf : BackForthBelow L M M m)
    (hcand : ∀ k n (xs : Fin n → M) x, ∃ y ∈ cand k n xs,
      bf.E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y))
    {n : ℕ} (φ : L.BoundedFormula Empty n) (hm : fdepth φ ≤ m) (xs : Fin n → M) :
    evalBF rel cand φ xs = true ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum => simp [evalBF, BoundedFormula.Realize]
  | equal t₁ t₂ => simp [evalBF, BoundedFormula.Realize]
  | rel R ts => simp [evalBF, BoundedFormula.Realize, hrel]
  | imp φ ψ ihφ ihψ =>
    simp only [fdepth, max_le_iff] at hm
    simp only [evalBF, BoundedFormula.realize_imp, ← ihφ hm.1 xs, ← ihψ hm.2 xs]
    cases evalBF rel cand φ xs <;> simp
  | @all n φ ih =>
    simp only [fdepth] at hm
    simp only [evalBF, List.all_eq_true, BoundedFormula.realize_all]
    constructor
    · intro h x
      obtain ⟨y, hy, hxy⟩ := hcand (qdepth φ) n xs x
      exact (bf.realize_iff φ hm _ _ _ le_rfl hxy).2 ((ih hm _).1 (h y hy))
    · intro h x _
      exact (ih hm _).2 (h x)

/-- The decision procedure evaluating a sentence `φ` with quantifiers ranging over candidates,
justified by a back-and-forth system respecting the terms of depth `fdepth φ`. -/
def DecisionProcedure.ofBackForthBelow (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ℕ → ℕ → ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ RelMap R xs)
    (bf : ∀ m, BackForthBelow L M M m)
    (hcand : ∀ m k n (xs : Fin n → M) x, ∃ y ∈ cand m k n xs,
      (bf m).E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y)) :
    DecisionProcedure L M :=
  DecisionProcedure.ofBool (fun φ => evalBF rel (cand (fdepth φ)) φ default) fun φ => by
    rw [evalBF_iff_below rel _ hrel (bf (fdepth φ)) (hcand _) φ le_rfl default]
    change BoundedFormula.Realize φ default default ↔ _
    rw [Subsingleton.elim (default : Empty → M) Empty.elim]

theorem DecisionProcedure.ofBackForthBelow_isComplete
    (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ℕ → ℕ → ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ RelMap R xs)
    (bf : ∀ m, BackForthBelow L M M m)
    (hcand : ∀ m k n (xs : Fin n → M) x, ∃ y ∈ cand m k n xs,
      (bf m).E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y)) :
    (DecisionProcedure.ofBackForthBelow rel cand hrel bf hcand).IsComplete :=
  DecisionProcedure.ofBool_isComplete _ _

end FODecide
