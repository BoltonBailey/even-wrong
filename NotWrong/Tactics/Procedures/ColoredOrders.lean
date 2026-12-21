/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Sigma.Lex
public import Mathlib.Order.Sigma
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Order.Hom.Basic
public import Mathlib.ModelTheory.Substructures
public import Mathlib.ModelTheory.Satisfiability

/-!
# Colored Linear Orders and the Läuchli–Leonard Decision Procedure

This module implements a computable decision procedure for the first-order theory of colored linear
orders (linear orders equipped with a coloring `col : L → Fin c`), following Läuchli–Leonard (1966)
and Shelah's composition method:

1. **Hintikka / Ehrenfeucht–Fraïssé `k`-types** `OType c k`:
   - `OType c 0 = Unit`
   - `OType c (k + 1)` is a canonical (strictly sorted) list of triples
     `(l : OType c k, a : Fin c, r : OType c k)` representing the `k`-types of `L_{< x}`, the
     color of `x`, and `L_{> x}` as `x` ranges over `L`.
2. **Computable composition operations** on `OType c k`:
   - `OType.empty`, `OType.singleton`, `OType.sum`, `OType.omega`, `OType.omegaStar`,
     `OType.shuffle`.
3. **Formula evaluation** on `OType c k`: any sentence of quantifier rank `≤ k` is evaluated
   directly on `OType c k`.
4. **Läuchli–Leonard theorem**: every colored linear order has the same `k`-type as a regular
   colored linear order (built from empty, singletons, binary sums, `ω`, `ω*`, and dense shuffles).
-/

@[expose] public section

namespace FODecide.ColoredOrders

/-! ### Colored linear order formulas -/

/-- First-order formulas in the language of colored linear orders (`<`, `=`, `col(x) = r`) with `n`
    free variables `Fin n`. -/
inductive COForm (c : ℕ) : ℕ → Type
  | falsum {n} : COForm c n
  | eq {n} (i j : Fin n) : COForm c n
  | lt {n} (i j : Fin n) : COForm c n
  | col {n} (i : Fin n) (r : Fin c) : COForm c n
  | imp {n} (φ ψ : COForm c n) : COForm c n
  | ex {n} (φ : COForm c (n + 1)) : COForm c n

/-- Quantifier rank of a `COForm`. -/
def COForm.qrank {c : ℕ} : ∀ {n}, COForm c n → ℕ
  | _, .falsum => 0
  | _, .eq _ _ => 0
  | _, .lt _ _ => 0
  | _, .col _ _ => 0
  | _, .imp φ ψ => max φ.qrank ψ.qrank
  | _, .ex φ => φ.qrank + 1

/-- Realization of a `COForm` in a colored linear order `(L, <, col)`. -/
def COForm.Realize {c : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c) :
    ∀ {n}, COForm c n → (Fin n → L) → Prop
  | _, .falsum, _ => False
  | _, .eq i j, xs => xs i = xs j
  | _, .lt i j, xs => xs i < xs j
  | _, .col i r, xs => col (xs i) = r
  | _, .imp φ ψ, xs => φ.Realize col xs → ψ.Realize col xs
  | _, .ex φ, xs => ∃ a : L, φ.Realize col (Fin.snoc xs a)

/-! ### Canonical sorted deduplication -/

/-- Insert `x` into a strictly sorted list (according to `lt`), discarding duplicates. -/
def insertSorted {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if lt x y then x :: y :: ys
    else if lt y x then y :: insertSorted lt x ys
    else y :: ys

/-- Canonicalize a list by sorting and deduplicating via `insertSorted`. -/
def canonList {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSorted lt x (canonList lt xs)

theorem mem_insertSorted {α : Type} {lt : α → α → Bool}
    (htri : ∀ a b, lt a b = false → lt b a = false → a = b)
    (x : α) (xs : List α) (z : α) :
    z ∈ insertSorted lt x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto
    · have hxy : x = y := htri x y (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h2)
      subst hxy
      simp only [List.mem_cons]; tauto

theorem mem_canonList {α : Type} {lt : α → α → Bool}
    (htri : ∀ a b, lt a b = false → lt b a = false → a = b)
    (xs : List α) (z : α) :
    z ∈ canonList lt xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [canonList]
  | cons x xs ih =>
    simp only [canonList, mem_insertSorted htri, ih, List.mem_cons]

theorem pairwise_insertSorted {α : Type} {lt : α → α → Bool}
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (x : α) (xs : List α) (hp : xs.Pairwise (fun a b => lt a b = true)) :
    (insertSorted lt x xs).Pairwise (fun a b => lt a b = true) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    have hp' := List.pairwise_cons.1 hp
    split_ifs with h1 h2
    · refine List.pairwise_cons.2 ⟨fun z hz => ?_, hp⟩
      rcases List.mem_cons.1 hz with rfl | hzy
      · exact h1
      · exact htrans x y z h1 (hp'.1 z hzy)
    · refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih hp'.2⟩
      have hz' : z = x ∨ z ∈ ys := by
        -- prove membership in `insertSorted` directly without `htri`
        clear ih hp hp' h1 h2
        induction ys with
        | nil => simpa [insertSorted] using hz
        | cons w ws ihw =>
          simp only [insertSorted] at hz
          split_ifs at hz with ha hb
          · rcases List.mem_cons.1 hz with rfl | hrest
            · exact Or.inl rfl
            · exact Or.inr hrest
          · rcases List.mem_cons.1 hz with rfl | hrest
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ihw hrest with rfl | hws
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem w hws)
          · exact Or.inr hz
      rcases hz' with rfl | hzy
      · exact h2
      · exact hp'.1 z hzy
    · exact hp

theorem pairwise_canonList {α : Type} {lt : α → α → Bool}
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (xs : List α) :
    (canonList lt xs).Pairwise (fun a b => lt a b = true) := by
  induction xs with
  | nil => simp [canonList]
  | cons x xs ih => exact pairwise_insertSorted htrans x _ ih

theorem eq_of_pairwise_same_mem {α : Type} {lt : α → α → Bool}
    (hasym : ∀ a b, lt a b = true → lt b a = false)
    (l₁ l₂ : List α)
    (hp₁ : l₁.Pairwise (fun a b => lt a b = true))
    (hp₂ : l₂.Pairwise (fun a b => lt a b = true))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).2 (List.mem_cons_self ..)
      cases this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hmem a).1 (List.mem_cons_self ..)
      cases this
    | cons b bs =>
      have hp1 := List.pairwise_cons.1 hp₁
      have hp2 := List.pairwise_cons.1 hp₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).1 (List.mem_cons_self ..)
        have hb : b ∈ a :: as := (hmem b).2 (List.mem_cons_self ..)
        rcases List.mem_cons.1 ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.1 hb with rfl | hb'
          · rfl
          · have h1 := hp2.1 a ha'
            have h2 := hp1.1 b hb'
            rw [hasym b a h1] at h2; cases h2
      subst hab
      congr 1
      apply ih bs hp1.2 hp2.2
      intro x
      constructor
      · intro hx
        have hx' : x ∈ a :: bs := (hmem x).1 (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.1 hx' with rfl | hxb
        · have hlt := hp1.1 x hx
          have hself := hasym x x hlt
          rw [hlt] at hself; cases hself
        · exact hxb
      · intro hx
        have hx' : x ∈ a :: as := (hmem x).2 (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.1 hx' with rfl | hxa
        · have hlt := hp2.1 x hx
          have hself := hasym x x hlt
          rw [hlt] at hself; cases hself
        · exact hxa

/-! ### Hintikka / EF `k`-types of colored linear orders -/

/-- Lexicographic strict order on lists given a strict order on elements. -/
def listLt {α : Type} (lt : α → α → Bool) : List α → List α → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if lt a b then true
    else if lt b a then false
    else listLt lt as bs

theorem listLt_asym {α : Type} {lt : α → α → Bool}
    (hasym : ∀ a b, lt a b = true → lt b a = false) :
    ∀ xs ys : List α, listLt lt xs ys = true → listLt lt ys xs = false
  | [], [], h => by simp [listLt] at h
  | [], _ :: _, _ => by simp [listLt]
  | _ :: _, [], h => by simp [listLt] at h
  | a :: as, b :: bs, h => by
    simp only [listLt] at h ⊢
    by_cases hab : lt a b = true
    · simp only [hab, hasym a b hab, Bool.false_eq_true, ↓reduceIte]
    · have habf := Bool.eq_false_iff.2 hab
      simp only [habf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hba : lt b a = true
      · simp [hba] at h
      · have hbaf := Bool.eq_false_iff.2 hba
        simp only [hbaf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact listLt_asym hasym as bs h

theorem listLt_tri {α : Type} {lt : α → α → Bool}
    (htri : ∀ a b, lt a b = false → lt b a = false → a = b) :
    ∀ xs ys : List α, listLt lt xs ys = false → listLt lt ys xs = false → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [listLt] at h
  | _ :: _, [], _, h => by simp [listLt] at h
  | a :: as, b :: bs, h1, h2 => by
    simp only [listLt] at h1 h2
    by_cases hab : lt a b = true
    · simp [hab] at h1
    · have habf := Bool.eq_false_iff.2 hab
      by_cases hba : lt b a = true
      · simp [hba] at h2
      · have hbaf := Bool.eq_false_iff.2 hba
        simp only [habf, hbaf, Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [htri a b habf hbaf, listLt_tri htri as bs h1 h2]

theorem listLt_trans {α : Type} {lt : α → α → Bool}
    (hasym : ∀ a b, lt a b = true → lt b a = false)
    (htri : ∀ a b, lt a b = false → lt b a = false → a = b)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true) :
    ∀ xs ys zs : List α, listLt lt xs ys = true → listLt lt ys zs = true → listLt lt xs zs = true
  | [], [], _, h1, _ => by simp [listLt] at h1
  | [], _ :: _, [], _, h2 => by simp [listLt] at h2
  | [], _ :: _, _ :: _, _, _ => by simp [listLt]
  | _ :: _, [], _, h1, _ => by simp [listLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [listLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [listLt] at h1 h2 ⊢
    by_cases hab : lt a b = true
    · by_cases hbc : lt b c = true
      · simp [htrans a b c hab hbc]
      · have hbcf := Bool.eq_false_iff.2 hbc
        simp only [hbcf, Bool.false_eq_true, ↓reduceIte] at h2
        by_cases hcb : lt c b = true
        · simp [hcb] at h2
        · have heq := htri b c hbcf (Bool.eq_false_iff.2 hcb)
          subst heq; simp [hab]
    · have habf := Bool.eq_false_iff.2 hab
      simp only [habf, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hba : lt b a = true
      · simp [hba] at h1
      · have hbaf := Bool.eq_false_iff.2 hba
        simp only [hbaf, Bool.false_eq_true, ↓reduceIte] at h1
        have heq := htri a b habf hbaf
        subst heq
        by_cases hac : lt a c = true
        · simp [hac]
        · have hacf := Bool.eq_false_iff.2 hac
          simp only [hacf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          by_cases hca : lt c a = true
          · simp [hca] at h2
          · have hcaf := Bool.eq_false_iff.2 hca
            simp only [hcaf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            exact listLt_trans hasym htri htrans as bs cs h1 h2

/-- Raw `k`-type of a `c`-colored linear order. Canonical elements are strictly sorted lists. -/
abbrev OType (c : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => List (OType c k × Fin c × OType c k)

/-- Strict total order on triples `(l, a, r)` given a strict total order `lt` on `OType c k`. -/
def tripleLt {c k : ℕ} (lt : OType c k → OType c k → Bool)
    (p q : OType c k × Fin c × OType c k) : Bool :=
  if lt p.1 q.1 then true
  else if lt q.1 p.1 then false
  else if p.2.1.val < q.2.1.val then true
  else if q.2.1.val < p.2.1.val then false
  else lt p.2.2 q.2.2

/-- Strict total order on `OType c k`. -/
def OType.lt {c : ℕ} : ∀ {k : ℕ}, OType c k → OType c k → Bool
  | 0, _, _ => false
  | k + 1, xs, ys => listLt (tripleLt (@OType.lt c k)) xs ys

theorem tripleLt_props {c k : ℕ} {lt : OType c k → OType c k → Bool}
    (hasym : ∀ a b, lt a b = true → lt b a = false)
    (htri : ∀ a b, lt a b = false → lt b a = false → a = b)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true) :
    (∀ p q, tripleLt lt p q = true → tripleLt lt q p = false) ∧
    (∀ p q, tripleLt lt p q = false → tripleLt lt q p = false → p = q) ∧
    (∀ p q r, tripleLt lt p q = true → tripleLt lt q r = true → tripleLt lt p r = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨l1, a1, r1⟩ ⟨l2, a2, r2⟩ h
    simp only [tripleLt] at h ⊢
    by_cases h1 : lt l1 l2 = true
    · simp [h1, hasym l1 l2 h1]
    · have h1f := Bool.eq_false_iff.2 h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : lt l2 l1 = true
      · simp [h2] at h
      · have h2f := Bool.eq_false_iff.2 h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases ha1 : a1.val < a2.val
        · simp [ha1, Nat.not_lt.2 (Nat.le_of_lt ha1)]
        · simp only [ha1, ↓reduceIte] at h ⊢
          by_cases ha2 : a2.val < a1.val
          · simp [ha2] at h
          · simp only [ha2, ↓reduceIte] at h ⊢
            exact hasym r1 r2 h
  · intro ⟨l1, a1, r1⟩ ⟨l2, a2, r2⟩ h1 h2
    simp only [tripleLt] at h1 h2
    by_cases hl1 : lt l1 l2 = true
    · simp [hl1] at h1
    · have hl1f := Bool.eq_false_iff.2 hl1
      by_cases hl2 : lt l2 l1 = true
      · simp [hl2] at h2
      · have hl2f := Bool.eq_false_iff.2 hl2
        simp only [hl1f, hl2f, Bool.false_eq_true, ↓reduceIte] at h1 h2
        have hl : l1 = l2 := htri l1 l2 hl1f hl2f
        by_cases ha1 : a1.val < a2.val
        · simp [ha1] at h1
        · by_cases ha2 : a2.val < a1.val
          · simp [ha2] at h2
          · simp only [ha1, ha2, ↓reduceIte] at h1 h2
            have ha : a1 = a2 := Fin.ext (by omega)
            have hr : r1 = r2 := htri r1 r2 h1 h2
            rw [hl, ha, hr]
  · intro ⟨l1, a1, r1⟩ ⟨l2, a2, r2⟩ ⟨l3, a3, r3⟩ h1 h2
    simp only [tripleLt] at h1 h2 ⊢
    by_cases hl12 : lt l1 l2 = true
    · by_cases hl23 : lt l2 l3 = true
      · simp [htrans l1 l2 l3 hl12 hl23]
      · have hl23f := Bool.eq_false_iff.2 hl23
        simp only [hl23f, Bool.false_eq_true, ↓reduceIte] at h2
        by_cases hl32 : lt l3 l2 = true
        · simp [hl32] at h2
        · have heq := htri l2 l3 hl23f (Bool.eq_false_iff.2 hl32)
          subst heq; simp [hl12]
    · have hl12f := Bool.eq_false_iff.2 hl12
      simp only [hl12f, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hl21 : lt l2 l1 = true
      · simp [hl21] at h1
      · have hl21f := Bool.eq_false_iff.2 hl21
        simp only [hl21f, Bool.false_eq_true, ↓reduceIte] at h1
        have heq := htri l1 l2 hl12f hl21f
        subst heq
        by_cases hl13 : lt l1 l3 = true
        · simp [hl13]
        · have hl13f := Bool.eq_false_iff.2 hl13
          simp only [hl13f, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          by_cases hl31 : lt l3 l1 = true
          · simp [hl31] at h2
          · have hl31f := Bool.eq_false_iff.2 hl31
            simp only [hl31f, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            by_cases ha12 : a1.val < a2.val
            · by_cases ha23 : a2.val < a3.val
              · simp [Nat.lt_trans ha12 ha23]
              · simp only [ha23, ↓reduceIte] at h2
                by_cases ha32 : a3.val < a2.val
                · simp [ha32] at h2
                · have haeq : a2.val = a3.val := by omega
                  simp [← haeq, ha12]
            · simp only [ha12, ↓reduceIte] at h1
              by_cases ha21 : a2.val < a1.val
              · simp [ha21] at h1
              · simp only [ha21, ↓reduceIte] at h1
                have haeq : a1 = a2 := Fin.ext (by omega)
                subst haeq
                by_cases ha13 : a1.val < a3.val
                · simp [ha13]
                · simp only [ha13, ↓reduceIte] at h2 ⊢
                  by_cases ha31 : a3.val < a1.val
                  · simp [ha31] at h2
                  · simp only [ha31, ↓reduceIte] at h2 ⊢
                    exact htrans r1 r2 r3 h1 h2

theorem OType.lt_props {c : ℕ} : ∀ k : ℕ,
    (∀ a b : OType c k, OType.lt a b = true → OType.lt b a = false) ∧
    (∀ a b : OType c k, OType.lt a b = false → OType.lt b a = false → a = b) ∧
    (∀ a b d : OType c k, OType.lt a b = true → OType.lt b d = true → OType.lt a d = true)
  | 0 => ⟨fun _ _ h => (by cases h), fun _ _ _ _ => rfl, fun _ _ _ h _ => (by cases h)⟩
  | k + 1 => by
    obtain ⟨hasym, htri, htrans⟩ := OType.lt_props k
    obtain ⟨tasym, ttri, ttrans⟩ := tripleLt_props hasym htri htrans
    exact ⟨listLt_asym tasym, listLt_tri ttri, listLt_trans tasym ttri ttrans⟩

/-- Computable `DecidableEq` on `OType c k` derived from `OType.lt`. -/
def OType.decEq {c : ℕ} : ∀ {k : ℕ}, DecidableEq (OType c k)
  | 0, _, _ => isTrue rfl
  | k + 1, a, b =>
    if h1 : OType.lt a b = true then
      isFalse fun heq => by
        subst heq
        have h := (OType.lt_props (c := c) (k + 1)).1 a a h1
        rw [h1] at h; cases h
    else if h2 : OType.lt b a = true then
      isFalse fun heq => by
        subst heq
        have h := (OType.lt_props (c := c) (k + 1)).1 a a h2
        rw [h2] at h; cases h
    else
      isTrue ((OType.lt_props (c := c) (k + 1)).2.1 a b
        (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h2))

instance {c k : ℕ} : DecidableEq (OType c k) := OType.decEq

/-- Canonicalize a list of triples into an `OType c (k + 1)`. -/
def OType.canon {c k : ℕ} (xs : List (OType c k × Fin c × OType c k)) : OType c (k + 1) :=
  canonList (tripleLt (@OType.lt c k)) xs

theorem OType.mem_canon {c k : ℕ} (xs : List (OType c k × Fin c × OType c k)) (p) :
    p ∈ OType.canon xs ↔ p ∈ xs := by
  obtain ⟨hasym, htri, htrans⟩ := OType.lt_props (c := c) k
  exact mem_canonList (tripleLt_props hasym htri htrans).2.1 xs p

theorem OType.canon_eq_of_mem_iff {c k : ℕ} (xs ys : List (OType c k × Fin c × OType c k))
    (h : ∀ p, p ∈ xs ↔ p ∈ ys) : OType.canon xs = OType.canon ys := by
  obtain ⟨hasym, htri, htrans⟩ := OType.lt_props (c := c) k
  obtain ⟨tasym, ttri, ttrans⟩ := tripleLt_props hasym htri htrans
  exact eq_of_pairwise_same_mem tasym _ _
    (pairwise_canonList ttrans xs) (pairwise_canonList ttrans ys)
    fun p => (mem_canonList ttri xs p).trans ((h p).trans (mem_canonList ttri ys p).symm)

/-- Canonicality predicate on `OType c k`. -/
def OType.IsCanon {c : ℕ} : ∀ {k : ℕ}, OType c k → Prop
  | 0, _ => True
  | k + 1, xs =>
    xs.Pairwise (fun a b => tripleLt (@OType.lt c k) a b = true) ∧
    ∀ p ∈ xs, p.1.IsCanon ∧ p.2.2.IsCanon

theorem OType.isCanon_canon {c k : ℕ} (xs : List (OType c k × Fin c × OType c k))
    (h : ∀ p ∈ xs, p.1.IsCanon ∧ p.2.2.IsCanon) : (OType.canon xs).IsCanon := by
  obtain ⟨hasym, htri, htrans⟩ := OType.lt_props (c := c) k
  obtain ⟨_, _, ttrans⟩ := tripleLt_props hasym htri htrans
  refine ⟨pairwise_canonList ttrans xs, fun p hp => h p ((OType.mem_canon xs p).1 hp)⟩

theorem OType.eq_of_isCanon_mem_iff {c k : ℕ} {x y : OType c (k + 1)}
    (hx : x.IsCanon) (hy : y.IsCanon) (h : ∀ p, p ∈ x ↔ p ∈ y) : x = y := by
  obtain ⟨hasym, htri, htrans⟩ := OType.lt_props (c := c) k
  obtain ⟨tasym, _, _⟩ := tripleLt_props hasym htri htrans
  exact eq_of_pairwise_same_mem tasym x y hx.1 hy.1 h

/-! ### Finite cardinality of canonical `OType c k` -/

/-- The list of ALL canonical `OType c k` values (finite, used only to bound loops / prove finiteness). -/
def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := allSublists xs
    rest ++ rest.map (x :: ·)

theorem mem_allSublists_of_sublist {α : Type} : ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → l₁ ∈ allSublists l₂
  | [], [], _ => by simp [allSublists]
  | _, _ :: _, .cons _ h => List.mem_append_left _ (mem_allSublists_of_sublist h)
  | _, _ :: _, .cons₂ x h => List.mem_append_right _ (List.mem_map.2 ⟨_, mem_allSublists_of_sublist h, rfl⟩)

/-- Finite list containing every canonical `OType c k` (in strictly increasing order). -/
def allOTypes (c : ℕ) : ∀ k : ℕ, List (OType c k)
  | 0 => [()]
  | k + 1 =>
    let prev := allOTypes c k
    let triples := prev.flatMap fun l => (List.finRange c).flatMap fun a => prev.map fun r => (l, a, r)
    let sortedTriples := canonList (tripleLt (@OType.lt c k)) triples
    canonList (@OType.lt c (k + 1)) (allSublists sortedTriples)

theorem mem_allOTypes {c : ℕ} : ∀ (k : ℕ) (t : OType c k), t.IsCanon → t ∈ allOTypes c k
  | 0, (), _ => List.mem_singleton_self ()
  | k + 1, t, ht => by
    obtain ⟨hasym, htri, htrans⟩ := OType.lt_props (c := c) k
    obtain ⟨tasym, ttri, ttrans⟩ := tripleLt_props hasym htri htrans
    obtain ⟨hasym1, htri1, _⟩ := OType.lt_props (c := c) (k + 1)
    simp only [allOTypes]
    rw [mem_canonList htri1]
    apply mem_allSublists_of_sublist
    -- `t` is strictly sorted and every element of `t` is in `sortedTriples` (which is strictly sorted),
    -- so `t` is a sublist of `sortedTriples`!
    have hsub_of_pw : ∀ {α : Type} (lt : α → α → Bool),
        (∀ a b, lt a b = true → lt b a = false) →
        (∀ a b c, lt a b = true → lt b c = true → lt a c = true) →
        ∀ (l₁ l₂ : List α),
          l₁.Pairwise (fun a b => lt a b = true) →
          l₂.Pairwise (fun a b => lt a b = true) →
          (∀ x ∈ l₁, x ∈ l₂) → l₁.Sublist l₂ := by
      intro α lt ha htr l₁ l₂ hp1 hp2 hmem
      induction l₂ generalizing l₁ with
      | nil =>
        cases l₁ with
        | nil => exact .slnil
        | cons x _ => exact absurd (hmem x (List.mem_cons_self ..)) (by simp)
      | cons y ys ih =>
        cases l₁ with
        | nil => exact List.nil_sublist _
        | cons x xs =>
          have hp1' := List.pairwise_cons.1 hp1
          have hp2' := List.pairwise_cons.1 hp2
          rcases List.mem_cons.1 (hmem x (List.mem_cons_self ..)) with rfl | hxys
          · refine List.Sublist.cons₂ x (ih xs hp1'.2 hp2'.2 fun z hz => ?_)
            rcases List.mem_cons.1 (hmem z (List.mem_cons_of_mem x hz)) with rfl | hzys
            · have hlt := hp1'.1 z hz
              have hf := ha z z hlt
              rw [hlt] at hf; cases hf
            · exact hzys
          · refine List.Sublist.cons y (ih (x :: xs) hp1 hp2'.2 fun z hz => ?_)
            rcases List.mem_cons.1 (hmem z hz) with rfl | hzys
            · rcases List.mem_cons.1 hz with rfl | hzx
              · have hlt := hp2'.1 z hxys
                have hf := ha z z hlt
                rw [hlt] at hf; cases hf
              · have h1 := hp2'.1 x hxys
                have h2 := hp1'.1 z hzx
                have h3 := htr z x z h1 h2
                have hf := ha z z h3
                rw [h3] at hf; cases hf
            · exact hzys
    apply hsub_of_pw (tripleLt (@OType.lt c k)) tasym ttrans _ _ ht.1 (pairwise_canonList ttrans _)
    intro ⟨l, a, r⟩ hp
    rw [mem_canonList ttri]
    have ⟨hl, hr⟩ := ht.2 (l, a, r) hp
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨l, mem_allOTypes k l hl, a, List.mem_finRange a, r, mem_allOTypes k r hr, rfl⟩

/-! ### Operations on `OType c k` -/

/-- Forget one quantifier-rank level: `OType c (k + 1) → OType c k`. -/
def OType.down {c : ℕ} : ∀ {k : ℕ}, OType c (k + 1) → OType c k
  | 0, _ => ()
  | k + 1, t => OType.canon (t.map fun (l, a, r) => (OType.down l, a, OType.down r))

theorem OType.isCanon_down {c : ℕ} : ∀ {k : ℕ} (t : OType c (k + 1)), t.IsCanon → (OType.down t).IsCanon
  | 0, _, _ => trivial
  | k + 1, t, ht => OType.isCanon_canon _ fun p hp => by
      obtain ⟨⟨l, a, r⟩, hmem, rfl⟩ := List.mem_map.1 hp
      exact ⟨OType.isCanon_down l (ht.2 _ hmem).1, OType.isCanon_down r (ht.2 _ hmem).2⟩

/-- `k`-type of the empty colored linear order. -/
def OType.empty {c : ℕ} : ∀ k : ℕ, OType c k
  | 0 => ()
  | _ + 1 => []

/-- `k`-type of a singleton colored linear order of color `a`. -/
def OType.singleton {c : ℕ} (a : Fin c) : ∀ k : ℕ, OType c k
  | 0 => ()
  | k + 1 => [(OType.empty k, a, OType.empty k)]

/-- `k`-type of the ordered sum `L₁ + L₂`. -/
def OType.sum {c : ℕ} : ∀ {k : ℕ}, OType c k → OType c k → OType c k
  | 0, _, _ => ()
  | k + 1, t1, t2 =>
    let d1 := OType.down t1
    let d2 := OType.down t2
    let fromL := t1.map fun (l, a, r) => (l, a, OType.sum r d2)
    let fromR := t2.map fun (l, a, r) => (OType.sum d1 l, a, r)
    OType.canon (fromL ++ fromR)

theorem OType.isCanon_empty {c : ℕ} : ∀ k, (OType.empty (c := c) k).IsCanon
  | 0 => trivial
  | _ + 1 => ⟨List.Pairwise.nil, fun _ h => by cases h⟩

theorem OType.isCanon_singleton {c : ℕ} (a : Fin c) : ∀ k, (OType.singleton a k).IsCanon
  | 0 => trivial
  | k + 1 => ⟨List.pairwise_singleton _ _, fun p hp => by
      simp only [OType.singleton, List.mem_singleton] at hp; subst hp
      exact ⟨OType.isCanon_empty k, OType.isCanon_empty k⟩⟩

theorem OType.isCanon_sum {c : ℕ} : ∀ {k : ℕ} (t1 t2 : OType c k),
    t1.IsCanon → t2.IsCanon → (OType.sum t1 t2).IsCanon
  | 0, _, _, _, _ => trivial
  | k + 1, t1, t2, h1, h2 => by
    apply OType.isCanon_canon
    intro p hp
    rcases List.mem_append.1 hp with hL | hR
    · obtain ⟨⟨l, a, r⟩, hm, rfl⟩ := List.mem_map.1 hL
      exact ⟨(h1.2 _ hm).1, OType.isCanon_sum r (OType.down t2) (h1.2 _ hm).2 (OType.isCanon_down t2 h2)⟩
    · obtain ⟨⟨l, a, r⟩, hm, rfl⟩ := List.mem_map.1 hR
      exact ⟨OType.isCanon_sum (OType.down t1) l (OType.isCanon_down t1 h1) (h2.2 _ hm).1, (h2.2 _ hm).2⟩

/-- Lazy unary fuel so fixpoint loops in `OType.powers` and Läuchli–Leonard closure never force
    exponential bounds in the Lean kernel. -/
inductive Fuel
  | zero
  | succ (f : Fuel)

namespace Fuel

def val : Fuel → ℕ
  | zero => 0
  | succ f => f.val + 1

def ofNat : ℕ → Fuel
  | 0 => zero
  | n + 1 => succ (ofNat n)

def add (a : Fuel) : Fuel → Fuel
  | zero => a
  | succ b => succ (add a b)

def mul (a : Fuel) : Fuel → Fuel
  | zero => zero
  | succ b => add (mul a b) a

def pow2 : Fuel → Fuel
  | zero => succ zero
  | succ f => add (pow2 f) (pow2 f)

@[simp] theorem val_ofNat (n : ℕ) : (ofNat n).val = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, val, ih]

@[simp] theorem val_add (a b : Fuel) : (add a b).val = a.val + b.val := by
  induction b with
  | zero => rfl
  | succ b ih => simp [add, val, ih]; omega

@[simp] theorem val_mul (a b : Fuel) : (mul a b).val = a.val * b.val := by
  induction b with
  | zero => simp [mul, val]
  | succ b ih => simp [mul, val_add, val, ih, Nat.mul_succ]

@[simp] theorem val_pow2 (f : Fuel) : (pow2 f).val = 2 ^ f.val := by
  induction f with
  | zero => rfl
  | succ f ih => simp only [pow2, val_add, val, ih, pow_succ]; omega

end Fuel

/-- Lazy upper bound on `(allOTypes c k).length`. -/
def otypeCardFuel (c : ℕ) : ℕ → Fuel
  | 0 => Fuel.ofNat 1
  | k + 1 =>
    let prev := otypeCardFuel c k
    Fuel.pow2 (Fuel.mul (Fuel.mul prev (Fuel.ofNat c)) prev)

theorem length_canonList_le {α : Type} (lt : α → α → Bool) (xs : List α) :
    (canonList lt xs).length ≤ xs.length := by
  have hins : ∀ x ys, (insertSorted lt x ys).length ≤ ys.length + 1 := by
    intro x ys
    induction ys with
    | nil => simp [insertSorted]
    | cons y ys ih =>
      simp only [insertSorted]
      split_ifs <;> simp <;> omega
  induction xs with
  | nil => simp [canonList]
  | cons x xs ih =>
    simp only [canonList, List.length_cons]
    exact le_trans (hins x _) (Nat.succ_le_succ ih)

theorem length_allSublists {α : Type} (xs : List α) : (allSublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [allSublists]
  | cons x xs ih =>
    simp only [allSublists, List.length_append, List.length_map, ih, List.length_cons, pow_succ]
    omega

theorem length_allOTypes_le (c : ℕ) : ∀ k, (allOTypes c k).length ≤ (otypeCardFuel c k).val
  | 0 => by simp [allOTypes, otypeCardFuel, Fuel.ofNat, Fuel.val]
  | k + 1 => by
    simp only [allOTypes, otypeCardFuel, Fuel.val_pow2, Fuel.val_mul, Fuel.val_ofNat]
    have h1 := length_canonList_le (@OType.lt c (k + 1))
      (allSublists (canonList (tripleLt (@OType.lt c k))
        ((allOTypes c k).flatMap fun l => (List.finRange c).flatMap fun a =>
          (allOTypes c k).map fun r => (l, a, r))))
    rw [length_allSublists] at h1
    have h2 := length_canonList_le (tripleLt (@OType.lt c k))
      ((allOTypes c k).flatMap fun l => (List.finRange c).flatMap fun a =>
        (allOTypes c k).map fun r => (l, a, r))
    have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (m : ℕ),
        (∀ x ∈ xs, (f x).length = m) → (xs.flatMap f).length = xs.length * m := by
      intro α β xs f m hm
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          hm x (List.mem_cons_self ..), ih (fun y hy => hm y (List.mem_cons_of_mem x hy)),
          Nat.succ_mul]
        omega
    have htr_len : ((allOTypes c k).flatMap fun l => (List.finRange c).flatMap fun a =>
        (allOTypes c k).map fun r => (l, a, r)).length =
        (allOTypes c k).length * (c * (allOTypes c k).length) := by
      rw [hflat _ _ (c * (allOTypes c k).length)]
      intro l _
      rw [hflat _ _ (allOTypes c k).length]
      · simp
      · intro a _; simp
    have hih := length_allOTypes_le c k
    have hle : (canonList (tripleLt (@OType.lt c k))
        ((allOTypes c k).flatMap fun l => (List.finRange c).flatMap fun a =>
          (allOTypes c k).map fun r => (l, a, r))).length ≤
        (otypeCardFuel c k).val * c * (otypeCardFuel c k).val := by
      have hm1 : (allOTypes c k).length * c ≤ (otypeCardFuel c k).val * c :=
        Nat.mul_le_mul_right c hih
      have hm2 : (allOTypes c k).length * c * (allOTypes c k).length ≤
          (otypeCardFuel c k).val * c * (otypeCardFuel c k).val :=
        Nat.mul_le_mul hm1 hih
      rw [htr_len, ← Nat.mul_assoc] at h2
      exact le_trans h2 hm2
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) hle)

/-- Finite powers `{t^0, t^1, ..., t^m}` in the finite monoid `(OType c k, OType.sum)`, computed
    lazily with `Fuel` until a repeat is hit. -/
def finitePowersAux {α : Type} [DecidableEq α] (mul : α → α → α) (t : α) :
    Fuel → α → List α → List α
  | .zero, _, acc => acc
  | .succ fuel, cur, acc =>
    if cur ∈ acc then acc
    else finitePowersAux mul t fuel (mul cur t) (cur :: acc)

def OType.powers {c : ℕ} {k : ℕ} (t : OType c k) : List (OType c k) :=
  finitePowersAux OType.sum t (Fuel.succ (otypeCardFuel c k)) (OType.empty k) []

/-- `k`-type of the `ω`-sum `L · ω`. -/
def OType.omega {c : ℕ} : ∀ {k : ℕ}, OType c k → OType c k
  | 0, _ => ()
  | k + 1, t =>
    let d := OType.down t
    let tw := OType.omega d
    let pows := OType.powers d
    OType.canon (pows.flatMap fun p => t.map fun (l, a, r) => (OType.sum p l, a, OType.sum r tw))

/-- `k`-type of the `ω*`-sum `L · ω*`. -/
def OType.omegaStar {c : ℕ} : ∀ {k : ℕ}, OType c k → OType c k
  | 0, _ => ()
  | k + 1, t =>
    let d := OType.down t
    let tws := OType.omegaStar d
    let pows := OType.powers d
    OType.canon (pows.flatMap fun p => t.map fun (l, a, r) => (OType.sum tws l, a, OType.sum r p))

/-- `k`-type of the dense shuffle `η(S)` of a nonempty list `S` of `k`-types. -/
def OType.shuffle {c : ℕ} : ∀ {k : ℕ}, List (OType c k) → OType c k
  | 0, _ => ()
  | k + 1, ts =>
    let ds := ts.map OType.down
    let tη := OType.shuffle ds
    OType.canon (ts.flatMap fun t => t.map fun (l, a, r) => (OType.sum tη l, a, OType.sum r tη))

/-! ### Semantics: `typeOf` a colored linear order -/

/-- The `k`-type of a colored linear order `(L, <, col)`. (Noncomputable: used only in proofs.) -/
noncomputable def typeOf {c : ℕ} (L : Type*) [LinearOrder L] (col : L → Fin c) :
    ∀ k : ℕ, OType c k
  | 0 => ()
  | k + 1 => by
    classical
    let prev := allOTypes c k
    let triples := prev.flatMap fun l =>
      (List.finRange c).flatMap fun a => prev.map fun r => (l, a, r)
    exact OType.canon (triples.filter fun p =>
      decide (∃ x : L, typeOf {y : L // y < x} (fun y => col y.1) k = p.1 ∧
                       col x = p.2.1 ∧
                       typeOf {y : L // x < y} (fun y => col y.1) k = p.2.2))

theorem typeOf_isCanon {c : ℕ} :
    ∀ (k : ℕ) (L : Type*) [LinearOrder L] (col : L → Fin c), (typeOf L col k).IsCanon
  | 0, _, _, _ => trivial
  | k + 1, L, _, col => by
    classical
    apply OType.isCanon_canon
    intro p hp
    have hmem := (List.mem_filter.1 hp).2
    obtain ⟨x, hl, _, hr⟩ := of_decide_eq_true hmem
    exact ⟨hl ▸ typeOf_isCanon k _ _, hr ▸ typeOf_isCanon k _ _⟩

theorem mem_typeOf_iff {c : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c) (k : ℕ)
    (p : OType c k × Fin c × OType c k) :
    p ∈ typeOf L col (k + 1) ↔
      ∃ x : L, typeOf {y : L // y < x} (fun y => col y.1) k = p.1 ∧
               col x = p.2.1 ∧
               typeOf {y : L // x < y} (fun y => col y.1) k = p.2.2 := by
  classical
  rcases p with ⟨l, a, r⟩
  simp only [typeOf]
  rw [OType.mem_canon, List.mem_filter]
  simp only [decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨x, rfl, rfl, rfl⟩
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨_, mem_allOTypes k _ (typeOf_isCanon k _ _), col x, List.mem_finRange _,
    _, mem_allOTypes k _ (typeOf_isCanon k _ _), rfl⟩

/-- Order-isomorphic colored linear orders have the exact same `k`-type! -/
theorem typeOf_orderIso {c : ℕ} {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (col₁ : L₁ → Fin c) (col₂ : L₂ → Fin c) (e : L₁ ≃o L₂) (hcol : ∀ x, col₂ (e x) = col₁ x) :
    ∀ k : ℕ, typeOf L₁ col₁ k = typeOf L₂ col₂ k
  | 0 => rfl
  | k + 1 => by
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _) (typeOf_isCanon _ _ _)
    intro p
    rw [mem_typeOf_iff, mem_typeOf_iff]
    constructor
    · rintro ⟨x, hl, ha, hr⟩
      refine ⟨e x, ?_, (hcol x).trans ha, ?_⟩
      · let eL : {y : L₁ // y < x} ≃o {y : L₂ // y < e x} :=
          { toFun := fun y => ⟨e y.1, e.lt_iff_lt.2 y.2⟩
            invFun := fun y => ⟨e.symm y.1, by
              have h := e.symm.lt_iff_lt.2 y.2; simpa using h⟩
            left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
            right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
            map_rel_iff' := fun {a b} => e.le_iff_le }
        exact (typeOf_orderIso _ _ eL (fun y => hcol y.1) k).symm.trans hl
      · let eR : {y : L₁ // x < y} ≃o {y : L₂ // e x < y} :=
          { toFun := fun y => ⟨e y.1, e.lt_iff_lt.2 y.2⟩
            invFun := fun y => ⟨e.symm y.1, by
              have h := e.symm.lt_iff_lt.2 y.2; simpa using h⟩
            left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
            right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
            map_rel_iff' := fun {a b} => e.le_iff_le }
        exact (typeOf_orderIso _ _ eR (fun y => hcol y.1) k).symm.trans hr
    · rintro ⟨y, hl, ha, hr⟩
      refine ⟨e.symm y, ?_, by rw [← hcol (e.symm y), e.apply_symm_apply]; exact ha, ?_⟩
      · let eL : {z : L₁ // z < e.symm y} ≃o {z : L₂ // z < y} :=
          { toFun := fun z => ⟨e z.1, by have := e.lt_iff_lt.2 z.2; simpa using this⟩
            invFun := fun z => ⟨e.symm z.1, e.symm.lt_iff_lt.2 z.2⟩
            left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
            right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
            map_rel_iff' := fun {a b} => e.le_iff_le }
        exact (typeOf_orderIso _ _ eL (fun z => hcol z.1) k).trans hl
      · let eR : {z : L₁ // e.symm y < z} ≃o {z : L₂ // y < z} :=
          { toFun := fun z => ⟨e z.1, by have := e.lt_iff_lt.2 z.2; simpa using this⟩
            invFun := fun z => ⟨e.symm z.1, e.symm.lt_iff_lt.2 z.2⟩
            left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
            right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
            map_rel_iff' := fun {a b} => e.le_iff_le }
        exact (typeOf_orderIso _ _ eR (fun z => hcol z.1) k).trans hr

theorem typeOf_down {c : ℕ} (L : Type*) [LinearOrder L] (col : L → Fin c) :
    ∀ k : ℕ, OType.down (typeOf L col (k + 1)) = typeOf L col k
  | 0 => rfl
  | k + 1 => by
    apply OType.eq_of_isCanon_mem_iff
      (OType.isCanon_down _ (typeOf_isCanon _ _ _)) (typeOf_isCanon _ _ _)
    intro ⟨l, a, r⟩
    simp only [OType.down]
    rw [OType.mem_canon, List.mem_map, mem_typeOf_iff]
    constructor
    · rintro ⟨⟨l', a', r'⟩, hmem, heq⟩
      obtain ⟨x, rfl, rfl, rfl⟩ := (mem_typeOf_iff col (k + 1) _).1 hmem
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨x, (typeOf_down _ _ k).symm, rfl, (typeOf_down _ _ k).symm⟩
    · rintro ⟨x, rfl, rfl, rfl⟩
      exact ⟨(typeOf {y : L // y < x} (fun y => col y.1) (k + 1), col x,
              typeOf {y : L // x < y} (fun y => col y.1) (k + 1)),
        (mem_typeOf_iff col (k + 1) _).2 ⟨x, rfl, rfl, rfl⟩,
        by simp only [typeOf_down]⟩

theorem typeOf_empty {c : ℕ} (col : Empty → Fin c) :
    ∀ k : ℕ, typeOf Empty col k = OType.empty k
  | 0 => rfl
  | k + 1 => by
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _) (OType.isCanon_empty _)
    intro p
    rw [mem_typeOf_iff]
    simp [OType.empty]

theorem typeOf_singleton {c : ℕ} (a : Fin c) :
    ∀ k : ℕ, typeOf Unit (fun _ => a) k = OType.singleton a k
  | 0 => rfl
  | k + 1 => by
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _) (OType.isCanon_singleton a _)
    intro p
    rw [mem_typeOf_iff]
    simp only [OType.singleton, List.mem_singleton]
    constructor
    · rintro ⟨_, hl, ha, hr⟩
      have heL : {y : Unit // y < ()} ≃o Empty :=
        { toFun := fun ⟨(), h⟩ => absurd h (lt_irrefl _)
          invFun := Empty.elim
          left_inv := fun ⟨(), h⟩ => absurd h (lt_irrefl _)
          right_inv := fun e => Empty.elim e
          map_rel_iff' := fun {x _} => absurd x.2 (lt_irrefl _) }
      have heR : {y : Unit // () < y} ≃o Empty :=
        { toFun := fun ⟨(), h⟩ => absurd h (lt_irrefl _)
          invFun := Empty.elim
          left_inv := fun ⟨(), h⟩ => absurd h (lt_irrefl _)
          right_inv := fun e => Empty.elim e
          map_rel_iff' := fun {x _} => absurd x.2 (lt_irrefl _) }
      have h1 : typeOf {y : Unit // y < ()} (fun _ => a) k = OType.empty k :=
        (typeOf_orderIso _ Empty.elim heL (fun x => absurd x.2 (lt_irrefl _)) k).trans
          (typeOf_empty Empty.elim k)
      have h2 : typeOf {y : Unit // () < y} (fun _ => a) k = OType.empty k :=
        (typeOf_orderIso _ Empty.elim heR (fun x => absurd x.2 (lt_irrefl _)) k).trans
          (typeOf_empty Empty.elim k)
      cases p with | mk l ar => cases ar with | mk a' r =>
      simp only [Prod.mk.injEq] at hl hr ⊢
      exact ⟨hl.symm.trans h1, ha.symm, hr.symm.trans h2⟩
    · rintro rfl
      refine ⟨(), ?_, rfl, ?_⟩
      · let heL : {y : Unit // y < ()} ≃o Empty :=
          { toFun := fun ⟨(), h⟩ => absurd h (lt_irrefl _)
            invFun := Empty.elim
            left_inv := fun ⟨(), h⟩ => absurd h (lt_irrefl _)
            right_inv := fun e => Empty.elim e
            map_rel_iff' := fun {x _} => absurd x.2 (lt_irrefl _) }
        exact (typeOf_orderIso _ Empty.elim heL (fun x => absurd x.2 (lt_irrefl _)) k).trans
          (typeOf_empty Empty.elim k)
      · let heR : {y : Unit // () < y} ≃o Empty :=
          { toFun := fun ⟨(), h⟩ => absurd h (lt_irrefl _)
            invFun := Empty.elim
            left_inv := fun ⟨(), h⟩ => absurd h (lt_irrefl _)
            right_inv := fun e => Empty.elim e
            map_rel_iff' := fun {x _} => absurd x.2 (lt_irrefl _) }
        exact (typeOf_orderIso _ Empty.elim heR (fun x => absurd x.2 (lt_irrefl _)) k).trans
          (typeOf_empty Empty.elim k)

/-- Ordered sum `Lex (L₁ ⊕ L₂)` of two linear orders (all of `L₁` before all of `L₂`). -/
abbrev SumLex (L₁ L₂ : Type*) := Lex (L₁ ⊕ L₂)

noncomputable def sumLexLtInl {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂] (x : L₁) :
    {y : L₁ // y < x} ≃o {y : Lex (L₁ ⊕ L₂) // y < toLex (Sum.inl x)} :=
  StrictMono.orderIsoOfSurjective
    (fun y => ⟨toLex (Sum.inl y.1), Sum.Lex.inl_lt_inl_iff.2 y.2⟩)
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h)
    (fun ⟨y, hy⟩ => by
      cases h : ofLex y with
      | inl y' =>
        have hy' : y = toLex (Sum.inl y') := by rw [← toLex_ofLex y, h]
        subst hy'
        exact ⟨⟨y', Sum.Lex.inl_lt_inl_iff.1 hy⟩, rfl⟩
      | inr z =>
        rw [← toLex_ofLex y, h] at hy
        exact absurd hy (not_lt.2 (le_of_lt (Sum.Lex.sep x z))))

noncomputable def sumLexGtInl {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂] (x : L₁) :
    Lex ({y : L₁ // x < y} ⊕ L₂) ≃o {y : Lex (L₁ ⊕ L₂) // toLex (Sum.inl x) < y} :=
  StrictMono.orderIsoOfSurjective
    (fun y => match ofLex y with
      | .inl y' => ⟨toLex (Sum.inl y'.1), Sum.Lex.inl_lt_inl_iff.2 y'.2⟩
      | .inr y' => ⟨toLex (Sum.inr y'), Sum.Lex.sep x y'⟩)
    (fun a b hab => by
      cases ha : ofLex a with
      | inl a1 =>
        cases hb : ofLex b with
        | inl b1 =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb, Sum.Lex.inl_lt_inl_iff] at hab
          simp only [ha, hb]; exact Sum.Lex.inl_lt_inl_iff.2 hab
        | inr b2 => simp only [ha, hb]; exact Sum.Lex.sep a1.1 b2
      | inr a2 =>
        cases hb : ofLex b with
        | inl b1 =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb] at hab
          exact absurd hab (not_lt.2 (le_of_lt (Sum.Lex.sep b1 a2)))
        | inr b2 =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb, Sum.Lex.inr_lt_inr_iff] at hab
          simp only [ha, hb]; exact Sum.Lex.inr_lt_inr_iff.2 hab)
    (fun ⟨y, hy⟩ => by
      cases h : ofLex y with
      | inl y' =>
        have hy' : y = toLex (Sum.inl y') := by rw [← toLex_ofLex y, h]
        subst hy'
        exact ⟨toLex (Sum.inl ⟨y', Sum.Lex.inl_lt_inl_iff.1 hy⟩), rfl⟩
      | inr y' =>
        have hy' : y = toLex (Sum.inr y') := by rw [← toLex_ofLex y, h]
        subst hy'
        exact ⟨toLex (Sum.inr y'), rfl⟩)

noncomputable def sumLexLtInr {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂] (x : L₂) :
    Lex (L₁ ⊕ {y : L₂ // y < x}) ≃o {y : Lex (L₁ ⊕ L₂) // y < toLex (Sum.inr x)} :=
  StrictMono.orderIsoOfSurjective
    (fun y => match ofLex y with
      | .inl y' => ⟨toLex (Sum.inl y'), Sum.Lex.sep y' x⟩
      | .inr y' => ⟨toLex (Sum.inr y'.1), Sum.Lex.inr_lt_inr_iff.2 y'.2⟩)
    (fun a b hab => by
      cases ha : ofLex a with
      | inl a1 =>
        cases hb : ofLex b with
        | inl b1 =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb, Sum.Lex.inl_lt_inl_iff] at hab
          simp only [ha, hb]; exact Sum.Lex.inl_lt_inl_iff.2 hab
        | inr b2 => simp only [ha, hb]; exact Sum.Lex.sep a1 b2.1
      | inr a2 =>
        cases hb : ofLex b with
        | inl b1 =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb] at hab
          exact absurd hab (not_lt.2 (le_of_lt (Sum.Lex.sep b1 a2)))
        | inr b2 =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb, Sum.Lex.inr_lt_inr_iff] at hab
          simp only [ha, hb]; exact Sum.Lex.inr_lt_inr_iff.2 hab)
    (fun ⟨y, hy⟩ => by
      cases h : ofLex y with
      | inl y' =>
        have hy' : y = toLex (Sum.inl y') := by rw [← toLex_ofLex y, h]
        subst hy'
        exact ⟨toLex (Sum.inl y'), rfl⟩
      | inr y' =>
        have hy' : y = toLex (Sum.inr y') := by rw [← toLex_ofLex y, h]
        subst hy'
        exact ⟨toLex (Sum.inr ⟨y', Sum.Lex.inr_lt_inr_iff.1 hy⟩), rfl⟩)

noncomputable def sumLexGtInr {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂] (x : L₂) :
    {y : L₂ // x < y} ≃o {y : Lex (L₁ ⊕ L₂) // toLex (Sum.inr x) < y} :=
  StrictMono.orderIsoOfSurjective
    (fun y => ⟨toLex (Sum.inr y.1), Sum.Lex.inr_lt_inr_iff.2 y.2⟩)
    (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h)
    (fun ⟨y, hy⟩ => by
      cases h : ofLex y with
      | inl z =>
        rw [← toLex_ofLex y, h] at hy
        exact absurd hy (not_lt.2 (le_of_lt (Sum.Lex.sep z x)))
      | inr y' =>
        have hy' : y = toLex (Sum.inr y') := by rw [← toLex_ofLex y, h]
        subst hy'
        exact ⟨⟨y', Sum.Lex.inr_lt_inr_iff.1 hy⟩, rfl⟩)

theorem typeOf_sum {c : ℕ} {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (col₁ : L₁ → Fin c) (col₂ : L₂ → Fin c) :
    ∀ k : ℕ, typeOf (Lex (L₁ ⊕ L₂)) (Sum.elim col₁ col₂ ∘ ofLex) k =
      OType.sum (typeOf L₁ col₁ k) (typeOf L₂ col₂ k)
  | 0 => rfl
  | k + 1 => by
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _)
      (OType.isCanon_sum _ _ (typeOf_isCanon _ _ _) (typeOf_isCanon _ _ _))
    intro p
    rw [mem_typeOf_iff]
    simp only [OType.sum, typeOf_down]
    rw [OType.mem_canon, List.mem_append, List.mem_map, List.mem_map]
    have hLtInl : ∀ x : L₁,
        typeOf {y : Lex (L₁ ⊕ L₂) // y < toLex (Sum.inl x)} (fun y => (Sum.elim col₁ col₂ ∘ ofLex) y.1) k =
        typeOf {y : L₁ // y < x} (fun y => col₁ y.1) k := fun x =>
      (typeOf_orderIso (fun y : {y : L₁ // y < x} => col₁ y.1)
        (fun y : {y : Lex (L₁ ⊕ L₂) // y < toLex (Sum.inl x)} => (Sum.elim col₁ col₂ ∘ ofLex) y.1)
        (sumLexLtInl x) (fun _ => rfl) k).symm
    have hGtInl : ∀ x : L₁,
        typeOf {y : Lex (L₁ ⊕ L₂) // toLex (Sum.inl x) < y} (fun y => (Sum.elim col₁ col₂ ∘ ofLex) y.1) k =
        OType.sum (typeOf {y : L₁ // x < y} (fun y => col₁ y.1) k) (typeOf L₂ col₂ k) := fun x =>
      (typeOf_orderIso (Sum.elim (fun y : {y : L₁ // x < y} => col₁ y.1) col₂ ∘ ofLex)
        (fun y : {y : Lex (L₁ ⊕ L₂) // toLex (Sum.inl x) < y} => (Sum.elim col₁ col₂ ∘ ofLex) y.1)
        (sumLexGtInl x)
        (fun y => by
          have hy : y = toLex (ofLex y) := (toLex_ofLex y).symm
          cases h : ofLex y <;> (rw [h] at hy; subst hy; rfl)) k).symm.trans
        (typeOf_sum (fun y : {y : L₁ // x < y} => col₁ y.1) col₂ k)
    have hLtInr : ∀ x : L₂,
        typeOf {y : Lex (L₁ ⊕ L₂) // y < toLex (Sum.inr x)} (fun y => (Sum.elim col₁ col₂ ∘ ofLex) y.1) k =
        OType.sum (typeOf L₁ col₁ k) (typeOf {y : L₂ // y < x} (fun y => col₂ y.1) k) := fun x =>
      (typeOf_orderIso (Sum.elim col₁ (fun y : {y : L₂ // y < x} => col₂ y.1) ∘ ofLex)
        (fun y : {y : Lex (L₁ ⊕ L₂) // y < toLex (Sum.inr x)} => (Sum.elim col₁ col₂ ∘ ofLex) y.1)
        (sumLexLtInr x)
        (fun y => by
          have hy : y = toLex (ofLex y) := (toLex_ofLex y).symm
          cases h : ofLex y <;> (rw [h] at hy; subst hy; rfl)) k).symm.trans
        (typeOf_sum col₁ (fun y : {y : L₂ // y < x} => col₂ y.1) k)
    have hGtInr : ∀ x : L₂,
        typeOf {y : Lex (L₁ ⊕ L₂) // toLex (Sum.inr x) < y} (fun y => (Sum.elim col₁ col₂ ∘ ofLex) y.1) k =
        typeOf {y : L₂ // x < y} (fun y => col₂ y.1) k := fun x =>
      (typeOf_orderIso (fun y : {y : L₂ // x < y} => col₂ y.1)
        (fun y : {y : Lex (L₁ ⊕ L₂) // toLex (Sum.inr x) < y} => (Sum.elim col₁ col₂ ∘ ofLex) y.1)
        (sumLexGtInr x) (fun _ => rfl) k).symm
    constructor
    · rintro ⟨y, hl, ha, hr⟩
      cases hy : ofLex y with
      | inl x =>
        have hy' : y = toLex (Sum.inl x) := by rw [← toLex_ofLex y, hy]
        subst hy'
        left
        refine ⟨(typeOf {z : L₁ // z < x} (fun z => col₁ z.1) k, col₁ x,
                 typeOf {z : L₁ // x < z} (fun z => col₁ z.1) k),
          (mem_typeOf_iff col₁ k _).2 ⟨x, rfl, rfl, rfl⟩, ?_⟩
        cases p with | mk l ar => cases ar with | mk a' r =>
        simp only [Prod.mk.injEq] at hl hr ⊢
        exact ⟨(hLtInl x).symm.trans hl, ha, (hGtInl x).symm.trans hr⟩
      | inr x =>
        have hy' : y = toLex (Sum.inr x) := by rw [← toLex_ofLex y, hy]
        subst hy'
        right
        refine ⟨(typeOf {z : L₂ // z < x} (fun z => col₂ z.1) k, col₂ x,
                 typeOf {z : L₂ // x < z} (fun z => col₂ z.1) k),
          (mem_typeOf_iff col₂ k _).2 ⟨x, rfl, rfl, rfl⟩, ?_⟩
        cases p with | mk l ar => cases ar with | mk a' r =>
        simp only [Prod.mk.injEq] at hl hr ⊢
        exact ⟨(hLtInr x).symm.trans hl, ha, (hGtInr x).symm.trans hr⟩
    · rintro (⟨⟨l, a, r⟩, hmem, rfl⟩ | ⟨⟨l, a, r⟩, hmem, rfl⟩)
      · obtain ⟨x, rfl, rfl, rfl⟩ := (mem_typeOf_iff col₁ k _).1 hmem
        exact ⟨toLex (Sum.inl x), hLtInl x, rfl, hGtInl x⟩
      · obtain ⟨x, rfl, rfl, rfl⟩ := (mem_typeOf_iff col₂ k _).1 hmem
        exact ⟨toLex (Sum.inr x), hLtInr x, rfl, hGtInr x⟩

/-! ### Monoid laws for `OType.sum` and `OType.powers` -/

theorem OType.down_sum {c : ℕ} : ∀ {k : ℕ} (t1 t2 : OType c (k + 1)),
    t1.IsCanon → t2.IsCanon →
    OType.down (OType.sum t1 t2) = OType.sum (OType.down t1) (OType.down t2)
  | 0, _, _, _, _ => rfl
  | k + 1, t1, t2, h1, h2 => by
    apply OType.eq_of_isCanon_mem_iff
      (OType.isCanon_down _ (OType.isCanon_sum t1 t2 h1 h2))
      (OType.isCanon_sum _ _ (OType.isCanon_down t1 h1) (OType.isCanon_down t2 h2))
    intro ⟨l, a, r⟩
    simp only [OType.down, OType.sum]
    rw [OType.mem_canon, OType.mem_canon, List.mem_map, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨⟨l', a', r'⟩, hm, heq⟩
      rw [OType.mem_canon, List.mem_append, List.mem_map, List.mem_map] at hm
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      rcases hm with ⟨⟨l0, a0, r0⟩, h0, he0⟩ | ⟨⟨l0, a0, r0⟩, h0, he0⟩
      · rcases Prod.mk.inj he0 with ⟨rfl, he02⟩; rcases Prod.mk.inj he02 with ⟨rfl, rfl⟩
        left
        refine ⟨(OType.down l0, a0, OType.down r0), ?_, ?_⟩
        · rw [OType.mem_canon, List.mem_map]; exact ⟨(l0, a0, r0), h0, rfl⟩
        · simp only [Prod.mk.injEq, true_and]
          exact (OType.down_sum r0 (OType.down t2) (h1.2 _ h0).2 (OType.isCanon_down t2 h2)).symm
      · rcases Prod.mk.inj he0 with ⟨rfl, he02⟩; rcases Prod.mk.inj he02 with ⟨rfl, rfl⟩
        right
        refine ⟨(OType.down l0, a0, OType.down r0), ?_, ?_⟩
        · rw [OType.mem_canon, List.mem_map]; exact ⟨(l0, a0, r0), h0, rfl⟩
        · simp only [Prod.mk.injEq, and_true]
          exact (OType.down_sum (OType.down t1) l0 (OType.isCanon_down t1 h1) (h2.2 _ h0).1).symm
    · rintro (⟨⟨l0, a0, r0⟩, h0, he0⟩ | ⟨⟨l0, a0, r0⟩, h0, he0⟩)
      · rw [OType.mem_canon, List.mem_map] at h0
        obtain ⟨⟨l1, a1, r1⟩, h1m, he1⟩ := h0
        rcases Prod.mk.inj he1 with ⟨rfl, he12⟩; rcases Prod.mk.inj he12 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj he0 with ⟨rfl, he02⟩; rcases Prod.mk.inj he02 with ⟨rfl, rfl⟩
        refine ⟨(l1, a1, OType.sum r1 (OType.down t2)), ?_, ?_⟩
        · rw [OType.mem_canon, List.mem_append, List.mem_map]
          exact Or.inl ⟨(l1, a1, r1), h1m, rfl⟩
        · simp only [Prod.mk.injEq, true_and]
          exact OType.down_sum r1 (OType.down t2) (h1.2 _ h1m).2 (OType.isCanon_down t2 h2)
      · rw [OType.mem_canon, List.mem_map] at h0
        obtain ⟨⟨l1, a1, r1⟩, h1m, he1⟩ := h0
        rcases Prod.mk.inj he1 with ⟨rfl, he12⟩; rcases Prod.mk.inj he12 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj he0 with ⟨rfl, he02⟩; rcases Prod.mk.inj he02 with ⟨rfl, rfl⟩
        refine ⟨(OType.sum (OType.down t1) l1, a1, r1), ?_, ?_⟩
        · rw [OType.mem_canon, List.mem_append, List.mem_map]
          exact Or.inr (List.mem_map.2 ⟨(l1, a1, r1), h1m, rfl⟩)
        · simp only [Prod.mk.injEq, and_true]
          exact OType.down_sum (OType.down t1) l1 (OType.isCanon_down t1 h1) (h2.2 _ h1m).1

theorem OType.down_empty {c : ℕ} : ∀ k : ℕ, OType.down (OType.empty (c := c) (k + 1)) = OType.empty k
  | 0 => rfl
  | _ + 1 => rfl

theorem OType.sum_empty_left {c : ℕ} : ∀ {k : ℕ} (t : OType c k), t.IsCanon →
    OType.sum (OType.empty k) t = t
  | 0, (), _ => rfl
  | k + 1, t, ht => by
    apply OType.eq_of_isCanon_mem_iff
      (OType.isCanon_sum _ t (OType.isCanon_empty _) ht) ht
    intro ⟨l, a, r⟩
    rw [OType.sum, OType.down_empty, OType.mem_canon]
    change (l, a, r) ∈ ([] : List _).map _ ++ t.map _ ↔ (l, a, r) ∈ t
    simp only [List.map_nil, List.nil_append, List.mem_map]
    constructor
    · rintro ⟨⟨l0, a0, r0⟩, h0, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      simpa [OType.sum_empty_left l0 (ht.2 _ h0).1] using h0
    · intro hm
      exact ⟨(l, a, r), hm, by simp [OType.sum_empty_left l (ht.2 _ hm).1]⟩

theorem OType.sum_empty_right {c : ℕ} : ∀ {k : ℕ} (t : OType c k), t.IsCanon →
    OType.sum t (OType.empty k) = t
  | 0, (), _ => rfl
  | k + 1, t, ht => by
    apply OType.eq_of_isCanon_mem_iff
      (OType.isCanon_sum t _ ht (OType.isCanon_empty _)) ht
    intro ⟨l, a, r⟩
    rw [OType.sum, OType.down_empty, OType.mem_canon]
    change (l, a, r) ∈ t.map _ ++ ([] : List _).map _ ↔ (l, a, r) ∈ t
    simp only [List.map_nil, List.append_nil, List.mem_map]
    constructor
    · rintro ⟨⟨l0, a0, r0⟩, h0, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      simpa [OType.sum_empty_right r0 (ht.2 _ h0).2] using h0
    · intro hm
      exact ⟨(l, a, r), hm, by simp [OType.sum_empty_right r (ht.2 _ hm).2]⟩

theorem OType.sum_assoc {c : ℕ} : ∀ {k : ℕ} (t1 t2 t3 : OType c k),
    t1.IsCanon → t2.IsCanon → t3.IsCanon →
    OType.sum (OType.sum t1 t2) t3 = OType.sum t1 (OType.sum t2 t3)
  | 0, (), (), (), _, _, _ => rfl
  | k + 1, t1, t2, t3, h1, h2, h3 => by
    apply OType.eq_of_isCanon_mem_iff
      (OType.isCanon_sum _ t3 (OType.isCanon_sum t1 t2 h1 h2) h3)
      (OType.isCanon_sum t1 _ h1 (OType.isCanon_sum t2 t3 h2 h3))
    intro ⟨l, a, r⟩
    have hd1 := OType.isCanon_down t1 h1
    have hd2 := OType.isCanon_down t2 h2
    have hd3 := OType.isCanon_down t3 h3
    conv_lhs => rw [OType.sum]
    conv_rhs => rw [OType.sum]
    rw [OType.down_sum t1 t2 h1 h2, OType.down_sum t2 t3 h2 h3]
    rw [OType.mem_canon, OType.mem_canon, List.mem_append, List.mem_append,
      List.mem_map, List.mem_map, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨⟨l0, a0, r0⟩, h0, heq⟩ | ⟨⟨l0, a0, r0⟩, h0, heq⟩)
      · rw [OType.sum, OType.mem_canon, List.mem_append, List.mem_map, List.mem_map] at h0
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        rcases h0 with ⟨⟨l1, a1, r1⟩, h1m, he1⟩ | ⟨⟨l1, a1, r1⟩, h1m, he1⟩
        · rcases Prod.mk.inj he1 with ⟨rfl, he12⟩; rcases Prod.mk.inj he12 with ⟨rfl, rfl⟩
          left
          refine ⟨(l1, a1, r1), h1m, ?_⟩
          simp only [Prod.mk.injEq, true_and]
          exact (OType.sum_assoc r1 (OType.down t2) (OType.down t3) (h1.2 _ h1m).2 hd2 hd3).symm
        · rcases Prod.mk.inj he1 with ⟨rfl, he12⟩; rcases Prod.mk.inj he12 with ⟨rfl, rfl⟩
          right
          refine ⟨(l1, a1, OType.sum r1 (OType.down t3)), ?_, rfl⟩
          rw [OType.sum, OType.mem_canon, List.mem_append, List.mem_map]
          exact Or.inl ⟨(l1, a1, r1), h1m, rfl⟩
      · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        right
        refine ⟨(OType.sum (OType.down t2) l0, a0, r0), ?_, ?_⟩
        · rw [OType.sum, OType.mem_canon, List.mem_append, List.mem_map]
          exact Or.inr (List.mem_map.2 ⟨(l0, a0, r0), h0, rfl⟩)
        · simp only [Prod.mk.injEq, and_true]
          exact (OType.sum_assoc (OType.down t1) (OType.down t2) l0 hd1 hd2 (h3.2 _ h0).1).symm
    · rintro (⟨⟨l0, a0, r0⟩, h0, heq⟩ | ⟨⟨l0, a0, r0⟩, h0, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        left
        refine ⟨(l0, a0, OType.sum r0 (OType.down t2)), ?_, ?_⟩
        · rw [OType.sum, OType.mem_canon, List.mem_append, List.mem_map]
          exact Or.inl ⟨(l0, a0, r0), h0, rfl⟩
        · simp only [Prod.mk.injEq, true_and]
          exact OType.sum_assoc r0 (OType.down t2) (OType.down t3) (h1.2 _ h0).2 hd2 hd3
      · rw [OType.sum, OType.mem_canon, List.mem_append, List.mem_map, List.mem_map] at h0
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        rcases h0 with ⟨⟨l1, a1, r1⟩, h1m, he1⟩ | ⟨⟨l1, a1, r1⟩, h1m, he1⟩
        · rcases Prod.mk.inj he1 with ⟨rfl, he12⟩; rcases Prod.mk.inj he12 with ⟨rfl, rfl⟩
          left
          refine ⟨(OType.sum (OType.down t1) l1, a1, r1), ?_, rfl⟩
          rw [OType.sum, OType.mem_canon, List.mem_append, List.mem_map]
          exact Or.inr (List.mem_map.2 ⟨(l1, a1, r1), h1m, rfl⟩)
        · rcases Prod.mk.inj he1 with ⟨rfl, he12⟩; rcases Prod.mk.inj he12 with ⟨rfl, rfl⟩
          right
          refine ⟨(l1, a1, r1), h1m, ?_⟩
          simp only [Prod.mk.injEq, and_true]
          exact OType.sum_assoc (OType.down t1) (OType.down t2) l1 hd1 hd2 (h3.2 _ h1m).1

/-- `n`-fold `OType.sum` power `t^n`. -/
def OType.pow {c k : ℕ} (t : OType c k) : ℕ → OType c k
  | 0 => OType.empty k
  | n + 1 => OType.sum (OType.pow t n) t

theorem OType.isCanon_pow {c k : ℕ} (t : OType c k) (ht : t.IsCanon) :
    ∀ n, (OType.pow t n).IsCanon
  | 0 => OType.isCanon_empty k
  | n + 1 => OType.isCanon_sum _ t (OType.isCanon_pow t ht n) ht

theorem OType.mem_powers_iff {c k : ℕ} (t : OType c k) (ht : t.IsCanon) (p : OType c k) :
    p ∈ OType.powers t ↔ ∃ n : ℕ, OType.pow t n = p := by
  have haux : ∀ (f : Fuel) (m : ℕ) (acc : List (OType c k)),
      acc.Nodup →
      (∀ x ∈ acc, x.IsCanon) →
      (∀ x, x ∈ acc ↔ ∃ i < m, OType.pow t i = x) →
      (allOTypes c k).length + 1 ≤ acc.length + f.val →
      ∀ x, x ∈ finitePowersAux OType.sum t f (OType.pow t m) acc ↔ ∃ n : ℕ, OType.pow t n = x := by
    intro f
    induction f with
    | zero =>
      intro m acc hnd hcan hacc hlen
      exfalso
      have hsub : ∀ x ∈ acc, x ∈ allOTypes c k := fun x hx => mem_allOTypes k x (hcan x hx)
      have hle : acc.length ≤ (allOTypes c k).length := by
        have := Finset.card_le_card (s := acc.toFinset) (t := (allOTypes c k).toFinset)
          (fun x hx => List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx)))
        rw [List.toFinset_card_of_nodup hnd] at this
        exact le_trans this (List.toFinset_card_le _)
      simp only [Fuel.val] at hlen; omega
    | succ f ih =>
      intro m acc hnd hcan hacc hlen x
      simp only [finitePowersAux]
      by_cases hmem : OType.pow t m ∈ acc
      · simp only [hmem, ↓reduceIte]
        rw [hacc]
        constructor
        · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
        · obtain ⟨i₀, hi₀, heq₀⟩ := (hacc _).1 hmem
          -- `pow t m = pow t i₀` with `i₀ < m`, so all powers `n ≥ m` reduce modulo `m - i₀`!
          have hred : ∀ n, ∃ j < m, OType.pow t j = OType.pow t n := by
            intro n
            induction n with
            | zero =>
              have hm_pos : 0 < m := by omega
              exact ⟨0, hm_pos, rfl⟩
            | succ n ihn =>
              obtain ⟨j, hj, hjeq⟩ := ihn
              by_cases hjm : j + 1 < m
              · exact ⟨j + 1, hjm, by simp [OType.pow, hjeq]⟩
              · have hj_eq : j + 1 = m := by omega
                refine ⟨i₀, hi₀, ?_⟩
                rw [heq₀, ← hj_eq]; simp [OType.pow, hjeq]
          rintro ⟨n, rfl⟩
          exact hred n
      · simp only [hmem, ↓reduceIte]
        have hnd' : (OType.pow t m :: acc).Nodup := List.nodup_cons.2 ⟨hmem, hnd⟩
        have hcan' : ∀ y ∈ OType.pow t m :: acc, y.IsCanon := fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact OType.isCanon_pow t ht m
          · exact hcan y hy'
        have hacc' : ∀ y, y ∈ OType.pow t m :: acc ↔ ∃ i < m + 1, OType.pow t i = y := fun y => by
          rw [List.mem_cons, hacc]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨m, Nat.lt_succ_self m, rfl⟩
            · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            by_cases him : i = m
            · exact Or.inl (him ▸ rfl)
            · exact Or.inr ⟨i, by omega, rfl⟩
        have hlen' : (allOTypes c k).length + 1 ≤ (OType.pow t m :: acc).length + f.val := by
          simp only [List.length_cons, Fuel.val] at hlen ⊢; omega
        exact ih (m + 1) (OType.pow t m :: acc) hnd' hcan' hacc' hlen' x
  exact haux (Fuel.succ (otypeCardFuel c k)) 0 [] List.nodup_nil (by simp) (by simp)
    (by simp only [List.length_nil, Nat.zero_add, Fuel.val]; have := length_allOTypes_le c k; omega) p

theorem OType.isCanon_omega {c : ℕ} : ∀ {k : ℕ} (t : OType c k), t.IsCanon → (OType.omega t).IsCanon
  | 0, _, _ => trivial
  | k + 1, t, ht => by
    apply OType.isCanon_canon
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨pw, hpw, hm⟩ := hp
    obtain ⟨n, rfl⟩ := (OType.mem_powers_iff _ (OType.isCanon_down t ht) pw).1 hpw
    obtain ⟨⟨l, a, r⟩, hmem, rfl⟩ := List.mem_map.1 hm
    exact ⟨OType.isCanon_sum _ l (OType.isCanon_pow _ (OType.isCanon_down t ht) n) (ht.2 _ hmem).1,
      OType.isCanon_sum r _ (ht.2 _ hmem).2 (OType.isCanon_omega _ (OType.isCanon_down t ht))⟩

theorem OType.isCanon_omegaStar {c : ℕ} :
    ∀ {k : ℕ} (t : OType c k), t.IsCanon → (OType.omegaStar t).IsCanon
  | 0, _, _ => trivial
  | k + 1, t, ht => by
    apply OType.isCanon_canon
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨pw, hpw, hm⟩ := hp
    obtain ⟨n, rfl⟩ := (OType.mem_powers_iff _ (OType.isCanon_down t ht) pw).1 hpw
    obtain ⟨⟨l, a, r⟩, hmem, rfl⟩ := List.mem_map.1 hm
    exact ⟨OType.isCanon_sum _ l (OType.isCanon_omegaStar _ (OType.isCanon_down t ht)) (ht.2 _ hmem).1,
      OType.isCanon_sum r _ (ht.2 _ hmem).2 (OType.isCanon_pow _ (OType.isCanon_down t ht) n)⟩

theorem OType.isCanon_shuffle {c : ℕ} :
    ∀ {k : ℕ} (ts : List (OType c k)), (∀ t ∈ ts, t.IsCanon) → (OType.shuffle ts).IsCanon
  | 0, _, _ => trivial
  | k + 1, ts, hts => by
    apply OType.isCanon_canon
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨t, ht, hm⟩ := hp
    obtain ⟨⟨l, a, r⟩, hmem, rfl⟩ := List.mem_map.1 hm
    have hη := OType.isCanon_shuffle (ts.map OType.down) fun d hd => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hd; exact OType.isCanon_down t' (hts t' ht')
    exact ⟨OType.isCanon_sum _ l hη ((hts t ht).2 _ hmem).1,
      OType.isCanon_sum r _ ((hts t ht).2 _ hmem).2 hη⟩

/-! ### Realizations of `OType.pow`, `OType.omega`, `OType.omegaStar`, and `OType.shuffle` -/

theorem typeOf_fin_prod {c : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c) (n : ℕ) :
    ∀ k : ℕ, typeOf (Lex (Fin n × L)) (fun p => col (ofLex p).2) k =
      OType.pow (typeOf L col k) n := by
  induction n with
  | zero =>
    intro k
    let e : Lex (Fin 0 × L) ≃o Empty :=
      { toFun := fun p => Fin.elim0 (ofLex p).1
        invFun := Empty.elim
        left_inv := fun p => Fin.elim0 (ofLex p).1
        right_inv := fun e => Empty.elim e
        map_rel_iff' := fun {a _} => Fin.elim0 (ofLex a).1 }
    exact (typeOf_orderIso _ Empty.elim e (fun p => Fin.elim0 (ofLex p).1) k).trans
      (typeOf_empty Empty.elim k)
  | succ n ih =>
    intro k
    -- `Lex (Fin (n + 1) × L) ≃o Lex (Lex (Fin n × L) ⊕ L)`
    let f : Lex (Lex (Fin n × L) ⊕ L) → Lex (Fin (n + 1) × L) := fun x =>
      match ofLex x with
      | .inl p => toLex ((ofLex p).1.castSucc, (ofLex p).2)
      | .inr y => toLex (Fin.last n, y)
    have hf_sm : StrictMono f := by
      intro a b hab
      cases ha : ofLex a with
      | inl p =>
        cases hb : ofLex b with
        | inl q =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb, Sum.Lex.inl_lt_inl_iff] at hab
          simp only [f, ha, hb]
          rw [Prod.Lex.lt_iff] at hab ⊢
          rcases hab with h1 | ⟨h1, h2⟩
          · exact Or.inl (Fin.castSucc_lt_castSucc_iff.2 h1)
          · exact Or.inr ⟨congrArg Fin.castSucc h1, h2⟩
        | inr y =>
          simp only [f, ha, hb, Prod.Lex.lt_iff]
          exact Or.inl (Fin.castSucc_lt_last (ofLex p).1)
      | inr x =>
        cases hb : ofLex b with
        | inl q =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb] at hab
          exact absurd hab (not_lt.2 (le_of_lt (Sum.Lex.sep q x)))
        | inr y =>
          rw [← toLex_ofLex a, ← toLex_ofLex b, ha, hb, Sum.Lex.inr_lt_inr_iff] at hab
          simp only [f, ha, hb, Prod.Lex.lt_iff]
          exact Or.inr ⟨rfl, hab⟩
    have hf_surj : Function.Surjective f := fun p => by
      rcases Fin.lastCases (motive := fun i => ∀ y : L, ∃ x, f x = toLex (i, y))
        (fun y => ⟨toLex (Sum.inr y), rfl⟩)
        (fun i y => ⟨toLex (Sum.inl (toLex (i, y))), rfl⟩) (ofLex p).1 (ofLex p).2 with ⟨x, hx⟩
      exact ⟨x, hx.trans (by rw [Prod.mk.eta, toLex_ofLex])⟩
    let e := hf_sm.orderIsoOfSurjective f hf_surj
    have hcol : ∀ x, col (ofLex (e x)).2 = (Sum.elim (fun p => col (ofLex p).2) col ∘ ofLex) x := by
      intro x
      have hx : x = toLex (ofLex x) := (toLex_ofLex x).symm
      cases h : ofLex x <;> (rw [h] at hx; subst hx; rfl)
    calc typeOf (Lex (Fin (n + 1) × L)) (fun p => col (ofLex p).2) k
        = typeOf (Lex (Lex (Fin n × L) ⊕ L)) (Sum.elim (fun p => col (ofLex p).2) col ∘ ofLex) k :=
          (typeOf_orderIso _ _ e hcol k).symm
      _ = OType.sum (typeOf (Lex (Fin n × L)) (fun p => col (ofLex p).2) k) (typeOf L col k) :=
          typeOf_sum _ _ k
      _ = OType.pow (typeOf L col k) (n + 1) := by rw [ih k]; rfl

theorem typeOf_omega {c : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c) :
    ∀ k : ℕ, typeOf (Lex (ℕ × L)) (fun p => col (ofLex p).2) k =
      OType.omega (typeOf L col k)
  | 0 => rfl
  | k + 1 => by
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _)
      (OType.isCanon_omega _ (typeOf_isCanon _ _ _))
    intro ⟨l, a, r⟩
    rw [mem_typeOf_iff]
    simp only [OType.omega, typeOf_down]
    rw [OType.mem_canon, List.mem_flatMap]
    have hLt : ∀ (n : ℕ) (x : L),
        typeOf {p : Lex (ℕ × L) // p < toLex (n, x)} (fun p => col (ofLex p.1).2) k =
        OType.sum (OType.pow (typeOf L col k) n) (typeOf {y : L // y < x} (fun y => col y.1) k) := by
      intro n x
      let f : Lex (Lex (Fin n × L) ⊕ {y : L // y < x}) → {p : Lex (ℕ × L) // p < toLex (n, x)} :=
        fun z => match ofLex z with
          | .inl q => ⟨toLex ((ofLex q).1.val, (ofLex q).2),
              Prod.Lex.lt_iff.2 (Or.inl (ofLex q).1.isLt)⟩
          | .inr y => ⟨toLex (n, y.1), Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, y.2⟩)⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl q1 =>
          cases hv : ofLex v with
          | inl q2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            rw [Prod.Lex.lt_iff] at huv ⊢
            rcases huv with h1 | ⟨h1, h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨congrArg Fin.val h1, h2⟩
          | inr y2 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Prod.Lex.lt_iff.2 (Or.inl (ofLex q1).1.isLt)
        | inr y1 =>
          cases hv : ofLex v with
          | inl q2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep q2 y1)))
          | inr y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, huv⟩)
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        rw [Prod.Lex.lt_iff] at hp
        rcases hp with h1 | ⟨h1, h2⟩
        · exact ⟨toLex (Sum.inl (toLex (⟨(ofLex p).1, h1⟩, (ofLex p).2))),
            Subtype.ext (by simp [f, Prod.mk.eta])⟩
        · refine ⟨toLex (Sum.inr ⟨(ofLex p).2, h2⟩), Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply ofLex.injective
          exact Prod.ext h1.symm rfl
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (ofLex (e z).1).2 =
          (Sum.elim (fun q : Lex (Fin n × L) => col (ofLex q).2) (fun y : {y : L // y < x} => col y.1) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum, typeOf_fin_prod]
    have hGt : ∀ (n : ℕ) (x : L),
        typeOf {p : Lex (ℕ × L) // toLex (n, x) < p} (fun p => col (ofLex p.1).2) k =
        OType.sum (typeOf {y : L // x < y} (fun y => col y.1) k) (OType.omega (typeOf L col k)) := by
      intro n x
      let f : Lex ({y : L // x < y} ⊕ Lex (ℕ × L)) → {p : Lex (ℕ × L) // toLex (n, x) < p} :=
        fun z => match ofLex z with
          | .inl y => ⟨toLex (n, y.1), Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, y.2⟩)⟩
          | .inr q => ⟨toLex (n + 1 + (ofLex q).1, (ofLex q).2),
              Prod.Lex.lt_iff.2 (Or.inl (show n < n + 1 + (ofLex q).1 by omega))⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl y1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, huv⟩)
          | inr q2 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Prod.Lex.lt_iff.2 (Or.inl (by simp; omega))
        | inr q1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep y2 q1)))
          | inr q2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            rw [Prod.Lex.lt_iff] at huv ⊢
            rcases huv with h1 | ⟨h1, h2⟩
            · exact Or.inl (by simp; omega)
            · exact Or.inr ⟨by simp [h1], h2⟩
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        rw [Prod.Lex.lt_iff] at hp
        rcases hp with h1 | ⟨h1, h2⟩
        · simp only [ofLex_toLex] at h1
          refine ⟨toLex (Sum.inr (toLex ((ofLex p).1 - (n + 1), (ofLex p).2))), Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply ofLex.injective
          exact Prod.ext (by simp; omega) rfl
        · refine ⟨toLex (Sum.inl ⟨(ofLex p).2, h2⟩), Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply ofLex.injective
          exact Prod.ext h1 rfl
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (ofLex (e z).1).2 =
          (Sum.elim (fun y : {y : L // x < y} => col y.1) (fun q : Lex (ℕ × L) => col (ofLex q).2) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum, typeOf_omega col k]
    constructor
    · rintro ⟨p, hl, ha, hr⟩
      have hp : p = toLex ((ofLex p).1, (ofLex p).2) := by rw [Prod.mk.eta, toLex_ofLex]
      rw [hp] at hl hr
      refine ⟨OType.pow (typeOf L col k) (ofLex p).1,
        (OType.mem_powers_iff _ (typeOf_isCanon _ _ _) _).2 ⟨(ofLex p).1, rfl⟩, ?_⟩
      rw [List.mem_map]
      refine ⟨(typeOf {y : L // y < (ofLex p).2} (fun y => col y.1) k, col (ofLex p).2,
               typeOf {y : L // (ofLex p).2 < y} (fun y => col y.1) k),
        (mem_typeOf_iff col k _).2 ⟨(ofLex p).2, rfl, rfl, rfl⟩, ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨(hLt _ _).symm.trans hl, ha, (hGt _ _).symm.trans hr⟩
    · rintro ⟨pw, hpw, hm⟩
      obtain ⟨n, rfl⟩ := (OType.mem_powers_iff _ (typeOf_isCanon _ _ _) pw).1 hpw
      obtain ⟨⟨l0, a0, r0⟩, h0, heq⟩ := List.mem_map.1 hm
      obtain ⟨x, rfl, rfl, rfl⟩ := (mem_typeOf_iff col k _).1 h0
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨toLex (n, x), hLt n x, rfl, hGt n x⟩

theorem typeOf_omegaStar {c : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c) :
    ∀ k : ℕ, typeOf (Lex (ℕᵒᵈ × L)) (fun p => col (ofLex p).2) k =
      OType.omegaStar (typeOf L col k)
  | 0 => rfl
  | k + 1 => by
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _)
      (OType.isCanon_omegaStar _ (typeOf_isCanon _ _ _))
    intro ⟨l, a, r⟩
    rw [mem_typeOf_iff]
    simp only [OType.omegaStar, typeOf_down]
    rw [OType.mem_canon, List.mem_flatMap]
    have hLt : ∀ (n : ℕ) (x : L),
        typeOf {p : Lex (ℕᵒᵈ × L) // p < toLex (OrderDual.toDual n, x)} (fun p => col (ofLex p.1).2) k =
        OType.sum (OType.omegaStar (typeOf L col k)) (typeOf {y : L // y < x} (fun y => col y.1) k) := by
      intro n x
      let f : Lex (Lex (ℕᵒᵈ × L) ⊕ {y : L // y < x}) →
          {p : Lex (ℕᵒᵈ × L) // p < toLex (OrderDual.toDual n, x)} :=
        fun z => match ofLex z with
          | .inl q => ⟨toLex (OrderDual.toDual (n + 1 + OrderDual.ofDual (ofLex q).1), (ofLex q).2),
              Prod.Lex.lt_iff.2 (Or.inl (show n < n + 1 + OrderDual.ofDual (ofLex q).1 by omega))⟩
          | .inr y => ⟨toLex (OrderDual.toDual n, y.1), Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, y.2⟩)⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl q1 =>
          cases hv : ofLex v with
          | inl q2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            rw [Prod.Lex.lt_iff] at huv ⊢
            rcases huv with h1 | ⟨h1, h2⟩
            · have h1' : OrderDual.ofDual (ofLex q2).1 < OrderDual.ofDual (ofLex q1).1 := h1
              exact Or.inl (show n + 1 + OrderDual.ofDual (ofLex q2).1 < n + 1 + OrderDual.ofDual (ofLex q1).1 by omega)
            · exact Or.inr ⟨by simp [h1], h2⟩
          | inr y2 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Prod.Lex.lt_iff.2 (Or.inl (show n < n + 1 + OrderDual.ofDual (ofLex q1).1 by omega))
        | inr y1 =>
          cases hv : ofLex v with
          | inl q2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep q2 y1)))
          | inr y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, huv⟩)
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        rw [Prod.Lex.lt_iff] at hp
        rcases hp with h1 | ⟨h1, h2⟩
        · have h1' : n < OrderDual.ofDual (ofLex p).1 := h1
          refine ⟨toLex (Sum.inl (toLex (OrderDual.toDual (OrderDual.ofDual (ofLex p).1 - (n + 1)), (ofLex p).2))),
            Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply ofLex.injective
          exact Prod.ext (OrderDual.ofDual.injective (by simp; omega)) rfl
        · refine ⟨toLex (Sum.inr ⟨(ofLex p).2, h2⟩), Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply ofLex.injective
          exact Prod.ext h1.symm rfl
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (ofLex (e z).1).2 =
          (Sum.elim (fun q : Lex (ℕᵒᵈ × L) => col (ofLex q).2) (fun y : {y : L // y < x} => col y.1) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum, typeOf_omegaStar col k]
    have hGt : ∀ (n : ℕ) (x : L),
        typeOf {p : Lex (ℕᵒᵈ × L) // toLex (OrderDual.toDual n, x) < p} (fun p => col (ofLex p.1).2) k =
        OType.sum (typeOf {y : L // x < y} (fun y => col y.1) k) (OType.pow (typeOf L col k) n) := by
      intro n x
      let f : Lex ({y : L // x < y} ⊕ Lex (Fin n × L)) →
          {p : Lex (ℕᵒᵈ × L) // toLex (OrderDual.toDual n, x) < p} :=
        fun z => match ofLex z with
          | .inl y => ⟨toLex (OrderDual.toDual n, y.1), Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, y.2⟩)⟩
          | .inr q => ⟨toLex (OrderDual.toDual (n - 1 - (ofLex q).1.val), (ofLex q).2),
              Prod.Lex.lt_iff.2 (Or.inl (show n - 1 - (ofLex q).1.val < n by have := (ofLex q).1.isLt; omega))⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl y1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, huv⟩)
          | inr q2 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Prod.Lex.lt_iff.2 (Or.inl (show n - 1 - (ofLex q2).1.val < n by have := (ofLex q2).1.isLt; omega))
        | inr q1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep y2 q1)))
          | inr q2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            rw [Prod.Lex.lt_iff] at huv ⊢
            rcases huv with h1 | ⟨h1, h2⟩
            · have hlt1 := (ofLex q1).1.isLt; have hlt2 := (ofLex q2).1.isLt
              exact Or.inl (show n - 1 - (ofLex q2).1.val < n - 1 - (ofLex q1).1.val by omega)
            · exact Or.inr ⟨by simp [h1], h2⟩
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        rw [Prod.Lex.lt_iff] at hp
        rcases hp with h1 | ⟨h1, h2⟩
        · have h1' : OrderDual.ofDual (ofLex p).1 < n := h1
          refine ⟨toLex (Sum.inr (toLex (⟨n - 1 - OrderDual.ofDual (ofLex p).1, by omega⟩, (ofLex p).2))),
            Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply ofLex.injective
          exact Prod.ext (OrderDual.ofDual.injective (by simp; omega)) rfl
        · refine ⟨toLex (Sum.inl ⟨(ofLex p).2, h2⟩), Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply ofLex.injective
          exact Prod.ext h1 rfl
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (ofLex (e z).1).2 =
          (Sum.elim (fun y : {y : L // x < y} => col y.1) (fun q : Lex (Fin n × L) => col (ofLex q).2) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum, typeOf_fin_prod]
    constructor
    · rintro ⟨p, hl, ha, hr⟩
      have hp : p = toLex (OrderDual.toDual (OrderDual.ofDual (ofLex p).1), (ofLex p).2) := by
        rw [OrderDual.toDual_ofDual, Prod.mk.eta, toLex_ofLex]
      rw [hp] at hl hr
      refine ⟨OType.pow (typeOf L col k) (OrderDual.ofDual (ofLex p).1),
        (OType.mem_powers_iff _ (typeOf_isCanon _ _ _) _).2 ⟨_, rfl⟩, ?_⟩
      rw [List.mem_map]
      refine ⟨(typeOf {y : L // y < (ofLex p).2} (fun y => col y.1) k, col (ofLex p).2,
               typeOf {y : L // (ofLex p).2 < y} (fun y => col y.1) k),
        (mem_typeOf_iff col k _).2 ⟨(ofLex p).2, rfl, rfl, rfl⟩, ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨(hLt _ _).symm.trans hl, ha, (hGt _ _).symm.trans hr⟩
    · rintro ⟨pw, hpw, hm⟩
      obtain ⟨n, rfl⟩ := (OType.mem_powers_iff _ (typeOf_isCanon _ _ _) pw).1 hpw
      obtain ⟨⟨l0, a0, r0⟩, h0, heq⟩ := List.mem_map.1 hm
      obtain ⟨x, rfl, rfl, rfl⟩ := (mem_typeOf_iff col k _).1 h0
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨toLex (OrderDual.toDual n, x), hLt n x, rfl, hGt n x⟩

/-! ### Dense shuffle `typeOf_dense_sum` and concrete realization over `ℚ` -/

/-- General dense-shuffle theorem: if `Q` is a dense linear order without endpoints and every
    `k`-type in `S` occurs densely and unboundedly in `Q`, then the lexicographic sum
    `Lex (Σ q : Q, L q)` has `k`-type `OType.shuffle S`! -/
theorem typeOf_dense_sum {c : ℕ} {Q : Type*} [LinearOrder Q]
    {L : Q → Type*} [∀ q, LinearOrder (L q)] (col : ∀ q, L q → Fin c) :
    ∀ (k : ℕ) (S : List (OType c k)),
      (∀ t ∈ S, t.IsCanon) →
      (∀ q : Q, typeOf (L q) (col q) k ∈ S) →
      (∀ t ∈ S, ∀ a b : Q, a < b → ∃ q, a < q ∧ q < b ∧ typeOf (L q) (col q) k = t) →
      (∀ t ∈ S, ∀ a : Q, ∃ q, q < a ∧ typeOf (L q) (col q) k = t) →
      (∀ t ∈ S, ∀ a : Q, ∃ q, a < q ∧ typeOf (L q) (col q) k = t) →
      (∀ t ∈ S, ∃ q : Q, typeOf (L q) (col q) k = t) →
      typeOf (Lex (Σ q : Q, L q)) (fun p => col (ofLex p).1 (ofLex p).2) k = OType.shuffle S
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, S, hScan, hmemS, hbetw, hbelow, habove, hex => by
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _) (OType.isCanon_shuffle S hScan)
    intro ⟨l, a, r⟩
    rw [mem_typeOf_iff]
    simp only [OType.shuffle]
    rw [OType.mem_canon, List.mem_flatMap]
    have hdown_can : ∀ d ∈ S.map OType.down, d.IsCanon := fun d hd => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd; exact OType.isCanon_down t (hScan t ht)
    have hLt : ∀ (q : Q) (x : L q),
        typeOf {p : Lex (Σ r : Q, L r) // p < toLex ⟨q, x⟩}
          (fun p => col (ofLex p.1).1 (ofLex p.1).2) k =
        OType.sum (OType.shuffle (S.map OType.down)) (typeOf {y : L q // y < x} (fun y => col q y.1) k) := by
      intro q x
      let QL := {r : Q // r < q}
      let f : Lex (Lex (Σ r : QL, L r.1) ⊕ {y : L q // y < x}) →
          {p : Lex (Σ r : Q, L r) // p < toLex ⟨q, x⟩} := fun z =>
        match ofLex z with
        | .inl u => ⟨toLex ⟨(ofLex u).1.1, (ofLex u).2⟩, Sigma.Lex.left _ _ (ofLex u).1.2⟩
        | .inr y => ⟨toLex ⟨q, y.1⟩, Sigma.Lex.right _ _ y.2⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl u1 =>
          cases hv : ofLex v with
          | inl v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            cases huv with
            | left _ _ hlt => exact Sigma.Lex.left _ _ hlt
            | right _ _ hlt => exact Sigma.Lex.right _ _ hlt
          | inr y2 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.left _ _ (ofLex u1).1.2
        | inr y1 =>
          cases hv : ofLex v with
          | inl v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep v1 y1)))
          | inr y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.right _ _ huv
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        have hp' : Sigma.Lex (· < ·) (fun _ => (· < ·)) (ofLex p) ⟨q, x⟩ := hp
        cases hp' with
        | @left i _ a1 _ hlt =>
          exact ⟨toLex (Sum.inl (toLex ⟨⟨i, hlt⟩, a1⟩)), Subtype.ext (by simp [f]; rfl)⟩
        | @right _ a1 _ hlt =>
          exact ⟨toLex (Sum.inr ⟨a1, hlt⟩), Subtype.ext (by simp [f]; rfl)⟩
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (ofLex (e z).1).1 (ofLex (e z).1).2 =
          (Sum.elim (fun u : Lex (Σ r : QL, L r.1) => col (ofLex u).1.1 (ofLex u).2)
                    (fun y : {y : L q // y < x} => col q y.1) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum]
      congr 1
      apply typeOf_dense_sum (Q := QL) (L := fun r => L r.1) (fun r => col r.1) k (S.map OType.down) hdown_can
      · intro r; exact List.mem_map.2 ⟨typeOf (L r.1) (col r.1) (k + 1), hmemS r.1, typeOf_down _ _ k⟩
      · intro d hd a b hab
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r, har, hrb, htr⟩ := hbetw t ht a.1 b.1 hab
        exact ⟨⟨r, lt_trans hrb b.2⟩, har, hrb, by rw [← typeOf_down _ _ k, htr]⟩
      · intro d hd a
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r, hra, htr⟩ := hbelow t ht a.1
        exact ⟨⟨r, lt_trans hra a.2⟩, hra, by rw [← typeOf_down _ _ k, htr]⟩
      · intro d hd a
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r, har, hrq, htr⟩ := hbetw t ht a.1 q a.2
        exact ⟨⟨r, hrq⟩, har, by rw [← typeOf_down _ _ k, htr]⟩
      · intro d hd
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r, hrq, htr⟩ := hbelow t ht q
        exact ⟨⟨r, hrq⟩, by rw [← typeOf_down _ _ k, htr]⟩
    have hGt : ∀ (q : Q) (x : L q),
        typeOf {p : Lex (Σ r : Q, L r) // toLex ⟨q, x⟩ < p}
          (fun p => col (ofLex p.1).1 (ofLex p.1).2) k =
        OType.sum (typeOf {y : L q // x < y} (fun y => col q y.1) k) (OType.shuffle (S.map OType.down)) := by
      intro q x
      let QR := {r : Q // q < r}
      let f : Lex ({y : L q // x < y} ⊕ Lex (Σ r : QR, L r.1)) →
          {p : Lex (Σ r : Q, L r) // toLex ⟨q, x⟩ < p} := fun z =>
        match ofLex z with
        | .inl y => ⟨toLex ⟨q, y.1⟩, Sigma.Lex.right _ _ y.2⟩
        | .inr u => ⟨toLex ⟨(ofLex u).1.1, (ofLex u).2⟩, Sigma.Lex.left _ _ (ofLex u).1.2⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl y1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.right _ _ huv
          | inr v1 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.left _ _ (ofLex v1).1.2
        | inr u1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep y2 u1)))
          | inr v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            cases huv with
            | left _ _ hlt => exact Sigma.Lex.left _ _ hlt
            | right _ _ hlt => exact Sigma.Lex.right _ _ hlt
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        have hp' : Sigma.Lex (· < ·) (fun _ => (· < ·)) ⟨q, x⟩ (ofLex p) := hp
        cases hp' with
        | @left _ j _ b1 hlt =>
          exact ⟨toLex (Sum.inr (toLex ⟨⟨j, hlt⟩, b1⟩)), Subtype.ext (by simp [f]; rfl)⟩
        | @right _ _ b1 hlt =>
          exact ⟨toLex (Sum.inl ⟨b1, hlt⟩), Subtype.ext (by simp [f]; rfl)⟩
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (ofLex (e z).1).1 (ofLex (e z).1).2 =
          (Sum.elim (fun y : {y : L q // x < y} => col q y.1)
                    (fun u : Lex (Σ r : QR, L r.1) => col (ofLex u).1.1 (ofLex u).2) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum]
      congr 1
      apply typeOf_dense_sum (Q := QR) (L := fun r => L r.1) (fun r => col r.1) k (S.map OType.down) hdown_can
      · intro r; exact List.mem_map.2 ⟨typeOf (L r.1) (col r.1) (k + 1), hmemS r.1, typeOf_down _ _ k⟩
      · intro d hd a b hab
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r, har, hrb, htr⟩ := hbetw t ht a.1 b.1 hab
        exact ⟨⟨r, lt_trans a.2 har⟩, har, hrb, by rw [← typeOf_down _ _ k, htr]⟩
      · intro d hd a
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r, hqr, hra, htr⟩ := hbetw t ht q a.1 a.2
        exact ⟨⟨r, hqr⟩, hra, by rw [← typeOf_down _ _ k, htr]⟩
      · intro d hd a
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r, har, htr⟩ := habove t ht a.1
        exact ⟨⟨r, lt_trans a.2 har⟩, har, by rw [← typeOf_down _ _ k, htr]⟩
      · intro d hd
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r, hqr, htr⟩ := habove t ht q
        exact ⟨⟨r, hqr⟩, by rw [← typeOf_down _ _ k, htr]⟩
    constructor
    · rintro ⟨p, hl, ha, hr⟩
      have hp : p = toLex ⟨(ofLex p).1, (ofLex p).2⟩ := by rw [toLex_ofLex]
      rw [hp] at hl hr
      refine ⟨typeOf (L (ofLex p).1) (col (ofLex p).1) (k + 1), hmemS (ofLex p).1, ?_⟩
      rw [List.mem_map]
      refine ⟨(typeOf {y : L (ofLex p).1 // y < (ofLex p).2} (fun y => col _ y.1) k,
               col (ofLex p).1 (ofLex p).2,
               typeOf {y : L (ofLex p).1 // (ofLex p).2 < y} (fun y => col _ y.1) k),
        (mem_typeOf_iff (col (ofLex p).1) k _).2 ⟨(ofLex p).2, rfl, rfl, rfl⟩, ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨(hLt _ _).symm.trans hl, ha, (hGt _ _).symm.trans hr⟩
    · rintro ⟨t, ht, hm⟩
      obtain ⟨q, rfl⟩ := hex t ht
      obtain ⟨⟨l0, a0, r0⟩, h0, heq⟩ := List.mem_map.1 hm
      obtain ⟨x, rfl, rfl, rfl⟩ := (mem_typeOf_iff (col q) k _).1 h0
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨toLex ⟨q, x⟩, hLt q x, rfl, hGt q x⟩

/-- Concrete dense coloring `ℚ → Fin m` (`m ≥ 1`) via `(Nat.log 2 q.den) % m`. -/
def denseCol (m : ℕ) (hm : 0 < m) (q : ℚ) : Fin m :=
  ⟨Nat.log 2 q.den % m, Nat.mod_lt _ hm⟩

theorem denseCol_between (m : ℕ) (hm : 0 < m) (r : Fin m) (a b : ℚ) (hab : a < b) :
    ∃ q : ℚ, a < q ∧ q < b ∧ denseCol m hm q = r := by
  -- Choose `e = t * m + r.val` with `e ≥ 1` and `2 < 2^e * (b - a)`.
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (b - a))
  let t : ℕ := N + 1
  let e : ℕ := t * m + r.val
  have he_pos : 1 ≤ e := by
    have : 1 ≤ t * m := Nat.mul_pos (by omega) hm
    omega
  have h2e_gt : (2 : ℚ) < (2 : ℚ) ^ e * (b - a) := by
    have hlt : (N : ℚ) < (2 : ℚ) ^ e := by
      have hnat : N < 2 ^ e := lt_of_lt_of_le (by
        have : t ≤ t * m := Nat.le_mul_of_pos_right t hm; omega) (Nat.lt_two_pow_self.le)
      exact_mod_cast hnat
    have h1 : 2 / (b - a) < (2 : ℚ) ^ e := lt_trans hN hlt
    exact (div_lt_iff₀ hba).1 h1
  let z : ℤ := ⌊(2 : ℚ) ^ e * a⌋ + 1
  have hz1 : (2 : ℚ) ^ e * a < (z : ℚ) := by
    simp only [z, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one _
  have hz2 : (z : ℚ) ≤ (2 : ℚ) ^ e * a + 1 := by
    simp only [z, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le ((2 : ℚ) ^ e * a)]
  let u : ℤ := if z % 2 = 0 then z + 1 else z
  have hu_odd : u % 2 = 1 := by
    simp only [u]; split_ifs with h <;> omega
  have hu_gt : (2 : ℚ) ^ e * a < (u : ℚ) := by
    simp only [u]; split_ifs
    · push_cast; linarith
    · exact hz1
  have hu_lt : (u : ℚ) < (2 : ℚ) ^ e * b := by
    have hle : (u : ℚ) ≤ (z : ℚ) + 1 := by
      simp only [u]; split_ifs <;> push_cast <;> linarith
    linarith [h2e_gt]
  have hcop : Nat.Coprime u.natAbs (2 ^ e) := by
    have hmod : u.natAbs % 2 = 1 := by omega
    have h2 : Nat.Coprime u.natAbs 2 := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod]
      rfl
    exact h2.pow_right e
  have h2e_ne : (2 ^ e : ℕ) ≠ 0 := by positivity
  let q : ℚ := { num := u, den := 2 ^ e, den_nz := h2e_ne, reduced := hcop }
  have h2e_pos : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
  have hq_eq : q = (u : ℚ) / (2 : ℚ) ^ e := by
    rw [← Rat.num_div_den q]
    simp [q]
  have hden : q.den = 2 ^ e := rfl
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [hq_eq, lt_div_iff₀ h2e_pos]; linarith
  · rw [hq_eq, div_lt_iff₀ h2e_pos]; linarith
  · apply Fin.ext
    simp only [denseCol, hden, Nat.log_pow (by omega : 1 < 2), e]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-! ### Formula evaluation on `OType c k` -/

/-- Insert `x` at position `j` in a list (for `j ≤ xs.length`). -/
def listInsertAt {α : Type} : ℕ → α → List α → List α
  | 0, x, xs => x :: xs
  | _ + 1, x, [] => [x]
  | j + 1, x, y :: ys => y :: listInsertAt j x ys

/-- Replace the `j`-th element of a list with two elements `a, b`. -/
def listSplitAt {α : Type} : ℕ → α → α → List α → List α
  | 0, a, b, _ :: xs => a :: b :: xs
  | 0, a, b, [] => [a, b]
  | j + 1, a, b, y :: ys => y :: listSplitAt j a b ys
  | _ + 1, a, b, [] => [a, b]

/-- Evaluate a `COForm c n` of quantifier rank `≤ k` on a sorted configuration of `m` distinct
    points with colors `pts : List (Fin c)` (length `m`), open-interval `k`-types
    `gaps : List (OType c k)` (length `m + 1`), and variable assignment `env : Fin n → Fin m`. -/
def evalCOForm {c : ℕ} :
    ∀ {n m : ℕ} (k : ℕ), COForm c n →
      List (Fin c) → List (OType c k) → (Fin n → Fin m) → Bool
  | _, _, _, .falsum, _, _, _ => false
  | _, _, _, .eq i j, _, _, env => decide (env i = env j)
  | _, _, _, .lt i j, _, _, env => decide ((env i).val < (env j).val)
  | _, _, _, .col i r, pts, _, env =>
    match pts[(env i).val]? with
    | some a => decide (a = r)
    | none => false
  | _, _, k, .imp φ ψ, pts, gaps, env =>
    !evalCOForm k φ pts gaps env || evalCOForm k ψ pts gaps env
  | _, _, 0, .ex _, _, _, _ => false
  | n, m, k + 1, .ex φ, pts, gaps, env =>
    let downGaps := gaps.map OType.down
    let hitExisting := (List.finRange m).any fun j =>
      evalCOForm k φ pts downGaps (Fin.snoc env j)
    let hitGap := (List.finRange (m + 1)).any fun j =>
      match gaps[j.val]? with
      | none => false
      | some g =>
        g.any fun (l, a, r) =>
          let pts' := listInsertAt j.val a pts
          let gaps' := listSplitAt j.val l r downGaps
          let shift (v : Fin m) : Fin (m + 1) :=
            if h : v.val < j.val then ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
            else ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩
          evalCOForm k φ pts' gaps' (Fin.snoc (fun i => shift (env i)) j)
    hitExisting || hitGap

/-- Evaluate a closed sentence `φ : COForm c 0` on a `k`-type `t : OType c k` (`φ.qrank ≤ k`). -/
def evalSentence {c : ℕ} (k : ℕ) (φ : COForm c 0) (t : OType c k) : Bool :=
  evalCOForm (m := 0) k φ [] [t] Fin.elim0

/-! ### Correctness of `evalCOForm` and `evalSentence` -/

private lemma listInsertAt_getElem? {α : Type} (j : ℕ) (x : α) (xs : List α) (hj : j ≤ xs.length)
    (i : ℕ) :
    (listInsertAt j x xs)[i]? =
      if i < j then xs[i]?
      else if i = j then some x
      else xs[i - 1]? := by
  induction j generalizing xs i with
  | zero =>
    cases i with
    | zero => simp [listInsertAt]
    | succ i => simp [listInsertAt]
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      cases i with
      | zero => simp [listInsertAt]
      | succ i =>
        simp only [listInsertAt, List.getElem?_cons_succ]
        rw [ih ys (by simpa using hj) i]
        split_ifs with h1 h2 h3 h4
        · rfl
        · omega
        · omega
        · omega
        · rfl
        · omega
        · omega
        · omega
        · have hi : i ≥ 1 := by omega
          cases i with
          | zero => omega
          | succ i' => simp

private lemma listInsertAt_length {α : Type} (j : ℕ) (x : α) (xs : List α) (hj : j ≤ xs.length) :
    (listInsertAt j x xs).length = xs.length + 1 := by
  induction j generalizing xs with
  | zero => simp [listInsertAt]
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons y ys => simp [listInsertAt, ih ys (by simpa using hj)]

private lemma listSplitAt_getElem? {α : Type} (j : ℕ) (a b : α) (xs : List α)
    (hj : j < xs.length) (i : ℕ) :
    (listSplitAt j a b xs)[i]? =
      if i < j then xs[i]?
      else if i = j then some a
      else if i = j + 1 then some b
      else xs[i - 1]? := by
  induction j generalizing xs i with
  | zero =>
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      cases i with
      | zero => simp [listSplitAt]
      | succ i =>
        cases i with
        | zero => simp [listSplitAt]
        | succ i => simp [listSplitAt]
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      cases i with
      | zero => simp [listSplitAt]
      | succ i =>
        simp only [listSplitAt, List.getElem?_cons_succ]
        rw [ih ys (by simpa using hj) i]
        split_ifs <;> try omega
        · rfl
        · rfl
        · rfl
        · cases i with
          | zero => omega
          | succ i' => simp

private lemma listSplitAt_length {α : Type} (j : ℕ) (a b : α) (xs : List α)
    (hj : j < xs.length) :
    (listSplitAt j a b xs).length = xs.length + 1 := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hj
    | cons y ys => simp [listSplitAt]
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons y ys => simp [listSplitAt, ih ys (by simpa using hj)]

/-- Membership predicate for the `j`-th open gap determined by `m` strictly increasing points `p`. -/
def gapPred {L : Type*} [LinearOrder L] {m : ℕ} (p : Fin m → L) (j : Fin (m + 1)) (x : L) : Prop :=
  (∀ h : 0 < j.val, p ⟨j.val - 1, by omega⟩ < x) ∧ (∀ h : j.val < m, x < p ⟨j.val, h⟩)

private lemma getElem?_finRange (n i : ℕ) :
    (List.finRange n)[i]? = if h : i < n then some ⟨i, h⟩ else none := by
  by_cases h : i < n
  · rw [dite_eq_left h, List.getElem?_eq_getElem (by simp [h]), List.getElem_finRange]; rfl
  · rw [dite_eq_right h, List.getElem?_eq_none (by simp; omega)]

/-- Insert a new point `y` into gap `j` of a sorted `m`-tuple `p`. -/
def insertPoint {L : Type*} {m : ℕ} (p : Fin m → L) (j : Fin (m + 1)) (y : L) :
    Fin (m + 1) → L := fun i =>
  if h1 : i.val < j.val then p ⟨i.val, by omega⟩
  else if h2 : i.val = j.val then y
  else p ⟨i.val - 1, by omega⟩

private lemma insertPoint_strictMono {L : Type*} [LinearOrder L] {m : ℕ}
    {p : Fin m → L} (hp : StrictMono p) (j : Fin (m + 1)) {y : L} (hy : gapPred p j y) :
    StrictMono (insertPoint p j y) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  simp only [insertPoint]
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
  · exact hp (by show a.val < b.val; exact hab')
  · exact lt_of_le_of_lt (hp.monotone (by show a.val ≤ j.val - 1; omega)) (hy.1 (by omega))
  · exact hp (by show a.val < b.val - 1; omega)
  · omega
  · omega
  · exact lt_of_lt_of_le (hy.2 (by omega)) (hp.monotone (by show j.val ≤ b.val - 1; omega))
  · omega
  · omega
  · exact hp (by show a.val - 1 < b.val - 1; omega)

private lemma insertPoint_shift {L : Type*} {m : ℕ} (p : Fin m → L) (j : Fin (m + 1)) (y : L)
    (v : Fin m) :
    insertPoint p j y (if _ : v.val < j.val then ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
                       else ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩) = p v := by
  split_ifs with h
  · simp [insertPoint, h]
  · simp only [insertPoint]
    have h1 : ¬ (v.val + 1 < j.val) := by omega
    have h2 : ¬ (v.val + 1 = j.val) := by omega
    simp [h1, h2]

private lemma insertPoint_self {L : Type*} {m : ℕ} (p : Fin m → L) (j : Fin (m + 1)) (y : L) :
    insertPoint p j y j = y := by
  simp [insertPoint]

private lemma exists_eq_or_gap {L : Type*} [LinearOrder L] {m : ℕ}
    {p : Fin m → L} (hp : StrictMono p) (y : L) :
    (∃ j : Fin m, p j = y) ∨ (∃ j : Fin (m + 1), gapPred p j y) := by
  by_cases hhit : ∃ j : Fin m, p j = y
  · exact Or.inl hhit
  · right
    push_neg at hhit
    by_cases hgt : ∃ j : Fin m, y < p j
    · classical
      let j0 : ℕ := Nat.find (show ∃ n, ∃ h : n < m, y < p ⟨n, h⟩ from
        let ⟨j, hj⟩ := hgt; ⟨j.val, j.isLt, hj⟩)
      obtain ⟨hj0m, hyj0⟩ := Nat.find_spec (show ∃ n, ∃ h : n < m, y < p ⟨n, h⟩ from
        let ⟨j, hj⟩ := hgt; ⟨j.val, j.isLt, hj⟩)
      refine ⟨⟨j0, Nat.lt_succ_of_lt hj0m⟩, ?_, ?_⟩
      · intro hpos
        have hpos' : 0 < j0 := hpos
        have hnot : ¬ y < p ⟨j0 - 1, by omega⟩ := fun hlt =>
          Nat.find_min (show ∃ n, ∃ h : n < m, y < p ⟨n, h⟩ from
            let ⟨j, hj⟩ := hgt; ⟨j.val, j.isLt, hj⟩) (show j0 - 1 < j0 by omega) ⟨by omega, hlt⟩
        exact lt_of_le_of_ne (not_lt.1 hnot) (hhit ⟨j0 - 1, by omega⟩)
      · intro _; exact hyj0
    · push_neg at hgt
      refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_, fun h => absurd h (lt_irrefl m)⟩
      intro hpos
      exact lt_of_le_of_ne (hgt ⟨m - 1, by omega⟩) (hhit ⟨m - 1, by omega⟩)

/-- Colors of `m` sorted points. -/
def ptsOf {L : Type*} {c m : ℕ} (p : Fin m → L) (col : L → Fin c) : List (Fin c) :=
  (List.finRange m).map (fun j => col (p j))

/-- Open-interval `k`-types of the `m + 1` gaps determined by `p`. -/
noncomputable def gapsOf {L : Type*} [LinearOrder L] {c m : ℕ}
    (p : Fin m → L) (col : L → Fin c) (k : ℕ) : List (OType c k) :=
  (List.finRange (m + 1)).map fun j =>
    typeOf {x : L // gapPred p j x} (fun x => col x.1) k

private lemma ptsOf_insertPoint {L : Type*} {c m : ℕ} (p : Fin m → L) (col : L → Fin c)
    (j : Fin (m + 1)) (y : L) :
    ptsOf (insertPoint p j y) col = listInsertAt j.val (col y) (ptsOf p col) := by
  apply List.ext_getElem?
  intro i
  rw [listInsertAt_getElem? j.val (col y) (ptsOf p col) (by simp [ptsOf]; omega)]
  simp only [ptsOf, List.getElem?_map, getElem?_finRange]
  by_cases hi : i < m + 1
  · rw [dite_eq_left hi]
    by_cases h1 : i < j.val
    · rw [ite_eq_left h1, dite_eq_left (by omega)]
      simp only [Option.map_some, Option.some.injEq, insertPoint, dite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = j.val
      · rw [ite_eq_left h2]
        simp only [Option.map_some, Option.some.injEq, insertPoint, dite_eq_right h1,
          dite_eq_left h2]
      · rw [ite_eq_right h2, dite_eq_left (by omega)]
        simp only [Option.map_some, Option.some.injEq, insertPoint, dite_eq_right h1,
          dite_eq_right h2]
  · rw [dite_eq_right hi]
    have h1 : ¬ i < j.val := by omega
    have h2 : ¬ i = j.val := by omega
    rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right (by omega)]
    rfl

private lemma gapsOf_down {L : Type*} [LinearOrder L] {c m : ℕ}
    (p : Fin m → L) (col : L → Fin c) (k : ℕ) :
    (gapsOf p col (k + 1)).map OType.down = gapsOf p col k := by
  simp only [gapsOf, List.map_map]
  apply List.map_congr_left
  intro j _
  exact typeOf_down _ _ k

private lemma gapsOf_insertPoint {L : Type*} [LinearOrder L] {c m : ℕ}
    {p : Fin m → L} (col : L → Fin c) (j : Fin (m + 1)) {y : L} (hy : gapPred p j y) (k : ℕ) :
    gapsOf (insertPoint p j y) col k =
      listSplitAt j.val
        (typeOf {x : {x : L // gapPred p j x} // x.1 < y} (fun x => col x.1.1) k)
        (typeOf {x : {x : L // gapPred p j x} // y < x.1} (fun x => col x.1.1) k)
        (gapsOf p col k) := by
  apply List.ext_getElem?
  intro i
  rw [listSplitAt_getElem? j.val _ _ (gapsOf p col k) (by simp [gapsOf]; omega)]
  simp only [gapsOf, List.getElem?_map, getElem?_finRange]
  by_cases hi : i < m + 2
  · rw [dif_pos hi]
    by_cases h1 : i < j.val
    · rw [if_pos h1, dif_pos (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      have hiff : ∀ x : L, gapPred (insertPoint p j y) ⟨i, hi⟩ x ↔ gapPred p ⟨i, by omega⟩ x := by
        intro x; constructor <;> rintro ⟨hl, hr⟩ <;> refine ⟨?_, ?_⟩
        · intro hpos; have := hl hpos; simp only [insertPoint] at this
          rw [dif_pos (by omega)] at this; exact this
        · intro hlt; have := hr (by omega); simp only [insertPoint] at this
          rw [dif_pos (by omega)] at this; exact this
        · intro hpos; simp only [insertPoint]; rw [dite_eq_left (by omega : i - 1 < j.val)]; exact hl hpos
        · intro hlt; simp only [insertPoint]; rw [dite_eq_left h1]; exact hr (show i < m by omega)
      let e : {x : L // gapPred (insertPoint p j y) ⟨i, hi⟩ x} ≃o
              {x : L // gapPred p ⟨i, by omega⟩ x} :=
        { toFun := fun ⟨x, hx⟩ => ⟨x, (hiff x).1 hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (hiff x).2 hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact typeOf_orderIso (fun x => col x.1) (fun x => col x.1) e (fun _ => rfl) k
    · rw [if_neg h1]
      by_cases h2 : i = j.val
      · rw [if_pos h2]; subst h2
        simp only [Option.map_some, Option.some.injEq]
        let e : {x : L // gapPred (insertPoint p j y) ⟨j.val, hi⟩ x} ≃o
                {x : {x : L // gapPred p j x} // x.1 < y} :=
          { toFun := fun ⟨x, hx⟩ =>
              ⟨⟨x, ⟨fun hpos => by
                  have hpos' : 0 < j.val := hpos
                  have := hx.1 hpos'
                  simp only [insertPoint] at this
                  rw [dite_eq_left (by omega : j.val - 1 < j.val)] at this
                  exact this,
                fun hlt => lt_trans (by
                  have := hx.2 (show j.val < m + 1 by omega)
                  simp only [insertPoint, lt_irrefl, ↓reduceDIte] at this
                  exact this) (hy.2 hlt)⟩⟩,
               by have := hx.2 (show j.val < m + 1 by omega)
                  simp only [insertPoint, lt_irrefl, ↓reduceDIte] at this
                  exact this⟩
            invFun := fun ⟨⟨x, hx⟩, hxy⟩ =>
              ⟨x, ⟨fun hpos => by
                    have hpos' : 0 < j.val := hpos
                    simp only [insertPoint]
                    rw [dite_eq_left (by omega : j.val - 1 < j.val)]
                    exact hx.1 hpos',
                   fun _ => by simp only [insertPoint, lt_irrefl, ↓reduceDIte]; exact hxy⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact typeOf_orderIso (fun x => col x.1) (fun x => col x.1.1) e (fun _ => rfl) k
      · rw [if_neg h2]
        by_cases h3 : i = j.val + 1
        · rw [if_pos h3]; subst h3
          simp only [Option.map_some, Option.some.injEq]
          let e : {x : L // gapPred (insertPoint p j y) ⟨j.val + 1, hi⟩ x} ≃o
                  {x : {x : L // gapPred p j x} // y < x.1} :=
            { toFun := fun ⟨x, hx⟩ =>
                ⟨⟨x, ⟨fun hpos => lt_trans (hy.1 hpos) (by
                    have := hx.1 (show 0 < j.val + 1 by omega)
                    simp only [insertPoint, Nat.add_sub_cancel, lt_irrefl, ↓reduceDIte] at this
                    exact this),
                  fun hlt => by
                    have := hx.2 (show j.val + 1 < m + 1 by omega)
                    simp only [insertPoint] at this
                    have hn1 : ¬ (j.val + 1 < j.val) := by omega
                    have hn2 : ¬ (j.val + 1 = j.val) := by omega
                    simp only [hn1, ↓reduceDIte, hn2, Nat.add_sub_cancel] at this
                    exact this⟩⟩,
                 by have := hx.1 (show 0 < j.val + 1 by omega)
                    simp only [insertPoint, Nat.add_sub_cancel, lt_irrefl, ↓reduceDIte] at this
                    exact this⟩
              invFun := fun ⟨⟨x, hx⟩, hyx⟩ =>
                ⟨x, ⟨fun _ => by
                      simp only [insertPoint, Nat.add_sub_cancel, lt_irrefl, ↓reduceDIte]
                      exact hyx,
                     fun hlt => by
                      have hlt' : j.val + 1 < m + 1 := hlt
                      simp only [insertPoint]
                      have hn1 : ¬ (j.val + 1 < j.val) := by omega
                      have hn2 : ¬ (j.val + 1 = j.val) := by omega
                      simp only [hn1, ↓reduceDIte, hn2, Nat.add_sub_cancel]
                      exact hx.2 (show j.val < m by omega)⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          exact typeOf_orderIso (fun x => col x.1) (fun x => col x.1.1) e (fun _ => rfl) k
        · rw [if_neg h3, dif_pos (by omega)]
          simp only [Option.map_some, Option.some.injEq]
          have hiff : ∀ x : L,
              gapPred (insertPoint p j y) ⟨i, hi⟩ x ↔ gapPred p ⟨i - 1, by omega⟩ x := by
            intro x; constructor <;> rintro ⟨hl, hr⟩ <;> refine ⟨?_, ?_⟩
            · intro hpos
              have := hl (show 0 < i by omega)
              simp only [insertPoint] at this
              have hn1 : ¬ (i - 1 < j.val) := by omega
              have hn2 : ¬ (i - 1 = j.val) := by omega
              simp only [hn1, ↓reduceDIte, hn2] at this
              convert this using 2
            · intro hlt
              have hlt' : i - 1 < m := hlt
              have := hr (show i < m + 1 by omega)
              simp only [insertPoint] at this
              have hn1 : ¬ (i < j.val) := by omega
              have hn2 : ¬ (i = j.val) := by omega
              simp only [hn1, ↓reduceDIte, hn2] at this
              exact this
            · intro hpos
              simp only [insertPoint]
              have hn1 : ¬ (i - 1 < j.val) := by omega
              have hn2 : ¬ (i - 1 = j.val) := by omega
              simp only [hn1, ↓reduceDIte, hn2]
              convert hl (show 0 < i - 1 by omega) using 2
            · intro hlt
              have hlt' : i < m + 1 := hlt
              simp only [insertPoint]
              have hn1 : ¬ (i < j.val) := by omega
              have hn2 : ¬ (i = j.val) := by omega
              simp only [hn1, ↓reduceDIte, hn2]
              exact hr (show i - 1 < m by omega)
          let e : {x : L // gapPred (insertPoint p j y) ⟨i, hi⟩ x} ≃o
                  {x : L // gapPred p ⟨i - 1, by omega⟩ x} :=
            { toFun := fun ⟨x, hx⟩ => ⟨x, (hiff x).1 hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, (hiff x).2 hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          exact typeOf_orderIso (fun x => col x.1) (fun x => col x.1) e (fun _ => rfl) k
  · rw [dif_neg hi]
    have hn1 : ¬ i < j.val := by omega
    have hn2 : ¬ i = j.val := by omega
    have hn3 : ¬ i = j.val + 1 := by omega
    simp [hn1, hn2, hn3, show ¬ i - 1 < m + 1 by omega]

theorem evalCOForm_iff {L : Type*} [LinearOrder L] {c : ℕ} (col : L → Fin c) :
    ∀ {n m : ℕ} (k : ℕ) (φ : COForm c n) (_ : φ.qrank ≤ k)
      (p : Fin m → L) (_ : StrictMono p) (env : Fin n → Fin m),
      evalCOForm k φ (ptsOf p col) (gapsOf p col k) env = true ↔
        φ.Realize col (fun i => p (env i))
  | _, _, _, .falsum, _, _, _, _ => by simp [evalCOForm, COForm.Realize]
  | _, _, _, .eq i j, _, p, hp, env => by
    simp only [evalCOForm, COForm.Realize, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => hp.injective h⟩
  | _, _, _, .lt i j, _, p, hp, env => by
    simp only [evalCOForm, COForm.Realize, decide_eq_true_eq]
    exact ⟨fun h => hp h, fun h => hp.lt_iff_lt.1 h⟩
  | _, _, _, .col i r, _, p, _, env => by
    simp only [evalCOForm, COForm.Realize, ptsOf, List.getElem?_map, getElem?_finRange,
      (env i).isLt, ↓reduceDIte, Option.map_some, decide_eq_true_eq]
  | _, _, k, .imp φ ψ, hqr, p, hp, env => by
    simp only [COForm.qrank, max_le_iff] at hqr
    simp only [evalCOForm, COForm.Realize, Bool.or_eq_true, Bool.not_eq_true']
    rw [← evalCOForm_iff col k φ hqr.1 p hp env, ← evalCOForm_iff col k ψ hqr.2 p hp env]
    cases evalCOForm k φ (ptsOf p col) (gapsOf p col k) env <;>
      cases evalCOForm k ψ (ptsOf p col) (gapsOf p col k) env <;> simp
  | _, _, 0, .ex φ, hqr, _, _, _ => by
    simp [COForm.qrank] at hqr
  | n, m, k + 1, .ex φ, hqr, p, hp, env => by
    simp only [COForm.qrank, Nat.add_le_add_iff_right] at hqr
    simp only [evalCOForm, COForm.Realize, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
      true_and]
    rw [gapsOf_down]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · refine ⟨p j, ?_⟩
        have h := (evalCOForm_iff col k φ hqr p hp (Fin.snoc env j)).1 hj
        convert h using 1
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
      · have hget : (gapsOf p col (k + 1))[j.val]? =
            some (typeOf {x : L // gapPred p j x} (fun x => col x.1) (k + 1)) := by
          simp only [gapsOf, List.getElem?_map, getElem?_finRange, j.isLt, ↓reduceDIte,
            Option.map_some]
        rw [hget] at hj
        simp only [List.any_eq_true] at hj
        obtain ⟨⟨l, a, r⟩, hmem, hev⟩ := hj
        obtain ⟨⟨y, hy⟩, hl, ha, hr⟩ :=
          (mem_typeOf_iff (fun x : {x : L // gapPred p j x} => col x.1) k _).1 hmem
        dsimp only at hl ha hr
        refine ⟨y, ?_⟩
        have hsm' := insertPoint_strictMono hp j hy
        have hpts' : listInsertAt j.val a (ptsOf p col) = ptsOf (insertPoint p j y) col := by
          rw [← ha, ptsOf_insertPoint]
        have hl' : typeOf {x : {x : L // gapPred p j x} // x.1 < y} (fun x => col x.1.1) k = l := by
          rw [← hl]
          let e : {x : {x : L // gapPred p j x} // x.1 < y} ≃o
                  {x : {x : L // gapPred p j x} // x < ⟨y, hy⟩} :=
            { toFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          exact typeOf_orderIso (fun x => col x.1.1) (fun x => col x.1.1) e (fun _ => rfl) k
        have hr' : typeOf {x : {x : L // gapPred p j x} // y < x.1} (fun x => col x.1.1) k = r := by
          rw [← hr]
          let e : {x : {x : L // gapPred p j x} // y < x.1} ≃o
                  {x : {x : L // gapPred p j x} // ⟨y, hy⟩ < x} :=
            { toFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          exact typeOf_orderIso (fun x => col x.1.1) (fun x => col x.1.1) e (fun _ => rfl) k
        have hgaps' : listSplitAt j.val l r (gapsOf p col k) = gapsOf (insertPoint p j y) col k := by
          rw [← hl', ← hr', gapsOf_insertPoint col j hy k]
        dsimp only at hev
        rw [hpts', hgaps'] at hev
        have h := (evalCOForm_iff col k φ hqr (insertPoint p j y) hsm'
          (Fin.snoc (fun i => if _ : (env i).val < j.val then ⟨(env i).val, Nat.lt_succ_of_lt (env i).isLt⟩
                              else ⟨(env i).val + 1, Nat.succ_lt_succ (env i).isLt⟩) j)).1 hev
        convert h using 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc, insertPoint_self]
        · intro i0
          simp only [Fin.snoc_castSucc]
          exact (insertPoint_shift p j y (env i0)).symm
    · rintro ⟨y, hy⟩
      rcases exists_eq_or_gap hp y with ⟨j, rfl⟩ | ⟨j, hgap⟩
      · left
        refine ⟨j, (evalCOForm_iff col k φ hqr p hp (Fin.snoc env j)).2 ?_⟩
        convert hy using 1
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
      · right
        refine ⟨j, ?_⟩
        have hget : (gapsOf p col (k + 1))[j.val]? =
            some (typeOf {x : L // gapPred p j x} (fun x => col x.1) (k + 1)) := by
          simp only [gapsOf, List.getElem?_map, getElem?_finRange, j.isLt, ↓reduceDIte,
            Option.map_some]
        rw [hget]
        simp only [List.any_eq_true]
        let eL : {x : {x : L // gapPred p j x} // x < ⟨y, hgap⟩} ≃o
                 {x : {x : L // gapPred p j x} // x.1 < y} :=
          { toFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        let eR : {x : {x : L // gapPred p j x} // ⟨y, hgap⟩ < x} ≃o
                 {x : {x : L // gapPred p j x} // y < x.1} :=
          { toFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        refine ⟨(typeOf {x : {x : L // gapPred p j x} // x.1 < y} (fun x => col x.1.1) k,
                 col y,
                 typeOf {x : {x : L // gapPred p j x} // y < x.1} (fun x => col x.1.1) k),
          (mem_typeOf_iff (fun x : {x : L // gapPred p j x} => col x.1) k _).2
            ⟨⟨y, hgap⟩,
             typeOf_orderIso (fun x => col x.1.1) (fun x => col x.1.1) eL (fun _ => rfl) k,
             rfl,
             typeOf_orderIso (fun x => col x.1.1) (fun x => col x.1.1) eR (fun _ => rfl) k⟩, ?_⟩
        dsimp only
        rw [← ptsOf_insertPoint, ← gapsOf_insertPoint col j hgap k]
        refine (evalCOForm_iff col k φ hqr (insertPoint p j y) (insertPoint_strictMono hp j hgap) _).2 ?_
        convert hy using 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc, insertPoint_self]
        · intro i0
          simp only [Fin.snoc_castSucc]
          exact insertPoint_shift p j y (env i0)

theorem evalSentence_iff {L : Type*} [LinearOrder L] {c : ℕ} (col : L → Fin c)
    (k : ℕ) (φ : COForm c 0) (hqr : φ.qrank ≤ k) :
    evalSentence k φ (typeOf L col k) = true ↔ φ.Realize col Fin.elim0 := by
  have hpts : ptsOf (Fin.elim0 : Fin 0 → L) col = [] := rfl
  have hgaps : gapsOf (Fin.elim0 : Fin 0 → L) col k = [typeOf L col k] := by
    simp only [gapsOf, List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
      List.cons.injEq, and_true]
    let e : {x : L // gapPred (Fin.elim0 : Fin 0 → L) 0 x} ≃o L :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, fun h => by omega, fun h => by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact typeOf_orderIso _ _ e (fun _ => rfl) k
  have h := evalCOForm_iff col k φ hqr Fin.elim0 (fun a => a.elim0) Fin.elim0
  rw [hpts, hgaps] at h
  simpa only [evalSentence, Subsingleton.elim (fun i : Fin 0 => Fin.elim0 (Fin.elim0 i)) Fin.elim0] using h

/-! ### Realizability of `OType.shuffle`, generalized `ω`/`ω*` sums, Ramsey, and Skolem hull -/

/-- A `k`-type is realizable if it is `typeOf L col k` for some colored linear order in `Type`. -/
def Realizable {c k : ℕ} (t : OType c k) : Prop :=
  ∃ (L : Type) (_ : LinearOrder L) (col : L → Fin c), typeOf L col k = t

theorem realizable_empty (c k : ℕ) : Realizable (OType.empty (c := c) k) :=
  ⟨Empty, inferInstance, fun x => x.elim, typeOf_empty (fun x => x.elim) k⟩

theorem realizable_singleton (c k : ℕ) (a : Fin c) : Realizable (OType.singleton a k) :=
  ⟨Unit, inferInstance, fun _ => a, typeOf_singleton a k⟩

theorem realizable_sum {c k : ℕ} {t1 t2 : OType c k}
    (h1 : Realizable t1) (h2 : Realizable t2) : Realizable (OType.sum t1 t2) := by
  rcases h1 with ⟨L1, _, col1, rfl⟩
  rcases h2 with ⟨L2, _, col2, rfl⟩
  exact ⟨Lex (L1 ⊕ L2), inferInstance, Sum.elim col1 col2 ∘ ofLex, typeOf_sum col1 col2 k⟩

theorem realizable_omega {c k : ℕ} {t : OType c k} (h : Realizable t) :
    Realizable (OType.omega t) := by
  rcases h with ⟨L, _, col, rfl⟩
  exact ⟨Lex (ℕ × L), inferInstance, fun p => col (ofLex p).2, typeOf_omega col k⟩

theorem realizable_omegaStar {c k : ℕ} {t : OType c k} (h : Realizable t) :
    Realizable (OType.omegaStar t) := by
  rcases h with ⟨L, _, col, rfl⟩
  exact ⟨Lex (ℕᵒᵈ × L), inferInstance, fun p => col (ofLex p).2, typeOf_omegaStar col k⟩

theorem realizable_shuffle {c k : ℕ} {S : List (OType c k)}
    (hne : S ≠ []) (hS : ∀ t ∈ S, Realizable t) : Realizable (OType.shuffle S) := by
  classical
  have hm : 0 < S.length := List.length_pos_of_ne_nil hne
  let L_i : Fin S.length → Type := fun i =>
    Classical.choose (hS S[i.val] (List.getElem_mem i.isLt))
  let inst_i : ∀ i : Fin S.length, LinearOrder (L_i i) := fun i =>
    Classical.choose (Classical.choose_spec (hS S[i.val] (List.getElem_mem i.isLt)))
  let col_i : ∀ i : Fin S.length, L_i i → Fin c := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (hS S[i.val] (List.getElem_mem i.isLt))))
  have hty_i : ∀ i : Fin S.length, @typeOf c (L_i i) (inst_i i) (col_i i) k = S[i.val] := fun i =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hS S[i.val] (List.getElem_mem i.isLt))))
  letI : ∀ i : Fin S.length, LinearOrder (L_i i) := inst_i
  let F : ℚ → Type := fun q => L_i (denseCol S.length hm q)
  let fcol : ∀ q : ℚ, F q → Fin c := fun q => col_i (denseCol S.length hm q)
  refine ⟨Lex (Σ q : ℚ, F q), inferInstance, fun p => fcol (ofLex p).1 (ofLex p).2, ?_⟩
  have hcan : ∀ t ∈ S, OType.IsCanon t := by
    intro t ht
    obtain ⟨L, _, col, rfl⟩ := hS t ht
    exact typeOf_isCanon k L col
  apply typeOf_dense_sum (Q := ℚ) (L := F) fcol k S hcan
  · intro q
    show @typeOf c (L_i (denseCol S.length hm q)) (inst_i _) (col_i _) k ∈ S
    rw [hty_i]
    exact List.getElem_mem _
  · intro t ht a b hab
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨q, haq, hqb, hq⟩ := denseCol_between S.length hm ⟨i, hi⟩ a b hab
    refine ⟨q, haq, hqb, ?_⟩
    show @typeOf c (L_i (denseCol S.length hm q)) (inst_i _) (col_i _) k = S[i]
    rw [hty_i, hq]
  · intro t ht a
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨q, _, hqa, hq⟩ := denseCol_between S.length hm ⟨i, hi⟩ (a - 1) a (by linarith)
    refine ⟨q, hqa, ?_⟩
    show @typeOf c (L_i (denseCol S.length hm q)) (inst_i _) (col_i _) k = S[i]
    rw [hty_i, hq]
  · intro t ht a
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨q, haq, _, hq⟩ := denseCol_between S.length hm ⟨i, hi⟩ a (a + 1) (by linarith)
    refine ⟨q, haq, ?_⟩
    show @typeOf c (L_i (denseCol S.length hm q)) (inst_i _) (col_i _) k = S[i]
    rw [hty_i, hq]
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨q, _, _, hq⟩ := denseCol_between S.length hm ⟨i, hi⟩ 0 1 (by norm_num)
    refine ⟨q, ?_⟩
    show @typeOf c (L_i (denseCol S.length hm q)) (inst_i _) (col_i _) k = S[i]
    rw [hty_i, hq]

/-- Finite sigma-sum of linear orders with the same `k`-type `t` has `k`-type `OType.pow t m`. -/
theorem typeOf_fin_sigma {c : ℕ} :
    ∀ (m : ℕ) (L : Fin m → Type*) [∀ i, LinearOrder (L i)]
      (col : ∀ i, L i → Fin c) (k : ℕ) (t : OType c k)
      (_ : ∀ i, typeOf (L i) (col i) k = t),
      typeOf (Lex (Σ i : Fin m, L i)) (fun p => col (ofLex p).1 (ofLex p).2) k = OType.pow t m
  | 0, L, _, col, k, t, _ => by
    let e : Lex (Σ i : Fin 0, L i) ≃o Empty :=
      { toFun := fun p => (ofLex p).1.elim0
        invFun := fun x => x.elim
        left_inv := fun p => (ofLex p).1.elim0
        right_inv := fun x => x.elim
        map_rel_iff' := fun {a} => (ofLex a).1.elim0 }
    rw [typeOf_orderIso (fun p => col (ofLex p).1 (ofLex p).2) (fun x => x.elim) e
        (fun p => (ofLex p).1.elim0) k, typeOf_empty (fun x => x.elim) k]
    rfl
  | m + 1, L, _, col, k, t, hty => by
    let f : Lex (Lex (Σ i : Fin m, L i.castSucc) ⊕ L (Fin.last m)) →
        Lex (Σ i : Fin (m + 1), L i) := fun z =>
      match ofLex z with
      | .inl u => toLex ⟨(ofLex u).1.castSucc, (ofLex u).2⟩
      | .inr x => toLex ⟨Fin.last m, x⟩
    have hf_sm : StrictMono f := by
      intro u v huv
      cases hu : ofLex u with
      | inl u1 =>
        cases hv : ofLex v with
        | inl v1 =>
          rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
          simp only [f, hu, hv]
          cases huv with
          | left _ _ hlt => exact Sigma.Lex.left _ _ (Fin.castSucc_lt_castSucc_iff.2 hlt)
          | right _ _ hlt => exact Sigma.Lex.right _ _ hlt
        | inr y2 =>
          simp only [f, hu, hv]
          exact Sigma.Lex.left _ _ (Fin.castSucc_lt_last _)
      | inr y1 =>
        cases hv : ofLex v with
        | inl v1 =>
          rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
          exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep v1 y1)))
        | inr y2 =>
          rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
          simp only [f, hu, hv]
          exact Sigma.Lex.right _ _ huv
    have hf_surj : Function.Surjective f := fun p => by
      have hp : p = toLex (ofLex p) := (toLex_ofLex p).symm
      rw [hp]
      rcases ofLex p with ⟨i, x⟩
      revert x
      refine Fin.lastCases ?_ ?_ i
      · intro x; exact ⟨toLex (Sum.inr x), by simp [f]⟩
      · intro i0 x; exact ⟨toLex (Sum.inl (toLex ⟨i0, x⟩)), by simp [f]⟩
    let e := hf_sm.orderIsoOfSurjective f hf_surj
    have hcol : ∀ z, col (ofLex (e z)).1 (ofLex (e z)).2 =
        (Sum.elim (fun u : Lex (Σ i : Fin m, L i.castSucc) => col (ofLex u).1.castSucc (ofLex u).2)
                  (col (Fin.last m)) ∘ ofLex) z := by
      intro z
      have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
      cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
    rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum,
        typeOf_fin_sigma m (fun i => L i.castSucc) (fun i => col i.castSucc) k t
          (fun i => hty i.castSucc),
        hty (Fin.last m)]
    rfl

/-- `ω`-sum of linear orders all having the same `k`-type `t` has `k`-type `OType.omega t`. -/
theorem typeOf_omega_sigma {c : ℕ} :
    ∀ (k : ℕ) (L : ℕ → Type*) [∀ n, LinearOrder (L n)]
      (col : ∀ n, L n → Fin c) (t : OType c k)
      (_ : ∀ n, typeOf (L n) (col n) k = t),
      typeOf (Lex (Σ n : ℕ, L n)) (fun p => col (ofLex p).1 (ofLex p).2) k = OType.omega t
  | 0, _, _, _, _, _ => rfl
  | k + 1, L, _, col, t, hty => by
    have hcan : OType.IsCanon t := by rw [← hty 0]; exact typeOf_isCanon (k + 1) (L 0) (col 0)
    have hcan_down : OType.IsCanon t.down := by
      rw [← hty 0, typeOf_down]; exact typeOf_isCanon k (L 0) (col 0)
    have hty_down : ∀ n, typeOf (L n) (col n) k = t.down := fun n => by
      rw [← hty n, typeOf_down]
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _) (OType.isCanon_omega t hcan)
    intro ⟨l, a, r⟩
    rw [mem_typeOf_iff]
    simp only [OType.omega]
    rw [OType.mem_canon, List.mem_flatMap]
    have hLt : ∀ (n : ℕ) (x : L n),
        typeOf {p : Lex (Σ m : ℕ, L m) // p < toLex ⟨n, x⟩}
          (fun p => col (ofLex p.1).1 (ofLex p.1).2) k =
        OType.sum (OType.pow t.down n) (typeOf {y : L n // y < x} (fun y => col n y.1) k) := by
      intro n x
      let f : Lex (Lex (Σ m : Fin n, L m.val) ⊕ {y : L n // y < x}) →
          {p : Lex (Σ m : ℕ, L m) // p < toLex ⟨n, x⟩} := fun z =>
        match ofLex z with
        | .inl u => ⟨toLex ⟨(ofLex u).1.val, (ofLex u).2⟩, Sigma.Lex.left _ _ (ofLex u).1.isLt⟩
        | .inr y => ⟨toLex ⟨n, y.1⟩, Sigma.Lex.right _ _ y.2⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl u1 =>
          cases hv : ofLex v with
          | inl v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            cases huv with
            | left _ _ hlt => exact Sigma.Lex.left _ _ hlt
            | right _ _ hlt => exact Sigma.Lex.right _ _ hlt
          | inr y2 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.left _ _ (ofLex u1).1.isLt
        | inr y1 =>
          cases hv : ofLex v with
          | inl v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep v1 y1)))
          | inr y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.right _ _ huv
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        have hp' : Sigma.Lex (· < ·) (fun _ => (· < ·)) (ofLex p) ⟨n, x⟩ := hp
        cases hp' with
        | @left m _ a1 _ hlt =>
          exact ⟨toLex (Sum.inl (toLex ⟨⟨m, hlt⟩, a1⟩)), Subtype.ext (by simp [f]; rfl)⟩
        | @right _ a1 _ hlt =>
          exact ⟨toLex (Sum.inr ⟨a1, hlt⟩), Subtype.ext (by simp [f]; rfl)⟩
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (ofLex (e z).1).1 (ofLex (e z).1).2 =
          (Sum.elim (fun u : Lex (Σ m : Fin n, L m.val) => col (ofLex u).1.val (ofLex u).2)
                    (fun y : {y : L n // y < x} => col n y.1) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum,
          typeOf_fin_sigma n (fun m => L m.val) (fun m => col m.val) k t.down
            (fun m => hty_down m.val)]
    have hGt : ∀ (n : ℕ) (x : L n),
        typeOf {p : Lex (Σ m : ℕ, L m) // toLex ⟨n, x⟩ < p}
          (fun p => col (ofLex p.1).1 (ofLex p.1).2) k =
        OType.sum (typeOf {y : L n // x < y} (fun y => col n y.1) k) (OType.omega t.down) := by
      intro n x
      let f : Lex ({y : L n // x < y} ⊕ Lex (Σ m : ℕ, L (n + 1 + m))) →
          {p : Lex (Σ m : ℕ, L m) // toLex ⟨n, x⟩ < p} := fun z =>
        match ofLex z with
        | .inl y => ⟨toLex ⟨n, y.1⟩, Sigma.Lex.right _ _ y.2⟩
        | .inr u => ⟨toLex ⟨n + 1 + (ofLex u).1, (ofLex u).2⟩, Sigma.Lex.left _ _ (by omega)⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl y1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.right _ _ huv
          | inr v1 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.left _ _ (by omega)
        | inr u1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep y2 u1)))
          | inr v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            cases huv with
            | @left a1 b1 _ _ hlt => exact Sigma.Lex.left _ _ (by show n + 1 + a1 < n + 1 + b1; omega)
            | right _ _ hlt => exact Sigma.Lex.right _ _ hlt
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        have hp' : Sigma.Lex (· < ·) (fun _ => (· < ·)) ⟨n, x⟩ (ofLex p) := hp
        cases hp' with
        | @left _ m _ b1 hlt =>
          have hm : n + 1 + (m - (n + 1)) = m := by omega
          refine ⟨toLex (Sum.inr (toLex ⟨m - (n + 1), hm.symm ▸ b1⟩)), Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply toLex_inj.2
          exact Sigma.ext hm (by exact eqRec_heq _ _)
        | @right _ _ b1 hlt =>
          exact ⟨toLex (Sum.inl ⟨b1, hlt⟩), Subtype.ext (by simp [f]; rfl)⟩
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (ofLex (e z).1).1 (ofLex (e z).1).2 =
          (Sum.elim (fun y : {y : L n // x < y} => col n y.1)
                    (fun u : Lex (Σ m : ℕ, L (n + 1 + m)) =>
                      col (n + 1 + (ofLex u).1) (ofLex u).2) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum,
          typeOf_omega_sigma k (fun m => L (n + 1 + m)) (fun m => col (n + 1 + m)) t.down
            (fun m => hty_down (n + 1 + m))]
    constructor
    · rintro ⟨p, hl, ha, hr⟩
      have hp : p = toLex ⟨(ofLex p).1, (ofLex p).2⟩ := by rw [toLex_ofLex]
      rw [hp] at hl hr
      refine ⟨OType.pow t.down (ofLex p).1, (OType.mem_powers_iff t.down hcan_down _).2 ⟨_, rfl⟩,
        List.mem_map.2 ⟨(typeOf {y : L (ofLex p).1 // y < (ofLex p).2} (fun y => col _ y.1) k,
         col (ofLex p).1 (ofLex p).2,
         typeOf {y : L (ofLex p).1 // (ofLex p).2 < y} (fun y => col _ y.1) k), ?_, ?_⟩⟩
      · rw [← hty (ofLex p).1]
        exact (mem_typeOf_iff (col (ofLex p).1) k _).2 ⟨(ofLex p).2, rfl, rfl, rfl⟩
      · simp only [Prod.mk.injEq]
        exact ⟨(hLt _ _).symm.trans hl, ha, (hGt _ _).symm.trans hr⟩
    · rintro ⟨pw, hpw, hmem⟩
      obtain ⟨⟨l0, a0, r0⟩, h0, heq⟩ := List.mem_map.1 hmem
      obtain ⟨n, rfl⟩ := (OType.mem_powers_iff t.down hcan_down pw).1 hpw
      rw [← hty n] at h0
      obtain ⟨x, rfl, rfl, rfl⟩ := (mem_typeOf_iff (col n) k _).1 h0
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨toLex ⟨n, x⟩, hLt n x, rfl, hGt n x⟩

/-- `ω*`-sum of linear orders all having the same `k`-type `t` has `k`-type `OType.omegaStar t`. -/
theorem typeOf_omegaStar_sigma {c : ℕ} :
    ∀ (k : ℕ) (L : ℕ → Type*) [∀ n, LinearOrder (L n)]
      (col : ∀ n, L n → Fin c) (t : OType c k)
      (_ : ∀ n, typeOf (L n) (col n) k = t),
      typeOf (Lex (Σ n : ℕᵒᵈ, L (OrderDual.ofDual n)))
        (fun p => col (OrderDual.ofDual (ofLex p).1) (ofLex p).2) k = OType.omegaStar t
  | 0, _, _, _, _, _ => rfl
  | k + 1, L, _, col, t, hty => by
    have hcan : OType.IsCanon t := by rw [← hty 0]; exact typeOf_isCanon (k + 1) (L 0) (col 0)
    have hcan_down : OType.IsCanon t.down := by
      rw [← hty 0, typeOf_down]; exact typeOf_isCanon k (L 0) (col 0)
    have hty_down : ∀ n, typeOf (L n) (col n) k = t.down := fun n => by
      rw [← hty n, typeOf_down]
    apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _) (OType.isCanon_omegaStar t hcan)
    intro ⟨l, a, r⟩
    rw [mem_typeOf_iff]
    simp only [OType.omegaStar]
    rw [OType.mem_canon, List.mem_flatMap]
    have hLt : ∀ (n : ℕ) (x : L n),
        typeOf {p : Lex (Σ m : ℕᵒᵈ, L (OrderDual.ofDual m)) // p < toLex ⟨OrderDual.toDual n, x⟩}
          (fun p => col (OrderDual.ofDual (ofLex p.1).1) (ofLex p.1).2) k =
        OType.sum (OType.omegaStar t.down) (typeOf {y : L n // y < x} (fun y => col n y.1) k) := by
      intro n x
      let f : Lex (Lex (Σ m : ℕᵒᵈ, L (n + 1 + OrderDual.ofDual m)) ⊕ {y : L n // y < x}) →
          {p : Lex (Σ m : ℕᵒᵈ, L (OrderDual.ofDual m)) // p < toLex ⟨OrderDual.toDual n, x⟩} :=
        fun z =>
          match ofLex z with
          | .inl u =>
            ⟨toLex ⟨OrderDual.toDual (n + 1 + OrderDual.ofDual (ofLex u).1), (ofLex u).2⟩,
             Sigma.Lex.left _ _ (by show n < n + 1 + OrderDual.ofDual (ofLex u).1; omega)⟩
          | .inr y => ⟨toLex ⟨OrderDual.toDual n, y.1⟩, Sigma.Lex.right _ _ y.2⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl u1 =>
          cases hv : ofLex v with
          | inl v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            cases huv with
            | @left a1 b1 _ _ hlt =>
              have hlt' : OrderDual.ofDual b1 < OrderDual.ofDual a1 := hlt
              exact Sigma.Lex.left _ _ (by
                show n + 1 + OrderDual.ofDual b1 < n + 1 + OrderDual.ofDual a1
                omega)
            | right _ _ hlt => exact Sigma.Lex.right _ _ hlt
          | inr y2 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.left _ _ (by show n < n + 1 + OrderDual.ofDual (ofLex u1).1; omega)
        | inr y1 =>
          cases hv : ofLex v with
          | inl v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep v1 y1)))
          | inr y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.right _ _ huv
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        have hp' : Sigma.Lex (· < ·) (fun _ => (· < ·)) (ofLex p) ⟨OrderDual.toDual n, x⟩ := hp
        cases hp' with
        | @left m _ a1 _ hlt =>
          have hlt' : n < OrderDual.ofDual m := hlt
          have hm : n + 1 + (OrderDual.ofDual m - (n + 1)) = OrderDual.ofDual m := by omega
          refine ⟨toLex (Sum.inl (toLex ⟨OrderDual.toDual (OrderDual.ofDual m - (n + 1)),
            hm.symm ▸ a1⟩)), Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply toLex_inj.2
          have hm' : OrderDual.toDual (n + 1 + (OrderDual.ofDual m - (n + 1))) = m :=
            congrArg OrderDual.toDual hm
          exact Sigma.ext hm' (by exact eqRec_heq _ _)
        | @right _ a1 _ hlt =>
          exact ⟨toLex (Sum.inr ⟨a1, hlt⟩), Subtype.ext (by simp [f]; rfl)⟩
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (OrderDual.ofDual (ofLex (e z).1).1) (ofLex (e z).1).2 =
          (Sum.elim (fun u : Lex (Σ m : ℕᵒᵈ, L (n + 1 + OrderDual.ofDual m)) =>
                      col (n + 1 + OrderDual.ofDual (ofLex u).1) (ofLex u).2)
                    (fun y : {y : L n // y < x} => col n y.1) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum,
          typeOf_omegaStar_sigma k (fun m => L (n + 1 + m)) (fun m => col (n + 1 + m)) t.down
            (fun m => hty_down (n + 1 + m))]
    have hGt : ∀ (n : ℕ) (x : L n),
        typeOf {p : Lex (Σ m : ℕᵒᵈ, L (OrderDual.ofDual m)) // toLex ⟨OrderDual.toDual n, x⟩ < p}
          (fun p => col (OrderDual.ofDual (ofLex p.1).1) (ofLex p.1).2) k =
        OType.sum (typeOf {y : L n // x < y} (fun y => col n y.1) k) (OType.pow t.down n) := by
      intro n x
      let f : Lex ({y : L n // x < y} ⊕ Lex (Σ m : Fin n, L (n - 1 - m.val))) →
          {p : Lex (Σ m : ℕᵒᵈ, L (OrderDual.ofDual m)) // toLex ⟨OrderDual.toDual n, x⟩ < p} :=
        fun z =>
          match ofLex z with
          | .inl y => ⟨toLex ⟨OrderDual.toDual n, y.1⟩, Sigma.Lex.right _ _ y.2⟩
          | .inr u =>
            ⟨toLex ⟨OrderDual.toDual (n - 1 - (ofLex u).1.val), (ofLex u).2⟩,
             Sigma.Lex.left _ _ (by show n - 1 - (ofLex u).1.val < n; omega)⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl y1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.right _ _ huv
          | inr v1 =>
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            exact Sigma.Lex.left _ _ (by show n - 1 - (ofLex v1).1.val < n; omega)
        | inr u1 =>
          cases hv : ofLex v with
          | inl y2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep y2 u1)))
          | inr v1 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simp only [f, hu, hv]; apply Subtype.mk_lt_mk.2
            cases huv with
            | @left a1 b1 _ _ hlt =>
              exact Sigma.Lex.left _ _ (by
                show n - 1 - b1.val < n - 1 - a1.val
                have := a1.isLt; have := b1.isLt; have : a1.val < b1.val := hlt; omega)
            | right _ _ hlt => exact Sigma.Lex.right _ _ hlt
      have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
        have hp' : Sigma.Lex (· < ·)
            (fun m : ℕᵒᵈ => (· < · : L (OrderDual.ofDual m) → L (OrderDual.ofDual m) → Prop))
            ⟨OrderDual.toDual n, x⟩ (ofLex p) := hp
        cases hp' with
        | @left _ m _ b1 hlt =>
          have hlt' : OrderDual.ofDual m < n := hlt
          have hm : n - 1 - (n - 1 - OrderDual.ofDual m) = OrderDual.ofDual m := by omega
          refine ⟨toLex (Sum.inr (toLex ⟨⟨n - 1 - OrderDual.ofDual m, by omega⟩,
            hm.symm ▸ b1⟩)), Subtype.ext ?_⟩
          simp only [f, ofLex_toLex]
          apply toLex_inj.2
          have hm' : OrderDual.toDual (n - 1 - (n - 1 - OrderDual.ofDual m)) = m :=
            congrArg OrderDual.toDual hm
          exact Sigma.ext hm' (by exact eqRec_heq _ _)
        | @right _ _ b1 hlt =>
          exact ⟨toLex (Sum.inl ⟨b1, hlt⟩), Subtype.ext (by simp [f]; rfl)⟩
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ z, col (OrderDual.ofDual (ofLex (e z).1).1) (ofLex (e z).1).2 =
          (Sum.elim (fun y : {y : L n // x < y} => col n y.1)
                    (fun u : Lex (Σ m : Fin n, L (n - 1 - m.val)) =>
                      col (n - 1 - (ofLex u).1.val) (ofLex u).2) ∘ ofLex) z := by
        intro z
        have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
        cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum,
          typeOf_fin_sigma n (fun m => L (n - 1 - m.val)) (fun m => col (n - 1 - m.val)) k t.down
            (fun m => hty_down (n - 1 - m.val))]
    constructor
    · rintro ⟨p, hl, ha, hr⟩
      obtain ⟨⟨m, x⟩, rfl⟩ : ∃ q, toLex q = p := ⟨ofLex p, toLex_ofLex p⟩
      let n := OrderDual.ofDual m
      refine ⟨OType.pow t.down n,
        (OType.mem_powers_iff t.down hcan_down _).2 ⟨_, rfl⟩,
        List.mem_map.2 ⟨(typeOf {y : L n // y < x} (fun y => col _ y.1) k,
         col n x,
         typeOf {y : L n // x < y} (fun y => col _ y.1) k), ?_, ?_⟩⟩
      · rw [← hty n]
        exact (mem_typeOf_iff (col n) k _).2 ⟨x, rfl, rfl, rfl⟩
      · simp only [Prod.mk.injEq]
        exact ⟨(hLt n x).symm.trans hl, ha, (hGt n x).symm.trans hr⟩
    · rintro ⟨pw, hpw, hmem⟩
      obtain ⟨⟨l0, a0, r0⟩, h0, heq⟩ := List.mem_map.1 hmem
      obtain ⟨n, rfl⟩ := (OType.mem_powers_iff t.down hcan_down pw).1 hpw
      rw [← hty n] at h0
      obtain ⟨x, rfl, rfl, rfl⟩ := (mem_typeOf_iff (col n) k _).1 h0
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨toLex ⟨OrderDual.toDual n, x⟩, hLt n x, rfl, hGt n x⟩

/-- Infinite Ramsey's theorem `ω → (ω)²_m` for a finite coloring of pairs of `ℕ`. -/
theorem ramsey_omega {m : ℕ} (f : ℕ → ℕ → Fin m) :
    ∃ (r : Fin m) (g : ℕ → ℕ), StrictMono g ∧ ∀ i j, i < j → f (g i) (g j) = r := by
  classical
  -- Helper: any infinite subset of `ℕ` has a strictly increasing enumeration
  have enum_inf : ∀ S : Set ℕ, S.Infinite → ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ n, e n ∈ S := by
    intro S hS
    have hgt : ∀ k : ℕ, ∃ n ∈ S, k < n := fun k => by
      have hinf : (S \ Set.Iic k).Infinite := hS.sdiff (Set.finite_Iic k)
      obtain ⟨n, hnS, hnk⟩ := hinf.nonempty
      exact ⟨n, hnS, not_le.1 hnk⟩
    let e : ℕ → ℕ := Nat.rec (Classical.choose hS.nonempty) (fun _ prev => Classical.choose (hgt prev))
    have heS : ∀ n, e n ∈ S := by
      intro n; cases n with
      | zero => exact Classical.choose_spec hS.nonempty
      | succ n => exact (Classical.choose_spec (hgt (e n))).1
    have he_lt : ∀ n, e n < e (n + 1) := fun n => (Classical.choose_spec (hgt (e n))).2
    exact ⟨e, strictMono_nat_of_lt_succ he_lt, heS⟩
  -- Helper: pigeonhole for infinite sets mapped into `Fin m`
  have pigeon : ∀ (S : Set ℕ), S.Infinite → ∀ (h : ℕ → Fin m),
      ∃ r : Fin m, {x ∈ S | h x = r}.Infinite := by
    intro S hS h
    by_contra hall
    push Not at hall
    have hfin : ∀ l : List (Fin m), (⋃ r ∈ l, {x ∈ S | h x = r}).Finite := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ih =>
        have heq : (⋃ a ∈ (r :: rs), {x ∈ S | h x = a}) =
            {x ∈ S | h x = r} ∪ (⋃ a ∈ rs, {x ∈ S | h x = a}) := by
          ext x; simp
        rw [heq]
        exact (hall r).union ih
    exact hS ((hfin (List.finRange m)).subset fun x hx =>
      Set.mem_iUnion.2 ⟨h x, Set.mem_iUnion.2 ⟨List.mem_finRange (h x), hx, rfl⟩⟩)
  -- Build a decreasing chain of infinite sets `S n`, elements `a n ∈ S n`, and colors `c n : Fin m`
  let step : {T : Set ℕ // T.Infinite} → ℕ × Fin m × {T : Set ℕ // T.Infinite} := fun ⟨T, hT⟩ =>
    let a := Classical.choose hT.nonempty
    let T' : Set ℕ := T \ Set.Iic a
    have hT' : T'.Infinite := hT.sdiff (Set.finite_Iic a)
    let r := Classical.choose (pigeon T' hT' (f a))
    have hr : {x ∈ T' | f a x = r}.Infinite := Classical.choose_spec (pigeon T' hT' (f a))
    (a, r, ⟨{x ∈ T' | f a x = r}, hr⟩)
  let chain : ℕ → {T : Set ℕ // T.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ prev => (step prev).2.2)
  let a : ℕ → ℕ := fun n => (step (chain n)).1
  let col : ℕ → Fin m := fun n => (step (chain n)).2.1
  have ha_mem : ∀ n, a n ∈ (chain n).1 := fun n =>
    Classical.choose_spec (chain n).2.nonempty
  have hchain_sub : ∀ n, (chain (n + 1)).1 ⊆ (chain n).1 := fun n x hx => by
    change x ∈ (step (chain n)).2.2.1 at hx
    exact hx.1.1
  have hchain_le : ∀ {i j}, i ≤ j → (chain j).1 ⊆ (chain i).1 := by
    intro i j hij
    induction hij with
    | refl => exact subset_refl _
    | step _ ih => exact (hchain_sub _).trans ih
  have hstep_prop : ∀ n x, x ∈ (chain (n + 1)).1 → a n < x ∧ f (a n) x = col n := by
    intro n x hx
    change x ∈ (step (chain n)).2.2.1 at hx
    exact ⟨not_le.1 hx.1.2, hx.2⟩
  obtain ⟨r, hr_inf⟩ := pigeon Set.univ Set.infinite_univ col
  obtain ⟨e, he_sm, he_mem⟩ := enum_inf _ hr_inf
  refine ⟨r, fun i => a (e i), ?_, ?_⟩
  · intro i j hij
    have heij : e i + 1 ≤ e j := Nat.succ_le_of_lt (he_sm hij)
    exact (hstep_prop (e i) (a (e j)) (hchain_le heij (ha_mem (e j)))).1
  · intro i j hij
    have heij : e i + 1 ≤ e j := Nat.succ_le_of_lt (he_sm hij)
    have hcol : col (e i) = r := (he_mem i).2
    rw [← hcol]
    exact (hstep_prop (e i) (a (e j)) (hchain_le heij (ha_mem (e j)))).2

/-- Direct Skolem hull: every colored linear order (in any universe) has a countable suborder
    with the exact same `k`-type. -/
theorem exists_countable_same_type {L : Type*} [LinearOrder L] {c : ℕ}
    (col : L → Fin c) (k : ℕ) :
    ∃ (S : Set L), S.Countable ∧
      typeOf S (fun x => col x.1) k = typeOf L col k := by
  classical
  -- Bounds in `WithBot (WithTop L)` (or `Option L × Option L`)
  let pred (lo hi : Option L) (x : L) : Prop :=
    (match lo with | none => True | some a => a < x) ∧
    (match hi with | none => True | some b => x < b)
  -- Given a set `S`, add one witness for every `(lo, hi, j, t)` with `lo, hi ∈ S ∪ {none}`, `j < k`
  let stepSet (S : Set L) : Set L :=
    S ∪ ⋃ (lo : {o : Option L // ∀ a, o = some a → a ∈ S})
          (hi : {o : Option L // ∀ b, o = some b → b ∈ S})
          (j : Fin k)
          (t : {t : OType c j.val × Fin c × OType c j.val //
                t ∈ typeOf {x : L // pred lo.1 hi.1 x} (fun x => col x.1) (j.val + 1)}),
        {(Classical.choose ((mem_typeOf_iff (fun x : {x : L // pred lo.1 hi.1 x} => col x.1)
            j.val t.1).1 t.2)).1}
  let hull : ℕ → Set L := Nat.rec ∅ (fun _ prev => stepSet prev)
  have hhull_cnt : ∀ n, (hull n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_empty
    | succ n ih =>
      have hopt : Countable {o : Option L // ∀ a, o = some a → a ∈ hull n} := by
        by_cases hne : (hull n).Nonempty
        · obtain ⟨e, he⟩ := @exists_surjective_nat {x : L // x ∈ hull n}
            ⟨⟨hne.some, hne.some_mem⟩⟩ ih.to_subtype
          let f : ℕ → {o : Option L // ∀ a, o = some a → a ∈ hull n}
            | 0 => ⟨none, fun _ h => nomatch h⟩
            | i + 1 => ⟨some (e i).1, fun _ h => Option.some.inj h ▸ (e i).2⟩
          have hf : Function.Surjective f := fun ⟨o, ho⟩ => by
            cases o with
            | none => exact ⟨0, rfl⟩
            | some a =>
              obtain ⟨i, hi⟩ := he ⟨a, ho a rfl⟩
              exact ⟨i + 1, Subtype.ext (by simp [f, hi])⟩
          exact hf.countable
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          let f : Unit → {o : Option L // ∀ a, o = some a → a ∈ hull n} :=
            fun _ => ⟨none, fun _ h => nomatch h⟩
          have hf : Function.Surjective f := fun ⟨o, ho⟩ => by
            cases o with
            | none => exact ⟨(), rfl⟩
            | some a => exact absurd (hne ▸ ho a rfl) (Set.notMem_empty a)
          exact hf.countable
      haveI := hopt
      refine ih.union (Set.countable_iUnion fun lo => Set.countable_iUnion fun hi =>
        Set.countable_iUnion fun j => ?_)
      haveI : Finite {t : OType c j.val × Fin c × OType c j.val //
          t ∈ typeOf {x : L // pred lo.1 hi.1 x} (fun x => col x.1) (j.val + 1)} :=
        Set.finite_coe_iff.2 (List.finite_toSet _)
      exact Set.countable_iUnion fun _ => Set.countable_singleton _
  have hhull_mono : ∀ {m n}, m ≤ n → hull m ⊆ hull n := by
    intro m n hmn
    induction hmn with
    | refl => exact subset_refl _
    | step _ ih => exact ih.trans Set.subset_union_left
  let S : Set L := ⋃ n, hull n
  have hS_cnt : S.Countable := Set.countable_iUnion hhull_cnt
  have hmain : ∀ (j : ℕ), j ≤ k →
      ∀ (lo hi : Option L),
        (∀ a, lo = some a → a ∈ S) →
        (∀ b, hi = some b → b ∈ S) →
        typeOf {x : S // pred lo hi x.1} (fun x => col x.1.1) j =
          typeOf {x : L // pred lo hi x} (fun x => col x.1) j := by
    intro j hj
    induction j with
    | zero => intro _ _ _ _; rfl
    | succ j ih =>
      intro lo hi hlo hhi
      apply OType.eq_of_isCanon_mem_iff (typeOf_isCanon _ _ _) (typeOf_isCanon _ _ _)
      intro ⟨l, a, r⟩
      rw [mem_typeOf_iff, mem_typeOf_iff]
      have hleft_eq : ∀ (x : S) (hx : pred lo hi x.1),
          typeOf {y : {z : S // pred lo hi z.1} // y < ⟨x, hx⟩} (fun y => col y.1.1.1) j =
            typeOf {y : {z : L // pred lo hi z} // y < ⟨x.1, hx⟩} (fun y => col y.1.1) j := by
        intro x hx
        let eS : {y : {z : S // pred lo hi z.1} // y < ⟨x, hx⟩} ≃o
                 {z : S // pred lo (some x.1) z.1} :=
          { toFun := fun ⟨⟨z, hz⟩, hzx⟩ => ⟨z, hz.1, hzx⟩
            invFun := fun ⟨z, hloz, hzx⟩ =>
              ⟨⟨z, hloz, match hi, hx.2 with
                | none, _ => trivial
                | some _, hxb => lt_trans hzx hxb⟩, hzx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        let eL : {y : {z : L // pred lo hi z} // y < ⟨x.1, hx⟩} ≃o
                 {z : L // pred lo (some x.1) z} :=
          { toFun := fun ⟨⟨z, hz⟩, hzx⟩ => ⟨z, hz.1, hzx⟩
            invFun := fun ⟨z, hloz, hzx⟩ =>
              ⟨⟨z, hloz, match hi, hx.2 with
                | none, _ => trivial
                | some _, hxb => lt_trans hzx hxb⟩, hzx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        rw [typeOf_orderIso (fun y => col y.1.1.1) (fun z => col z.1.1) eS (fun _ => rfl) j,
            typeOf_orderIso (fun y => col y.1.1) (fun z => col z.1) eL (fun _ => rfl) j]
        exact ih (by omega) lo (some x.1) hlo (fun b hb => Option.some.inj hb ▸ x.2)
      have hright_eq : ∀ (x : S) (hx : pred lo hi x.1),
          typeOf {y : {z : S // pred lo hi z.1} // ⟨x, hx⟩ < y} (fun y => col y.1.1.1) j =
            typeOf {y : {z : L // pred lo hi z} // ⟨x.1, hx⟩ < y} (fun y => col y.1.1) j := by
        intro x hx
        let eS : {y : {z : S // pred lo hi z.1} // ⟨x, hx⟩ < y} ≃o
                 {z : S // pred (some x.1) hi z.1} :=
          { toFun := fun ⟨⟨z, hz⟩, hxz⟩ => ⟨z, hxz, hz.2⟩
            invFun := fun ⟨z, hxz, hhiz⟩ =>
              ⟨⟨z, match lo, hx.1 with
                | none, _ => trivial
                | some _, hax => lt_trans hax hxz, hhiz⟩, hxz⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        let eL : {y : {z : L // pred lo hi z} // ⟨x.1, hx⟩ < y} ≃o
                 {z : L // pred (some x.1) hi z} :=
          { toFun := fun ⟨⟨z, hz⟩, hxz⟩ => ⟨z, hxz, hz.2⟩
            invFun := fun ⟨z, hxz, hhiz⟩ =>
              ⟨⟨z, match lo, hx.1 with
                | none, _ => trivial
                | some _, hax => lt_trans hax hxz, hhiz⟩, hxz⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        rw [typeOf_orderIso (fun y => col y.1.1.1) (fun z => col z.1.1) eS (fun _ => rfl) j,
            typeOf_orderIso (fun y => col y.1.1) (fun z => col z.1) eL (fun _ => rfl) j]
        exact ih (by omega) (some x.1) hi (fun a ha => Option.some.inj ha ▸ x.2) hhi
      constructor
      · rintro ⟨⟨x, hx⟩, hl, ha, hr⟩
        refine ⟨⟨x.1, hx⟩, (hleft_eq x hx).symm.trans hl, ha, (hright_eq x hx).symm.trans hr⟩
      · intro hmemL
        have hmem_ty : (l, a, r) ∈ typeOf {x : L // pred lo hi x} (fun x => col x.1) (j + 1) :=
          (mem_typeOf_iff (fun x : {x : L // pred lo hi x} => col x.1) j _).2 hmemL
        obtain ⟨n1, hn1⟩ : ∃ n, ∀ a, lo = some a → a ∈ hull n := by
          cases lo with
          | none => exact ⟨0, fun _ h => nomatch h⟩
          | some a =>
            obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hlo a rfl)
            exact ⟨n, fun _ h => Option.some.inj h ▸ hn⟩
        obtain ⟨n2, hn2⟩ : ∃ n, ∀ b, hi = some b → b ∈ hull n := by
          cases hi with
          | none => exact ⟨0, fun _ h => nomatch h⟩
          | some b =>
            obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hhi b rfl)
            exact ⟨n, fun _ h => Option.some.inj h ▸ hn⟩
        let n := max n1 n2
        have hlo_n : ∀ a, lo = some a → a ∈ hull n := fun a ha =>
          hhull_mono (le_max_left n1 n2) (hn1 a ha)
        have hhi_n : ∀ b, hi = some b → b ∈ hull n := fun b hb =>
          hhull_mono (le_max_right n1 n2) (hn2 b hb)
        let w := Classical.choose ((mem_typeOf_iff (fun x : {x : L // pred lo hi x} => col x.1)
          j (l, a, r)).1 hmem_ty)
        have hw_spec := Classical.choose_spec ((mem_typeOf_iff
          (fun x : {x : L // pred lo hi x} => col x.1) j (l, a, r)).1 hmem_ty)
        have hw_S : w.1 ∈ S := by
          refine Set.mem_iUnion.2 ⟨n + 1, Or.inr ?_⟩
          refine Set.mem_iUnion.2 ⟨⟨lo, hlo_n⟩, Set.mem_iUnion.2 ⟨⟨hi, hhi_n⟩,
            Set.mem_iUnion.2 ⟨⟨j, by omega⟩, Set.mem_iUnion.2 ⟨⟨(l, a, r), hmem_ty⟩, rfl⟩⟩⟩⟩
        refine ⟨⟨⟨w.1, hw_S⟩, w.2⟩,
          (hleft_eq ⟨w.1, hw_S⟩ w.2).trans hw_spec.1,
          hw_spec.2.1,
          (hright_eq ⟨w.1, hw_S⟩ w.2).trans hw_spec.2.2⟩
  refine ⟨S, hS_cnt, ?_⟩
  let eS : S ≃o {x : S // pred none none x.1} :=
    { toFun := fun x => ⟨x, trivial, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let eL : L ≃o {x : L // pred none none x} :=
    { toFun := fun x => ⟨x, trivial, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [typeOf_orderIso (fun x : S => col x.1) (fun x => col x.1.1) eS (fun _ => rfl) k,
      typeOf_orderIso col (fun x => col x.1) eL (fun _ => rfl) k]
  exact hmain k le_rfl none none (fun _ h => nomatch h) (fun _ h => nomatch h)

/-! ### Computable regular `k`-types and Läuchli–Leonard theorem -/

/-- All nonempty sublists of a list. -/
def nonemptySublists {α : Type} : List α → List (List α)
  | [] => []
  | x :: xs =>
    let rest := nonemptySublists xs
    [x] :: (rest ++ rest.map (x :: ·))

private lemma mem_nonemptySublists_of_sublist {α : Type} :
    ∀ {l s : List α}, s.Sublist l → s ≠ [] → s ∈ nonemptySublists l
  | [], [], _, hne => absurd rfl hne
  | x :: xs, s, hsub, hne => by
    cases hsub with
    | cons _ hsub' =>
      simp only [nonemptySublists, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl (mem_nonemptySublists_of_sublist hsub' hne))
    | cons_cons _ hsub' =>
      rename_i s'
      cases s' with
      | nil => simp [nonemptySublists]
      | cons y ys =>
        simp only [nonemptySublists, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr ⟨y :: ys, mem_nonemptySublists_of_sublist hsub' (by simp), rfl⟩)

private lemma sublist_of_mem_nonemptySublists {α : Type} :
    ∀ {l s : List α}, s ∈ nonemptySublists l → s.Sublist l ∧ s ≠ []
  | [], _, h => by simp [nonemptySublists] at h
  | x :: xs, s, h => by
    simp only [nonemptySublists, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | h | ⟨s', hs', rfl⟩
    · exact ⟨List.Sublist.cons_cons x (List.nil_sublist xs), by simp⟩
    · have ⟨h1, h2⟩ := sublist_of_mem_nonemptySublists h
      exact ⟨List.Sublist.cons x h1, h2⟩
    · have ⟨h1, _⟩ := sublist_of_mem_nonemptySublists hs'
      exact ⟨List.Sublist.cons_cons x h1, by simp⟩

/-- One closure step for regular `k`-types under `sum`, `omega`, `omegaStar`, and `shuffle`. -/
def regStep {c k : ℕ} (cur : List (OType c k)) : List (OType c k) :=
  let sums := cur.flatMap fun t1 => cur.map fun t2 => OType.sum t1 t2
  let omegas := cur.map OType.omega
  let omegaStars := cur.map OType.omegaStar
  let shuffles := (nonemptySublists cur).map OType.shuffle
  canonList OType.lt (cur ++ sums ++ omegas ++ omegaStars ++ shuffles)

/-- Fuel-bounded fixpoint iteration for regular `k`-types. -/
def regOTypesAux {c k : ℕ} : Fuel → List (OType c k) → List (OType c k)
  | .zero, cur => cur
  | .succ f, cur =>
    let next := regStep cur
    if next.length ≤ cur.length then cur
    else regOTypesAux f next

/-- Computable list of all realizable (regular) `k`-types of `c`-colored linear orders. -/
def regOTypes (c k : ℕ) : List (OType c k) :=
  let init := canonList OType.lt (OType.empty k :: (List.finRange c).map (fun a => OType.singleton a k))
  regOTypesAux (otypeCardFuel c k) init

private lemma OType.shuffle_congr {c : ℕ} :
    ∀ (k : ℕ) (S₁ S₂ : List (OType c k)),
      (∀ t ∈ S₁, t.IsCanon) → (∀ t ∈ S₂, t.IsCanon) →
      (∀ t, t ∈ S₁ ↔ t ∈ S₂) → OType.shuffle S₁ = OType.shuffle S₂
  | 0, _, _, _, _, _ => rfl
  | k + 1, S₁, S₂, h1, h2, hiff => by
    have hdown : ∀ d, d ∈ S₁.map OType.down ↔ d ∈ S₂.map OType.down := fun d => by
      simp only [List.mem_map]
      exact ⟨fun ⟨t, ht, heq⟩ => ⟨t, (hiff t).1 ht, heq⟩,
             fun ⟨t, ht, heq⟩ => ⟨t, (hiff t).2 ht, heq⟩⟩
    have hdown1 : ∀ d ∈ S₁.map OType.down, d.IsCanon := fun d hd => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd; exact OType.isCanon_down t (h1 t ht)
    have hdown2 : ∀ d ∈ S₂.map OType.down, d.IsCanon := fun d hd => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd; exact OType.isCanon_down t (h2 t ht)
    have hsh : OType.shuffle (S₁.map OType.down) = OType.shuffle (S₂.map OType.down) :=
      OType.shuffle_congr k _ _ hdown1 hdown2 hdown
    apply OType.eq_of_isCanon_mem_iff (OType.isCanon_shuffle S₁ h1) (OType.isCanon_shuffle S₂ h2)
    intro p
    simp only [OType.shuffle, hsh]
    rw [OType.mem_canon, OType.mem_canon, List.mem_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hp⟩; exact ⟨t, (hiff t).1 ht, hp⟩
    · rintro ⟨t, ht, hp⟩; exact ⟨t, (hiff t).2 ht, hp⟩

private lemma nodup_subset_length_le {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  have hcard : l1.toFinset.card ≤ l2.toFinset.card :=
    Finset.card_le_card (fun x hx => List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx)))
  rw [List.toFinset_card_of_nodup h1] at hcard
  exact le_trans hcard (List.toFinset_card_le l2)

private lemma nodup_subset_eq_of_length_le {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) (hle : l2.length ≤ l1.length) :
    ∀ x ∈ l2, x ∈ l1 := by
  have hsubF : l1.toFinset ⊆ l2.toFinset := fun x hx =>
    List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))
  have hcard : l2.toFinset.card ≤ l1.toFinset.card := by
    rw [List.toFinset_card_of_nodup h1, List.toFinset_card_of_nodup h2]; exact hle
  have heq : l1.toFinset = l2.toFinset := Finset.eq_of_subset_of_card_le hsubF hcard
  intro x hx
  exact List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 hx)

private lemma regStep_pairwise {c k : ℕ} (cur : List (OType c k)) :
    (regStep cur).Pairwise (fun a b => OType.lt a b = true) :=
  pairwise_canonList (OType.lt_props k).2.2 _

private lemma regStep_isCanon {c k : ℕ} {cur : List (OType c k)}
    (hcur : ∀ t ∈ cur, t.IsCanon) : ∀ t ∈ regStep cur, t.IsCanon := by
  intro t ht
  rw [regStep, mem_canonList (OType.lt_props k).2.1] at ht
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ht
  rcases ht with (((h | ⟨t1, h1, t2, h2, rfl⟩) | ⟨t1, h1, rfl⟩) | ⟨t1, h1, rfl⟩) | ⟨S, hS, rfl⟩
  · exact hcur t h
  · exact OType.isCanon_sum _ _ (hcur t1 h1) (hcur t2 h2)
  · exact OType.isCanon_omega _ (hcur t1 h1)
  · exact OType.isCanon_omegaStar _ (hcur t1 h1)
  · exact OType.isCanon_shuffle S (fun u hu => hcur u ((sublist_of_mem_nonemptySublists hS).1.subset hu))

private lemma subset_regStep {c k : ℕ} (cur : List (OType c k)) :
    ∀ t ∈ cur, t ∈ regStep cur := by
  intro t ht
  rw [regStep, mem_canonList (OType.lt_props k).2.1]
  simp [ht]

private lemma regStep_realizable {c k : ℕ} {cur : List (OType c k)}
    (hcur : ∀ t ∈ cur, Realizable t) : ∀ t ∈ regStep cur, Realizable t := by
  intro t ht
  rw [regStep, mem_canonList (OType.lt_props k).2.1] at ht
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ht
  rcases ht with (((h | ⟨t1, h1, t2, h2, rfl⟩) | ⟨t1, h1, rfl⟩) | ⟨t1, h1, rfl⟩) | ⟨S, hS, rfl⟩
  · exact hcur t h
  · exact realizable_sum (hcur t1 h1) (hcur t2 h2)
  · exact realizable_omega (hcur t1 h1)
  · exact realizable_omegaStar (hcur t1 h1)
  · have ⟨hsub, hne⟩ := sublist_of_mem_nonemptySublists hS
    exact realizable_shuffle hne (fun u hu => hcur u (hsub.subset hu))

private lemma regOTypesAux_realizable {c k : ℕ} :
    ∀ (f : Fuel) (cur : List (OType c k)),
      (∀ t ∈ cur, Realizable t) → ∀ t ∈ regOTypesAux f cur, Realizable t
  | .zero, _, hcur => hcur
  | .succ f, cur, hcur => by
    simp only [regOTypesAux]
    split_ifs
    · exact hcur
    · exact regOTypesAux_realizable f (regStep cur) (regStep_realizable hcur)

/-- Soundness of `regOTypes`: every regular `k`-type is realizable by a colored linear order. -/
theorem regOTypes_sound (c k : ℕ) : ∀ t ∈ regOTypes c k, Realizable t := by
  unfold regOTypes
  apply regOTypesAux_realizable
  intro t ht
  rw [mem_canonList (OType.lt_props k).2.1] at ht
  simp only [List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨a, _, rfl⟩
  · exact realizable_empty c k
  · exact realizable_singleton c k a

theorem regOTypes_isCanon (c k : ℕ) : ∀ t ∈ regOTypes c k, t.IsCanon := fun t ht => by
  obtain ⟨L, _, col, rfl⟩ := regOTypes_sound c k t ht
  exact typeOf_isCanon k L col

private lemma regOTypesAux_subset {c k : ℕ} :
    ∀ (f : Fuel) (cur : List (OType c k)), ∀ t ∈ cur, t ∈ regOTypesAux f cur
  | .zero, _, _, ht => ht
  | .succ f, cur, t, ht => by
    simp only [regOTypesAux]
    split_ifs
    · exact ht
    · exact regOTypesAux_subset f (regStep cur) t (subset_regStep cur t ht)

private lemma regOTypesAux_fixpoint {c k : ℕ} :
    ∀ (f : Fuel) (cur : List (OType c k)),
      cur.Pairwise (fun a b => OType.lt a b = true) →
      (∀ t ∈ cur, t.IsCanon) →
      (allOTypes c k).length - cur.length ≤ f.val →
      ∀ t ∈ regStep (regOTypesAux f cur), t ∈ regOTypesAux f cur
  | .zero, cur, hpw, hcan, hle => by
    have hcur_le : (allOTypes c k).length ≤ cur.length := by
      simp only [Fuel.val] at hle; omega
    have hne : ∀ {a b : OType c k}, OType.lt a b = true → a ≠ b := fun h heq => by
      subst heq; exact Bool.noConfusion (h.symm.trans ((OType.lt_props k).1 _ _ h))
    have hnext_nodup : (regStep cur).Nodup := (regStep_pairwise cur).imp hne
    have hcur_nodup : cur.Nodup := hpw.imp hne
    have hnext_le : (regStep cur).length ≤ (allOTypes c k).length :=
      nodup_subset_length_le hnext_nodup
        (fun t ht => mem_allOTypes k t (regStep_isCanon hcan t ht))
    exact nodup_subset_eq_of_length_le hcur_nodup hnext_nodup (subset_regStep cur)
      (le_trans hnext_le hcur_le)
  | .succ f, cur, hpw, hcan, hle => by
    simp only [regOTypesAux]
    split_ifs with hlen
    · have hne : ∀ {a b : OType c k}, OType.lt a b = true → a ≠ b := fun h heq => by
        subst heq; exact Bool.noConfusion (h.symm.trans ((OType.lt_props k).1 _ _ h))
      have hcur_nodup : cur.Nodup := hpw.imp hne
      have hnext_nodup : (regStep cur).Nodup := (regStep_pairwise cur).imp hne
      exact nodup_subset_eq_of_length_le hcur_nodup hnext_nodup (subset_regStep cur) hlen
    · have hgt : cur.length < (regStep cur).length := Nat.lt_of_not_le hlen
      apply regOTypesAux_fixpoint f (regStep cur) (regStep_pairwise cur) (regStep_isCanon hcan)
      simp only [Fuel.val] at hle
      omega

theorem regOTypes_empty (c k : ℕ) : OType.empty k ∈ regOTypes c k := by
  unfold regOTypes
  apply regOTypesAux_subset
  rw [mem_canonList (OType.lt_props k).2.1]
  simp

theorem regOTypes_singleton (c k : ℕ) (a : Fin c) : OType.singleton a k ∈ regOTypes c k := by
  unfold regOTypes
  apply regOTypesAux_subset
  rw [mem_canonList (OType.lt_props k).2.1]
  simp

theorem regOTypes_fixpoint (c k : ℕ) :
    ∀ t ∈ regStep (regOTypes c k), t ∈ regOTypes c k := by
  unfold regOTypes
  apply regOTypesAux_fixpoint
  · exact pairwise_canonList (OType.lt_props k).2.2 _
  · intro t ht
    rw [mem_canonList (OType.lt_props k).2.1] at ht
    simp only [List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨a, _, rfl⟩
    · exact OType.isCanon_empty k
    · exact OType.isCanon_singleton a k
  · exact le_trans (Nat.sub_le _ _) (length_allOTypes_le c k)

theorem regOTypes_sum {c k : ℕ} {t1 t2 : OType c k}
    (h1 : t1 ∈ regOTypes c k) (h2 : t2 ∈ regOTypes c k) :
    OType.sum t1 t2 ∈ regOTypes c k := by
  apply regOTypes_fixpoint
  rw [regStep, mem_canonList (OType.lt_props k).2.1]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t1, h1, t2, h2, rfl⟩)))

theorem regOTypes_omega {c k : ℕ} {t : OType c k} (ht : t ∈ regOTypes c k) :
    OType.omega t ∈ regOTypes c k := by
  apply regOTypes_fixpoint
  rw [regStep, mem_canonList (OType.lt_props k).2.1]
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))

theorem regOTypes_omegaStar {c k : ℕ} {t : OType c k} (ht : t ∈ regOTypes c k) :
    OType.omegaStar t ∈ regOTypes c k := by
  apply regOTypes_fixpoint
  rw [regStep, mem_canonList (OType.lt_props k).2.1]
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨t, ht, rfl⟩)

theorem regOTypes_shuffle {c k : ℕ} {S : List (OType c k)}
    (hne : S ≠ []) (hS : ∀ t ∈ S, t ∈ regOTypes c k) :
    OType.shuffle S ∈ regOTypes c k := by
  let S' := (regOTypes c k).filter (fun t => decide (t ∈ S))
  have hiff : ∀ t, t ∈ S ↔ t ∈ S' := fun t => by
    simp only [S', List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ht => ⟨hS t ht, ht⟩, fun h => h.2⟩
  have hne' : S' ≠ [] := by
    intro hnil
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S hne
    have := (hiff t).1 ht
    rw [hnil] at this
    exact List.not_mem_nil this
  have hcanS : ∀ t ∈ S, t.IsCanon := fun t ht => regOTypes_isCanon c k t (hS t ht)
  have hcanS' : ∀ t ∈ S', t.IsCanon := fun t ht => hcanS t ((hiff t).2 ht)
  rw [OType.shuffle_congr k S S' hcanS hcanS' hiff]
  apply regOTypes_fixpoint
  rw [regStep, mem_canonList (OType.lt_props k).2.1]
  simp only [List.mem_append, List.mem_map]
  exact Or.inr ⟨S', mem_nonemptySublists_of_sublist (List.filter_sublist) hne', rfl⟩

private lemma regOTypesAux_pairwise {c k : ℕ} :
    ∀ (f : Fuel) (cur : List (OType c k)),
      cur.Pairwise (fun a b => OType.lt a b = true) →
      (regOTypesAux f cur).Pairwise (fun a b => OType.lt a b = true)
  | .zero, _, hpw => hpw
  | .succ f, cur, hpw => by
    simp only [regOTypesAux]
    split_ifs
    · exact hpw
    · exact regOTypesAux_pairwise f (regStep cur) (regStep_pairwise cur)

theorem regOTypes_pairwise (c k : ℕ) :
    (regOTypes c k).Pairwise (fun a b => OType.lt a b = true) :=
  regOTypesAux_pairwise _ _ (pairwise_canonList (OType.lt_props k).2.2 _)

/-! ### Completeness (Läuchli–Leonard 1966) -/

/-- Completeness for a countable colored linear order: its `k`-type belongs to `regOTypes c k`. -/
private theorem regOTypes_complete_countable {L : Type*} [LinearOrder L] [Countable L]
    {c : ℕ} (col : L → Fin c) (k : ℕ) :
    typeOf L col k ∈ regOTypes c k := by
  classical
  let R := regOTypes c k
  -- Helper: type of any empty subtype is `OType.empty k ∈ R`
  have hEmpty : ∀ (P : L → Prop), (∀ x, ¬ P x) →
      typeOf {x : L // P x} (fun x => col x.1) k ∈ R := fun P hP => by
    let e : {x : L // P x} ≃o Empty :=
      { toFun := fun ⟨x, hx⟩ => absurd hx (hP x)
        invFun := fun y => y.elim
        left_inv := fun ⟨x, hx⟩ => absurd hx (hP x)
        right_inv := fun y => y.elim
        map_rel_iff' := fun {a} => absurd a.2 (hP a.1) }
    rw [typeOf_orderIso (fun x => col x.1) (fun y => y.elim) e
        (fun x => absurd x.2 (hP x.1)) k, typeOf_empty]
    exact regOTypes_empty c k
  -- Helper: type of a singleton subtype `{z // z = x}` is `OType.singleton (col x) k ∈ R`
  have hSing : ∀ x : L, typeOf {z : L // z = x} (fun z => col z.1) k ∈ R := fun x => by
    let e : {z : L // z = x} ≃o Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨x, rfl⟩
        left_inv := fun ⟨_, hz⟩ => Subtype.ext hz.symm
        right_inv := fun _ => rfl
        map_rel_iff' := fun {a b} => by
          have ha := a.2; have hb := b.2
          simp [Subtype.mk_le_mk, ha, hb] }
    rw [typeOf_orderIso (fun z => col z.1) (fun _ => col x) e (fun z => (congrArg col z.2).symm) k,
        typeOf_singleton]
    exact regOTypes_singleton c k (col x)
  -- Helper: splitting a predicate `P` into `P ∧ (· < m)` and `P ∧ (m ≤ ·)`
  have hSplit : ∀ (P : L → Prop) (m : L),
      typeOf {x : L // P x} (fun x => col x.1) k =
        OType.sum (typeOf {x : L // P x ∧ x < m} (fun x => col x.1) k)
                  (typeOf {x : L // P x ∧ m ≤ x} (fun x => col x.1) k) := fun P m => by
    let f : Lex ({x : L // P x ∧ x < m} ⊕ {x : L // P x ∧ m ≤ x}) → {x : L // P x} := fun z =>
      match ofLex z with
      | .inl a => ⟨a.1, a.2.1⟩
      | .inr b => ⟨b.1, b.2.1⟩
    have hf_sm : StrictMono f := by
      intro u v huv
      cases hu : ofLex u with
      | inl a1 =>
        cases hv : ofLex v with
        | inl a2 =>
          rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
          simpa [f, hu, hv] using huv
        | inr b2 =>
          simp only [f, hu, hv]; exact Subtype.mk_lt_mk.2 (lt_of_lt_of_le a1.2.2 b2.2.2)
      | inr b1 =>
        cases hv : ofLex v with
        | inl a2 =>
          rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
          exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep a2 b1)))
        | inr b2 =>
          rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
          simpa [f, hu, hv] using huv
    have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
      by_cases h : x < m
      · exact ⟨toLex (Sum.inl ⟨x, hx, h⟩), by simp [f]⟩
      · exact ⟨toLex (Sum.inr ⟨x, hx, not_lt.1 h⟩), by simp [f]⟩
    let e := hf_sm.orderIsoOfSurjective f hf_surj
    have hcol : ∀ z, col (e z).1 =
        (Sum.elim (fun a : {x : L // P x ∧ x < m} => col a.1)
                  (fun b : {x : L // P x ∧ m ≤ x} => col b.1) ∘ ofLex) z := by
      intro z
      have hz : z = toLex (ofLex z) := (toLex_ofLex z).symm
      cases h : ofLex z <;> (rw [h] at hz; subst hz; rfl)
    rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum]
  -- Helper: type of half-open interval `[a, b)`
  let IcoType (a b : L) : OType c k :=
    typeOf {z : L // a ≤ z ∧ z < b} (fun z => col z.1) k
  -- Helper: `[a, c) = [a, b) + [b, c)` for `a ≤ b ≤ c`
  have hIco_sum : ∀ {a b d : L}, a ≤ b → b ≤ d →
      IcoType a d = OType.sum (IcoType a b) (IcoType b d) := fun {a b d} hab hbd => by
    dsimp only [IcoType]
    rw [hSplit (fun z => a ≤ z ∧ z < d) b]
    congr 1
    · let e : {z : L // (a ≤ z ∧ z < d) ∧ z < b} ≃o {z : L // a ≤ z ∧ z < b} :=
        { toFun := fun ⟨z, ⟨haz, _⟩, hzb⟩ => ⟨z, haz, hzb⟩
          invFun := fun ⟨z, haz, hzb⟩ => ⟨z, ⟨haz, lt_of_lt_of_le hzb hbd⟩, hzb⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
      exact typeOf_orderIso (fun z => col z.1) (fun z => col z.1) e (fun _ => rfl) k
    · let e : {z : L // (a ≤ z ∧ z < d) ∧ b ≤ z} ≃o {z : L // b ≤ z ∧ z < d} :=
        { toFun := fun ⟨z, ⟨_, hzd⟩, hbz⟩ => ⟨z, hbz, hzd⟩
          invFun := fun ⟨z, hbz, hzd⟩ => ⟨z, ⟨le_trans hab hbz, hzd⟩, hbz⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
      exact typeOf_orderIso (fun z => col z.1) (fun z => col z.1) e (fun _ => rfl) k
  -- Condensation equivalence relation: every half-open subinterval `[a, b)` between `x` and `y` is in `R`
  let condRel (x y : L) : Prop :=
    ∀ a b : L, min x y ≤ a → a ≤ b → b ≤ max x y → IcoType a b ∈ R
  have hcond_refl : ∀ x : L, condRel x x := fun x a b ha hab hb => by
    simp only [min_self, max_self] at ha hb
    have heq : a = b := le_antisymm hab (le_trans hb ha)
    exact hEmpty _ (fun z ⟨h1, h2⟩ => not_lt_of_ge (heq ▸ h1) h2)
  have hcond_symm : ∀ {x y : L}, condRel x y → condRel y x := fun h a b ha hab hb => by
    rw [min_comm] at ha; rw [max_comm] at hb; exact h a b ha hab hb
  have hcond_between : ∀ {x y u v : L},
      min x y ≤ u → u ≤ v → v ≤ max x y → condRel x y → condRel u v :=
    fun hlo huv hhi hxy a b ha hab hb => by
      rw [min_eq_left huv] at ha; rw [max_eq_right huv] at hb
      exact hxy a b (le_trans hlo ha) hab (le_trans hb hhi)
  have hcond_convex : ∀ {x u y : L}, x ≤ u → u ≤ y → condRel x y → condRel x u :=
    fun hxu huy hxy =>
      hcond_between (by rw [min_eq_left (le_trans hxu huy)]) hxu
        (by rw [max_eq_right (le_trans hxu huy)]; exact huy) hxy
  have hcond_trans : ∀ {x y z : L}, condRel x y → condRel y z → condRel x z := by
    have hord : ∀ {u v w : L}, u ≤ v → v ≤ w → condRel u v → condRel v w → condRel u w :=
      fun {u v w} huv hvw h1 h2 a b ha hab hb => by
        rw [min_eq_left (le_trans huv hvw)] at ha
        rw [max_eq_right (le_trans huv hvw)] at hb
        by_cases hbv : b ≤ v
        · exact h1 a b (by rwa [min_eq_left huv]) hab (by rwa [max_eq_right huv])
        · by_cases hva : v ≤ a
          · exact h2 a b (by rwa [min_eq_left hvw]) hab (by rwa [max_eq_right hvw])
          · have hav : a ≤ v := le_of_not_ge hva
            have hvb : v ≤ b := le_of_not_ge hbv
            rw [hIco_sum hav hvb]
            exact regOTypes_sum
              (h1 a v (by rwa [min_eq_left huv]) hav (by rw [max_eq_right huv]))
              (h2 v b (by rw [min_eq_left hvw]) hvb (by rwa [max_eq_right hvw]))
    intro x y z hxy hyz
    rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2
    · exact hord h1 h2 hxy hyz
    · rcases le_total x z with h3 | h3
      · exact hcond_convex h3 h2 hxy
      · exact hcond_symm (hcond_between (by rw [min_eq_right h2]) h3
          (by rw [max_eq_left h2]; exact h1) hyz)
    · rcases le_total x z with h3 | h3
      · exact hcond_between (by rw [min_eq_left (le_trans h1 h3)]; exact h1) h3
          (by rw [max_eq_right (le_trans h1 h3)]) hyz
      · exact hcond_symm (hcond_between (by rw [min_eq_right h1]; exact h2) h3
          (by rw [max_eq_left h1]) hxy)
    · exact hcond_symm (hord h2 h1 (hcond_symm hyz) (hcond_symm hxy))
  -- Wait: simplify the `y ≤ x ≤ z` case cleanly:
  -- Actually let's prove `convex_in_class_mem` for ANY convex subset `C : Set L` inside one class!
  have hConvex_mem : ∀ (C : Set L),
      (∀ x ∈ C, ∀ y ∈ C, ∀ z, x ≤ z → z ≤ y → z ∈ C) →
      (∀ x ∈ C, ∀ y ∈ C, condRel x y) →
      typeOf {z : L // z ∈ C} (fun z => col z.1) k ∈ R := by
    intro C hconv hcls
    by_cases hCne : C.Nonempty
    · obtain ⟨x0, hx0⟩ := hCne
      rw [hSplit (· ∈ C) x0]
      apply regOTypes_sum
      · -- Lower part: `{z // z ∈ C ∧ z < x0}`
        let C_lt : Set L := {z | z ∈ C ∧ z < x0}
        by_cases hne : C_lt.Nonempty
        · by_cases hmin : ∃ m ∈ C_lt, ∀ z ∈ C_lt, m ≤ z
          · obtain ⟨m, ⟨hmC, hmx0⟩, hm_le⟩ := hmin
            have hiff : ∀ z : L, (z ∈ C ∧ z < x0) ↔ (m ≤ z ∧ z < x0) := fun z =>
              ⟨fun hz => ⟨hm_le z hz, hz.2⟩,
               fun ⟨hmz, hzx0⟩ => ⟨hconv m hmC x0 hx0 z hmz (le_of_lt hzx0), hzx0⟩⟩
            let e : {z : L // z ∈ C ∧ z < x0} ≃o {z : L // m ≤ z ∧ z < x0} :=
              { toFun := fun ⟨z, hz⟩ => ⟨z, (hiff z).1 hz⟩
                invFun := fun ⟨z, hz⟩ => ⟨z, (hiff z).2 hz⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
            rw [typeOf_orderIso (fun z => col z.1) (fun z => col z.1) e (fun _ => rfl) k]
            exact hcls m hmC x0 hx0 m x0 (by rw [min_eq_left (le_of_lt hmx0)])
              (le_of_lt hmx0) (by rw [max_eq_right (le_of_lt hmx0)])
          · -- No minimum: countable coinitial sequence + Ramsey + `typeOf_omegaStar_sigma`
            push Not at hmin
            have hstep : ∀ y ∈ C_lt, ∃ z ∈ C_lt, z < y := fun y hy => hmin y hy
            haveI : Nonempty {z : L // z ∈ C_lt} := ⟨⟨hne.some, hne.some_mem⟩⟩
            obtain ⟨enum, henum⟩ := exists_surjective_nat {z : L // z ∈ C_lt}
            let seq : ℕ → {z : L // z ∈ C_lt} :=
              Nat.rec ⟨hne.some, hne.some_mem⟩ fun n prev =>
                let target := min prev.1 (enum n).1
                have ht : target ∈ C_lt := by
                  dsimp only [target]
                  rcases le_total prev.1 (enum n).1 with h | h
                  · rw [min_eq_left h]; exact prev.2
                  · rw [min_eq_right h]; exact (enum n).2
                let w := Classical.choose (hstep target ht)
                ⟨w, (Classical.choose_spec (hstep target ht)).1⟩
            have hseq_lt : ∀ n, (seq (n + 1)).1 < (seq n).1 := fun n => by
              have hspec := (Classical.choose_spec (hstep (min (seq n).1 (enum n).1) (by
                rcases le_total (seq n).1 (enum n).1 with h | h
                · rw [min_eq_left h]; exact (seq n).2
                · rw [min_eq_right h]; exact (enum n).2))).2
              exact lt_of_lt_of_le hspec (min_le_left _ _)
            have hseq_coinit : ∀ z ∈ C_lt, ∃ n, (seq n).1 < z := fun z hz => by
              obtain ⟨n, hn⟩ := henum ⟨z, hz⟩
              refine ⟨n + 1, ?_⟩
              have hspec := (Classical.choose_spec (hstep (min (seq n).1 (enum n).1) (by
                rcases le_total (seq n).1 (enum n).1 with h | h
                · rw [min_eq_left h]; exact (seq n).2
                · rw [min_eq_right h]; exact (enum n).2))).2
              have hval : (enum n).1 = z := congrArg Subtype.val hn
              exact lt_of_lt_of_le hspec (le_trans (min_le_right _ _) (le_of_eq hval))
            have hseq_anti : StrictAnti (fun n => (seq n).1) :=
              strictAnti_nat_of_succ_lt hseq_lt
            -- Color `(i, j)` (`i < j`) by index of `IcoType (seq j).1 (seq i).1` in `allOTypes c k`
            have hall_ne : 0 < (allOTypes c k).length := by
              have := mem_allOTypes k (OType.empty (c := c) k) (OType.isCanon_empty k)
              exact List.length_pos_of_mem this
            let idxOf (t : OType c k) : Fin (allOTypes c k).length :=
              if h : t ∈ allOTypes c k then
                ⟨(allOTypes c k).idxOf t, List.idxOf_lt_length_iff.2 h⟩
              else ⟨0, hall_ne⟩
            have hidx_get : ∀ t, t.IsCanon → (allOTypes c k)[(idxOf t).val] = t := fun t ht => by
              have hm : t ∈ allOTypes c k := mem_allOTypes k t ht
              simp only [idxOf, dite_eq_left hm, List.getElem_idxOf]
            obtain ⟨r, g, hg_sm, hg_col⟩ := ramsey_omega (fun i j => idxOf (IcoType (seq j).1 (seq i).1))
            let b : ℕ → {z : L // z ∈ C_lt} := fun n => seq (g n)
            have hb_anti : StrictAnti (fun n => (b n).1) := hseq_anti.comp_strictMono hg_sm
            have hb_coinit : ∀ z ∈ C_lt, ∃ n, (b n).1 < z := fun z hz => by
              obtain ⟨m, hm⟩ := hseq_coinit z hz
              exact ⟨m, lt_of_le_of_lt (hseq_anti.antitone (hg_sm.id_le m)) hm⟩
            let t0 : OType c k := (allOTypes c k)[r.val]
            have ht0_eq : ∀ n, IcoType (b (n + 1)).1 (b n).1 = t0 := fun n => by
              have hc : idxOf (IcoType (b (n + 1)).1 (b n).1) = r :=
                hg_col n (n + 1) (Nat.lt_succ_self n)
              have hcan : (IcoType (b (n + 1)).1 (b n).1).IsCanon := typeOf_isCanon k _ _
              rw [← hidx_get _ hcan]
              exact congrArg (fun i : Fin (allOTypes c k).length => (allOTypes c k)[i.val]) hc
            have ht0_mem : t0 ∈ R := by
              rw [← ht0_eq 0]
              have hlt : (b 1).1 < (b 0).1 := hb_anti (Nat.lt_succ_self 0)
              exact hcls (b 1).1 (b 1).2.1 (b 0).1 (b 0).2.1 (b 1).1 (b 0).1
                (by rw [min_eq_left (le_of_lt hlt)]) (le_of_lt hlt)
                (by rw [max_eq_right (le_of_lt hlt)])
            -- Split `C_lt` at `(b 0).1`: `C_lt = (C_lt ∩ (< b 0)) + [b 0, x0)`
            rw [hSplit (fun z => z ∈ C ∧ z < x0) (b 0).1]
            apply regOTypes_sum
            · -- `C_lt ∩ (< b 0) ≃o Lex (Σ n : ℕᵒᵈ, [b (n+1), b n))`
              let seg (n : ℕ) := {z : L // (b (n + 1)).1 ≤ z ∧ z < (b n).1}
              let f : Lex (Σ n : ℕᵒᵈ, seg (OrderDual.ofDual n)) →
                  {z : L // (z ∈ C ∧ z < x0) ∧ z < (b 0).1} := fun p =>
                let n := OrderDual.ofDual (ofLex p).1
                let z := (ofLex p).2
                ⟨z.1, ⟨⟨hconv (b (n + 1)).1 (b (n + 1)).2.1 (b n).1 (b n).2.1 z.1 z.2.1 (le_of_lt z.2.2),
                        lt_trans z.2.2 (b n).2.2⟩,
                       lt_of_lt_of_le z.2.2 (hb_anti.antitone (Nat.zero_le n))⟩⟩
              have hf_sm : StrictMono f := by
                intro u v huv
                have huv' : Sigma.Lex (· < ·)
                    (fun m : ℕᵒᵈ => (· < · : seg (OrderDual.ofDual m) → seg (OrderDual.ofDual m) → Prop))
                    (ofLex u) (ofLex v) := huv
                cases huv' with
                | @left m1 m2 a1 a2 hlt =>
                  have hlt' : OrderDual.ofDual m2 < OrderDual.ofDual m1 := hlt
                  exact Subtype.mk_lt_mk.2 (lt_of_lt_of_le a1.2.2
                    (le_trans (hb_anti.antitone (Nat.succ_le_of_lt hlt')) a2.2.1))
                | @right _ _ _ hlt => exact hlt
              have hf_surj : Function.Surjective f := fun ⟨z, ⟨hzC, hzx0⟩, hzb0⟩ => by
                have hex : ∃ n, (b n).1 ≤ z := by
                  obtain ⟨n, hn⟩ := hb_coinit z ⟨hzC, hzx0⟩
                  exact ⟨n, le_of_lt hn⟩
                let n0 := Nat.find hex
                have hn0 : (b n0).1 ≤ z := Nat.find_spec hex
                have hn0_pos : 0 < n0 := by
                  by_contra h0; push Not at h0
                  have : n0 = 0 := by omega
                  rw [this] at hn0; exact not_lt_of_ge hn0 hzb0
                have hprev : z < (b (n0 - 1)).1 := not_le.1 (Nat.find_min hex (by omega : n0 - 1 < n0))
                have hsub : n0 - 1 + 1 = n0 := by omega
                refine ⟨toLex ⟨OrderDual.toDual (n0 - 1), ⟨z, hsub.symm ▸ hn0, hprev⟩⟩, rfl⟩
              let e := hf_sm.orderIsoOfSurjective f hf_surj
              rw [← typeOf_orderIso (fun p => col (ofLex p).2.1) (fun z => col z.1) e (fun _ => rfl) k,
                  typeOf_omegaStar_sigma k seg (fun n z => col z.1) t0 ht0_eq]
              exact regOTypes_omegaStar ht0_mem
            · -- `C_lt ∩ (≥ b 0) ≃o [b 0, x0)`
              let e : {z : L // (z ∈ C ∧ z < x0) ∧ (b 0).1 ≤ z} ≃o
                      {z : L // (b 0).1 ≤ z ∧ z < x0} :=
                { toFun := fun ⟨z, ⟨_, hzx0⟩, hbz⟩ => ⟨z, hbz, hzx0⟩
                  invFun := fun ⟨z, hbz, hzx0⟩ =>
                    ⟨z, ⟨hconv (b 0).1 (b 0).2.1 x0 hx0 z hbz (le_of_lt hzx0), hzx0⟩, hbz⟩
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
              rw [typeOf_orderIso (fun z => col z.1) (fun z => col z.1) e (fun _ => rfl) k]
              exact hcls (b 0).1 (b 0).2.1 x0 hx0 (b 0).1 x0
                (by rw [min_eq_left (le_of_lt (b 0).2.2)]) (le_of_lt (b 0).2.2)
                (by rw [max_eq_right (le_of_lt (b 0).2.2)])
        · exact hEmpty _ (fun z hz => hne ⟨z, hz⟩)
      · -- Upper part: `{z // z ∈ C ∧ x0 ≤ z}`
        let C_ge : Set L := {z | z ∈ C ∧ x0 ≤ z}
        by_cases hmax : ∃ m ∈ C_ge, ∀ z ∈ C_ge, z ≤ m
        · obtain ⟨m, ⟨hmC, hx0m⟩, hle_m⟩ := hmax
          rw [hSplit (fun z => z ∈ C ∧ x0 ≤ z) m]
          apply regOTypes_sum
          · let e : {z : L // (z ∈ C ∧ x0 ≤ z) ∧ z < m} ≃o {z : L // x0 ≤ z ∧ z < m} :=
              { toFun := fun ⟨z, ⟨_, hx0z⟩, hzm⟩ => ⟨z, hx0z, hzm⟩
                invFun := fun ⟨z, hx0z, hzm⟩ =>
                  ⟨z, ⟨hconv x0 hx0 m hmC z hx0z (le_of_lt hzm), hx0z⟩, hzm⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
            rw [typeOf_orderIso (fun z => col z.1) (fun z => col z.1) e (fun _ => rfl) k]
            exact hcls x0 hx0 m hmC x0 m (by rw [min_eq_left hx0m]) hx0m (by rw [max_eq_right hx0m])
          · let e : {z : L // (z ∈ C ∧ x0 ≤ z) ∧ m ≤ z} ≃o {z : L // z = m} :=
              { toFun := fun ⟨z, hz, hmz⟩ => ⟨z, le_antisymm (hle_m z hz) hmz⟩
                invFun := fun ⟨z, hzm⟩ => ⟨z, hzm ▸ ⟨hmC, hx0m⟩, hzm ▸ le_refl m⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
            rw [typeOf_orderIso (fun z => col z.1) (fun z => col z.1) e (fun _ => rfl) k]
            exact hSing m
        · -- No maximum: countable cofinal sequence + Ramsey + `typeOf_omega_sigma`
          push Not at hmax
          have hstep : ∀ y ∈ C_ge, ∃ z ∈ C_ge, y < z := fun y hy => hmax y hy
          haveI : Nonempty {z : L // z ∈ C_ge} := ⟨⟨x0, hx0, le_refl x0⟩⟩
          obtain ⟨enum, henum⟩ := exists_surjective_nat {z : L // z ∈ C_ge}
          let seq : ℕ → {z : L // z ∈ C_ge} :=
            Nat.rec ⟨x0, hx0, le_refl x0⟩ fun n prev =>
              let target := max prev.1 (enum n).1
              have ht : target ∈ C_ge := by
                dsimp only [target]
                rcases le_total prev.1 (enum n).1 with h | h
                · rw [max_eq_right h]; exact (enum n).2
                · rw [max_eq_left h]; exact prev.2
              let w := Classical.choose (hstep target ht)
              ⟨w, (Classical.choose_spec (hstep target ht)).1⟩
          have hseq_lt : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n => by
            have hspec := (Classical.choose_spec (hstep (max (seq n).1 (enum n).1) (by
              rcases le_total (seq n).1 (enum n).1 with h | h
              · rw [max_eq_right h]; exact (enum n).2
              · rw [max_eq_left h]; exact (seq n).2))).2
            exact lt_of_le_of_lt (le_max_left _ _) hspec
          have hseq_cof : ∀ z ∈ C_ge, ∃ n, z < (seq n).1 := fun z hz => by
            obtain ⟨n, hn⟩ := henum ⟨z, hz⟩
            refine ⟨n + 1, ?_⟩
            have hspec := (Classical.choose_spec (hstep (max (seq n).1 (enum n).1) (by
              rcases le_total (seq n).1 (enum n).1 with h | h
              · rw [max_eq_right h]; exact (enum n).2
              · rw [max_eq_left h]; exact (seq n).2))).2
            have hval : z = (enum n).1 := (congrArg Subtype.val hn).symm
            exact lt_of_le_of_lt (le_trans (le_of_eq hval) (le_max_right _ _)) hspec
          have hseq_sm : StrictMono (fun n => (seq n).1) := strictMono_nat_of_lt_succ hseq_lt
          have hall_ne : 0 < (allOTypes c k).length := by
            have := mem_allOTypes k (OType.empty (c := c) k) (OType.isCanon_empty k)
            exact List.length_pos_of_mem this
          let idxOf (t : OType c k) : Fin (allOTypes c k).length :=
            if h : t ∈ allOTypes c k then
              ⟨(allOTypes c k).idxOf t, List.idxOf_lt_length_iff.2 h⟩
            else ⟨0, hall_ne⟩
          have hidx_get : ∀ t, t.IsCanon → (allOTypes c k)[(idxOf t).val] = t := fun t ht => by
            have hm : t ∈ allOTypes c k := mem_allOTypes k t ht
            simp only [idxOf, dite_eq_left hm, List.getElem_idxOf]
          obtain ⟨r, g, hg_sm, hg_col⟩ := ramsey_omega (fun i j => idxOf (IcoType (seq i).1 (seq j).1))
          let b : ℕ → {z : L // z ∈ C_ge} := fun n => seq (g n)
          have hb_sm : StrictMono (fun n => (b n).1) := hseq_sm.comp hg_sm
          have hb_cof : ∀ z ∈ C_ge, ∃ n, z < (b n).1 := fun z hz => by
            obtain ⟨m, hm⟩ := hseq_cof z hz
            exact ⟨m, lt_of_lt_of_le hm (hseq_sm.monotone (hg_sm.id_le m))⟩
          let t0 : OType c k := (allOTypes c k)[r.val]
          have ht0_eq : ∀ n, IcoType (b n).1 (b (n + 1)).1 = t0 := fun n => by
            have hc : idxOf (IcoType (b n).1 (b (n + 1)).1) = r :=
              hg_col n (n + 1) (Nat.lt_succ_self n)
            have hcan : (IcoType (b n).1 (b (n + 1)).1).IsCanon := typeOf_isCanon k _ _
            rw [← hidx_get _ hcan]
            exact congrArg (fun i : Fin (allOTypes c k).length => (allOTypes c k)[i.val]) hc
          have ht0_mem : t0 ∈ R := by
            rw [← ht0_eq 0]
            have hlt : (b 0).1 < (b 1).1 := hb_sm (Nat.lt_succ_self 0)
            exact hcls (b 0).1 (b 0).2.1 (b 1).1 (b 1).2.1 (b 0).1 (b 1).1
              (by rw [min_eq_left (le_of_lt hlt)]) (le_of_lt hlt)
              (by rw [max_eq_right (le_of_lt hlt)])
          rw [hSplit (fun z => z ∈ C ∧ x0 ≤ z) (b 0).1]
          apply regOTypes_sum
          · let e : {z : L // (z ∈ C ∧ x0 ≤ z) ∧ z < (b 0).1} ≃o
                    {z : L // x0 ≤ z ∧ z < (b 0).1} :=
              { toFun := fun ⟨z, ⟨_, hx0z⟩, hzb⟩ => ⟨z, hx0z, hzb⟩
                invFun := fun ⟨z, hx0z, hzb⟩ =>
                  ⟨z, ⟨hconv x0 hx0 (b 0).1 (b 0).2.1 z hx0z (le_of_lt hzb), hx0z⟩, hzb⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
            rw [typeOf_orderIso (fun z => col z.1) (fun z => col z.1) e (fun _ => rfl) k]
            exact hcls x0 hx0 (b 0).1 (b 0).2.1 x0 (b 0).1
              (by rw [min_eq_left (b 0).2.2]) (b 0).2.2 (by rw [max_eq_right (b 0).2.2])
          · let seg (n : ℕ) := {z : L // (b n).1 ≤ z ∧ z < (b (n + 1)).1}
            let f : Lex (Σ n : ℕ, seg n) → {z : L // (z ∈ C ∧ x0 ≤ z) ∧ (b 0).1 ≤ z} := fun p =>
              let n := (ofLex p).1
              let z := (ofLex p).2
              ⟨z.1, ⟨⟨hconv (b n).1 (b n).2.1 (b (n + 1)).1 (b (n + 1)).2.1 z.1 z.2.1 (le_of_lt z.2.2),
                      le_trans (b n).2.2 z.2.1⟩,
                     le_trans (hb_sm.monotone (Nat.zero_le n)) z.2.1⟩⟩
            have hf_sm : StrictMono f := by
              intro u v huv
              have huv' : Sigma.Lex (· < ·) (fun n => (· < · : seg n → seg n → Prop))
                  (ofLex u) (ofLex v) := huv
              cases huv' with
              | @left n1 n2 a1 a2 hlt =>
                exact Subtype.mk_lt_mk.2 (lt_of_lt_of_le a1.2.2
                  (le_trans (hb_sm.monotone (Nat.succ_le_of_lt hlt)) a2.2.1))
              | @right _ _ _ hlt => exact hlt
            have hf_surj : Function.Surjective f := fun ⟨z, ⟨hzC, hx0z⟩, hb0z⟩ => by
              have hex : ∃ n, z < (b n).1 := hb_cof z ⟨hzC, hx0z⟩
              let n0 := Nat.find hex
              have hn0 : z < (b n0).1 := Nat.find_spec hex
              have hn0_pos : 0 < n0 := by
                by_contra h0; push Not at h0
                have : n0 = 0 := by omega
                rw [this] at hn0; exact not_lt_of_ge hb0z hn0
              have hprev : (b (n0 - 1)).1 ≤ z := not_lt.1 (Nat.find_min hex (by omega : n0 - 1 < n0))
              have hsub : n0 - 1 + 1 = n0 := by omega
              refine ⟨toLex ⟨n0 - 1, ⟨z, hprev, hsub.symm ▸ hn0⟩⟩, rfl⟩
            let e := hf_sm.orderIsoOfSurjective f hf_surj
            rw [← typeOf_orderIso (fun p => col (ofLex p).2.1) (fun z => col z.1) e (fun _ => rfl) k,
                typeOf_omega_sigma k seg (fun n z => col z.1) t0 ht0_eq]
            exact regOTypes_omega ht0_mem
    · exact hEmpty _ (fun z hz => hCne ⟨z, hz⟩)
  -- Now form the quotient linear order `Q := L / condRel`
  let s : Setoid L := ⟨condRel, ⟨hcond_refl, hcond_symm, hcond_trans⟩⟩
  let Q := Quotient s
  -- Define `<` on `Q`: `⟦x⟧ < ⟦y⟧ ↔ x < y ∧ ¬ condRel x y`
  have hlt_wd_mp : ∀ x1 y1 x2 y2 : L, condRel x1 x2 → condRel y1 y2 →
      x1 < y1 ∧ ¬ condRel x1 y1 → x2 < y2 ∧ ¬ condRel x2 y2 := by
    intro x1 y1 x2 y2 hx hy ⟨hlt, hnc⟩
    refine ⟨?_, fun h => hnc (hcond_trans hx (hcond_trans h (hcond_symm hy)))⟩
    by_contra hge; push Not at hge
    -- `x1 < y1` and `y2 ≤ x2`, while `x1 ~ x2` and `y1 ~ y2`.
    rcases le_total x1 x2 with hx12 | hx21
    · rcases le_total y1 x2 with hy1x2 | hx2y1
      · exact hnc (hcond_convex (le_of_lt hlt) hy1x2 hx)
      · exact hnc (hcond_trans hx (hcond_between (by rw [min_eq_right (le_trans hge hx2y1)]; exact hge)
          hx2y1 (by rw [max_eq_left (le_trans hge hx2y1)]) hy))
    · rcases le_total y2 x1 with hy2x1 | hx1y2
      · exact hnc (hcond_between (by rw [min_eq_right (le_trans hy2x1 (le_of_lt hlt))]; exact hy2x1)
          (le_of_lt hlt) (by rw [max_eq_left (le_trans hy2x1 (le_of_lt hlt))]) hy)
      · have heq : x1 = y2 := le_antisymm hx1y2 (le_trans hge hx21)
        exact hnc (heq ▸ hcond_symm hy)
  have hlt_wd : ∀ x1 y1 x2 y2 : L, condRel x1 x2 → condRel y1 y2 →
      (x1 < y1 ∧ ¬ condRel x1 y1) = (x2 < y2 ∧ ¬ condRel x2 y2) := fun x1 y1 x2 y2 hx hy =>
    propext ⟨hlt_wd_mp x1 y1 x2 y2 hx hy, hlt_wd_mp x2 y2 x1 y1 (hcond_symm hx) (hcond_symm hy)⟩
  let qLt : Q → Q → Prop := Quotient.lift₂ (fun x y => x < y ∧ ¬ condRel x y) hlt_wd
  let qLe : Q → Q → Prop := fun a b => a = b ∨ qLt a b
  have hqLt_irrefl : ∀ a : Q, ¬ qLt a a := fun a =>
    Quotient.inductionOn a fun x ⟨h, _⟩ => lt_irrefl x h
  have hqLt_trans : ∀ {a b d : Q}, qLt a b → qLt b d → qLt a d := fun {a b d} =>
    Quotient.inductionOn₃ a b d fun x y z ⟨hxy, hnc1⟩ ⟨hyz, hnc2⟩ =>
      ⟨lt_trans hxy hyz, fun hxz => hnc1 (hcond_convex (le_of_lt hxy) (le_of_lt hyz) hxz)⟩
  have hqLt_trich : ∀ a b : Q, qLt a b ∨ a = b ∨ qLt b a := fun a b =>
    Quotient.inductionOn₂ a b fun x y => by
      by_cases h : condRel x y
      · exact Or.inr (Or.inl (Quotient.sound h))
      · rcases lt_trichotomy x y with h1 | rfl | h1
        · exact Or.inl ⟨h1, h⟩
        · exact absurd (hcond_refl x) h
        · exact Or.inr (Or.inr ⟨h1, fun h' => h (hcond_symm h')⟩)
  letI : LinearOrder Q :=
    { le := qLe
      lt := qLt
      le_refl := fun _ => Or.inl rfl
      le_trans := fun _ _ _ h1 h2 => by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (hqLt_trans h1 h2)
      le_antisymm := fun a b h1 h2 => by
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · exact absurd (hqLt_trans h1 h2) (hqLt_irrefl a)
      le_total := fun a b => by
        rcases hqLt_trich a b with h | rfl | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h; refine ⟨Or.inr h, fun h2 => ?_⟩
          rcases h2 with rfl | h2
          · exact hqLt_irrefl b h
          · exact hqLt_irrefl a (hqLt_trans h h2)
        · rintro ⟨rfl | h, h2⟩
          · exact absurd (Or.inl rfl) h2
          · exact h
      toDecidableLE := Classical.decRel _ }
  -- Helper: each `q : Q` is a convex class, so any convex subset of `{z | ⟦z⟧ = q}` has type in `R`
  have hClass_conv : ∀ (q : Q) (P : L → Prop),
      (∀ x y z, P x → P y → x ≤ z → z ≤ y → P z) →
      (∀ x, P x → Quotient.mk s x = q) →
      typeOf {z : L // P z} (fun z => col z.1) k ∈ R := fun q P hPc hPq =>
    hConvex_mem {z | P z} (fun x hx y hy z hxz hzy => hPc x y z hx hy hxz hzy)
      (fun x hx y hy => Quotient.exact ((hPq x hx).trans (hPq y hy).symm))
  -- Step 4: `Q` is dense!
  have hQ_dense : ∀ q1 q2 : Q, q1 < q2 → ∃ q3 : Q, q1 < q3 ∧ q3 < q2 := by
    intro q1 q2 hq12
    by_contra hno; push Not at hno
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q1
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q2
    have hxy : x < y := hq12.1
    have hcond : condRel x y := by
      intro a b ha hab hb
      rw [min_eq_left (le_of_lt hxy)] at ha
      rw [max_eq_right (le_of_lt hxy)] at hb
      -- Every `z ∈ [a, b)` has `⟦z⟧ = ⟦x⟧` or `⟦z⟧ = ⟦y⟧`
      have hmem : ∀ z, a ≤ z → z < b → Quotient.mk s z = Quotient.mk s x ∨ Quotient.mk s z = Quotient.mk s y := by
        intro z haz hzb
        have hxz : x ≤ z := le_trans ha haz
        have hzy : z ≤ y := le_trans (le_of_lt hzb) hb
        have hle1 : Quotient.mk s x ≤ Quotient.mk s z := by
          rcases eq_or_lt_of_le hxz with rfl | hlt
          · exact le_refl _
          · by_cases h : condRel x z
            · exact le_of_eq (Quotient.sound h)
            · exact le_of_lt ⟨hlt, h⟩
        have hle2 : Quotient.mk s z ≤ Quotient.mk s y := by
          rcases eq_or_lt_of_le hzy with rfl | hlt
          · exact le_refl _
          · by_cases h : condRel z y
            · exact le_of_eq (Quotient.sound h)
            · exact le_of_lt ⟨hlt, h⟩
        rcases eq_or_lt_of_le hle1 with h1 | h1
        · exact Or.inl h1.symm
        · rcases eq_or_lt_of_le hle2 with h2 | h2
          · exact Or.inr h2
          · exact absurd h2 (not_lt_of_ge (hno (Quotient.mk s z) h1))
      -- Split `[a, b)` into `[a, b) ∩ ⟦x⟧` and `[a, b) ∩ ⟦y⟧`
      let f : Lex ({z : L // (a ≤ z ∧ z < b) ∧ Quotient.mk s z = Quotient.mk s x} ⊕
                   {z : L // (a ≤ z ∧ z < b) ∧ Quotient.mk s z = Quotient.mk s y}) →
              {z : L // a ≤ z ∧ z < b} := fun u =>
        match ofLex u with
        | .inl v => ⟨v.1, v.2.1⟩
        | .inr v => ⟨v.1, v.2.1⟩
      have hf_sm : StrictMono f := by
        intro u v huv
        cases hu : ofLex u with
        | inl a1 =>
          cases hv : ofLex v with
          | inl a2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inl_lt_inl_iff] at huv
            simpa [f, hu, hv] using huv
          | inr b2 =>
            simp only [f, hu, hv]
            have hltQ : Quotient.mk s a1.1 < Quotient.mk s b2.1 := by
              rw [a1.2.2, b2.2.2]; exact hq12
            exact hltQ.1
        | inr b1 =>
          cases hv : ofLex v with
          | inl a2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv] at huv
            exact absurd huv (not_lt.2 (le_of_lt (Sum.Lex.sep a2 b1)))
          | inr b2 =>
            rw [← toLex_ofLex u, ← toLex_ofLex v, hu, hv, Sum.Lex.inr_lt_inr_iff] at huv
            simpa [f, hu, hv] using huv
      have hf_surj : Function.Surjective f := fun ⟨z, haz, hzb⟩ => by
        rcases hmem z haz hzb with h | h
        · exact ⟨toLex (Sum.inl ⟨z, ⟨haz, hzb⟩, h⟩), by simp [f]⟩
        · exact ⟨toLex (Sum.inr ⟨z, ⟨haz, hzb⟩, h⟩), by simp [f]⟩
      let e := hf_sm.orderIsoOfSurjective f hf_surj
      have hcol : ∀ u, col (e u).1 =
          (Sum.elim (fun v : {z : L // (a ≤ z ∧ z < b) ∧ Quotient.mk s z = Quotient.mk s x} => col v.1)
                    (fun v : {z : L // (a ≤ z ∧ z < b) ∧ Quotient.mk s z = Quotient.mk s y} => col v.1) ∘ ofLex) u := by
        intro u
        have hu : u = toLex (ofLex u) := (toLex_ofLex u).symm
        cases h : ofLex u <;> (rw [h] at hu; subst hu; rfl)
      dsimp only [IcoType]
      rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum]
      apply regOTypes_sum
      · exact hClass_conv (Quotient.mk s x) _
          (fun u v w ⟨⟨hau, _⟩, hqu⟩ ⟨⟨_, hvb⟩, hqv⟩ huw hwv =>
            ⟨⟨le_trans hau huw, lt_of_le_of_lt hwv hvb⟩,
             (Quotient.sound (hcond_convex huw hwv (Quotient.exact (hqu.trans hqv.symm)))).symm.trans hqu⟩)
          (fun _ h => h.2)
      · exact hClass_conv (Quotient.mk s y) _
          (fun u v w ⟨⟨hau, _⟩, hqu⟩ ⟨⟨_, hvb⟩, hqv⟩ huw hwv =>
            ⟨⟨le_trans hau huw, lt_of_le_of_lt hwv hvb⟩,
             (Quotient.sound (hcond_convex huw hwv (Quotient.exact (hqu.trans hqv.symm)))).symm.trans hqu⟩)
          (fun _ h => h.2)
    exact hq12.2 hcond
  -- Step 5: `Q` has at most one element!
  have hQ_sub : Subsingleton Q := by
    refine ⟨fun q0 q1 => ?_⟩
    by_contra hne
    wlog h01 : q0 < q1 generalizing q0 q1
    · exact (this q1 q0 (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 h01) (Ne.symm hne)))
    -- Type of each class `q : Q`
    let clsType (q : Q) : OType c k :=
      typeOf {z : L // Quotient.mk s z = q} (fun z => col z.1) k
    have hclsType_mem : ∀ q : Q, clsType q ∈ R := fun q =>
      hClass_conv q _ (fun u v w hqu hqv huw hwv =>
        (Quotient.sound (hcond_convex huw hwv (Quotient.exact (hqu.trans hqv.symm)))).symm.trans hqu)
        (fun _ h => h)
    -- For any `u < v` in `Q`, list of types appearing in `(u, v)`
    let typesIn (u v : Q) : List (OType c k) :=
      R.filter (fun t => decide (∃ q : Q, u < q ∧ q < v ∧ clsType q = t))
    have htypesIn_mem : ∀ u v t, t ∈ typesIn u v ↔ ∃ q : Q, u < q ∧ q < v ∧ clsType q = t := fun u v t => by
      simp only [typesIn, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨let ⟨q, _, _, hq⟩ := h; hq ▸ hclsType_mem q, h⟩⟩
    have hex_min : ∃ n, ∃ u v : Q, q0 ≤ u ∧ u < v ∧ v ≤ q1 ∧ (typesIn u v).length = n :=
      ⟨(typesIn q0 q1).length, q0, q1, le_refl _, h01, le_refl _, rfl⟩
    let nmin := Nat.find hex_min
    obtain ⟨u, v, hq0u, huv, hvq1, hlen_min⟩ := Nat.find_spec hex_min
    -- By minimality, every subinterval `(r, s) ⊆ (u, v)` has the EXACT same `typesIn`!
    have hhom : ∀ r s : Q, u ≤ r → r < s → s ≤ v →
        ∀ t ∈ typesIn u v, ∃ q : Q, r < q ∧ q < s ∧ clsType q = t := by
      intro r s hur hrs hsv t ht
      have hsub : ∀ x ∈ typesIn r s, x ∈ typesIn u v := fun x hx => by
        obtain ⟨q, hrq, hqs, hqt⟩ := (htypesIn_mem r s x).1 hx
        exact (htypesIn_mem u v x).2 ⟨q, lt_of_le_of_lt hur hrq, lt_of_lt_of_le hqs hsv, hqt⟩
      have hge : (typesIn u v).length ≤ (typesIn r s).length := by
        rw [hlen_min]
        exact Nat.find_min' hex_min ⟨r, s, le_trans hq0u hur, hrs, le_trans hsv hvq1, rfl⟩
      have hnodupR : R.Nodup :=
        (regOTypes_pairwise c k).imp (fun h heq => by
          subst heq; exact Bool.noConfusion (h.symm.trans ((OType.lt_props k).1 _ _ h)))
      have hmem := nodup_subset_eq_of_length_le (hnodupR.filter _) (hnodupR.filter _) hsub hge t ht
      exact (htypesIn_mem r s t).1 hmem
    -- Pick `u < qa < qb < v` by density of `Q`
    obtain ⟨qa, hua, hav⟩ := hQ_dense u v huv
    obtain ⟨qb, hab, hbv⟩ := hQ_dense qa v hav
    obtain ⟨x, hx⟩ := Quotient.exists_rep qa
    obtain ⟨y, hy⟩ := Quotient.exists_rep qb
    have hxy : x < y := (hx.symm ▸ hy.symm ▸ hab).1
    -- Show `condRel x y`, contradicting `qa < qb`!
    have hcond : condRel x y := by
      intro a b ha1 hab_le hb1
      rw [min_eq_left (le_of_lt hxy)] at ha1
      rw [max_eq_right (le_of_lt hxy)] at hb1
      by_cases hcab : condRel a b
      · exact hcab a b (by rw [min_eq_left hab_le]) hab_le (by rw [max_eq_right hab_le])
      · have hab_lt : a < b := lt_of_le_of_ne hab_le (fun h => hcab (h ▸ hcond_refl a))
        let q1' := Quotient.mk s a
        let q2' := Quotient.mk s b
        have hq12' : q1' < q2' := ⟨hab_lt, hcab⟩
        have hqa1 : qa ≤ q1' := by
          rw [← hx]
          rcases eq_or_lt_of_le ha1 with rfl | hlt
          · exact le_refl _
          · by_cases h : condRel x a
            · exact le_of_eq (Quotient.sound h)
            · exact le_of_lt ⟨hlt, h⟩
        have h2qb : q2' ≤ qb := by
          rw [← hy]
          rcases eq_or_lt_of_le hb1 with rfl | hlt
          · exact le_refl _
          · by_cases h : condRel b y
            · exact le_of_eq (Quotient.sound h)
            · exact le_of_lt ⟨hlt, h⟩
        have huq1 : u < q1' := lt_of_lt_of_le hua hqa1
        have hq2v : q2' < v := lt_of_le_of_lt h2qb hbv
        -- Split `[a, b)` into 3 pieces: `([a, b) ∩ q1') + (⋃_{q1' < q < q2'} q) + ([a, b) ∩ q2')`
        let P1 (z : L) := (a ≤ z ∧ z < b) ∧ Quotient.mk s z = q1'
        let P2 (z : L) := q1' < Quotient.mk s z ∧ Quotient.mk s z < q2'
        let P3 (z : L) := (a ≤ z ∧ z < b) ∧ Quotient.mk s z = q2'
        let f : Lex (Lex ({z : L // P1 z} ⊕ {z : L // P2 z}) ⊕ {z : L // P3 z}) →
                {z : L // a ≤ z ∧ z < b} := fun w =>
          match ofLex w with
          | .inl w1 =>
            match ofLex w1 with
            | .inl z => ⟨z.1, z.2.1⟩
            | .inr z => ⟨z.1, le_of_lt z.2.1.1, z.2.2.1⟩
          | .inr z => ⟨z.1, z.2.1⟩
        have hf_sm : StrictMono f := by
          intro w1 w2 hw
          cases h1 : ofLex w1 with
          | inl u1 =>
            cases h2 : ofLex w2 with
            | inl u2 =>
              rw [← toLex_ofLex w1, ← toLex_ofLex w2, h1, h2, Sum.Lex.inl_lt_inl_iff] at hw
              simp only [f, h1, h2]
              cases hu1 : ofLex u1 with
              | inl z1 =>
                cases hu2 : ofLex u2 with
                | inl z2 =>
                  rw [← toLex_ofLex u1, ← toLex_ofLex u2, hu1, hu2, Sum.Lex.inl_lt_inl_iff] at hw
                  simpa [hu1, hu2] using hw
                | inr z2 =>
                  simp only [hu1, hu2]
                  exact (z1.2.2.symm ▸ z2.2.1).1
              | inr z1 =>
                cases hu2 : ofLex u2 with
                | inl z2 =>
                  rw [← toLex_ofLex u1, ← toLex_ofLex u2, hu1, hu2] at hw
                  exact absurd hw (not_lt.2 (le_of_lt (Sum.Lex.sep z2 z1)))
                | inr z2 =>
                  rw [← toLex_ofLex u1, ← toLex_ofLex u2, hu1, hu2, Sum.Lex.inr_lt_inr_iff] at hw
                  simpa [hu1, hu2] using hw
            | inr z2 =>
              simp only [f, h1, h2]
              cases hu1 : ofLex u1 with
              | inl z1 =>
                simp only [hu1]; exact (z1.2.2.symm ▸ z2.2.2.symm ▸ hq12').1
              | inr z1 =>
                simp only [hu1]; exact (z2.2.2.symm ▸ z1.2.2).1
          | inr z1 =>
            cases h2 : ofLex w2 with
            | inl u2 =>
              rw [← toLex_ofLex w1, ← toLex_ofLex w2, h1, h2] at hw
              exact absurd hw (not_lt.2 (le_of_lt (Sum.Lex.sep u2 z1)))
            | inr z2 =>
              rw [← toLex_ofLex w1, ← toLex_ofLex w2, h1, h2, Sum.Lex.inr_lt_inr_iff] at hw
              simpa [f, h1, h2] using hw
        have hf_surj : Function.Surjective f := fun ⟨z, haz, hzb⟩ => by
          have hle1 : q1' ≤ Quotient.mk s z := by
            rcases eq_or_lt_of_le haz with rfl | hlt
            · exact le_refl _
            · by_cases h : condRel a z
              · exact le_of_eq (Quotient.sound h)
              · exact le_of_lt ⟨hlt, h⟩
          have hle2 : Quotient.mk s z ≤ q2' := by
            by_cases h : condRel z b
            · exact le_of_eq (Quotient.sound h)
            · exact le_of_lt ⟨hzb, h⟩
          rcases eq_or_lt_of_le hle1 with h1 | h1
          · exact ⟨toLex (Sum.inl (toLex (Sum.inl ⟨z, ⟨haz, hzb⟩, h1.symm⟩))), by simp [f]⟩
          · rcases eq_or_lt_of_le hle2 with h2 | h2
            · exact ⟨toLex (Sum.inr ⟨z, ⟨haz, hzb⟩, h2⟩), by simp [f]⟩
            · exact ⟨toLex (Sum.inl (toLex (Sum.inr ⟨z, h1, h2⟩))), by simp [f]⟩
        let e := hf_sm.orderIsoOfSurjective f hf_surj
        have hcol : ∀ w, col (e w).1 =
            (Sum.elim (Sum.elim (fun z : {z : L // P1 z} => col z.1)
                                (fun z : {z : L // P2 z} => col z.1) ∘ ofLex)
                      (fun z : {z : L // P3 z} => col z.1) ∘ ofLex) w := by
          intro w
          have hw : w = toLex (ofLex w) := (toLex_ofLex w).symm
          cases h1 : ofLex w with
          | inl w1 =>
            rw [h1] at hw; subst hw
            have hw1 : w1 = toLex (ofLex w1) := (toLex_ofLex w1).symm
            cases h2 : ofLex w1 <;> (rw [h2] at hw1; subst hw1; rfl)
          | inr z => rw [h1] at hw; subst hw; rfl
        dsimp only [IcoType]
        rw [← typeOf_orderIso _ _ e hcol k, typeOf_sum, typeOf_sum]
        apply regOTypes_sum
        · apply regOTypes_sum
          · exact hClass_conv q1' P1
              (fun a1 b1 w ⟨⟨ha, _⟩, h1⟩ ⟨⟨_, hb⟩, h2⟩ haw hwb =>
                ⟨⟨le_trans ha haw, lt_of_le_of_lt hwb hb⟩,
                 (Quotient.sound (hcond_convex haw hwb (Quotient.exact (h1.trans h2.symm)))).symm.trans h1⟩)
              (fun _ h => h.2)
          · -- Middle piece `{z // q1' < ⟦z⟧ ∧ ⟦z⟧ < q2'}` has type `OType.shuffle (typesIn u v) ∈ R`!
            let Qmid := {q : Q // q1' < q ∧ q < q2'}
            let F (q : Qmid) := {z : L // Quotient.mk s z = q.1}
            let eMid : Lex (Σ q : Qmid, F q) ≃o {z : L // P2 z} :=
              let g : Lex (Σ q : Qmid, F q) → {z : L // P2 z} := fun p =>
                ⟨(ofLex p).2.1, by change q1' < Quotient.mk s (ofLex p).2.1 ∧ Quotient.mk s (ofLex p).2.1 < q2'
                                   rw [(ofLex p).2.2]; exact (ofLex p).1.2⟩
              have hg_sm : StrictMono g := by
                intro p1 p2 hp
                have hp' : Sigma.Lex (· < ·) (fun q => (· < · : F q → F q → Prop))
                    (ofLex p1) (ofLex p2) := hp
                cases hp' with
                | @left q1 q2 z1 z2 hlt =>
                  have hq : Quotient.mk s z1.1 < Quotient.mk s z2.1 := by
                    rw [z1.2, z2.2]; exact hlt
                  exact Subtype.mk_lt_mk.2 hq.1
                | @right _ _ _ hlt => exact hlt
              have hg_surj : Function.Surjective g := fun ⟨z, hz⟩ =>
                ⟨toLex ⟨⟨Quotient.mk s z, hz⟩, ⟨z, rfl⟩⟩, rfl⟩
              hg_sm.orderIsoOfSurjective g hg_surj
            rw [← typeOf_orderIso (fun p => col (ofLex p).2.1) (fun z => col z.1) eMid (fun _ => rfl) k]
            have hS_can : ∀ t ∈ typesIn u v, t.IsCanon := fun t ht =>
              regOTypes_isCanon c k t (by
                obtain ⟨q, _, _, rfl⟩ := (htypesIn_mem u v t).1 ht
                exact hclsType_mem q)
            have hS_ne : typesIn u v ≠ [] := by
              obtain ⟨qm, h1m, h2m⟩ := hQ_dense u v huv
              intro hnil
              have hm : clsType qm ∈ typesIn u v := (htypesIn_mem u v _).2 ⟨qm, h1m, h2m, rfl⟩
              rw [hnil] at hm; exact List.not_mem_nil hm
            rw [typeOf_dense_sum (Q := Qmid) (L := F) (fun q z => col z.1) k (typesIn u v) hS_can]
            · exact regOTypes_shuffle hS_ne (fun t ht => by
                obtain ⟨q, _, _, rfl⟩ := (htypesIn_mem u v t).1 ht; exact hclsType_mem q)
            · intro q
              exact (htypesIn_mem u v _).2 ⟨q.1, lt_trans huq1 q.2.1, lt_trans q.2.2 hq2v, rfl⟩
            · intro t ht a1 b1 hab1
              obtain ⟨q, haq, hqb, hqt⟩ := hhom a1.1 b1.1
                (le_of_lt (lt_trans huq1 a1.2.1)) hab1 (le_of_lt (lt_trans b1.2.2 hq2v)) t ht
              exact ⟨⟨q, lt_trans a1.2.1 haq, lt_trans hqb b1.2.2⟩, haq, hqb, hqt⟩
            · intro t ht a1
              obtain ⟨q, h1q, hqa, hqt⟩ := hhom q1' a1.1 (le_of_lt huq1) a1.2.1
                (le_of_lt (lt_trans a1.2.2 hq2v)) t ht
              exact ⟨⟨q, h1q, lt_trans hqa a1.2.2⟩, hqa, hqt⟩
            · intro t ht a1
              obtain ⟨q, haq, hq2, hqt⟩ := hhom a1.1 q2'
                (le_of_lt (lt_trans huq1 a1.2.1)) a1.2.2 (le_of_lt hq2v) t ht
              exact ⟨⟨q, lt_trans a1.2.1 haq, hq2⟩, haq, hqt⟩
            · intro t ht
              obtain ⟨q, h1q, hq2, hqt⟩ := hhom q1' q2' (le_of_lt huq1) hq12' (le_of_lt hq2v) t ht
              exact ⟨⟨q, h1q, hq2⟩, hqt⟩
        · exact hClass_conv q2' P3
            (fun a1 b1 w ⟨⟨ha, _⟩, h1⟩ ⟨⟨_, hb⟩, h2⟩ haw hwb =>
              ⟨⟨le_trans ha haw, lt_of_le_of_lt hwb hb⟩,
               (Quotient.sound (hcond_convex haw hwb (Quotient.exact (h1.trans h2.symm)))).symm.trans h1⟩)
            (fun _ h => h.2)
    have hEq : qa = qb := by rw [← hx, ← hy]; exact Quotient.sound hcond
    exact ne_of_lt hab hEq
  -- Step 6: Since `Subsingleton Q`, all of `L` is a single `condRel`-class!
  let eAll : L ≃o {z : L // z ∈ (Set.univ : Set L)} :=
    { toFun := fun z => ⟨z, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
  rw [typeOf_orderIso col (fun z => col z.1) eAll (fun _ => rfl) k]
  exact hConvex_mem Set.univ (fun _ _ _ _ _ _ _ => trivial)
    (fun x _ y _ => Quotient.exact (Subsingleton.elim (Quotient.mk s x) (Quotient.mk s y)))

/-- **Läuchli–Leonard Theorem (1966)**: every colored linear order (in any universe) has a regular
    `k`-type in `regOTypes c k`. -/
theorem regOTypes_complete {L : Type*} [LinearOrder L] {c : ℕ}
    (col : L → Fin c) (k : ℕ) :
    typeOf L col k ∈ regOTypes c k := by
  obtain ⟨S, hS_cnt, hS_eq⟩ := exists_countable_same_type col k
  haveI : Countable S := hS_cnt.to_subtype
  rw [← hS_eq]
  exact regOTypes_complete_countable (fun x : S => col x.1) k

/-! ### Computable Decision Procedure for Colored Linear Orders -/

/-- Computable validity checker for closed sentences over `c`-colored linear orders. -/
def coValid {c : ℕ} (φ : COForm c 0) : Bool :=
  (regOTypes c φ.qrank).all (evalSentence φ.qrank φ)

/-- Computable satisfiability checker for closed sentences over `c`-colored linear orders. -/
def coSatisfiable {c : ℕ} (φ : COForm c 0) : Bool :=
  (regOTypes c φ.qrank).any (evalSentence φ.qrank φ)

theorem coValid_iff {c : ℕ} (φ : COForm c 0) :
    coValid φ = true ↔ ∀ (L : Type) [LinearOrder L] (col : L → Fin c), φ.Realize col Fin.elim0 := by
  simp only [coValid, List.all_eq_true]
  constructor
  · intro hall L _ col
    exact (evalSentence_iff col φ.qrank φ le_rfl).1 (hall _ (regOTypes_complete col φ.qrank))
  · intro hvalid t ht
    obtain ⟨L, _, col, rfl⟩ := regOTypes_sound c φ.qrank t ht
    exact (evalSentence_iff col φ.qrank φ le_rfl).2 (hvalid L col)

theorem coSatisfiable_iff {c : ℕ} (φ : COForm c 0) :
    coSatisfiable φ = true ↔
      ∃ (L : Type) (_ : LinearOrder L) (col : L → Fin c), φ.Realize col Fin.elim0 := by
  simp only [coSatisfiable, List.any_eq_true]
  constructor
  · rintro ⟨t, ht, hev⟩
    obtain ⟨L, _, col, rfl⟩ := regOTypes_sound c φ.qrank t ht
    exact ⟨L, inferInstance, col, (evalSentence_iff col φ.qrank φ le_rfl).1 hev⟩
  · rintro ⟨L, _, col, hreal⟩
    exact ⟨typeOf L col φ.qrank, regOTypes_complete col φ.qrank,
      (evalSentence_iff col φ.qrank φ le_rfl).2 hreal⟩

end FODecide.ColoredOrders
