/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.Tactics.Languages
public import EvenWrong.Tactics.SetDecisionProcedure
public import NotWrong.Tactics.Procedures.BoundedGroups

/-!
# Decision procedure for the first-order theory of abelian groups (Szmielew / Baur–Monk)

A computable, complete `SetDecisionProcedure` for the sentences of `addGroupLang` true in every
abelian group:
1. **Baur–Monk pp-quantifier elimination**: every formula of `addGroupLang` is reduced to a
   Boolean combination of divisibility atoms `d ∣ L(x)` and 1-variable pp-index conditions
   (using Smith Normal Form over `ℤ` for existential pp-elimination and B. H. Neumann's lemma +
   inclusion-exclusion for negated pp-formulas).
2. **Szmielew invariants**: every closed Boolean combination of pp-index conditions holds in all
   abelian groups iff it holds on finitely many finite-multiplicity profiles of the Szmielew
   building blocks `ZMod (p^k)`, `ℤ_{(p)}`, `ℤ(p^∞)`, and `ℚ`.
-/

@[expose] public section

namespace FODecide.AbelianGroups

open FirstOrder FirstOrder.Language FODecide.Theories FODecide.BoundedGroups

/-! ### Environments and `ℤ`-linear forms -/

/-- Prepend a value to an infinite environment. -/
def cons {A : Type*} (x : A) (ρ : ℕ → A) : ℕ → A
  | 0 => x
  | k + 1 => ρ k

/-- Convert a `Fin n → A` tuple to an infinite environment, most-recently-bound variable at 0. -/
def envOf {A : Type*} [Zero A] {n : ℕ} (xs : Fin n → A) : ℕ → A :=
  fun k => if h : k < n then xs ⟨n - 1 - k, by omega⟩ else 0

theorem envOf_snoc {A : Type*} [Zero A] {n : ℕ} (xs : Fin n → A) (x : A) :
    envOf (Fin.snoc (α := fun _ => A) xs x) = cons x (envOf xs) := by
  funext k
  cases k with
  | zero =>
    simp only [envOf, cons, Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_zero, Nat.add_sub_cancel]
    change Fin.snoc (α := fun _ => A) xs x (Fin.last n) = x
    exact Fin.snoc_last (α := fun _ => A) x xs
  | succ k =>
    simp only [envOf, cons]
    split_ifs with h1 h2 h2
    · have hlt : n - 1 - k < n := by omega
      have hcast : (⟨n - 1 - k, by omega⟩ : Fin (n + 1)) = (⟨n - 1 - k, hlt⟩ : Fin n).castSucc := rfl
      have heq : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
      simp only [heq, hcast, Fin.snoc_castSucc]
    · omega
    · omega
    · rfl

theorem envOf_zero {A : Type*} [Zero A] : envOf (default : Fin 0 → A) = fun _ => 0 := by
  funext k; simp [envOf]

/-- A `ℤ`-linear combination of variables `x_0, x_1, ...` (no constant term). -/
abbrev ZLin := List ℤ

namespace ZLin

/-- Evaluate a `ZLin` in an additive commutative group. -/
def eval {A : Type*} [AddCommGroup A] (ρ : ℕ → A) : ZLin → A
  | [] => 0
  | c :: cs => c • ρ 0 + eval (fun k => ρ (k + 1)) cs

theorem eval_nil {A : Type*} [AddCommGroup A] (ρ : ℕ → A) : eval ρ [] = 0 := rfl

theorem eval_cons {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (c : ℤ) (cs : ZLin) :
    eval ρ (c :: cs) = c • ρ 0 + eval (fun k => ρ (k + 1)) cs := rfl

/-- Variable `x_k`. -/
def var : ℕ → ZLin
  | 0 => [1]
  | k + 1 => 0 :: var k

theorem eval_var {A : Type*} [AddCommGroup A] (ρ : ℕ → A) :
    ∀ k, eval ρ (var k) = ρ k
  | 0 => by simp [var, eval]
  | k + 1 => by simp [var, eval, eval_var (fun j => ρ (j + 1)) k]

theorem eval_var_envOf {A : Type*} [AddCommGroup A] {n : ℕ} (xs : Fin n → A) (i : Fin n) :
    eval (envOf xs) (var (n - 1 - i.val)) = xs i := by
  have hi := i.isLt
  rw [eval_var, envOf, dif_pos (by omega)]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Pointwise addition of `ZLin`s. -/
def add : ZLin → ZLin → ZLin
  | [], b => b
  | a, [] => a
  | c :: cs, d :: ds => (c + d) :: add cs ds

theorem eval_add {A : Type*} [AddCommGroup A] (ρ : ℕ → A) :
    ∀ a b : ZLin, eval ρ (add a b) = eval ρ a + eval ρ b
  | [], b => by simp [add, eval]
  | c :: cs, [] => by simp [add, eval]
  | c :: cs, d :: ds => by
    simp only [add, eval, eval_add (fun k => ρ (k + 1)) cs ds, add_zsmul]
    abel

/-- Scalar multiplication of a `ZLin` by `z : ℤ`. -/
def smul (z : ℤ) : ZLin → ZLin
  | [] => []
  | c :: cs => (z * c) :: smul z cs

theorem eval_smul {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (z : ℤ) :
    ∀ a : ZLin, eval ρ (smul z a) = z • eval ρ a
  | [] => by simp [smul, eval]
  | c :: cs => by
    simp only [smul, eval, eval_smul (fun k => ρ (k + 1)) z cs, smul_add, mul_zsmul]

/-- Negation of a `ZLin`. -/
def neg (a : ZLin) : ZLin := smul (-1) a

theorem eval_neg {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (a : ZLin) :
    eval ρ (neg a) = -eval ρ a := by
  rw [neg, eval_smul, neg_one_zsmul]

/-- Subtraction of `ZLin`s. -/
def sub (a b : ZLin) : ZLin := add a (neg b)

theorem eval_sub {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (a b : ZLin) :
    eval ρ (sub a b) = eval ρ a - eval ρ b := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

/-- Coefficient of `x_0`. -/
def head : ZLin → ℤ
  | [] => 0
  | c :: _ => c

/-- Remaining linear form in `x_1, x_2, ...` (shifted down by 1). -/
def tail : ZLin → ZLin
  | [] => []
  | _ :: cs => cs

theorem eval_cons_eq {A : Type*} [AddCommGroup A] (x : A) (ρ : ℕ → A) (L : ZLin) :
    eval (cons x ρ) L = L.head • x + eval ρ L.tail := by
  cases L with
  | nil => simp [eval, head, tail]
  | cons c cs => rfl

theorem eval_zero_env {A : Type*} [AddCommGroup A] : ∀ L : ZLin, eval (fun _ => (0 : A)) L = 0
  | [] => rfl
  | c :: cs => by simp [eval, eval_zero_env cs]

end ZLin

/-! ### Divisibility atoms, pp-formulas, and 1-variable pp-subgroups -/

/-- A divisibility atom `(d, L)` meaning `∃ y, d • y = L(ρ)` (with `d = 0` meaning `L(ρ) = 0`). -/
abbrev DivAtom := ℕ × ZLin

/-- A positive primitive formula: a conjunction of divisibility atoms. -/
abbrev PP := List DivAtom

/-- Semantics of a divisibility atom in an abelian group. -/
def DivAtom.eval {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (a : DivAtom) : Prop :=
  ∃ y : A, a.1 • y = a.2.eval ρ

/-- Semantics of a pp-formula. -/
def PP.eval {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (φ : PP) : Prop :=
  ∀ a ∈ φ, a.eval ρ

/-- A 1-variable pp-subgroup specification: conjunction of `∃ y, d • y = c • x`. -/
abbrev SubPP := List (ℕ × ℤ)

/-- The 1-variable pp-subgroup defined by `S` in `A`. -/
def SubPP.toAddSubgroup (A : Type*) [AddCommGroup A] (S : SubPP) : AddSubgroup A where
  carrier := {x | ∀ p ∈ S, ∃ y : A, p.1 • y = p.2 • x}
  zero_mem' p _ := ⟨0, by simp⟩
  add_mem' {x₁ x₂} h₁ h₂ p hp := by
    obtain ⟨y₁, hy₁⟩ := h₁ p hp
    obtain ⟨y₂, hy₂⟩ := h₂ p hp
    exact ⟨y₁ + y₂, by rw [smul_add, hy₁, hy₂, smul_add]⟩
  neg_mem' {x} hx p hp := by
    obtain ⟨y, hy⟩ := hx p hp
    exact ⟨-y, by rw [smul_neg, hy, smul_neg]⟩

theorem SubPP.mem_toAddSubgroup {A : Type*} [AddCommGroup A] (S : SubPP) (x : A) :
    x ∈ S.toAddSubgroup A ↔ ∀ p ∈ S, ∃ y : A, p.1 • y = p.2 • x := Iff.rfl

theorem SubPP.toAddSubgroup_append (A : Type*) [AddCommGroup A] (S₁ S₂ : SubPP) :
    (S₁ ++ S₂).toAddSubgroup A = S₁.toAddSubgroup A ⊓ S₂.toAddSubgroup A := by
  ext x
  simp only [mem_toAddSubgroup, List.mem_append, AddSubgroup.mem_inf]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

/-- Homogeneous 1-variable subgroup associated to `φ : PP` in variable `x_0`. -/
def PP.hom (φ : PP) : SubPP :=
  φ.map fun a => (a.1, a.2.head)

theorem PP.eval_coset {A : Type*} [AddCommGroup A] (φ : PP) (ρ : ℕ → A) {x₀ : A}
    (hx₀ : φ.eval (cons x₀ ρ)) (x : A) :
    φ.eval (cons x ρ) ↔ x - x₀ ∈ φ.hom.toAddSubgroup A := by
  simp only [PP.eval, DivAtom.eval, SubPP.mem_toAddSubgroup, PP.hom, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hx a ha
    obtain ⟨y₀, hy₀⟩ := hx₀ a ha
    obtain ⟨y, hy⟩ := hx a ha
    refine ⟨y - y₀, ?_⟩
    rw [smul_sub, hy, hy₀, ZLin.eval_cons_eq, ZLin.eval_cons_eq, smul_sub]
    abel
  · intro h a ha
    obtain ⟨y₀, hy₀⟩ := hx₀ a ha
    obtain ⟨w, hw⟩ := h a ha
    refine ⟨y₀ + w, ?_⟩
    rw [smul_add, hy₀, hw, ZLin.eval_cons_eq, ZLin.eval_cons_eq, smul_sub]
    abel

/-! ### Existential elimination for `PP` via Smith Normal Form over `ℤ` -/

section SNF

/-- Evaluate a `ℤ`-linear combination of a list of group elements `v`. -/
def evalRow {A : Type*} [AddCommGroup A] : List ℤ → List A → A
  | [], _ => 0
  | _, [] => 0
  | c :: cs, x :: xs => c • x + evalRow cs xs

theorem evalRow_nil_left {A : Type*} [AddCommGroup A] (v : List A) : evalRow [] v = 0 := rfl

theorem evalRow_nil_right {A : Type*} [AddCommGroup A] (r : List ℤ) :
    evalRow r ([] : List A) = 0 := by
  cases r <;> rfl

theorem evalRow_add {A : Type*} [AddCommGroup A] (v : List A) :
    ∀ r₁ r₂ : List ℤ, evalRow (ZLin.add r₁ r₂) v = evalRow r₁ v + evalRow r₂ v
  | [], r₂ => by simp [ZLin.add, evalRow]
  | c :: cs, [] => by simp [ZLin.add, evalRow]
  | c :: cs, d :: ds => by
    cases v with
    | nil => simp [ZLin.add, evalRow]
    | cons x xs =>
      simp only [ZLin.add, evalRow, evalRow_add xs cs ds, add_zsmul]
      abel

theorem evalRow_smul {A : Type*} [AddCommGroup A] (v : List A) (z : ℤ) :
    ∀ r : List ℤ, evalRow (ZLin.smul z r) v = z • evalRow r v
  | [] => by simp [ZLin.smul, evalRow]
  | c :: cs => by
    cases v with
    | nil => simp [ZLin.smul, evalRow]
    | cons x xs =>
      simp only [ZLin.smul, evalRow, evalRow_smul xs z cs, smul_add, mul_zsmul]

/-- A linear system `M · v = rhs` over `ℤ`, represented as rows paired with `ZLin` RHSs. -/
abbrev LinSys := List (List ℤ × ZLin)

/-- Satisfaction of a `LinSys` by a variable vector `v : List A` of length `ncols`. -/
def LinSys.Sat {A : Type*} [AddCommGroup A] (ncols : ℕ) (ρ : ℕ → A) (sys : LinSys) : Prop :=
  ∃ v : List A, v.length = ncols ∧ ∀ row ∈ sys, evalRow row.1 v = row.2.eval ρ

/-- Pad or truncate a row to length `ncols`. -/
def padRow : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | n + 1, [] => 0 :: padRow n []
  | n + 1, c :: cs => c :: padRow n cs

theorem padRow_length (n : ℕ) (r : List ℤ) : (padRow n r).length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => cases r <;> simp [padRow, ih]

theorem evalRow_padRow {A : Type*} [AddCommGroup A] :
    ∀ (r : List ℤ) (v : List A), evalRow (padRow v.length r) v = evalRow r v
  | _, [] => by simp [padRow, evalRow_nil_right]
  | [], x :: xs => by simp [padRow, evalRow, evalRow_padRow [] xs]
  | c :: cs, x :: xs => by simp [padRow, evalRow, evalRow_padRow cs xs]

/-- Swap elements at indices `i` and `j` in a list (no-op if out of bounds). -/
def swapIdx {α : Type*} (i j : ℕ) (ls : List α) : List α :=
  match ls[i]?, ls[j]? with
  | some a, some b => (ls.set i b).set j a
  | _, _ => ls

theorem swapIdx_length {α : Type*} (i j : ℕ) (ls : List α) : (swapIdx i j ls).length = ls.length := by
  unfold swapIdx
  cases ls[i]? <;> cases ls[j]? <;> simp

theorem swapIdx_getElem_eq {α : Type*} (ls : List α) {i j : ℕ}
    (hi : i < ls.length) (hj : j < ls.length) (k : ℕ) (hk : k < ls.length) :
    (swapIdx i j ls)[k]'(by rw [swapIdx_length]; exact hk) =
      if k = j then ls[i] else if k = i then ls[j] else ls[k] := by
  simp only [swapIdx, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  by_cases hkj : k = j
  · subst hkj; simp [List.getElem_set_self]
  · have hne : j ≠ k := Ne.symm hkj
    rw [List.getElem_set_ne hne]
    by_cases hki : k = i
    · subst hki; simp [hkj, List.getElem_set_self]
    · simp [hkj, hki, List.getElem_set_ne (Ne.symm hki)]

theorem evalRow_swapIdx {A : Type*} [AddCommGroup A] (r : List ℤ) (v : List A)
    (hr : r.length = v.length) {i j : ℕ} (hi : i < v.length) (hj : j < v.length) :
    evalRow (swapIdx i j r) (swapIdx i j v) = evalRow r v := by
  have hsum : ∀ (a : List ℤ) (b : List A) (hab : a.length = b.length),
      evalRow a b = ∑ k : Fin b.length, a[k.val]'(by omega) • b[k.val] := by
    intro a b hab
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => simp [evalRow]
      | cons _ _ => simp at hab
    | cons c cs ih =>
      cases b with
      | nil => simp at hab
      | cons x xs =>
        simp only [evalRow, List.length_cons, Fin.sum_univ_succ]
        exact congrArg (c • x + ·) (ih xs (by simpa using hab))
  rw [hsum _ _ (by rw [swapIdx_length, swapIdx_length, hr]), hsum r v hr]
  have hlen : (swapIdx i j v).length = v.length := swapIdx_length i j v
  let e : Fin v.length ≃ Fin (swapIdx i j v).length :=
    (Equiv.swap (⟨i, hi⟩ : Fin v.length) ⟨j, hj⟩).trans (finCongr hlen.symm)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have hek : (e k).val < v.length := by have := (e k).isLt; omega
  have hr_i : i < r.length := hr.symm ▸ hi
  have hr_j : j < r.length := hr.symm ▸ hj
  have hr_ek : (e k).val < r.length := hr.symm ▸ hek
  have h1 := swapIdx_getElem_eq r hr_i hr_j (e k).val hr_ek
  have h2 := swapIdx_getElem_eq v hi hj (e k).val hek
  simp only [h1, h2]
  by_cases hki : k.val = i
  · have hke : (e k).val = j := by
      have : k = ⟨i, hi⟩ := Fin.ext hki
      simp [e, this]
    simp [hke, hki]
  · by_cases hkj : k.val = j
    · have hke : (e k).val = i := by
        have : k = ⟨j, hj⟩ := Fin.ext hkj
        simp [e, this]
      by_cases hij : i = j
      · omega
      · have hij' : i ≠ j := hij
        simp [hke, hkj, hij']
    · have hke : (e k).val = k.val := by
        have hne1 : k ≠ ⟨i, hi⟩ := fun h => hki (congrArg Fin.val h)
        have hne2 : k ≠ ⟨j, hj⟩ := fun h => hkj (congrArg Fin.val h)
        simp [e, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      simp [hke, hki, hkj]

/-- Swap two columns `i` and `j` of a `LinSys` (all rows have length `ncols`). -/
def swapCols (i j : ℕ) (sys : LinSys) : LinSys :=
  sys.map fun (r, rhs) => (swapIdx i j r, rhs)

theorem sat_swapCols {A : Type*} [AddCommGroup A] {ncols i j : ℕ}
    (hi : i < ncols) (hj : j < ncols) (ρ : ℕ → A) (sys : LinSys)
    (hlen : ∀ row ∈ sys, row.1.length = ncols) :
    LinSys.Sat ncols ρ (swapCols i j sys) ↔ LinSys.Sat ncols ρ sys := by
  constructor
  · rintro ⟨v, hv, hsat⟩
    refine ⟨swapIdx i j v, by rw [swapIdx_length, hv], fun row hrow => ?_⟩
    have h1 := hsat (swapIdx i j row.1, row.2) (List.mem_map.2 ⟨row, hrow, rfl⟩)
    dsimp only at h1
    rw [← h1]
    have hinv : swapIdx i j (swapIdx i j v) = v := by
      apply List.ext_getElem (by rw [swapIdx_length, swapIdx_length])
      intro k hk _
      have hlen1 : (swapIdx i j v).length = v.length := swapIdx_length i j v
      have hk1 : k < (swapIdx i j v).length := by omega
      rw [swapIdx_getElem_eq (swapIdx i j v) (by omega) (by omega) k hk1]
      by_cases hkj : k = j
      · rw [if_pos hkj, swapIdx_getElem_eq v (by omega) (by omega) i (by omega)]
        by_cases hij : i = j <;> simp [hkj, hij]
      · rw [if_neg hkj]
        by_cases hki : k = i
        · rw [if_pos hki, swapIdx_getElem_eq v (by omega) (by omega) j (by omega)]
          simp [hki]
        · rw [if_neg hki, swapIdx_getElem_eq v (by omega) (by omega) k (by omega)]
          simp [hkj, hki]
    have h2 := evalRow_swapIdx row.1 (swapIdx i j v) (by rw [swapIdx_length, hv, hlen row hrow])
      (by rw [swapIdx_length, hv]; exact hi) (by rw [swapIdx_length, hv]; exact hj)
    rw [hinv] at h2
    exact h2.symm
  · rintro ⟨v, hv, hsat⟩
    refine ⟨swapIdx i j v, by rw [swapIdx_length, hv], fun row hrow => ?_⟩
    obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.1 hrow
    dsimp only
    rw [evalRow_swapIdx row₀.1 v (by rw [hv, hlen row₀ hrow₀]) (hv ▸ hi) (hv ▸ hj)]
    exact hsat row₀ hrow₀

/-- Add `q` times column `0` to column `j` (`j > 0`) in a row. -/
def addCol0ToRow (j : ℕ) (q : ℤ) (r : List ℤ) : List ℤ :=
  match r with
  | [] => []
  | c0 :: _ =>
    match r[j]? with
    | some cj => r.set j (cj + q * c0)
    | none => r

theorem addCol0ToRow_length (j : ℕ) (q : ℤ) (r : List ℤ) :
    (addCol0ToRow j q r).length = r.length := by
  unfold addCol0ToRow
  cases r with
  | nil => rfl
  | cons c0 cs => cases (c0 :: cs)[j]? <;> simp

theorem evalRow_addCol0ToRow {A : Type*} [AddCommGroup A] (r : List ℤ) (v : List A)
    (hr : r.length = v.length) {j : ℕ} (hj0 : 0 < j) (hj : j < v.length) (q : ℤ) :
    evalRow (addCol0ToRow j q r) v =
      evalRow r (v.set 0 (v[0]'(by omega) + q • v[j])) := by
  have hsum : ∀ (a : List ℤ) (b : List A) (hab : a.length = b.length),
      evalRow a b = ∑ k : Fin b.length, a[k.val]'(by omega) • b[k.val] := by
    intro a b hab
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => simp [evalRow]
      | cons _ _ => simp at hab
    | cons c cs ih =>
      cases b with
      | nil => simp at hab
      | cons x xs =>
        simp only [evalRow, List.length_cons, Fin.sum_univ_succ]
        exact congrArg (c • x + ·) (ih xs (by simpa using hab))
  cases r with
  | nil => simp at hr; omega
  | cons c0 cs =>
    have hlen_r : (c0 :: cs).length = v.length := hr
    have hjr : j < (c0 :: cs).length := hlen_r ▸ hj
    have h1 : addCol0ToRow j q (c0 :: cs) = (c0 :: cs).set j ((c0 :: cs)[j]'hjr + q * c0) := by
      dsimp only [addCol0ToRow]
      rw [List.getElem?_eq_getElem hjr]
    rw [h1, hsum _ _ (by simp [hlen_r]), hsum _ _ (by simp [hlen_r])]
    let e : Fin v.length ≃ Fin (v.set 0 (v[0]'(by omega) + q • v[j])).length :=
      finCongr (by simp)
    rw [← Equiv.sum_comp e]
    let k0 : Fin v.length := ⟨0, by omega⟩
    let kj : Fin v.length := ⟨j, hj⟩
    have h0j : k0 ≠ kj := fun h => by
      have := congrArg Fin.val h; dsimp [k0, kj] at this; omega
    have split_sum : ∀ f : Fin v.length → A,
        ∑ k : Fin v.length, f k =
          f k0 + f kj + ∑ k ∈ (Finset.univ.erase k0).erase kj, f k := by
      intro f
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ k0)]
      rw [← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨h0j.symm, Finset.mem_univ _⟩)]
      abel
    rw [split_sum, split_sum]
    have hrest :
        ∑ k ∈ (Finset.univ.erase k0).erase kj,
          ((c0 :: cs).set j ((c0 :: cs)[j]'hjr + q * c0))[k.val]'(by simp [hlen_r]) • v[k.val] =
        ∑ k ∈ (Finset.univ.erase k0).erase kj,
          (c0 :: cs)[(e k).val]'(by simp [e, hlen_r]) •
            (v.set 0 (v[0]'(by omega) + q • v[j]))[(e k).val] := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k.val ≠ j := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
      have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Fin.ext h)
      simp [e, List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hk0)]
    rw [hrest]
    simp only [k0, kj, e, finCongr_apply, Fin.val_cast,
      List.getElem_set_ne (Ne.symm (Nat.ne_of_gt hj0)),
      List.getElem_set_self, List.getElem_set_ne (Nat.ne_of_gt hj0),
      List.getElem_cons_zero, add_zsmul, smul_add, mul_zsmul]
    rw [smul_comm q c0]
    abel

/-- Add `q` times column `0` to column `j` (`j > 0`) in a `LinSys`. -/
def addCol0 (j : ℕ) (q : ℤ) (sys : LinSys) : LinSys :=
  sys.map fun (r, rhs) => (addCol0ToRow j q r, rhs)

theorem sat_addCol0 {A : Type*} [AddCommGroup A] {ncols j : ℕ}
    (hj0 : 0 < j) (hj : j < ncols) (q : ℤ) (ρ : ℕ → A) (sys : LinSys)
    (hlen : ∀ row ∈ sys, row.1.length = ncols) :
    LinSys.Sat ncols ρ (addCol0 j q sys) ↔ LinSys.Sat ncols ρ sys := by
  constructor
  · rintro ⟨v, hv, hsat⟩
    refine ⟨v.set 0 (v[0]'(by omega) + q • v[j]'(by omega)), by simp [hv], fun row hrow => ?_⟩
    have h1 := hsat (addCol0ToRow j q row.1, row.2) (List.mem_map.2 ⟨row, hrow, rfl⟩)
    dsimp only at h1
    rw [← h1]
    exact (evalRow_addCol0ToRow row.1 v (by rw [hv, hlen row hrow]) hj0 (hv ▸ hj) q).symm
  · rintro ⟨v, hv, hsat⟩
    refine ⟨v.set 0 (v[0]'(by omega) - q • v[j]'(by omega)), by simp [hv], fun row hrow => ?_⟩
    obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.1 hrow
    dsimp only
    let v' := v.set 0 (v[0]'(by omega) - q • v[j]'(by omega))
    have hv' : v'.length = ncols := by simp [v', hv]
    rw [evalRow_addCol0ToRow row₀.1 v' (by rw [hv', hlen row₀ hrow₀]) hj0 (hv' ▸ hj) q]
    have hrestore : v'.set 0 (v'[0]'(by omega) + q • v'[j]'(by omega)) = v := by
      apply List.ext_getElem (by simp [v'])
      intro k hk _
      by_cases hk0 : k = 0
      · subst hk0
        simp only [v', List.getElem_set_self, List.getElem_set_ne (Nat.ne_of_gt hj0).symm]
        abel
      · simp [v', List.getElem_set_ne (Ne.symm hk0)]
    rw [hrestore]
    exact hsat row₀ hrow₀

/-- Subtract `q` times the pivot row `(r0, rhs0)` from every row in `rest`. -/
def reduceRows (r0 : List ℤ) (rhs0 : ZLin) (rest : LinSys) : LinSys :=
  match r0 with
  | [] => rest
  | c0 :: _ =>
    if c0 == 0 then rest
    else rest.map fun (r, rhs) =>
      let q := r.headD 0 / c0
      if q == 0 then (r, rhs)
      else (ZLin.sub r (ZLin.smul q r0), ZLin.sub rhs (ZLin.smul q rhs0))

theorem sat_reduceRows {A : Type*} [AddCommGroup A] {ncols : ℕ} (ρ : ℕ → A)
    (r0 : List ℤ) (rhs0 : ZLin) (rest : LinSys) :
    LinSys.Sat ncols ρ ((r0, rhs0) :: reduceRows r0 rhs0 rest) ↔
      LinSys.Sat ncols ρ ((r0, rhs0) :: rest) := by
  unfold reduceRows
  cases r0 with
  | nil => rfl
  | cons c0 cs =>
    dsimp only
    split_ifs with hc0
    · rfl
    · constructor
      · rintro ⟨v, hv, hsat⟩
        refine ⟨v, hv, fun row hrow => ?_⟩
        rcases List.mem_cons.1 hrow with rfl | hmem
        · exact hsat _ (List.mem_cons_self ..)
        · have h0 := hsat (c0 :: cs, rhs0) (List.mem_cons_self ..)
          have h1 := hsat _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨row, hmem, rfl⟩))
          dsimp only at h0 h1
          split_ifs at h1 with hq
          · exact h1
          · rw [ZLin.sub, evalRow_add, ZLin.neg, evalRow_smul, evalRow_smul,
              ZLin.eval_sub, ZLin.eval_smul] at h1
            rw [h0] at h1
            have : evalRow row.1 v - (row.1.headD 0 / c0) • rhs0.eval ρ =
                row.2.eval ρ - (row.1.headD 0 / c0) • rhs0.eval ρ := by
              simpa [neg_one_zsmul, sub_eq_add_neg] using h1
            exact sub_left_inj.1 this
      · rintro ⟨v, hv, hsat⟩
        refine ⟨v, hv, fun row hrow => ?_⟩
        rcases List.mem_cons.1 hrow with rfl | hmem
        · exact hsat _ (List.mem_cons_self ..)
        · obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.1 hmem
          have h0 := hsat (c0 :: cs, rhs0) (List.mem_cons_self ..)
          have h1 := hsat row₀ (List.mem_cons_of_mem _ hrow₀)
          dsimp only at h0 h1 ⊢
          split_ifs with hq
          · exact h1
          · rw [ZLin.sub, evalRow_add, ZLin.neg, evalRow_smul, evalRow_smul,
              ZLin.eval_sub, ZLin.eval_smul, h0, h1]
            simp [neg_one_zsmul, sub_eq_add_neg]

/-- Reduce all columns `j > 0` in row 0 against column 0. -/
def reduceColsLoop : ℕ → ℕ → ℤ → List ℤ → LinSys → LinSys
  | 0, _, _, _, sys => sys
  | k + 1, j, c0, r0, sys =>
    let cj := r0.getD j 0
    let q := -(cj / c0)
    let sys' := if q == 0 then sys else addCol0 j q sys
    reduceColsLoop k (j + 1) c0 r0 sys'

theorem sat_reduceColsLoop {A : Type*} [AddCommGroup A] {ncols : ℕ} (ρ : ℕ → A)
    (c0 : ℤ) (r0 : List ℤ) :
    ∀ (k j : ℕ) (hj0 : 0 < j) (hjk : j + k ≤ ncols) (sys : LinSys)
      (hlen : ∀ row ∈ sys, row.1.length = ncols),
      LinSys.Sat ncols ρ (reduceColsLoop k j c0 r0 sys) ↔ LinSys.Sat ncols ρ sys
  | 0, _, _, _, _, _ => Iff.rfl
  | k + 1, j, hj0, hjk, sys, hlen => by
    unfold reduceColsLoop
    dsimp only
    set q := -(r0.getD j 0 / c0)
    have hstep : LinSys.Sat ncols ρ (if q == 0 then sys else addCol0 j q sys) ↔
        LinSys.Sat ncols ρ sys := by
      split_ifs
      · rfl
      · exact sat_addCol0 hj0 (by omega) q ρ sys hlen
    have hlen' : ∀ row ∈ (if q == 0 then sys else addCol0 j q sys), row.1.length = ncols := by
      split_ifs
      · exact hlen
      · intro row hrow
        obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.1 hrow
        rw [addCol0ToRow_length]
        exact hlen row₀ hrow₀
    rw [sat_reduceColsLoop ρ c0 r0 k (j + 1) (by omega) (by omega) _ hlen', hstep]

/-- Find the position `(rowIdx, colIdx)` of a nonzero entry with minimum `natAbs` in `sys`. -/
def findMinPivot (sys : LinSys) : Option (ℕ × ℕ × ℕ) :=
  let rec scanRow (rIdx cIdx : ℕ) (best : Option (ℕ × ℕ × ℕ)) : List ℤ → Option (ℕ × ℕ × ℕ)
    | [] => best
    | c :: cs =>
      let a := c.natAbs
      let best' :=
        if a == 0 then best
        else match best with
          | none => some (a, rIdx, cIdx)
          | some (ba, _, _) => if a < ba then some (a, rIdx, cIdx) else best
      scanRow rIdx (cIdx + 1) best' cs
  let rec scanSys (rIdx : ℕ) (best : Option (ℕ × ℕ × ℕ)) : LinSys → Option (ℕ × ℕ × ℕ)
    | [] => best
    | (r, _) :: rest => scanSys (rIdx + 1) (scanRow rIdx 0 best r) rest
  scanSys 0 none sys

/-- Check if row 0 (after col 0) and col 0 (after row 0) are all zero. -/
def pivotClean : LinSys → Bool
  | [] => true
  | (r0, _) :: rest =>
    (r0.drop 1).all (· == 0) && rest.all fun (r, _) => r.headD 0 == 0

/-- Reduce row 0 and col 0 until the pivot is clean (all other entries in row 0 and col 0 are 0)
or the matrix is all zero. Fuel is initialized to `a + 1` where `a` is the minimum nonzero `natAbs`
in `sys`. -/
def cleanPivot : ℕ → ℕ → LinSys → Option (ℕ × ZLin × LinSys)
  | 0, _, _ => none
  | fuel + 1, ncols, sys =>
    match findMinPivot sys with
    | none => none
    | some (_, rIdx, cIdx) =>
      let sys1 := swapIdx 0 rIdx sys
      let sys2 := if cIdx == 0 then sys1 else swapCols 0 cIdx sys1
      match sys2 with
      | [] => none
      | (r0, rhs0) :: rest =>
        if pivotClean sys2 then
          some ((r0.headD 0).natAbs, rhs0, rest.map fun (r, rhs) => (r.drop 1, rhs))
        else
          let sys3 := (r0, rhs0) :: reduceRows r0 rhs0 rest
          let c0 := r0.headD 0
          let sys4 := reduceColsLoop (ncols - 1) 1 c0 r0 sys3
          if pivotClean sys4 then
            match sys4 with
            | [] => none
            | (r0', rhs0') :: rest' =>
              some ((r0'.headD 0).natAbs, rhs0', rest'.map fun (r, rhs) => (r.drop 1, rhs))
          else
            cleanPivot fuel ncols sys4

/-- Structural-recursion SNF elimination on `ncols` columns. -/
def snfCols : ℕ → LinSys → PP
  | 0, sys => sys.map fun (_, rhs) => (0, rhs)
  | ncols + 1, sys =>
    match findMinPivot sys with
    | none => sys.map fun (_, rhs) => (0, rhs)
    | some (a, _, _) =>
      match cleanPivot a (ncols + 1) sys with
      | none => sys.map fun (_, rhs) => (0, rhs)
      | some (d, rhs0, subSys) => (d, rhs0) :: snfCols ncols subSys

/-- Eliminate `∃ x_0` from a `PP` formula by building the `LinSys` and running `snfCols`. -/
def elimExPP (φ : PP) : PP :=
  let ncols := φ.length + 1
  let sys : LinSys := (List.finRange φ.length).map fun i =>
    let a := φ[i.val]
    let row : List ℤ := (a.2.head) ::
      (List.finRange φ.length).map fun j => if j == i then -(a.1 : ℤ) else 0
    (row, a.2.tail.neg)
  snfCols ncols sys

/-! ### Correctness of `cleanPivot`, `snfCols`, and `elimExPP` -/

theorem sat_swapRows {A : Type*} [AddCommGroup A] {ncols : ℕ} (ρ : ℕ → A)
    (i j : ℕ) (sys : LinSys) :
    LinSys.Sat ncols ρ (swapIdx i j sys) ↔ LinSys.Sat ncols ρ sys := by
  unfold swapIdx
  cases hi : sys[i]? with
  | none => rfl
  | some a =>
    cases hj : sys[j]? with
    | none => rfl
    | some b =>
      dsimp only
      have hi' : i < sys.length := by
        by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi; cases hi
      have hj' : j < sys.length := by
        by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj; cases hj
      have ha : sys[i] = a := by rw [List.getElem?_eq_getElem hi'] at hi; exact Option.some.inj hi
      have hb : sys[j] = b := by rw [List.getElem?_eq_getElem hj'] at hj; exact Option.some.inj hj
      have hmem_iff : ∀ x, x ∈ (sys.set i b).set j a ↔ x ∈ sys := by
        intro x
        simp only [List.mem_iff_getElem, List.length_set]
        constructor
        · rintro ⟨k, hk, rfl⟩
          by_cases hkj : k = j
          · subst hkj; rw [List.getElem_set_self]; exact ⟨i, hi', ha⟩
          · rw [List.getElem_set_ne (Ne.symm hkj)]
            by_cases hki : k = i
            · subst hki; rw [List.getElem_set_self]; exact ⟨j, hj', hb⟩
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact ⟨k, hk, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          by_cases hki : k = i
          · subst hki
            refine ⟨j, hj', ?_⟩
            rw [List.getElem_set_self, ha]
          · by_cases hkj : k = j
            · subst hkj
              refine ⟨i, hi', ?_⟩
              rw [List.getElem_set_ne hki, List.getElem_set_self, hb]
            · refine ⟨k, hk, ?_⟩
              rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
      constructor
      · rintro ⟨v, hv, hsat⟩; exact ⟨v, hv, fun r hr => hsat r ((hmem_iff r).2 hr)⟩
      · rintro ⟨v, hv, hsat⟩; exact ⟨v, hv, fun r hr => hsat r ((hmem_iff r).1 hr)⟩

theorem findMinPivot_spec (sys : LinSys) :
    match findMinPivot sys with
    | none => ∀ row ∈ sys, ∀ c ∈ row.1, c = 0
    | some (a, rIdx, cIdx) =>
      0 < a ∧ ∃ hr : rIdx < sys.length, ∃ hc : cIdx < (sys[rIdx]'hr).1.length,
        ((sys[rIdx]'hr).1[cIdx]'hc).natAbs = a ∧
        ∀ row ∈ sys, ∀ c ∈ row.1, c ≠ 0 → a ≤ c.natAbs := by
  have hrow : ∀ (rIdx cIdx : ℕ) (r : List ℤ) (best : Option (ℕ × ℕ × ℕ)),
      (∀ (ba br bc : ℕ), best = some (ba, br, bc) →
        0 < ba ∧ ∃ hr : br < sys.length, ∃ hc : bc < (sys[br]'hr).1.length,
          ((sys[br]'hr).1[bc]'hc).natAbs = ba) →
      (∀ k (hk : k < r.length), ∃ hr : rIdx < sys.length,
        ∃ hc : cIdx + k < (sys[rIdx]'hr).1.length, (sys[rIdx]'hr).1[cIdx + k]'hc = r[k]'hk) →
      match findMinPivot.scanRow rIdx cIdx best r with
      | none => best = none ∧ ∀ c ∈ r, c = 0
      | some (a, br, bc) =>
        0 < a ∧ ∃ hr : br < sys.length, ∃ hc : bc < (sys[br]'hr).1.length,
          ((sys[br]'hr).1[bc]'hc).natAbs = a ∧
          (∀ ba br0 bc0, best = some (ba, br0, bc0) → a ≤ ba) ∧
          (∀ c ∈ r, c ≠ 0 → a ≤ c.natAbs) := by
    intro rIdx cIdx r
    induction r generalizing cIdx with
    | nil =>
      intro best hbest _
      cases best with
      | none => exact ⟨rfl, fun _ h => nomatch h⟩
      | some p =>
        obtain ⟨ba, br, bc⟩ := p
        obtain ⟨h1, h2, h3, h4⟩ := hbest ba br bc rfl
        exact ⟨h1, h2, h3, h4, fun _ _ _ h => by cases h; exact le_rfl, fun _ h => nomatch h⟩
    | cons c cs ih =>
      intro best hbest hget
      unfold findMinPivot.scanRow
      dsimp only
      have hget0 := hget 0 (Nat.zero_lt_succ _)
      obtain ⟨hr0, hc0, hval0⟩ := hget0
      have hget_tail : ∀ k (hk : k < cs.length), ∃ hr : rIdx < sys.length,
          ∃ hc : cIdx + 1 + k < (sys[rIdx]'hr).1.length,
            (sys[rIdx]'hr).1[cIdx + 1 + k]'hc = cs[k]'hk := by
        intro k hk
        obtain ⟨hr, hc, hv⟩ := hget (k + 1) (Nat.succ_lt_succ hk)
        exact ⟨hr, by rwa [show cIdx + 1 + k = cIdx + (k + 1) by omega], by
          simpa [show cIdx + 1 + k = cIdx + (k + 1) by omega] using hv⟩
      by_cases hc : c.natAbs = 0
      · have hc' : c = 0 := Int.natAbs_eq_zero.1 hc
        simp only [hc, beq_self_eq_true, ↓reduceIte]
        have res := ih (cIdx + 1) best hbest hget_tail
        cases hres : findMinPivot.scanRow rIdx (cIdx + 1) best cs with
        | none =>
          rw [hres] at res
          exact ⟨res.1, fun x hx => (List.mem_cons.1 hx).elim (· ▸ hc') (res.2 x)⟩
        | some p =>
          rw [hres] at res
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := res
          exact ⟨h1, h2, h3, h4, h5, fun x hx hx0 =>
            (List.mem_cons.1 hx).elim (fun h => absurd (h.trans hc') hx0) (h6 x · hx0)⟩
      · have hpos : 0 < c.natAbs := Nat.pos_of_ne_zero hc
        have hbeq : (c.natAbs == 0) = false := beq_false_of_ne hc
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        set best' := match best with
          | none => some (c.natAbs, rIdx, cIdx)
          | some (ba, _, _) => if c.natAbs < ba then some (c.natAbs, rIdx, cIdx) else best
        have hbest' : ∀ ba br bc, best' = some (ba, br, bc) →
            0 < ba ∧ ∃ hr : br < sys.length, ∃ hc : bc < (sys[br]'hr).1.length,
              ((sys[br]'hr).1[bc]'hc).natAbs = ba := by
          intro ba br bc hb
          cases best with
          | none =>
            simp only [best'] at hb; cases hb
            exact ⟨hpos, hr0, by simpa using hc0, by simpa using congrArg Int.natAbs hval0⟩
          | some p =>
            obtain ⟨pa, pr, pc⟩ := p
            simp only [best'] at hb
            split_ifs at hb with hlt
            · cases hb
              exact ⟨hpos, hr0, by simpa using hc0, by simpa using congrArg Int.natAbs hval0⟩
            · exact hbest ba br bc hb
        have res := ih (cIdx + 1) best' hbest' hget_tail
        cases hres : findMinPivot.scanRow rIdx (cIdx + 1) best' cs with
        | none =>
          rw [hres] at res
          cases best with
          | none => simp [best'] at res
          | some p =>
            obtain ⟨pa, pr, pc⟩ := p
            simp only [best'] at res
            split_ifs at res <;> simp at res
        | some p =>
          rw [hres] at res
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := res
          refine ⟨h1, h2, h3, h4, ?_, ?_⟩
          · intro ba br0 bc0 hb
            cases best with
            | none => cases hb
            | some p0 =>
              cases hb
              simp only [best'] at h5
              split_ifs at h5 with hlt
              · exact (h5 _ _ _ rfl).trans (Nat.le_of_lt hlt)
              · exact h5 _ _ _ rfl
          · intro x hx hx0
            rcases List.mem_cons.1 hx with rfl | hmem
            · cases best with
              | none => exact h5 _ _ _ rfl
              | some p0 =>
                obtain ⟨pa, pr, pc⟩ := p0
                simp only [best'] at h5
                split_ifs at h5 with hlt
                · exact h5 _ _ _ rfl
                · exact (h5 _ _ _ rfl).trans (Nat.le_of_not_lt hlt)
            · exact h6 x hmem hx0
  have hsys : ∀ (rIdx : ℕ) (rest : LinSys) (best : Option (ℕ × ℕ × ℕ)),
      (∀ (ba br bc : ℕ), best = some (ba, br, bc) →
        0 < ba ∧ ∃ hr : br < sys.length, ∃ hc : bc < (sys[br]'hr).1.length,
          ((sys[br]'hr).1[bc]'hc).natAbs = ba) →
      (∀ k (hk : k < rest.length), ∃ hr : rIdx + k < sys.length, sys[rIdx + k]'hr = rest[k]'hk) →
      match findMinPivot.scanSys rIdx best rest with
      | none => best = none ∧ ∀ row ∈ rest, ∀ c ∈ row.1, c = 0
      | some (a, br, bc) =>
        0 < a ∧ ∃ hr : br < sys.length, ∃ hc : bc < (sys[br]'hr).1.length,
          ((sys[br]'hr).1[bc]'hc).natAbs = a ∧
          (∀ ba br0 bc0, best = some (ba, br0, bc0) → a ≤ ba) ∧
          (∀ row ∈ rest, ∀ c ∈ row.1, c ≠ 0 → a ≤ c.natAbs) := by
    intro rIdx rest
    induction rest generalizing rIdx with
    | nil =>
      intro best hbest _
      cases best with
      | none => exact ⟨rfl, fun _ h => nomatch h⟩
      | some p =>
        obtain ⟨ba, br, bc⟩ := p
        obtain ⟨h1, h2, h3, h4⟩ := hbest ba br bc rfl
        exact ⟨h1, h2, h3, h4, fun _ _ _ h => by cases h; exact le_rfl, fun _ h => nomatch h⟩
    | cons hd tl ih =>
      intro best hbest hget
      unfold findMinPivot.scanSys
      obtain ⟨hr0, hval0⟩ := hget 0 (Nat.zero_lt_succ _)
      have hget_row : ∀ k (hk : k < hd.1.length), ∃ hr : rIdx < sys.length,
          ∃ hc : 0 + k < (sys[rIdx]'hr).1.length, (sys[rIdx]'hr).1[0 + k]'hc = hd.1[k]'hk := by
        intro k hk
        refine ⟨by simpa using hr0, ?_, ?_⟩
        · have : sys[rIdx]'(by simpa using hr0) = hd := by simpa using hval0
          simpa [this] using hk
        · have : sys[rIdx]'(by simpa using hr0) = hd := by simpa using hval0
          simp [this]
      have hmid := hrow rIdx 0 hd.1 best hbest hget_row
      set best' := findMinPivot.scanRow rIdx 0 best hd.1
      have hbest' : ∀ ba br bc, best' = some (ba, br, bc) →
          0 < ba ∧ ∃ hr : br < sys.length, ∃ hc : bc < (sys[br]'hr).1.length,
            ((sys[br]'hr).1[bc]'hc).natAbs = ba := by
        intro ba br bc hb
        rw [hb] at hmid
        obtain ⟨h1, hr, hc, h4, -, -⟩ := hmid
        exact ⟨h1, hr, hc, h4⟩
      have hget_tl : ∀ k (hk : k < tl.length), ∃ hr : rIdx + 1 + k < sys.length,
          sys[rIdx + 1 + k]'hr = tl[k]'hk := by
        intro k hk
        obtain ⟨hr, hv⟩ := hget (k + 1) (Nat.succ_lt_succ hk)
        exact ⟨by rwa [show rIdx + 1 + k = rIdx + (k + 1) by omega], by
          simpa [show rIdx + 1 + k = rIdx + (k + 1) by omega] using hv⟩
      have res := ih (rIdx + 1) best' hbest' hget_tl
      cases hres : findMinPivot.scanSys (rIdx + 1) best' tl with
      | none =>
        rw [hres] at res
        rw [res.1] at hmid
        exact ⟨hmid.1, fun row hrow => (List.mem_cons.1 hrow).elim (· ▸ hmid.2) (res.2 row)⟩
      | some p =>
        rw [hres] at res
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := res
        refine ⟨h1, h2, h3, h4, ?_, ?_⟩
        · intro ba br0 bc0 hb
          cases hb' : best' with
          | none => rw [hb'] at hmid; rw [hmid.1] at hb; cases hb
          | some p' =>
            obtain ⟨pa, pr, pc⟩ := p'
            rw [hb'] at hmid
            obtain ⟨-, -, -, -, hm5, -⟩ := hmid
            exact (h5 _ _ _ hb').trans (hm5 ba br0 bc0 hb)
        · intro row hrow c hc hc0
          rcases List.mem_cons.1 hrow with rfl | hmem
          · cases hb' : best' with
            | none => rw [hb'] at hmid; exact absurd (hmid.2 c hc) hc0
            | some p' =>
              obtain ⟨pa, pr, pc⟩ := p'
              rw [hb'] at hmid
              obtain ⟨-, -, -, -, -, hm6⟩ := hmid
              exact (h5 _ _ _ hb').trans (hm6 c hc hc0)
          · exact h6 row hmem c hc hc0
  have := hsys 0 sys none (fun _ _ _ h => nomatch h) (fun k hk => ⟨by simpa using hk, by simp⟩)
  unfold findMinPivot
  cases h : findMinPivot.scanSys 0 none sys with
  | none => rw [h] at this; exact this.2
  | some p =>
    rw [h] at this
    obtain ⟨h1, hr, hc, h4, -, h6⟩ := this
    exact ⟨h1, hr, hc, h4, h6⟩

theorem evalRow_zero_row {A : Type*} [AddCommGroup A] (v : List A) :
    ∀ r : List ℤ, (∀ c ∈ r, c = 0) → evalRow r v = 0
  | [], _ => rfl
  | c :: cs, h => by
    cases v with
    | nil => rfl
    | cons x xs =>
      simp only [evalRow, h c (List.mem_cons_self ..), zero_zsmul, zero_add]
      exact evalRow_zero_row xs cs (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem exists_zsmul_eq_iff_natAbs {A : Type*} [AddCommGroup A] (c : ℤ) (b : A) :
    (∃ x : A, c • x = b) ↔ (∃ y : A, c.natAbs • y = b) := by
  rcases Int.natAbs_eq c with h | h
  · constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨x, by simpa [← natCast_zsmul, ← h] using hx⟩
  · constructor <;> rintro ⟨x, hx⟩
    · refine ⟨-x, ?_⟩
      rw [← natCast_zsmul, smul_neg, ← neg_zsmul, ← h]
      exact hx
    · refine ⟨-x, ?_⟩
      rw [h, neg_zsmul, smul_neg, neg_neg, natCast_zsmul]
      exact hx

theorem sat_of_pivotClean {A : Type*} [AddCommGroup A] {ncols : ℕ} (ρ : ℕ → A)
    (r0 : List ℤ) (rhs0 : ZLin) (rest : LinSys)
    (hlen : ∀ row ∈ (r0, rhs0) :: rest, row.1.length = ncols + 1)
    (hclean : pivotClean ((r0, rhs0) :: rest) = true) :
    LinSys.Sat (ncols + 1) ρ ((r0, rhs0) :: rest) ↔
      (∃ y : A, (r0.headD 0).natAbs • y = rhs0.eval ρ) ∧
        LinSys.Sat ncols ρ (rest.map fun (r, rhs) => (r.drop 1, rhs)) := by
  have hclean' := Bool.and_eq_true_iff.1 hclean
  have hr0_tail0 : ∀ c ∈ r0.drop 1, c = 0 := fun c hc =>
    beq_iff_eq.1 (List.all_eq_true.1 hclean'.1 c hc)
  have hrest_hd0 : ∀ row ∈ rest, row.1.headD 0 = 0 := fun row hrow =>
    beq_iff_eq.1 (List.all_eq_true.1 hclean'.2 row hrow)
  have hr0_len : r0.length = ncols + 1 := hlen _ (List.mem_cons_self ..)
  cases r0 with
  | nil => simp at hr0_len
  | cons c0 cs =>
    simp only [List.drop_succ_cons, List.drop_zero] at hr0_tail0
    simp only [List.headD_cons]
    rw [← exists_zsmul_eq_iff_natAbs]
    constructor
    · rintro ⟨v, hv, hsat⟩
      cases v with
      | nil => simp at hv
      | cons x xs =>
        have hxs : xs.length = ncols := by simpa using hv
        refine ⟨⟨x, ?_⟩, xs, hxs, ?_⟩
        · have h0 := hsat (c0 :: cs, rhs0) (List.mem_cons_self ..)
          simpa [evalRow, evalRow_zero_row xs cs hr0_tail0] using h0
        · intro row hrow
          obtain ⟨⟨r, rhs⟩, hmem, rfl⟩ := List.mem_map.1 hrow
          have hr_len := hlen (r, rhs) (List.mem_cons_of_mem _ hmem)
          cases r with
          | nil => simp at hr_len
          | cons d ds =>
            have hd0 : d = 0 := hrest_hd0 (d :: ds, rhs) hmem
            have h1 := hsat (d :: ds, rhs) (List.mem_cons_of_mem _ hmem)
            simpa [evalRow, hd0] using h1
    · rintro ⟨⟨x, hx⟩, xs, hxs, hsat⟩
      refine ⟨x :: xs, by simp [hxs], fun row hrow => ?_⟩
      rcases List.mem_cons.1 hrow with rfl | hmem
      · simpa [evalRow, evalRow_zero_row xs cs hr0_tail0] using hx
      · have hr_len := hlen row (List.mem_cons_of_mem _ hmem)
        cases hr : row.1 with
        | nil => simp [hr] at hr_len
        | cons d ds =>
          have hd0 : d = 0 := by simpa [hr] using hrest_hd0 row hmem
          have h1 := hsat (ds, row.2) (List.mem_map.2 ⟨row, hmem, by simp [hr]⟩)
          simpa [evalRow, hr, hd0] using h1

theorem sub_tdiv_mul_natAbs_lt (x c0 : ℤ) (hc0 : c0 ≠ 0) :
    (x - x / c0 * c0).natAbs < c0.natAbs := by
  have h1 : x - x / c0 * c0 = x % c0 := by
    have := Int.emod_add_mul_ediv x c0
    linarith [mul_comm c0 (x / c0)]
  rw [h1]
  have hnn : 0 ≤ x % c0 := Int.emod_nonneg x hc0
  have hlt : x % c0 < |c0| := Int.emod_lt_abs x hc0
  have habs : (|c0| : ℤ) = (c0.natAbs : ℤ) := Int.abs_eq_natAbs c0
  omega

theorem addCol0ToRow_headD (j : ℕ) (hj : 0 < j) (q : ℤ) (r : List ℤ) :
    (addCol0ToRow j q r).headD 0 = r.headD 0 := by
  unfold addCol0ToRow
  cases r with
  | nil => rfl
  | cons c0 cs =>
    cases (c0 :: cs)[j]? with
    | none => rfl
    | some cj =>
      cases j with
      | zero => omega
      | succ j' => simp

theorem addCol0ToRow_getElem (j : ℕ) (hj0 : 0 < j) (q : ℤ) (r : List ℤ)
    (hj : j < r.length) (k : ℕ) (hk : k < r.length) :
    (addCol0ToRow j q r)[k]'(by rw [addCol0ToRow_length]; exact hk) =
      if k = j then r[j] + q * r.headD 0 else r[k] := by
  unfold addCol0ToRow
  cases r with
  | nil => simp at hj
  | cons c0 cs =>
    have hget : (c0 :: cs)[j]? = some ((c0 :: cs)[j]'hj) := List.getElem?_eq_getElem hj
    simp only [hget, List.headD_cons]
    by_cases hkj : k = j
    · subst hkj; simp [List.getElem_set_self]
    · simp [hkj, List.getElem_set_ne (Ne.symm hkj)]

theorem reduceColsLoop_spec (c0 : ℤ) (r0 : List ℤ) :
    ∀ (k j : ℕ) (hj0 : 0 < j) (sys : LinSys),
      (reduceColsLoop k j c0 r0 sys).length = sys.length ∧
      (∀ row ∈ reduceColsLoop k j c0 r0 sys, ∃ row₀ ∈ sys,
        row.1.length = row₀.1.length ∧ row.1.headD 0 = row₀.1.headD 0) ∧
      (∀ (h0 : 0 < sys.length) (h0' : 0 < (reduceColsLoop k j c0 r0 sys).length)
          (m : ℕ) (hm : m < (sys[0]).1.length),
        ((reduceColsLoop k j c0 r0 sys)[0]'h0').1.length = (sys[0]).1.length ∧
        ∀ (hm' : m < ((reduceColsLoop k j c0 r0 sys)[0]'h0').1.length),
          ((reduceColsLoop k j c0 r0 sys)[0]'h0').1[m]'hm' =
            if j ≤ m ∧ m < j + k then
              (sys[0]).1[m]'hm + (-(r0.getD m 0 / c0)) * (sys[0]).1.headD 0
            else (sys[0]).1[m]'hm)
  | 0, j, _, sys => by
    refine ⟨rfl, fun row hrow => ⟨row, hrow, rfl, rfl⟩, fun h0 h0' m hm => ⟨rfl, fun hm' => ?_⟩⟩
    simp [reduceColsLoop]
  | k + 1, j, hj0, sys => by
    unfold reduceColsLoop
    dsimp only
    set q := -(r0.getD j 0 / c0)
    set sys' := if q == 0 then sys else addCol0 j q sys
    have hsys'_len : sys'.length = sys.length := by
      dsimp only [sys']; split_ifs <;> simp [addCol0]
    have hsys'_mem : ∀ row ∈ sys', ∃ row₀ ∈ sys,
        row.1.length = row₀.1.length ∧ row.1.headD 0 = row₀.1.headD 0 := by
      intro row hrow
      dsimp only [sys'] at hrow
      split_ifs at hrow
      · exact ⟨row, hrow, rfl, rfl⟩
      · obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.1 hrow
        exact ⟨row₀, hrow₀, addCol0ToRow_length j q row₀.1, addCol0ToRow_headD j hj0 q row₀.1⟩
    have ih := reduceColsLoop_spec c0 r0 k (j + 1) (by omega) sys'
    refine ⟨ih.1.trans hsys'_len, ?_, ?_⟩
    · intro row hrow
      obtain ⟨row₁, hrow₁, hl1, hh1⟩ := ih.2.1 row hrow
      obtain ⟨row₀, hrow₀, hl0, hh0⟩ := hsys'_mem row₁ hrow₁
      exact ⟨row₀, hrow₀, hl1.trans hl0, hh1.trans hh0⟩
    · intro h0 h0' m hm
      have h0s : 0 < sys'.length := hsys'_len.symm ▸ h0
      have hlen0 : (sys'[0]'h0s).1.length = (sys[0]'h0).1.length := by
        dsimp only [sys']
        split_ifs
        · rfl
        · simp [addCol0, addCol0ToRow_length]
      have hhd0 : (sys'[0]'h0s).1.headD 0 = (sys[0]'h0).1.headD 0 := by
        dsimp only [sys']
        split_ifs
        · rfl
        · simp only [addCol0, List.getElem_map]
          exact addCol0ToRow_headD j hj0 q (sys[0]'h0).1
      have hm_s : m < (sys'[0]'h0s).1.length := hlen0.symm ▸ hm
      have hstep0 : (sys'[0]'h0s).1[m]'hm_s =
          if m = j then (sys[0]'h0).1[m]'hm + q * (sys[0]'h0).1.headD 0
          else (sys[0]'h0).1[m]'hm := by
        dsimp only [sys']
        split_ifs with hq
        · have hq0 : q = 0 := beq_iff_eq.1 hq
          by_cases hmj : m = j <;> simp [hmj, hq0]
        · simp only [addCol0, List.getElem_map]
          by_cases hmj : m = j
          · subst hmj
            exact addCol0ToRow_getElem m hj0 q (sys[0]'h0).1 hm m hm
          · by_cases hj_lt : j < (sys[0]'h0).1.length
            · rw [addCol0ToRow_getElem j hj0 q (sys[0]'h0).1 hj_lt m hm]
              simp [hmj]
            · have hnone : addCol0ToRow j q (sys[0]'h0).1 = (sys[0]'h0).1 := by
                unfold addCol0ToRow
                cases hr : (sys[0]'h0).1 with
                | nil => rfl
                | cons a as =>
                  have : (a :: as)[j]? = none := List.getElem?_eq_none (by
                    have : (a :: as).length = (sys[0]'h0).1.length := by rw [hr]
                    omega)
                  simp [this]
              simp [hnone, hmj]
      obtain ⟨hlen_ih, hval_ih⟩ := ih.2.2 h0s h0' m hm_s
      refine ⟨hlen_ih.trans hlen0, fun hm' => ?_⟩
      rw [hval_ih hm', hstep0, hhd0]
      by_cases hmj : m = j
      · subst hmj
        have h1 : ¬ (m + 1 ≤ m ∧ m < m + 1 + k) := by omega
        have h2 : m ≤ m ∧ m < m + (k + 1) := by omega
        simp [h1, h2, q]
      · by_cases hlt : j + 1 ≤ m ∧ m < j + 1 + k
        · have hlt' : j ≤ m ∧ m < j + (k + 1) := by omega
          simp [hmj, hlt, hlt']
        · have hlt' : ¬ (j ≤ m ∧ m < j + (k + 1)) := by omega
          simp only [hmj, ↓reduceIte, hlt, hlt']

theorem cleanPivot_spec {A : Type*} [AddCommGroup A] (ρ : ℕ → A) :
    ∀ (fuel ncols : ℕ) (sys : LinSys) (hlen : ∀ row ∈ sys, row.1.length = ncols + 1)
      (a r c : ℕ) (hfp : findMinPivot sys = some (a, r, c)) (hfuel : a ≤ fuel),
      ∃ d rhs0 subSys,
        cleanPivot fuel (ncols + 1) sys = some (d, rhs0, subSys) ∧
        (∀ row ∈ subSys, row.1.length = ncols) ∧
        (LinSys.Sat (ncols + 1) ρ sys ↔
          (∃ y : A, d • y = rhs0.eval ρ) ∧ LinSys.Sat ncols ρ subSys) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ncols sys _ a r c hfp hfuel
    have hspec := findMinPivot_spec sys
    rw [hfp] at hspec
    omega
  | succ fuel ih =>
    intro ncols sys hlen a rIdx cIdx hfp hfuel
    have hspec := findMinPivot_spec sys
    rw [hfp] at hspec
    obtain ⟨ha_pos, hr_lt, hc_lt, hval_a, hmin_a⟩ := hspec
    unfold cleanPivot
    rw [hfp]
    dsimp only
    set sys1 := swapIdx 0 rIdx sys
    set sys2 := if cIdx == 0 then sys1 else swapCols 0 cIdx sys1
    have hlen1 : ∀ row ∈ sys1, row.1.length = ncols + 1 := by
      intro row hrow
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hrow
      rw [swapIdx_length] at hk
      rw [swapIdx_getElem_eq sys (by omega) hr_lt k hk]
      split_ifs <;> exact hlen _ (List.getElem_mem _)
    have hlen2 : ∀ row ∈ sys2, row.1.length = ncols + 1 := by
      dsimp only [sys2]
      split_ifs
      · exact hlen1
      · intro row hrow
        obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.1 hrow
        rw [swapIdx_length]; exact hlen1 row₀ hrow₀
    have hsat2 : LinSys.Sat (ncols + 1) ρ sys2 ↔ LinSys.Sat (ncols + 1) ρ sys := by
      dsimp only [sys2]
      have hsat1 : LinSys.Sat (ncols + 1) ρ sys1 ↔ LinSys.Sat (ncols + 1) ρ sys := sat_swapRows ρ 0 rIdx sys
      split_ifs
      · exact hsat1
      · have hc_lt' : cIdx < ncols + 1 := by
          have := hlen (sys[rIdx]) (List.getElem_mem _); omega
        exact (sat_swapCols (Nat.zero_lt_succ _) hc_lt' ρ sys1 hlen1).trans hsat1
    cases hsys2 : sys2 with
    | nil =>
      have hne : sys2.length = sys.length := by
        dsimp only [sys2]
        split_ifs <;> simp [sys1, swapIdx_length, swapCols]
      rw [hsys2] at hne; simp at hne; omega
    | cons hd rest =>
      obtain ⟨r0, rhs0⟩ := hd
      dsimp only
      have hr0_len : r0.length = ncols + 1 := hlen2 (r0, rhs0) (hsys2 ▸ List.mem_cons_self ..)
      have hpivot_val : (r0.headD 0).natAbs = a := by
        have h0_lt : 0 < sys2.length := by rw [hsys2]; exact Nat.zero_lt_succ _
        have hsys2_0 : sys2[0] = (r0, rhs0) := by simp [hsys2]
        have h1 : (sys1[0]'(by rw [swapIdx_length]; omega)) = sys[rIdx] := by
          rw [swapIdx_getElem_eq sys (by omega) hr_lt 0 (by omega)]
          by_cases hr0 : 0 = rIdx <;> simp [hr0]
        have h2 : r0[0]'(by omega) = (sys[rIdx]).1[cIdx]'hc_lt := by
          have hlen_sys2_0 : (sys2[0]'h0_lt).1.length = ncols + 1 := hlen2 _ (List.getElem_mem _)
          have hhead : (sys2[0]'h0_lt).1[0]'(by omega) = r0[0]'(by omega) := by
            simp [hsys2_0]
          rw [← hhead]
          dsimp only [sys2]
          split_ifs with hc0
          · have hc0' : cIdx = 0 := beq_iff_eq.1 hc0
            subst hc0'; simp [h1]
          · simp only [swapCols, List.getElem_map, h1]
            rw [swapIdx_getElem_eq (sys[rIdx]).1 (by rw [hlen _ (List.getElem_mem _)]; omega)
              hc_lt 0 (by rw [hlen _ (List.getElem_mem _)]; omega)]
            have hcne : (0 : ℕ) ≠ cIdx := fun h => hc0 (beq_iff_eq.2 h.symm)
            simp [hcne]
        cases hr0_eq : r0 with
        | nil => simp [hr0_eq] at hr0_len
        | cons c0 cs =>
          simp only [List.headD_cons]
          simp only [hr0_eq, List.getElem_cons_zero] at h2
          rw [h2, hval_a]
      have hc0_ne : r0.headD 0 ≠ 0 := fun h => by rw [h] at hpivot_val; simp at hpivot_val; omega
      simp only [Nat.add_sub_cancel]
      by_cases hclean : pivotClean ((r0, rhs0) :: rest) = true
      · rw [if_pos hclean]
        refine ⟨(r0.headD 0).natAbs, rhs0, rest.map (fun (r, rhs) => (r.drop 1, rhs)), rfl, ?_, ?_⟩
        · intro row hrow
          obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.1 hrow
          have := hlen2 row₀ (hsys2 ▸ List.mem_cons_of_mem _ hrow₀)
          simp [this]
        · rw [← hsat2, hsys2]
          exact sat_of_pivotClean ρ r0 rhs0 rest (hsys2 ▸ hlen2) hclean
      · rw [if_neg hclean]
        set sys3 := (r0, rhs0) :: reduceRows r0 rhs0 rest
        set c0 := r0.headD 0
        set sys4 := reduceColsLoop ncols 1 c0 r0 sys3
        have hlen_sub : ∀ (a b : List ℤ), a.length = ncols + 1 → b.length = ncols + 1 →
            (ZLin.sub a b).length = ncols + 1 := by
          have hadd : ∀ (x y : List ℤ), (ZLin.add x y).length = max x.length y.length := by
            intro x
            induction x with
            | nil => intro y; simp [ZLin.add]
            | cons a as ih => intro y; cases y <;> simp [ZLin.add, ih]
          have hsmul : ∀ (z : ℤ) (x : List ℤ), (ZLin.smul z x).length = x.length := by
            intro z x; induction x with | nil => rfl | cons a as ih => simp [ZLin.smul, ih]
          intro a b ha hb
          rw [ZLin.sub, ZLin.neg, hadd, hsmul, ha, hb, max_self]
        have hlen3 : ∀ row ∈ sys3, row.1.length = ncols + 1 := by
          intro row hrow
          rcases List.mem_cons.1 hrow with rfl | hmem
          · exact hr0_len
          · unfold reduceRows at hmem
            cases hr0_eq : r0 with
            | nil => simp [hr0_eq] at hr0_len
            | cons d0 ds =>
              simp only [hr0_eq] at hmem
              have hd0_ne : (d0 == 0) = false := beq_false_of_ne (by simpa [hr0_eq, c0] using hc0_ne)
              simp only [hd0_ne, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hmem
              obtain ⟨row₀, hrow₀, rfl⟩ := hmem
              have hrow₀_len := hlen2 row₀ (hsys2 ▸ List.mem_cons_of_mem _ hrow₀)
              split_ifs
              · exact hrow₀_len
              · refine hlen_sub row₀.1 (ZLin.smul _ (d0 :: ds)) hrow₀_len ?_
                have hsm : ∀ (z : ℤ) (x : List ℤ), (ZLin.smul z x).length = x.length := by
                  intro z x; induction x with | nil => rfl | cons a as ih => simp [ZLin.smul, ih]
                rw [hsm, ← hr0_eq, hr0_len]
        have hsat3 : LinSys.Sat (ncols + 1) ρ sys3 ↔ LinSys.Sat (ncols + 1) ρ sys2 := by
          rw [hsys2]; exact sat_reduceRows ρ r0 rhs0 rest
        have hsat4 : LinSys.Sat (ncols + 1) ρ sys4 ↔ LinSys.Sat (ncols + 1) ρ sys3 :=
          sat_reduceColsLoop ρ c0 r0 ncols 1 (Nat.zero_lt_one) (by omega) sys3 hlen3
        have hspec4 := reduceColsLoop_spec c0 r0 ncols 1 (Nat.zero_lt_one) sys3
        have hlen4 : ∀ row ∈ sys4, row.1.length = ncols + 1 := by
          intro row hrow
          obtain ⟨row₀, hrow₀, hl, -⟩ := hspec4.2.1 row hrow
          exact hl.trans (hlen3 row₀ hrow₀)
        have hsys4_ne : 0 < sys4.length := by rw [hspec4.1]; simp [sys3]
        by_cases hclean4 : pivotClean sys4 = true
        · rw [if_pos hclean4]
          cases hsys4 : sys4 with
          | nil => rw [hsys4] at hsys4_ne; simp at hsys4_ne
          | cons hd4 rest4 =>
            obtain ⟨r0', rhs0'⟩ := hd4
            refine ⟨(r0'.headD 0).natAbs, rhs0', rest4.map (fun (r, rhs) => (r.drop 1, rhs)),
              rfl, ?_, ?_⟩
            · intro row hrow
              obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.1 hrow
              have := hlen4 row₀ (hsys4 ▸ List.mem_cons_of_mem _ hrow₀)
              simp [this]
            · rw [← hsat2, ← hsat3, ← hsat4, hsys4]
              exact sat_of_pivotClean ρ r0' rhs0' rest4 (hsys4 ▸ hlen4) (hsys4 ▸ hclean4)
        · rw [if_neg hclean4]
          -- `pivotClean sys4 = false`: show `sys4` has a nonzero entry with `natAbs < a`!
          have hex_lt : ∃ row ∈ sys4, ∃ c ∈ row.1, c ≠ 0 ∧ c.natAbs < a := by
            cases hsys4 : sys4 with
            | nil => rw [hsys4] at hsys4_ne; simp at hsys4_ne
            | cons hd4 rest4 =>
              obtain ⟨r0', rhs0'⟩ := hd4
              rw [hsys4] at hclean4
              simp only [pivotClean, Bool.and_eq_true, not_and] at hclean4
              by_cases hrow0_clean : (r0'.drop 1).all (· == 0) = true
              · have hrest_not := hclean4 hrow0_clean
                simp only [List.all_eq_true, not_forall, beq_iff_eq] at hrest_not
                obtain ⟨row4, hrow4_mem, hrow4_ne⟩ := hrest_not
                have hrow4_in : row4 ∈ sys4 := hsys4 ▸ List.mem_cons_of_mem _ hrow4_mem
                -- Find the corresponding row in `sys3` (actually in `reduceRows r0 rhs0 rest`,
                -- wait: `row4` has `row4.1.headD 0 = row3.1.headD 0` for some `row3 ∈ sys3`,
                -- and `row4` is at index `≥ 1` so `row3 ∈ reduceRows r0 rhs0 rest`!)
                -- Let's show `row4.1.headD 0` is a remainder mod `c0`!
                have hrest3_hd : ∀ row ∈ reduceRows r0 rhs0 rest,
                    (row.1.headD 0).natAbs < a := by
                  intro row hrow
                  unfold reduceRows at hrow
                  cases hr0_eq : r0 with
                  | nil => simp [hr0_eq] at hr0_len
                  | cons d0 ds =>
                    have hd0_eq : d0 = c0 := by simp [c0, hr0_eq]
                    have hd0_ne : (d0 == 0) = false := beq_false_of_ne (hd0_eq ▸ hc0_ne)
                    simp only [hr0_eq, hd0_ne, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hrow
                    obtain ⟨⟨r, rhs⟩, hrmem, rfl⟩ := hrow
                    dsimp only
                    split_ifs with hq
                    · have hq0 : r.headD 0 / d0 = 0 := beq_iff_eq.1 hq
                      have hsub : r.headD 0 - r.headD 0 / d0 * d0 = r.headD 0 := by rw [hq0]; simp
                      rw [← hsub, ← hpivot_val, ← hd0_eq]
                      exact sub_tdiv_mul_natAbs_lt (r.headD 0) d0 (hd0_eq ▸ hc0_ne)
                    · cases r with
                      | nil =>
                        have := hlen2 ([], rhs) (hsys2 ▸ List.mem_cons_of_mem _ hrmem)
                        simp at this
                      | cons x xs =>
                        simp only [ZLin.sub, ZLin.neg, ZLin.smul, ZLin.add, List.headD_cons]
                        rw [← hpivot_val, ← hd0_eq]
                        have heq : x + -1 * ((x / d0) * d0) = x - x / d0 * d0 := by ring
                        rw [heq]
                        exact sub_tdiv_mul_natAbs_lt x d0 (hd0_eq ▸ hc0_ne)
                -- Now relate `row4 ∈ rest4` to a row in `reduceRows r0 rhs0 rest`!
                -- Wait: `reduceColsLoop` is a `List.map`, so the tail of `sys4` maps from the tail of `sys3`!
                have htail_hd : ∀ (k j : ℕ) (hj0 : 0 < j) (s : LinSys) (i : ℕ)
                    (hi : i < (reduceColsLoop k j c0 r0 s).length),
                    ((reduceColsLoop k j c0 r0 s)[i]'hi).1.headD 0 =
                      (s[i]'(by rw [← (reduceColsLoop_spec c0 r0 k j hj0 s).1]; exact hi)).1.headD 0 := by
                  intro k
                  induction k with
                  | zero => intro j _ s i hi; rfl
                  | succ k ihk =>
                    intro j hj0 s i hi
                    unfold reduceColsLoop
                    dsimp only
                    rw [ihk (j + 1) (by omega)]
                    split_ifs
                    · rfl
                    · simp only [addCol0, List.getElem_map]
                      exact addCol0ToRow_headD j hj0 _ _
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hrow4_mem
                have hidx1 : idx + 1 < sys4.length := by rw [hsys4]; simp; omega
                have hhd_eq := htail_hd ncols 1 (Nat.zero_lt_one) sys3 (idx + 1) hidx1
                have hget4 : (sys4[idx + 1]'hidx1) = rest4[idx]'hidx := by simp [hsys4]
                have hget3 : (sys3[idx + 1]'(by rw [← hspec4.1]; exact hidx1)) ∈
                    reduceRows r0 rhs0 rest := by
                  simp only [sys3, List.getElem_cons_succ]
                  exact List.getElem_mem _
                have hlt_a : (rest4[idx].1.headD 0).natAbs < a := by
                  rw [← hget4, hhd_eq]
                  exact hrest3_hd _ hget3
                have hr4_len := hlen4 (rest4[idx]) hrow4_in
                cases hr4 : (rest4[idx]).1 with
                | nil => simp [hr4] at hr4_len
                | cons x xs =>
                  refine ⟨rest4[idx], List.mem_cons_of_mem _ (List.getElem_mem _), x, by simp [hr4], ?_, ?_⟩
                  · simpa [hr4] using hrow4_ne
                  · simpa [hr4] using hlt_a
              · -- Some entry in `r0'.drop 1` is nonzero!
                simp only [List.all_eq_true, not_forall, beq_iff_eq] at hrow0_clean
                obtain ⟨x, hx_mem, hx_ne⟩ := hrow0_clean
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hx_mem
                have hr0'_len : r0'.length = ncols + 1 := hlen4 (r0', rhs0') (hsys4 ▸ List.mem_cons_self ..)
                have hidx_lt : idx + 1 < r0'.length := by simp at hidx; omega
                have hget_drop : (r0'.drop 1)[idx]'hidx = r0'[idx + 1]'hidx_lt := by
                  simp [Nat.add_comm]
                have h0_3 : 0 < sys3.length := by simp [sys3]
                have hm_3 : idx + 1 < (sys3[0]'h0_3).1.length := by simp [sys3, hr0_len]; omega
                have hm_4 : idx + 1 < (sys4[0]'hsys4_ne).1.length := by simp [hsys4, hr0'_len]; omega
                have hval4 := (hspec4.2.2 h0_3 hsys4_ne (idx + 1) hm_3).2 hm_4
                have hcond : 1 ≤ idx + 1 ∧ idx + 1 < 1 + ncols := by omega
                simp only [hcond, and_self, ↓reduceIte, sys3, List.getElem_cons_zero] at hval4
                have hget_r0 : r0.getD (idx + 1) 0 = r0[idx + 1]'(by omega) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
                rw [hget_r0] at hval4
                have hget_r0' : (sys4[0]'hsys4_ne).1[idx + 1]'hm_4 = r0'[idx + 1]'hidx_lt := by
                  simp [hsys4]
                rw [hget_r0'] at hval4
                refine ⟨(r0', rhs0'), List.mem_cons_self .., r0'[idx + 1]'hidx_lt,
                  List.getElem_mem _, by rwa [← hget_drop], ?_⟩
                rw [hval4, ← hpivot_val]
                have heq : r0[idx + 1]'(by omega) + -(r0[idx + 1]'(by omega) / c0) * r0.headD 0 =
                    r0[idx + 1]'(by omega) - r0[idx + 1]'(by omega) / c0 * c0 := by
                  simp [c0]; ring
                rw [heq]
                exact sub_tdiv_mul_natAbs_lt _ c0 hc0_ne
          -- Therefore `findMinPivot sys4 = some (a', r', c')` with `a' < a ≤ fuel + 1`, so `a' ≤ fuel`!
          cases hfp4 : findMinPivot sys4 with
          | none =>
            have hall0 := findMinPivot_spec sys4
            rw [hfp4] at hall0
            obtain ⟨row, hrow, c, hc, hc_ne, -⟩ := hex_lt
            exact absurd (hall0 row hrow c hc) hc_ne
          | some p4 =>
            obtain ⟨a', r', c'⟩ := p4
            have hspec4' := findMinPivot_spec sys4
            rw [hfp4] at hspec4'
            obtain ⟨row, hrow, c, hc, hc_ne, hlt_a⟩ := hex_lt
            have ha'_le : a' ≤ c.natAbs := hspec4'.2.2.2.2 row hrow c hc hc_ne
            obtain ⟨d, rhs0', subSys, hres, hsub_len, hsat_ih⟩ :=
              ih ncols sys4 hlen4 a' r' c' hfp4 (by omega)
            refine ⟨d, rhs0', subSys, hres, hsub_len, ?_⟩
            rw [← hsat2, ← hsat3, ← hsat4, hsat_ih]

theorem snfCols_iff {A : Type*} [AddCommGroup A] (ρ : ℕ → A) :
    ∀ (ncols : ℕ) (sys : LinSys) (hlen : ∀ row ∈ sys, row.1.length = ncols),
      (snfCols ncols sys).eval ρ ↔ LinSys.Sat ncols ρ sys
  | 0, sys, hlen => by
    simp only [snfCols, PP.eval, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, DivAtom.eval, zero_smul, LinSys.Sat]
    constructor
    · intro h
      refine ⟨[], rfl, fun row hrow => ?_⟩
      have hr0 : row.1 = [] := List.eq_nil_of_length_eq_zero (hlen row hrow)
      rw [hr0, evalRow_nil_left]
      exact (h row hrow).choose_spec
    · rintro ⟨v, -, hsat⟩ row hmem
      refine ⟨0, ?_⟩
      have hr0 : row.1 = [] := List.eq_nil_of_length_eq_zero (hlen row hmem)
      simpa [hr0, evalRow_nil_left] using hsat row hmem
  | ncols + 1, sys, hlen => by
    unfold snfCols
    cases hfp : findMinPivot sys with
    | none =>
      have hall0 := findMinPivot_spec sys
      rw [hfp] at hall0
      simp only [PP.eval, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, DivAtom.eval, zero_smul, LinSys.Sat]
      constructor
      · intro h
        refine ⟨List.replicate (ncols + 1) 0, List.length_replicate, fun row hrow => ?_⟩
        rw [evalRow_zero_row _ row.1 (hall0 row hrow)]
        exact (h row hrow).choose_spec
      · rintro ⟨v, -, hsat⟩ row hmem
        refine ⟨0, ?_⟩
        have := hsat row hmem
        rwa [evalRow_zero_row v row.1 (hall0 row hmem)] at this
    | some p =>
      obtain ⟨a, r, c⟩ := p
      obtain ⟨d, rhs0, subSys, hclean, hsub_len, hsat⟩ :=
        cleanPivot_spec ρ a ncols sys hlen a r c hfp le_rfl
      dsimp only
      rw [hclean, hsat]
      simp only [PP.eval, List.mem_cons, forall_eq_or_imp, DivAtom.eval]
      exact and_congr Iff.rfl (snfCols_iff ρ ncols subSys hsub_len)

theorem elimExPP_iff {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (φ : PP) :
    (elimExPP φ).eval ρ ↔ ∃ x : A, φ.eval (cons x ρ) := by
  unfold elimExPP
  set sys : LinSys := (List.finRange φ.length).map fun i =>
    let a := φ[i.val]
    let row : List ℤ := (a.2.head) ::
      (List.finRange φ.length).map fun j => if j == i then -(a.1 : ℤ) else 0
    (row, a.2.tail.neg)
  have hlen : ∀ row ∈ sys, row.1.length = φ.length + 1 := by
    intro row hrow
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
    simp
  rw [snfCols_iff ρ (φ.length + 1) sys hlen]
  have heval_row : ∀ (i : Fin φ.length) (x : A) (ys : List A) (hys : ys.length = φ.length),
      evalRow ((φ[i.val]).2.head ::
        (List.finRange φ.length).map fun j => if j == i then -((φ[i.val]).1 : ℤ) else 0) (x :: ys) =
      (φ[i.val]).2.head • x - (φ[i.val]).1 • ys[i.val]'(hys.symm ▸ i.isLt) := by
    intro i x ys hys
    have hsum : ∀ (r : List ℤ) (v : List A) (hrv : r.length = v.length),
        evalRow r v = ∑ k : Fin v.length, r[k.val]'(by omega) • v[k.val] := by
      intro r v hrv
      induction r generalizing v with
      | nil =>
        cases v with
        | nil => simp [evalRow]
        | cons _ _ => simp at hrv
      | cons c cs ih =>
        cases v with
        | nil => simp at hrv
        | cons b bs =>
          simp only [evalRow, List.length_cons, Fin.sum_univ_succ]
          exact congrArg (c • b + ·) (ih bs (by simpa using hrv))
    simp only [evalRow]
    rw [hsum _ ys (by simp [hys])]
    have hterm : ∀ k : Fin ys.length,
        ((List.finRange φ.length).map fun j => if j == i then -((φ[i.val]).1 : ℤ) else 0)[k.val]'(by
          simp; omega) • ys[k.val] =
        if k = i.cast hys.symm then -((φ[i.val]).1 • ys[k.val]) else 0 := by
      intro k
      simp only [List.getElem_map, List.getElem_finRange]
      by_cases hki : (⟨k.val, hys ▸ k.isLt⟩ : Fin φ.length) = i
      · have hki' : k = i.cast hys.symm := Fin.ext (congrArg (Fin.val (n := φ.length)) hki)
        simp [hki, hki', neg_zsmul, natCast_zsmul]
      · have hki' : k ≠ i.cast hys.symm := fun h =>
          hki (Fin.ext (congrArg (Fin.val (n := ys.length)) h))
        simp [hki, hki']
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_add_neg]
    rfl
  constructor
  · rintro ⟨v, hv, hsat⟩
    cases v with
    | nil => simp at hv
    | cons x ys =>
      have hys : ys.length = φ.length := by simpa using hv
      refine ⟨x, fun a ha => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      have h1 := hsat _ (List.mem_map.2 ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩)
      dsimp only at h1
      rw [heval_row ⟨i, hi⟩ x ys hys, ZLin.eval_neg] at h1
      refine ⟨ys[i]'(hys.symm ▸ hi), ?_⟩
      rw [ZLin.eval_cons_eq]
      have : (φ[i]).2.head • x + (φ[i]).2.tail.eval ρ = (φ[i]).1 • ys[i]'(hys.symm ▸ hi) := by
        have h2 := congrArg (· + (φ[i]).1 • ys[i]'(hys.symm ▸ hi) + (φ[i]).2.tail.eval ρ) h1
        abel_nf at h2 ⊢
        exact h2
      exact this.symm
  · rintro ⟨x, hx⟩
    have hpick : ∀ i : Fin φ.length, ∃ y : A, (φ[i.val]).1 • y = (φ[i.val]).2.eval (cons x ρ) :=
      fun i => hx _ (List.getElem_mem _)
    choose yf hyf using hpick
    let ys : List A := (List.finRange φ.length).map yf
    have hys : ys.length = φ.length := by simp [ys]
    refine ⟨x :: ys, by simp [hys], fun row hrow => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
    dsimp only
    rw [heval_row i x ys hys, ZLin.eval_neg]
    have hys_i : ys[i.val]'(hys.symm ▸ i.isLt) = yf i := by simp [ys]
    rw [hys_i, hyf i, ZLin.eval_cons_eq]
    abel

end SNF

/-! ### Subgroup indices, B. H. Neumann's lemma, and inclusion-exclusion -/

section Neumann

/-- The index `[H : H ∩ K]` as an `ENat` (`⊤` when infinite). -/
noncomputable def addSubgroupIndex {A : Type*} [AddCommGroup A] (H K : AddSubgroup A) : ℕ∞ :=
  ENat.card (H ⧸ K.addSubgroupOf H)

theorem addSubgroupIndex_pos {A : Type*} [AddCommGroup A] (H K : AddSubgroup A) :
    0 < addSubgroupIndex H K := by
  unfold addSubgroupIndex
  haveI : Nonempty (H ⧸ K.addSubgroupOf H) := ⟨0⟩
  exact ENat.card_pos

theorem addSubgroupIndex_ne_zero {A : Type*} [AddCommGroup A] (H K : AddSubgroup A) :
    addSubgroupIndex H K ≠ 0 := ne_of_gt (addSubgroupIndex_pos H K)

theorem addSubgroupIndex_top {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    addSubgroupIndex H ⊤ = 1 := by
  unfold addSubgroupIndex
  have hsub : (⊤ : AddSubgroup A).addSubgroupOf H = ⊤ := by ext x; simp
  rw [hsub]
  haveI : Unique (H ⧸ (⊤ : AddSubgroup H)) :=
    { default := 0
      uniq := fun a => QuotientAddGroup.induction_on a fun x =>
        (QuotientAddGroup.eq).2 trivial }
  exact ENat.card_eq_one_iff_unique.2 ⟨inferInstance⟩

theorem addSubgroupIndex_eq_one_iff {A : Type*} [AddCommGroup A] (H K : AddSubgroup A) :
    addSubgroupIndex H K = 1 ↔ H ≤ K := by
  unfold addSubgroupIndex
  rw [ENat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨huniq⟩ x hx
    have heq : (QuotientAddGroup.mk (0 : H) : H ⧸ K.addSubgroupOf H) =
        QuotientAddGroup.mk ⟨x, hx⟩ := Subsingleton.elim _ _
    have h0 := (QuotientAddGroup.eq).1 heq
    simpa [AddSubgroup.mem_addSubgroupOf] using h0
  · intro hHK
    refine ⟨{ default := 0, uniq := fun a => QuotientAddGroup.induction_on a fun x =>
      (QuotientAddGroup.eq).2 ?_ }⟩
    have : -x + 0 = -x := by abel
    rw [this]
    exact K.neg_mem (hHK x.2)

theorem enat_mul_ne_top {a b : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a * b ≠ ⊤ := by
  rw [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb, ← Nat.cast_mul]
  exact ENat.coe_ne_top _

theorem list_prod_enat_ne_top : ∀ (L : List ℕ∞), (∀ x ∈ L, x ≠ ⊤) → L.prod ≠ ⊤
  | [], _ => by simp
  | x :: rest, h => by
    simp only [List.prod_cons]
    exact enat_mul_ne_top (h x (List.mem_cons_self ..))
      (list_prod_enat_ne_top rest fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem addSubgroupIndex_anti {A : Type*} [AddCommGroup A] {H K₁ K₂ : AddSubgroup A}
    (h : K₁ ≤ K₂) : addSubgroupIndex H K₂ ≤ addSubgroupIndex H K₁ := by
  unfold addSubgroupIndex
  have hle : K₁.addSubgroupOf H ≤ K₂.addSubgroupOf H := fun x hx => h hx
  let f : H ⧸ K₁.addSubgroupOf H → H ⧸ K₂.addSubgroupOf H :=
    QuotientAddGroup.map (K₁.addSubgroupOf H) (K₂.addSubgroupOf H) (AddMonoidHom.id H)
      (by simpa using hle)
  have hsurj : Function.Surjective f := fun q => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  obtain ⟨g, hg⟩ := hsurj.hasRightInverse
  exact ENat.card_le_card_of_injective (f := g) fun y₁ y₂ heq => by
    rw [← hg y₁, ← hg y₂, heq]

theorem addSubgroupIndex_mul_tower {A : Type*} [AddCommGroup A] (H D K : AddSubgroup A)
    (hDH : D ≤ H) :
    addSubgroupIndex H (D ⊓ K) = addSubgroupIndex H D * addSubgroupIndex D K := by
  classical
  unfold addSubgroupIndex
  have hle : (D ⊓ K).addSubgroupOf H ≤ D.addSubgroupOf H := fun x hx => hx.1
  let f : H ⧸ (D ⊓ K).addSubgroupOf H → H ⧸ D.addSubgroupOf H :=
    QuotientAddGroup.map _ _ (AddMonoidHom.id H) (by simpa using hle)
  have hfib : ∀ q : H ⧸ D.addSubgroupOf H,
      Nonempty ({x : H ⧸ (D ⊓ K).addSubgroupOf H // f x = q} ≃ (D ⧸ K.addSubgroupOf D)) := by
    intro q
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective q
    let inc : D →+ H ⧸ (D ⊓ K).addSubgroupOf H :=
      (QuotientAddGroup.mk' ((D ⊓ K).addSubgroupOf H)).comp (AddSubgroup.inclusion hDH)
    let liftInc : D ⧸ K.addSubgroupOf D →+ H ⧸ (D ⊓ K).addSubgroupOf H :=
      QuotientAddGroup.lift (K.addSubgroupOf D) inc (fun d hd => by
        exact (QuotientAddGroup.eq_zero_iff _).2 ⟨d.2, hd⟩)
    have hdiffD : ∀ (y : H ⧸ (D ⊓ K).addSubgroupOf H),
        f y = QuotientAddGroup.mk x₀ → (Quotient.out y - x₀).1 ∈ D := by
      intro y hy
      have h1 : f (QuotientAddGroup.mk (Quotient.out y)) = QuotientAddGroup.mk x₀ := by
        simpa [Quotient.out_eq'] using hy
      have h2 : QuotientAddGroup.mk (Quotient.out y) = (QuotientAddGroup.mk x₀ : H ⧸ D.addSubgroupOf H) := h1
      have h3 : -x₀ + Quotient.out y ∈ D.addSubgroupOf H := (QuotientAddGroup.eq).1 h2.symm
      simpa [AddSubgroup.mem_addSubgroupOf, sub_eq_add_neg, add_comm] using h3
    refine ⟨{
      toFun := fun ⟨y, hy⟩ => QuotientAddGroup.mk ⟨(Quotient.out y - x₀).1, hdiffD y hy⟩
      invFun := fun z => ⟨QuotientAddGroup.mk x₀ + liftInc z, by
        induction z using QuotientAddGroup.induction_on with
        | H d =>
          change f (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩)) = QuotientAddGroup.mk x₀
          change (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩) : H ⧸ D.addSubgroupOf H) =
            QuotientAddGroup.mk x₀
          rw [QuotientAddGroup.eq]
          change -(x₀ + ⟨d.1, hDH d.2⟩) + x₀ ∈ D.addSubgroupOf H
          have : (-(x₀ + (⟨d.1, hDH d.2⟩ : H)) + x₀).1 = -d.1 := by simp
          simp only [AddSubgroup.mem_addSubgroupOf, this]
          exact D.neg_mem d.2⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        change QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (Quotient.out y - x₀) = y
        have hmk : (QuotientAddGroup.mk x₀ : H ⧸ (D ⊓ K).addSubgroupOf H) +
            QuotientAddGroup.mk (Quotient.out y - x₀) =
            QuotientAddGroup.mk (x₀ + (Quotient.out y - x₀)) := rfl
        rw [hmk, add_sub_cancel]
        exact Quotient.out_eq' y
      right_inv := fun z => by
        induction z using QuotientAddGroup.induction_on with
        | H d =>
          dsimp only
          rw [QuotientAddGroup.eq]
          have hmem : Quotient.out (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩) :
              H ⧸ (D ⊓ K).addSubgroupOf H) - (x₀ + ⟨d.1, hDH d.2⟩) ∈ (D ⊓ K).addSubgroupOf H := by
            have heq : (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩) : H ⧸ (D ⊓ K).addSubgroupOf H) =
                QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩))) :=
              (Quotient.out_eq' _).symm
            have h := (QuotientAddGroup.eq).1 heq
            simpa [sub_eq_add_neg, add_comm] using h
          have hK : (Quotient.out (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩) :
              H ⧸ (D ⊓ K).addSubgroupOf H) - (x₀ + ⟨d.1, hDH d.2⟩)).1 ∈ K := hmem.2
          have heq2 : QuotientAddGroup.mk x₀ + liftInc (QuotientAddGroup.mk d) =
              (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩) : H ⧸ (D ⊓ K).addSubgroupOf H) := rfl
          change (-(Quotient.out (QuotientAddGroup.mk x₀ + liftInc (QuotientAddGroup.mk d)) - x₀).1 + d.1) ∈ K
          rw [heq2]
          have : -(Quotient.out (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩) :
              H ⧸ (D ⊓ K).addSubgroupOf H) - x₀).1 + d.1 =
              -((Quotient.out (QuotientAddGroup.mk (x₀ + ⟨d.1, hDH d.2⟩) :
                H ⧸ (D ⊓ K).addSubgroupOf H) - (x₀ + ⟨d.1, hDH d.2⟩)).1) := by
            simp [sub_eq_add_neg]; abel
          rw [this]
          exact K.neg_mem hK }⟩
  let e : (H ⧸ (D ⊓ K).addSubgroupOf H) ≃ (H ⧸ D.addSubgroupOf H) × (D ⧸ K.addSubgroupOf D) :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun q => (hfib q).some).trans (Equiv.sigmaEquivProd _ _))
  rw [ENat.card_congr e, ENat.card_prod]

theorem addSubgroupIndex_inf_le_mul {A : Type*} [AddCommGroup A] (H K₁ K₂ : AddSubgroup A) :
    addSubgroupIndex H (K₁ ⊓ K₂) ≤ addSubgroupIndex H K₁ * addSubgroupIndex H K₂ := by
  unfold addSubgroupIndex
  let φ : H ⧸ (K₁ ⊓ K₂).addSubgroupOf H → (H ⧸ K₁.addSubgroupOf H) × (H ⧸ K₂.addSubgroupOf H) :=
    QuotientAddGroup.lift ((K₁ ⊓ K₂).addSubgroupOf H)
      ((QuotientAddGroup.mk' (K₁.addSubgroupOf H)).prod (QuotientAddGroup.mk' (K₂.addSubgroupOf H)))
      (fun x hx => by
        exact Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 hx.1)
          ((QuotientAddGroup.eq_zero_iff _).2 hx.2))
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      induction b using QuotientAddGroup.induction_on with
      | H y =>
        have hab' : (QuotientAddGroup.mk x : H ⧸ K₁.addSubgroupOf H) = QuotientAddGroup.mk y ∧
            (QuotientAddGroup.mk x : H ⧸ K₂.addSubgroupOf H) = QuotientAddGroup.mk y :=
          Prod.mk.inj hab
        have h1 : -x + y ∈ K₁.addSubgroupOf H := (QuotientAddGroup.eq).1 hab'.1
        have h2 : -x + y ∈ K₂.addSubgroupOf H := (QuotientAddGroup.eq).1 hab'.2
        exact (QuotientAddGroup.eq).2 ⟨h1, h2⟩
  calc ENat.card (H ⧸ (K₁ ⊓ K₂).addSubgroupOf H)
      ≤ ENat.card ((H ⧸ K₁.addSubgroupOf H) × (H ⧸ K₂.addSubgroupOf H)) :=
        ENat.card_le_card_of_injective hφ_inj
    _ = ENat.card (H ⧸ K₁.addSubgroupOf H) * ENat.card (H ⧸ K₂.addSubgroupOf H) :=
        ENat.card_prod _ _

open Classical in
/-- B. H. Neumann's Lemma (Part 1): if a group `G` is covered by finitely many cosets of subgroups,
at least one subgroup has finite index in `G`. -/
theorem neumann_exists_finite_index {A : Type*} [AddCommGroup A] (G : AddSubgroup A) :
    ∀ (m : ℕ) (cs : List (A × AddSubgroup A)),
      (cs.map Prod.snd).toFinset.card ≤ m →
      (∀ x ∈ G, ∃ p ∈ cs, x - p.1 ∈ p.2) →
      ∃ p ∈ cs, addSubgroupIndex G p.2 ≠ ⊤ := by
  classical
  intro m
  induction m with
  | zero =>
    intro cs hcard hcov
    have hcs : cs = [] := by
      cases cs with
      | nil => rfl
      | cons p rest =>
        have hmem : p.2 ∈ ((p :: rest).map Prod.snd).toFinset := by simp
        have hpos : 0 < ((p :: rest).map Prod.snd).toFinset.card :=
          Finset.card_pos.2 ⟨p.2, hmem⟩
        omega
    obtain ⟨p, hp, -⟩ := hcov 0 G.zero_mem
    simp [hcs] at hp
  | succ m ih =>
    intro cs hcard hcov
    by_contra hall_inf
    push Not at hall_inf
    cases cs with
    | nil =>
      obtain ⟨p, hp, -⟩ := hcov 0 G.zero_mem
      simp at hp
    | cons p₀ rest =>
      set H := p₀.2
      have hH_inf : addSubgroupIndex G H = ⊤ := hall_inf p₀ (List.mem_cons_self ..)
      -- Split `p₀ :: rest` into cosets of `H` (`same`) and cosets of other subgroups (`other`)
      let same := (p₀ :: rest).filter fun p => decide (p.2 = H)
      let other := (p₀ :: rest).filter fun p => !decide (p.2 = H)
      -- Since `[G : G ∩ H] = ⊤`, there is a `g ∈ G` not in any coset of `same`!
      have hex_g : ∃ g ∈ G, ∀ p ∈ same, g - p.1 ∉ H := by
        let hits : Finset (G ⧸ H.addSubgroupOf G) :=
          same.toFinset.biUnion fun p =>
            if h : ∃ a ∈ G, a - p.1 ∈ H then {QuotientAddGroup.mk ⟨h.choose, h.choose_spec.1⟩}
            else ∅
        have hinf : Infinite (G ⧸ H.addSubgroupOf G) :=
          ENat.card_eq_top.1 hH_inf
        obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset hits
        obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
        refine ⟨g, hg, fun p hp hgp => hq ?_⟩
        refine Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, ?_⟩
        have hex : ∃ a ∈ G, a - p.1 ∈ H := ⟨g, hg, hgp⟩
        rw [dif_pos hex, Finset.mem_singleton, QuotientAddGroup.eq]
        change (-(⟨g, hg⟩ : G) + ⟨hex.choose, hex.choose_spec.1⟩).1 ∈ H
        have h1 : hex.choose - p.1 ∈ H := hex.choose_spec.2
        have h2 : g - p.1 ∈ H := hgp
        have : -g + hex.choose = (hex.choose - p.1) - (g - p.1) := by abel
        change -g + hex.choose ∈ H
        rw [this]
        exact H.sub_mem h1 h2
      obtain ⟨g, hg, hg_miss⟩ := hex_g
      -- Every `x ∈ G` with `x - g ∈ H` must be covered by `other`!
      have hg_cov : ∀ h ∈ G, h ∈ H → ∃ q ∈ other, (g + h) - q.1 ∈ q.2 := by
        intro h hhG hhH
        obtain ⟨q, hq, hxq⟩ := hcov (g + h) (G.add_mem hg hhG)
        by_cases hqH : q.2 = H
        · exfalso
          apply hg_miss q (List.mem_filter.2 ⟨hq, decide_eq_true hqH⟩)
          rw [hqH] at hxq
          have : g - q.1 = (g + h - q.1) - h := by abel
          rw [this]
          exact H.sub_mem hxq hhH
        · exact ⟨q, List.mem_filter.2 ⟨hq, by simp [hqH]⟩, hxq⟩
      -- Replace every coset `p ∈ same` (that meets `G`) by translates of `other`!
      let sameHit := same.filter fun p => decide (∃ a ∈ G, a - p.1 ∈ H)
      let translated : List (A × AddSubgroup A) :=
        sameHit.flatMap fun p =>
          if h : ∃ a ∈ G, a - p.1 ∈ H then
            other.map fun q => (h.choose - g + q.1, q.2)
          else []
      let cs' := other ++ translated
      have hsub_sub : (cs'.map Prod.snd).toFinset ⊆ ((p₀ :: rest).map Prod.snd).toFinset.erase H := by
        intro K hK
        simp only [cs', List.map_append, List.toFinset_append, Finset.mem_union,
          List.mem_toFinset, List.mem_map] at hK
        refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · rcases hK with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · have hq' := (List.mem_filter.1 hq).2
            simpa using hq'
          · simp only [translated, List.mem_flatMap] at hq
            obtain ⟨p, _, hq'⟩ := hq
            split_ifs at hq' with hex
            · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq'
              have hq₀' := (List.mem_filter.1 hq₀).2
              simpa using hq₀'
            · simp at hq'
        · rcases hK with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · exact List.mem_toFinset.2 (List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, rfl⟩)
          · simp only [translated, List.mem_flatMap] at hq
            obtain ⟨p, _, hq'⟩ := hq
            split_ifs at hq' with hex
            · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq'
              exact List.mem_toFinset.2 (List.mem_map.2 ⟨q₀, (List.mem_filter.1 hq₀).1, rfl⟩)
            · simp at hq'
      have hcard' : (cs'.map Prod.snd).toFinset.card ≤ m := by
        have hH_mem : H ∈ ((p₀ :: rest).map Prod.snd).toFinset := by simp [H]
        have hle := Finset.card_le_card hsub_sub
        rw [Finset.card_erase_of_mem hH_mem] at hle
        omega
      have hcov' : ∀ x ∈ G, ∃ p ∈ cs', x - p.1 ∈ p.2 := by
        intro x hx
        obtain ⟨p, hp, hxp⟩ := hcov x hx
        by_cases hpH : p.2 = H
        · have hp_same : p ∈ same := List.mem_filter.2 ⟨hp, decide_eq_true hpH⟩
          have hex : ∃ a ∈ G, a - p.1 ∈ H := ⟨x, hx, hpH ▸ hxp⟩
          have hp_hit : p ∈ sameHit := List.mem_filter.2 ⟨hp_same, decide_eq_true hex⟩
          have hdiff_G : x - hex.choose ∈ G := G.sub_mem hx hex.choose_spec.1
          have hdiff_H : x - hex.choose ∈ H := by
            have : x - hex.choose = (x - p.1) - (hex.choose - p.1) := by abel
            rw [this]
            exact H.sub_mem (hpH ▸ hxp) hex.choose_spec.2
          obtain ⟨q, hq, hgxq⟩ := hg_cov (x - hex.choose) hdiff_G hdiff_H
          refine ⟨(hex.choose - g + q.1, q.2), List.mem_append_right _ ?_, ?_⟩
          · refine List.mem_flatMap.2 ⟨p, hp_hit, ?_⟩
            rw [dif_pos hex]
            exact List.mem_map.2 ⟨q, hq, rfl⟩
          · have : x - (hex.choose - g + q.1) = g + (x - hex.choose) - q.1 := by abel
            rw [this]; exact hgxq
        · exact ⟨p, List.mem_append_left _ (List.mem_filter.2 ⟨hp, by simp [hpH]⟩), hxp⟩
      obtain ⟨q, hq, hq_fin⟩ := ih cs' hcard' hcov'
      have hq_orig : ∃ r ∈ p₀ :: rest, r.2 = q.2 := by
        rcases List.mem_append.1 hq with hq | hq
        · exact ⟨q, (List.mem_filter.1 hq).1, rfl⟩
        · obtain ⟨p, _, hq'⟩ := List.mem_flatMap.1 hq
          split_ifs at hq' with hex
          · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq'
            exact ⟨q₀, (List.mem_filter.1 hq₀).1, rfl⟩
          · simp at hq'
      obtain ⟨r, hr, hrq⟩ := hq_orig
      exact hq_fin (hrq ▸ hall_inf r hr)

/-- Infimum of a list of subgroups intersected with `H`. -/
def infSubgroups {A : Type*} [AddCommGroup A] (H : AddSubgroup A) : List (AddSubgroup A) → AddSubgroup A
  | [] => H
  | K :: rest => K ⊓ infSubgroups H rest

theorem infSubgroups_le {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    ∀ Ks : List (AddSubgroup A), infSubgroups H Ks ≤ H
  | [] => le_rfl
  | _ :: rest => inf_le_right.trans (infSubgroups_le H rest)

theorem infSubgroups_le_mem {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    ∀ (Ks : List (AddSubgroup A)) {K : AddSubgroup A}, K ∈ Ks → infSubgroups H Ks ≤ K
  | [], _, h => nomatch h
  | K₁ :: rest, K, h => by
    rcases List.mem_cons.1 h with rfl | hmem
    · exact inf_le_left
    · exact inf_le_right.trans (infSubgroups_le_mem H rest hmem)

theorem addSubgroupIndex_infSubgroups_le_prod {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    ∀ Ks : List (AddSubgroup A),
      addSubgroupIndex H (infSubgroups H Ks) ≤ (Ks.map fun K => addSubgroupIndex H K).prod
  | [] => by
    simp only [infSubgroups, List.map_nil, List.prod_nil]
    have : addSubgroupIndex H H = 1 := (addSubgroupIndex_eq_one_iff H H).2 le_rfl
    rw [this]
  | K :: rest => by
    simp only [infSubgroups, List.map_cons, List.prod_cons]
    exact (addSubgroupIndex_inf_le_mul H K (infSubgroups H rest)).trans
      (mul_le_mul' le_rfl (addSubgroupIndex_infSubgroups_le_prod H rest))

/-- B. H. Neumann's Lemma (Part 2): any cosets of infinite-index subgroups can be dropped from a
covering of `G`. -/
theorem neumann_drop_infinite {A : Type*} [AddCommGroup A] (G : AddSubgroup A)
    (cs : List (A × AddSubgroup A))
    (hcov : ∀ x ∈ G, ∃ p ∈ cs, x - p.1 ∈ p.2) :
    ∀ x ∈ G, ∃ p ∈ cs, addSubgroupIndex G p.2 ≠ ⊤ ∧ x - p.1 ∈ p.2 := by
  classical
  let F := cs.filter fun p => decide (addSubgroupIndex G p.2 ≠ ⊤)
  let I := cs.filter fun p => decide (addSubgroupIndex G p.2 = ⊤)
  let D := infSubgroups G (F.map Prod.snd)
  have hDG : D ≤ G := infSubgroups_le G _
  have hD_fin : addSubgroupIndex G D ≠ ⊤ := by
    have hle := addSubgroupIndex_infSubgroups_le_prod G (F.map Prod.snd)
    have hprod_ne : ((F.map Prod.snd).map fun K => addSubgroupIndex G K).prod ≠ ⊤ := by
      refine list_prod_enat_ne_top _ fun x hx => ?_
      obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hK
      exact of_decide_eq_true (List.mem_filter.1 hp).2
    exact ne_top_of_le_ne_top hprod_ne hle
  intro x hx
  by_contra hmiss
  push Not at hmiss
  -- Then the entire coset `x + D` misses `F`, so `D` is covered by translates of `I`!
  have hD_cov : ∀ d ∈ D, ∃ p ∈ I, d - (p.1 - x) ∈ p.2 := by
    intro d hd
    have hxd : x + d ∈ G := G.add_mem hx (hDG hd)
    obtain ⟨p, hp, hxp⟩ := hcov (x + d) hxd
    by_cases hfin : addSubgroupIndex G p.2 ≠ ⊤
    · exfalso
      have hpF : p ∈ F := List.mem_filter.2 ⟨hp, decide_eq_true hfin⟩
      have hDp : D ≤ p.2 := infSubgroups_le_mem G (F.map Prod.snd) (List.mem_map.2 ⟨p, hpF, rfl⟩)
      apply hmiss p hp hfin
      have : x - p.1 = (x + d - p.1) - d := by abel
      rw [this]
      exact p.2.sub_mem hxp (hDp hd)
    · push Not at hfin
      refine ⟨p, List.mem_filter.2 ⟨hp, decide_eq_true hfin⟩, ?_⟩
      have : d - (p.1 - x) = x + d - p.1 := by abel
      rwa [this]
  let I' := I.map fun p => (p.1 - x, p.2)
  have hI'_cov : ∀ d ∈ D, ∃ p ∈ I', d - p.1 ∈ p.2 := by
    intro d hd
    obtain ⟨p, hp, hdp⟩ := hD_cov d hd
    exact ⟨(p.1 - x, p.2), List.mem_map.2 ⟨p, hp, rfl⟩, hdp⟩
  obtain ⟨q, hq, hq_fin⟩ :=
    neumann_exists_finite_index D (I'.map Prod.snd).toFinset.card I' le_rfl hI'_cov
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  have hp_inf : addSubgroupIndex G p.2 = ⊤ := of_decide_eq_true (List.mem_filter.1 hp).2
  have hle : addSubgroupIndex G p.2 ≤ addSubgroupIndex G (D ⊓ p.2) :=
    addSubgroupIndex_anti inf_le_right
  rw [addSubgroupIndex_mul_tower G D p.2 hDG, hp_inf] at hle
  exact enat_mul_ne_top hD_fin hq_fin (top_unique hle)

/-- B. H. Neumann's Lemma (Part 3): if `G` is covered by `r` cosets, at least one subgroup has
index `≤ r` in `G`. -/
theorem neumann_exists_le_length {A : Type*} [AddCommGroup A] (G : AddSubgroup A)
    (cs : List (A × AddSubgroup A))
    (hcov : ∀ x ∈ G, ∃ p ∈ cs, x - p.1 ∈ p.2) :
    ∃ p ∈ cs, addSubgroupIndex G p.2 ≤ cs.length := by
  classical
  have hfin_cov := neumann_drop_infinite G cs hcov
  let F := cs.filter fun p => decide (addSubgroupIndex G p.2 ≠ ⊤)
  let D := infSubgroups G (F.map Prod.snd)
  have hDG : D ≤ G := infSubgroups_le G _
  have hD_fin : addSubgroupIndex G D ≠ ⊤ := by
    have hle := addSubgroupIndex_infSubgroups_le_prod G (F.map Prod.snd)
    have hprod_ne : ((F.map Prod.snd).map fun K => addSubgroupIndex G K).prod ≠ ⊤ := by
      refine list_prod_enat_ne_top _ fun x hx => ?_
      obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hK
      exact of_decide_eq_true (List.mem_filter.1 hp).2
    exact ne_top_of_le_ne_top hprod_ne hle
  -- `Q = G ⧸ D` is finite!
  have hQ_fin : Finite (G ⧸ D.addSubgroupOf G) := ENat.card_lt_top.1 (lt_top_iff_ne_top.2 hD_fin)
  letI : Fintype (G ⧸ D.addSubgroupOf G) := Fintype.ofFinite _
  -- Each `p ∈ F` covers at most `[G ∩ p.2 : D] = |Q| / [G : p.2]` elements of `Q`!
  let coverSet (p : A × AddSubgroup A) : Finset (G ⧸ D.addSubgroupOf G) :=
    Finset.univ.filter fun q => ∃ g : G, QuotientAddGroup.mk g = q ∧ g.1 - p.1 ∈ p.2
  have huniv : (Finset.univ : Finset (G ⧸ D.addSubgroupOf G)) =
      (Finset.univ : Finset (Fin F.length)).biUnion fun i => coverSet F[i.val] := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨p, hp, hfin, hgp⟩ := hfin_cov g.1 g.2
    have hpF : p ∈ F := List.mem_filter.2 ⟨hp, decide_eq_true hfin⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpF
    exact ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, g, rfl, hgp⟩⟩
  -- For each `i`, `(coverSet F[i]).card * [G : F[i].2].toNat ≤ Fintype.card Q`
  have hcard_bound : ∀ i : Fin F.length,
      (coverSet F[i.val]).card * (addSubgroupIndex G F[i.val].2).toNat ≤
        Fintype.card (G ⧸ D.addSubgroupOf G) := by
    intro i
    set p := F[i.val]
    have hpF : p ∈ F := List.getElem_mem _
    have hp_fin : addSubgroupIndex G p.2 ≠ ⊤ := of_decide_eq_true (List.mem_filter.1 hpF).2
    have hDp : D ≤ p.2 := infSubgroups_le_mem G (F.map Prod.snd) (List.mem_map.2 ⟨p, hpF, rfl⟩)
    by_cases hne : (coverSet p).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      obtain ⟨g₀, -, hg₀⟩ := (Finset.mem_filter.1 hq₀).2
      -- Map `coverSet p` injectively into `(G ⊓ p.2) ⧸ D.addSubgroupOf (G ⊓ p.2)`!
      let H := G ⊓ p.2
      have hDH : D ≤ H := le_inf hDG hDp
      have hHG : H ≤ G := inf_le_left
      have hQ_eq : (Fintype.card (G ⧸ D.addSubgroupOf G) : ℕ∞) = addSubgroupIndex G D := by
        unfold addSubgroupIndex; rw [ENat.card_eq_coe_fintype_card]
      have htower : addSubgroupIndex G D = addSubgroupIndex G H * addSubgroupIndex H D := by
        have hinf : H ⊓ D = D := inf_eq_right.2 hDH
        conv_lhs => rw [← hinf]
        exact addSubgroupIndex_mul_tower G H D hHG
      have hGH_eq : addSubgroupIndex G H = addSubgroupIndex G p.2 := by
        unfold addSubgroupIndex
        have : H.addSubgroupOf G = p.2.addSubgroupOf G := by
          ext x; simp [H, AddSubgroup.mem_addSubgroupOf, x.2]
        rw [this]
      rw [hGH_eq] at htower
      have hHD_fin : addSubgroupIndex H D ≠ ⊤ := by
        intro htop
        rw [htop, ENat.mul_top (addSubgroupIndex_ne_zero G p.2)] at htower
        exact hD_fin htower
      have hcard_le : ((coverSet p).card : ℕ∞) ≤ addSubgroupIndex H D := by
        have hmemH : ∀ q ∈ coverSet p, (Quotient.out q - g₀).1 ∈ H := by
          intro q hq
          obtain ⟨g, hgq, hgp⟩ := (Finset.mem_filter.1 hq).2
          have hdiffD : (Quotient.out q - g).1 ∈ D := by
            have heq : (QuotientAddGroup.mk g : G ⧸ D.addSubgroupOf G) =
                QuotientAddGroup.mk (Quotient.out q) := hgq.trans (Quotient.out_eq' q).symm
            have h := (QuotientAddGroup.eq).1 heq
            simpa [AddSubgroup.mem_addSubgroupOf, sub_eq_add_neg, add_comm] using h
          refine ⟨G.sub_mem (Quotient.out q).2 g₀.2, ?_⟩
          change (Quotient.out q).1 - g₀.1 ∈ p.2
          have : (Quotient.out q).1 - g₀.1 = ((Quotient.out q).1 - g.1) + ((g.1 - p.1) - (g₀.1 - p.1)) := by abel
          rw [this]
          exact p.2.add_mem (hDp hdiffD) (p.2.sub_mem hgp hg₀)
        let φ : {q // q ∈ coverSet p} → H ⧸ D.addSubgroupOf H :=
          fun ⟨q, hq⟩ => QuotientAddGroup.mk ⟨(Quotient.out q - g₀).1, hmemH q hq⟩
        have hφ_inj : Function.Injective φ := by
          rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
          apply Subtype.ext
          have h1 := (QuotientAddGroup.eq).1 heq
          have hD : (Quotient.out q₂ - Quotient.out q₁).1 ∈ D := by
            have : (Quotient.out q₂ - Quotient.out q₁).1 =
                -((Quotient.out q₁ - g₀).1) + (Quotient.out q₂ - g₀).1 := by
              simp [sub_eq_add_neg]; abel
            rw [this]; exact h1
          have hqeq : (QuotientAddGroup.mk (Quotient.out q₁) : G ⧸ D.addSubgroupOf G) =
              QuotientAddGroup.mk (Quotient.out q₂) :=
            (QuotientAddGroup.eq).2 (by simpa [AddSubgroup.mem_addSubgroupOf, sub_eq_add_neg, add_comm] using hD)
          simpa [Quotient.out_eq'] using hqeq
        calc ((coverSet p).card : ℕ∞)
            = ENat.card {q // q ∈ coverSet p} := by rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
          _ ≤ ENat.card (H ⧸ D.addSubgroupOf H) := ENat.card_le_card_of_injective hφ_inj
      have hprod : ((coverSet p).card : ℕ∞) * addSubgroupIndex G p.2 ≤ addSubgroupIndex G D := by
        rw [htower, mul_comm (addSubgroupIndex G p.2)]
        exact mul_le_mul' hcard_le le_rfl
      rw [← hQ_eq, ← ENat.coe_toNat hp_fin, ← Nat.cast_mul, Nat.cast_le] at hprod
      exact hprod
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  -- Now by pigeonhole: if every `i` had `[G : F[i].2] > cs.length`, then `|Q| < |Q|`!
  by_contra hall_gt
  push Not at hall_gt
  have hQ_pos : 0 < Fintype.card (G ⧸ D.addSubgroupOf G) := Fintype.card_pos_iff.2 ⟨0⟩
  have hF_le : F.length ≤ cs.length := List.length_filter_le _ _
  have hsum_le : Fintype.card (G ⧸ D.addSubgroupOf G) ≤ ∑ i : Fin F.length, (coverSet F[i.val]).card := by
    calc Fintype.card (G ⧸ D.addSubgroupOf G)
        = (Finset.univ : Finset (G ⧸ D.addSubgroupOf G)).card := (Finset.card_univ).symm
      _ = ((Finset.univ : Finset (Fin F.length)).biUnion fun i => coverSet F[i.val]).card := by rw [huniv]
      _ ≤ ∑ i : Fin F.length, (coverSet F[i.val]).card := Finset.card_biUnion_le
  have hstrict : Fintype.card (G ⧸ D.addSubgroupOf G) * (cs.length + 1) ≤
      F.length * Fintype.card (G ⧸ D.addSubgroupOf G) := by
    calc Fintype.card (G ⧸ D.addSubgroupOf G) * (cs.length + 1)
        ≤ (∑ i : Fin F.length, (coverSet F[i.val]).card) * (cs.length + 1) :=
          Nat.mul_le_mul_right _ hsum_le
      _ = ∑ i : Fin F.length, (coverSet F[i.val]).card * (cs.length + 1) := Finset.sum_mul ..
      _ ≤ ∑ i : Fin F.length, (coverSet F[i.val]).card * (addSubgroupIndex G F[i.val].2).toNat := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
          have hpF : F[i.val] ∈ F := List.getElem_mem _
          have hp_mem : F[i.val] ∈ cs := (List.mem_filter.1 hpF).1
          have hp_fin : addSubgroupIndex G F[i.val].2 ≠ ⊤ := of_decide_eq_true (List.mem_filter.1 hpF).2
          have hgt := hall_gt F[i.val] hp_mem
          rw [← ENat.coe_toNat hp_fin, Nat.cast_lt] at hgt
          omega
      _ ≤ ∑ _i : Fin F.length, Fintype.card (G ⧸ D.addSubgroupOf G) :=
          Finset.sum_le_sum fun i _ => hcard_bound i
      _ = F.length * Fintype.card (G ⧸ D.addSubgroupOf G) := by simp
  nlinarith

/-- Quantitative B. H. Neumann threshold `B(r) = r^(2^(r - 1))` (with `B(0) = 1`). -/
def neumannBound (r : ℕ) : ℕ :=
  if r == 0 then 1 else r ^ (2 ^ (r - 1))

/-- B. H. Neumann's Lemma (Part 4, quantitative): if `G` is covered by `r` cosets, then `G` is
already covered by those cosets whose subgroups have index `≤ neumannBound r` in `G`. -/
theorem neumann_bound {A : Type*} [AddCommGroup A] (G : AddSubgroup A)
    (cs : List (A × AddSubgroup A))
    (hcov : ∀ x ∈ G, ∃ p ∈ cs, x - p.1 ∈ p.2) :
    ∀ x ∈ G, ∃ p ∈ cs, addSubgroupIndex G p.2 ≤ neumannBound cs.length ∧ x - p.1 ∈ p.2 := by
  classical
  set r := cs.length
  by_cases hr0 : r = 0
  · have hcs : cs = [] := List.eq_nil_of_length_eq_zero hr0
    obtain ⟨p, hp, -⟩ := hcov 0 G.zero_mem
    simp [hcs] at hp
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hB_eq : neumannBound r = r ^ (2 ^ (r - 1)) := by
    simp [neumannBound, hr0]
  -- By induction on `m = r - I.card`, grow `I : Finset (Fin cs.length)` until `I` covers `G`!
  have hgrow : ∀ (m : ℕ) (I : Finset (Fin cs.length)),
      r - I.card ≤ m →
      (∀ i ∈ I, addSubgroupIndex G cs[i.val].2 ≤ neumannBound r) →
      (∏ i ∈ I, addSubgroupIndex G cs[i.val].2) ≤ (r ^ (2 ^ I.card - 1) : ℕ) →
      ∀ x ∈ G, ∃ p ∈ cs, addSubgroupIndex G p.2 ≤ neumannBound r ∧ x - p.1 ∈ p.2 := by
    intro m
    induction m with
    | zero =>
      intro I hcard hI_le _ x hx
      have hI_eq : I = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : I.card ≤ r := (Finset.card_le_univ I).trans (by simp [r])
        have hfc : Fintype.card (Fin cs.length) = r := by simp [r]
        omega
      obtain ⟨p, hp, hxp⟩ := hcov x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      exact ⟨cs[i], List.getElem_mem _, hI_le ⟨i, hi⟩ (hI_eq ▸ Finset.mem_univ _), hxp⟩
    | succ m ih =>
      intro I hcard hI_le hI_prod
      by_cases hI_cov : ∀ x ∈ G, ∃ i ∈ I, x - cs[i.val].1 ∈ cs[i.val].2
      · intro x hx
        obtain ⟨i, hi, hxi⟩ := hI_cov x hx
        exact ⟨cs[i.val], List.getElem_mem _, hI_le i hi, hxi⟩
      · push Not at hI_cov
        obtain ⟨x₀, hx₀, hx₀_miss⟩ := hI_cov
        let D := infSubgroups G (I.toList.map fun i => cs[i.val].2)
        have hDG : D ≤ G := infSubgroups_le G _
        have hD_le_prod : addSubgroupIndex G D ≤ ∏ i ∈ I, addSubgroupIndex G cs[i.val].2 := by
          have h1 := addSubgroupIndex_infSubgroups_le_prod G (I.toList.map fun i => cs[i.val].2)
          have hprod_eq : ((I.toList.map fun i => cs[i.val].2).map fun K => addSubgroupIndex G K).prod =
              ∏ i ∈ I, addSubgroupIndex G cs[i.val].2 := by
            rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
            rfl
          rwa [hprod_eq] at h1
        have hD_le : addSubgroupIndex G D ≤ (r ^ (2 ^ I.card - 1) : ℕ) :=
          hD_le_prod.trans hI_prod
        -- Every `d ∈ D` has `x₀ + d` missed by `I`, so covered by `J = univ \ I`!
        let J : List (Fin cs.length) := (Finset.univ \ I).toList
        let restCosets : List (A × AddSubgroup A) := J.map fun j => (cs[j.val].1 - x₀, cs[j.val].2)
        have hrest_cov : ∀ d ∈ D, ∃ p ∈ restCosets, d - p.1 ∈ p.2 := by
          intro d hd
          obtain ⟨p, hp, hxd⟩ := hcov (x₀ + d) (G.add_mem hx₀ (hDG hd))
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
          by_cases hjI : (⟨j, hj⟩ : Fin cs.length) ∈ I
          · exfalso
            have hDj : D ≤ cs[j].2 := infSubgroups_le_mem G _
              (List.mem_map.2 ⟨⟨j, hj⟩, Finset.mem_toList.2 hjI, rfl⟩)
            apply hx₀_miss ⟨j, hj⟩ hjI
            have : x₀ - cs[j].1 = (x₀ + d - cs[j].1) - d := by abel
            rw [this]
            exact cs[j].2.sub_mem hxd (hDj hd)
          · refine ⟨(cs[j].1 - x₀, cs[j].2), List.mem_map.2 ⟨⟨j, hj⟩,
              Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hjI⟩), rfl⟩, ?_⟩
            have : d - (cs[j].1 - x₀) = x₀ + d - cs[j].1 := by abel
            rwa [this]
        obtain ⟨q, hq, hq_le⟩ := neumann_exists_le_length D restCosets hrest_cov
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
        have hj_notI : j ∉ I := (Finset.mem_sdiff.1 (Finset.mem_toList.1 hj)).2
        have hI_lt : I.card < r := by
          have h1 : (insert j I).card ≤ r := by simpa [r] using Finset.card_le_univ (insert j I)
          rw [Finset.card_insert_of_notMem hj_notI] at h1
          omega
        have hrest_len : restCosets.length ≤ r := by
          simp only [restCosets, List.length_map, J, Finset.length_toList]
          exact (Finset.card_le_univ _).trans (by simp [r])
        have hDj_le : addSubgroupIndex D cs[j.val].2 ≤ (r : ℕ∞) :=
          hq_le.trans (Nat.cast_le.2 hrest_len)
        have hGj_le : addSubgroupIndex G cs[j.val].2 ≤ (r ^ (2 ^ I.card) : ℕ) := by
          have h1 : addSubgroupIndex G cs[j.val].2 ≤ addSubgroupIndex G (D ⊓ cs[j.val].2) :=
            addSubgroupIndex_anti inf_le_right
          rw [addSubgroupIndex_mul_tower G D cs[j.val].2 hDG] at h1
          calc addSubgroupIndex G cs[j.val].2
              ≤ addSubgroupIndex G D * addSubgroupIndex D cs[j.val].2 := h1
            _ ≤ (r ^ (2 ^ I.card - 1) : ℕ) * (r : ℕ∞) := mul_le_mul' hD_le hDj_le
            _ = (r ^ (2 ^ I.card) : ℕ) := by
                rw [← Nat.cast_mul, ← pow_succ]
                congr 2
                have : 1 ≤ 2 ^ I.card := Nat.one_le_two_pow
                omega
        have hGj_le_B : addSubgroupIndex G cs[j.val].2 ≤ neumannBound r := by
          rw [hB_eq]
          refine hGj_le.trans (Nat.cast_le.2 (Nat.pow_le_pow_right hr_pos ?_))
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hIns_prod : (∏ i ∈ insert j I, addSubgroupIndex G cs[i.val].2) ≤
            (r ^ (2 ^ (insert j I).card - 1) : ℕ) := by
          rw [Finset.prod_insert hj_notI, Finset.card_insert_of_notMem hj_notI]
          calc addSubgroupIndex G cs[j.val].2 * ∏ i ∈ I, addSubgroupIndex G cs[i.val].2
              ≤ (r ^ (2 ^ I.card) : ℕ) * (r ^ (2 ^ I.card - 1) : ℕ) := mul_le_mul' hGj_le hI_prod
            _ = (r ^ (2 ^ (I.card + 1) - 1) : ℕ) := by
                rw [← Nat.cast_mul, ← pow_add]
                congr 2
                have : 1 ≤ 2 ^ I.card := Nat.one_le_two_pow
                rw [pow_succ]; omega
        exact ih (insert j I) (by rw [Finset.card_insert_of_notMem hj_notI]; omega)
          (fun i hi => (Finset.mem_insert.1 hi).elim (· ▸ hGj_le_B) (hI_le i)) hIns_prod
  exact hgrow r ∅ (by simp) (fun _ h => nomatch h) (by simp)

/-! ### Inclusion-exclusion on finite coset quotients -/

/-- Inclusion-exclusion for the complement of a union of `n` `Finset`s inside `U`. -/
theorem card_sdiff_biUnion_eq_sum {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (U : Finset α) (S : Fin n → Finset α),
      (((U \ Finset.univ.biUnion S).card : ℤ)) =
        ∑ J : Finset (Fin n), (-1 : ℤ) ^ J.card *
          ((U.filter fun x => ∀ j ∈ J, x ∈ S j).card : ℤ)
  | 0, U, S => by
    have h0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext J; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty J
    rw [h0]; simp
  | n + 1, U, S => by
    -- Split `U \ (S 0 ∪ ⋃_{i} S i.succ)` into `(U \ ⋃ S i.succ) \ ((U ∩ S 0) \ ⋃ S i.succ)`!
    let S' : Fin n → Finset α := fun i => S i.succ
    let V : Finset α := U.filter fun x => x ∈ S 0
    have hset : U \ Finset.univ.biUnion S =
        (U \ Finset.univ.biUnion S') \ (V \ Finset.univ.biUnion S') := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_filter, V, S', Fin.exists_fin_succ]
      by_cases hxU : x ∈ U <;> by_cases h0 : x ∈ S 0 <;> simp [hxU, h0]
    have hsub : V \ Finset.univ.biUnion S' ⊆ U \ Finset.univ.biUnion S' := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_filter, V] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
    rw [hset, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub),
      card_sdiff_biUnion_eq_sum n U S',
      card_sdiff_biUnion_eq_sum n V S']
    let e0 : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
      ⟨fun J => J.map ⟨Fin.succ, Fin.succ_injective _⟩,
       fun J₁ J₂ h => by
         ext i
         have := Finset.ext_iff.1 h i.succ
         simpa using this⟩
    let e1 : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
      ⟨fun J => insert 0 (J.map ⟨Fin.succ, Fin.succ_injective _⟩),
       fun J₁ J₂ h => by
         ext i
         have := Finset.ext_iff.1 h i.succ
         simpa using this⟩
    have he0_mem : ∀ (J : Finset (Fin n)) (k : Fin (n + 1)),
        k ∈ e0 J ↔ ∃ i ∈ J, i.succ = k := by
      intro J k; exact Finset.mem_map
    have he1_mem : ∀ (J : Finset (Fin n)) (k : Fin (n + 1)),
        k ∈ e1 J ↔ k = 0 ∨ ∃ i ∈ J, i.succ = k := by
      intro J k; exact Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_map)
    have hdisj : Disjoint (Finset.univ.map e0) (Finset.univ.map e1) := by
      rw [Finset.disjoint_left]
      intro J hJ0 hJ1
      obtain ⟨J₁, -, rfl⟩ := Finset.mem_map.1 hJ0
      obtain ⟨J₂, -, hEq⟩ := Finset.mem_map.1 hJ1
      have h0 : (0 : Fin (n + 1)) ∈ e1 J₂ := (he1_mem J₂ 0).2 (Or.inl rfl)
      rw [hEq, he0_mem] at h0
      obtain ⟨i, -, hi⟩ := h0
      exact Fin.succ_ne_zero i hi
    have huniv : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
        Finset.univ.map e0 ∪ Finset.univ.map e1 := by
      ext J
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      let J' : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ J
      by_cases h0 : (0 : Fin (n + 1)) ∈ J
      · right
        refine ⟨J', ?_⟩
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp [he1_mem, h0]
        · simp [he1_mem, J']
      · left
        refine ⟨J', ?_⟩
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp [he0_mem, h0]
        · simp [he0_mem, J']
    rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun J _ => ?_
      have hcard : (e0 J).card = J.card := Finset.card_map _
      have hfilt : (U.filter fun x => ∀ j ∈ e0 J, x ∈ S j) =
          U.filter fun x => ∀ i ∈ J, x ∈ S' i := by
        ext x
        simp only [Finset.mem_filter, he0_mem, S']
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, fun i hi => h i.succ ⟨i, hi, rfl⟩⟩,
          fun ⟨hx, h⟩ => ⟨hx, fun j ⟨i, hi, hji⟩ => hji ▸ h i hi⟩⟩
      rw [hcard, hfilt]
    · refine Finset.sum_congr rfl fun J _ => ?_
      have h0_not : (0 : Fin (n + 1)) ∉ J.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp
      have hcard : (e1 J).card = J.card + 1 := by
        change (insert (0 : Fin (n + 1)) (J.map ⟨Fin.succ, Fin.succ_injective _⟩)).card = J.card + 1
        rw [Finset.card_insert_of_notMem h0_not, Finset.card_map]
      have hfilt : (U.filter fun x => ∀ j ∈ e1 J, x ∈ S j) =
          V.filter fun x => ∀ i ∈ J, x ∈ S' i := by
        ext x
        simp only [Finset.mem_filter, he1_mem, V, S']
        constructor
        · rintro ⟨hxU, hall⟩
          exact ⟨⟨hxU, hall 0 (Or.inl rfl)⟩, fun i hi => hall i.succ (Or.inr ⟨i, hi, rfl⟩)⟩
        · rintro ⟨⟨hxU, hx0⟩, hall⟩
          refine ⟨hxU, ?_⟩
          rintro j (rfl | ⟨i, hi, rfl⟩)
          · exact hx0
          · exact hall i hi
      rw [hcard, hfilt, pow_succ]
      ring

open Classical in
/-- Exact inclusion-exclusion criterion for a coset `x₀ + H` not to be covered by finitely many
finite-index cosets `S_j` (`j : Fin n`), where each `S_j ⊆ x₀ + H` is either empty or a coset
of `H ⊓ Ks[j]`. -/
theorem coset_not_covered_iff {A : Type*} [AddCommGroup A] (H : AddSubgroup A) (x₀ : A)
    (n : ℕ) (Ks : Fin n → AddSubgroup A)
    (hfin : ∀ j : Fin n, addSubgroupIndex H (Ks j) ≠ ⊤)
    (S : Fin n → Set A)
    (hS : ∀ j : Fin n, (S j = ∅) ∨ ∃ a, a - x₀ ∈ H ∧ ∀ x, x ∈ S j ↔ x - a ∈ H ⊓ Ks j) :
    (∃ x, x - x₀ ∈ H ∧ ∀ j : Fin n, x ∉ S j) ↔
      let P : ℕ := ∏ J : Finset (Fin n),
        (addSubgroupIndex H (infSubgroups H (J.toList.map Ks))).toNat
      0 < ∑ J : Finset (Fin n),
        if (∃ x, x - x₀ ∈ H ∧ ∀ j ∈ J, x ∈ S j) then
          (-1 : ℤ) ^ J.card *
            ((P / (addSubgroupIndex H (infSubgroups H (J.toList.map Ks))).toNat : ℕ) : ℤ)
        else 0 := by
  classical
  let D : AddSubgroup A := infSubgroups H ((List.finRange n).map Ks)
  have hDH : D ≤ H := infSubgroups_le H _
  have hD_le : ∀ j : Fin n, D ≤ Ks j := fun j =>
    infSubgroups_le_mem H _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
  have hD_fin : addSubgroupIndex H D ≠ ⊤ := by
    have hle := addSubgroupIndex_infSubgroups_le_prod H ((List.finRange n).map Ks)
    have hprod_ne : (((List.finRange n).map Ks).map fun K => addSubgroupIndex H K).prod ≠ ⊤ := by
      refine list_prod_enat_ne_top _ fun x hx => ?_
      obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hK
      exact hfin j
    exact ne_top_of_le_ne_top hprod_ne hle
  have hQ_fin : Finite (H ⧸ D.addSubgroupOf H) := ENat.card_lt_top.1 (lt_top_iff_ne_top.2 hD_fin)
  letI : Fintype (H ⧸ D.addSubgroupOf H) := Fintype.ofFinite _
  let Q := H ⧸ D.addSubgroupOf H
  let qCard : ℕ := Fintype.card Q
  have hqCard_eq : (qCard : ℕ∞) = addSubgroupIndex H D := by
    unfold addSubgroupIndex qCard Q; rw [ENat.card_eq_coe_fintype_card]
  have hqCard_pos : 0 < qCard := Fintype.card_pos_iff.2 ⟨0⟩
  -- For each `j`, `QS j : Finset Q` is the image of `(S j - x₀) ∩ H` in `Q`
  let QS (j : Fin n) : Finset Q :=
    Finset.univ.filter fun q => ∃ h : H, QuotientAddGroup.mk h = q ∧ x₀ + h.1 ∈ S j
  have hQS_mem : ∀ (j : Fin n) (h : H),
      (QuotientAddGroup.mk h : Q) ∈ QS j ↔ x₀ + h.1 ∈ S j := by
    intro j h
    simp only [QS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h', hh', hx'⟩
      have hdiffD : (h - h').1 ∈ D := by
        have := (QuotientAddGroup.eq).1 hh'
        simpa [AddSubgroup.mem_addSubgroupOf, sub_eq_add_neg, add_comm] using this
      rcases hS j with hEmpty | ⟨a, haH, ha_iff⟩
      · simp [hEmpty] at hx'
      · rw [ha_iff] at hx' ⊢
        have : x₀ + h.1 - a = (x₀ + h'.1 - a) + (h.1 - h'.1) := by abel
        rw [this]
        exact ⟨H.add_mem hx'.1 (hDH hdiffD), (Ks j).add_mem hx'.2 (hD_le j hdiffD)⟩
    · intro hx; exact ⟨h, rfl, hx⟩
  -- The LHS holds iff `(Finset.univ \ Finset.univ.biUnion QS).card > 0`!
  have hlhs : (∃ x, x - x₀ ∈ H ∧ ∀ j : Fin n, x ∉ S j) ↔
      0 < (Finset.univ \ Finset.univ.biUnion QS).card := by
    rw [Finset.card_pos]
    constructor
    · rintro ⟨x, hxH, hmiss⟩
      refine ⟨QuotientAddGroup.mk ⟨x - x₀, hxH⟩, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      intro j hj
      have := (hQS_mem j ⟨x - x₀, hxH⟩).1 hj
      simp only [add_sub_cancel] at this
      exact hmiss j this
    · rintro ⟨q, hq⟩
      obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
      refine ⟨x₀ + h.1, by simp [h.2], fun j hj => ?_⟩
      have hmem : (QuotientAddGroup.mk h : Q) ∈ Finset.univ.biUnion QS :=
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, (hQS_mem j h).2 hj⟩
      exact (Finset.mem_sdiff.1 hq).2 hmem
  -- For each `J : Finset (Fin n)`, compute `(Finset.univ.filter fun q => ∀ j ∈ J, q ∈ QS j).card`!
  let HJ (J : Finset (Fin n)) : AddSubgroup A := infSubgroups H (J.toList.map Ks)
  have hHJ_le_H : ∀ J, HJ J ≤ H := fun J => infSubgroups_le H _
  have hD_le_HJ : ∀ J, D ≤ HJ J := by
    intro J
    have haux : ∀ L : List (Fin n), D ≤ infSubgroups H (L.map Ks) := by
      intro L
      induction L with
      | nil => exact hDH
      | cons j rest ih => exact le_inf (hD_le j) ih
    exact haux J.toList
  have hHJ_fin : ∀ J, addSubgroupIndex H (HJ J) ≠ ⊤ := fun J =>
    ne_top_of_le_ne_top hD_fin (addSubgroupIndex_anti (hD_le_HJ J))
  have hHJ_dvd : ∀ J, (addSubgroupIndex H (HJ J)).toNat ∣ qCard := by
    intro J
    have hinf : HJ J ⊓ D = D := inf_eq_right.2 (hD_le_HJ J)
    have htower : addSubgroupIndex H D = addSubgroupIndex H (HJ J) * addSubgroupIndex (HJ J) D := by
      conv_lhs => rw [← hinf]
      exact addSubgroupIndex_mul_tower H (HJ J) D (hHJ_le_H J)
    have hHD_fin : addSubgroupIndex (HJ J) D ≠ ⊤ := by
      intro htop
      rw [htop, ENat.mul_top (addSubgroupIndex_ne_zero H (HJ J))] at htower
      exact hD_fin htower
    rw [← hqCard_eq, ← ENat.coe_toNat (hHJ_fin J), ← ENat.coe_toNat hHD_fin,
      ← Nat.cast_mul, Nat.cast_inj] at htower
    exact ⟨(addSubgroupIndex (HJ J) D).toNat, htower⟩
  have hcard_J : ∀ J : Finset (Fin n),
      (Finset.univ.filter fun q : Q => ∀ j ∈ J, q ∈ QS j).card =
        if (∃ x, x - x₀ ∈ H ∧ ∀ j ∈ J, x ∈ S j) then
          qCard / (addSubgroupIndex H (HJ J)).toNat
        else 0 := by
    intro J
    by_cases hex : ∃ x, x - x₀ ∈ H ∧ ∀ j ∈ J, x ∈ S j
    · rw [if_pos hex]
      obtain ⟨x₁, hx₁H, hx₁S⟩ := hex
      -- The filter set is in bijection with `HJ J ⧸ D.addSubgroupOf (HJ J)`!
      let Fset := Finset.univ.filter fun q : Q => ∀ j ∈ J, q ∈ QS j
      have hmem_F : ∀ (h : H), (QuotientAddGroup.mk h : Q) ∈ Fset ↔
          (x₀ + h.1) - x₁ ∈ HJ J := by
        intro h
        simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, hQS_mem]
        have hHJ_mem : ∀ z : A, z ∈ HJ J ↔ z ∈ H ∧ ∀ j ∈ J, z ∈ Ks j := by
          intro z
          have haux : ∀ L : List (Fin n), z ∈ infSubgroups H (L.map Ks) ↔
              z ∈ H ∧ ∀ j ∈ L, z ∈ Ks j := by
            intro L
            induction L with
            | nil => simp [infSubgroups]
            | cons j rest ih =>
              simp only [List.map_cons, infSubgroups, AddSubgroup.mem_inf, ih,
                List.mem_cons, forall_eq_or_imp]
              tauto
          simpa [HJ] using haux J.toList
        rw [hHJ_mem]
        have hdiffH : x₀ + h.1 - x₁ ∈ H := by
          have : x₀ + h.1 - x₁ = h.1 - (x₁ - x₀) := by abel
          rw [this]; exact H.sub_mem h.2 hx₁H
        constructor
        · intro hall
          refine ⟨hdiffH, fun j hj => ?_⟩
          rcases hS j with hEmpty | ⟨a, -, ha_iff⟩
          · have := hall j hj; simp [hEmpty] at this
          · have h1 := (ha_iff (x₀ + h.1)).1 (hall j hj)
            have h2 := (ha_iff x₁).1 (hx₁S j hj)
            have : x₀ + h.1 - x₁ = (x₀ + h.1 - a) - (x₁ - a) := by abel
            rw [this]; exact (Ks j).sub_mem h1.2 h2.2
        · rintro ⟨-, hall⟩ j hj
          rcases hS j with hEmpty | ⟨a, -, ha_iff⟩
          · have := hx₁S j hj; simp [hEmpty] at this
          · have h2 := (ha_iff x₁).1 (hx₁S j hj)
            rw [ha_iff]
            have : x₀ + h.1 - a = (x₀ + h.1 - x₁) + (x₁ - a) := by abel
            rw [this]
            exact ⟨H.add_mem hdiffH h2.1, (Ks j).add_mem (hall j hj) h2.2⟩
      let h₁ : H := ⟨x₁ - x₀, hx₁H⟩
      have hdiff_mem : ∀ q ∈ Fset, (Quotient.out q - h₁).1 ∈ HJ J := by
        intro q hq
        have hq' : (QuotientAddGroup.mk (Quotient.out q) : Q) ∈ Fset := by
          simpa [Quotient.out_eq] using hq
        have hmem := (hmem_F (Quotient.out q)).1 hq'
        have : (Quotient.out q - h₁).1 = x₀ + (Quotient.out q).1 - x₁ := by
          simp [h₁]; abel
        rwa [this]
      let e : (HJ J ⧸ D.addSubgroupOf (HJ J)) ≃ {q : Q // q ∈ Fset} :=
        { toFun := Quotient.lift (fun z : HJ J => ⟨QuotientAddGroup.mk (h₁ + ⟨z.1, hHJ_le_H J z.2⟩), by
              rw [hmem_F]
              have : x₀ + (h₁.1 + z.1) - x₁ = z.1 := by simp [h₁]; abel
              simpa [this] using z.2⟩) (fun z₁ z₂ hrel => by
              apply Subtype.ext
              change (QuotientAddGroup.mk (h₁ + ⟨z₁.1, hHJ_le_H J z₁.2⟩) : Q) =
                QuotientAddGroup.mk (h₁ + ⟨z₂.1, hHJ_le_H J z₂.2⟩)
              rw [QuotientAddGroup.eq]
              have hD : (-z₁ + z₂).1 ∈ D :=
                (QuotientAddGroup.leftRel_apply (s := D.addSubgroupOf (HJ J))).1 hrel
              change (-(h₁ + ⟨z₁.1, hHJ_le_H J z₁.2⟩) + (h₁ + ⟨z₂.1, hHJ_le_H J z₂.2⟩)).1 ∈ D
              have : (-(h₁ + ⟨z₁.1, hHJ_le_H J z₁.2⟩) + (h₁ + ⟨z₂.1, hHJ_le_H J z₂.2⟩)).1 =
                  (-z₁ + z₂).1 := by simp
              rw [this]; exact hD)
          invFun := fun ⟨q, hq⟩ => QuotientAddGroup.mk ⟨(Quotient.out q - h₁).1, hdiff_mem q hq⟩
          left_inv := fun z => by
            induction z using QuotientAddGroup.induction_on with
            | H w =>
              dsimp only
              rw [QuotientAddGroup.eq]
              change (-(Quotient.out (QuotientAddGroup.mk (h₁ + ⟨w.1, hHJ_le_H J w.2⟩) : Q) - h₁).1 + w.1) ∈ D
              have hq : (QuotientAddGroup.mk (h₁ + ⟨w.1, hHJ_le_H J w.2⟩) : Q) =
                  QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk (h₁ + ⟨w.1, hHJ_le_H J w.2⟩) : Q)) :=
                (Quotient.out_eq' _).symm
              have hD := (QuotientAddGroup.eq).1 hq
              have heq : -(Quotient.out (QuotientAddGroup.mk (h₁ + ⟨w.1, hHJ_le_H J w.2⟩) : Q) - h₁).1 + w.1 =
                  -((-(h₁ + ⟨w.1, hHJ_le_H J w.2⟩) +
                    Quotient.out (QuotientAddGroup.mk (h₁ + ⟨w.1, hHJ_le_H J w.2⟩) : Q)).1) := by
                simp [sub_eq_add_neg]; abel
              rw [heq]; exact D.neg_mem hD
          right_inv := fun ⟨q, hq⟩ => by
            apply Subtype.ext
            change (QuotientAddGroup.mk (h₁ + (Quotient.out q - h₁)) : Q) = q
            rw [add_sub_cancel]
            exact Quotient.out_eq' q }
      have hcard_eq : (Fset.card : ℕ∞) = addSubgroupIndex (HJ J) D := by
        unfold addSubgroupIndex
        rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_coe]
      have hinf : HJ J ⊓ D = D := inf_eq_right.2 (hD_le_HJ J)
      have htower : addSubgroupIndex H D = addSubgroupIndex H (HJ J) * addSubgroupIndex (HJ J) D := by
        conv_lhs => rw [← hinf]
        exact addSubgroupIndex_mul_tower H (HJ J) D (hHJ_le_H J)
      rw [← hqCard_eq, ← hcard_eq, ← ENat.coe_toNat (hHJ_fin J), ← Nat.cast_mul, Nat.cast_inj] at htower
      have hidx_pos : 0 < (addSubgroupIndex H (HJ J)).toNat :=
        Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero H (HJ J) (by
          rw [← ENat.coe_toNat (hHJ_fin J), h0]; rfl)
      rw [htower, Nat.mul_div_cancel_left _ hidx_pos]
    · rw [if_neg hex]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq
      obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact hex ⟨x₀ + h.1, by simp [h.2], fun j hj => (hQS_mem j h).1 (hq j hj)⟩
  -- Combine `hlhs`, `card_sdiff_biUnion_eq_sum`, `hcard_J`, and `hHJ_dvd`!
  set P : ℕ := ∏ J : Finset (Fin n), (addSubgroupIndex H (HJ J)).toNat
  have hP_pos : 0 < P := Finset.prod_pos fun J _ =>
    Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero H (HJ J) (by
      rw [← ENat.coe_toNat (hHJ_fin J), h0]; rfl)
  rw [hlhs]
  have hIE : (((Finset.univ \ Finset.univ.biUnion QS).card : ℤ)) =
      ∑ J : Finset (Fin n), (-1 : ℤ) ^ J.card *
        ((Finset.univ.filter fun q : Q => ∀ j ∈ J, q ∈ QS j).card : ℤ) :=
    card_sdiff_biUnion_eq_sum n Finset.univ QS
  have hmul : (((Finset.univ \ Finset.univ.biUnion QS).card : ℤ)) * (P : ℤ) =
      (qCard : ℤ) * ∑ J : Finset (Fin n),
        if (∃ x, x - x₀ ∈ H ∧ ∀ j ∈ J, x ∈ S j) then
          (-1 : ℤ) ^ J.card * ((P / (addSubgroupIndex H (HJ J)).toNat : ℕ) : ℤ)
        else 0 := by
    rw [hIE, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hcard_J J]
    split_ifs with hex
    · have hdvd1 : (addSubgroupIndex H (HJ J)).toNat ∣ qCard := hHJ_dvd J
      have hdvd2 : (addSubgroupIndex H (HJ J)).toNat ∣ P :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ J)
      set idx := (addSubgroupIndex H (HJ J)).toNat
      have hidx_pos : 0 < idx := Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero H (HJ J) (by
        rw [← ENat.natCast_toNat (hHJ_fin J)]; exact congrArg Nat.cast h0)
      have hnat : (qCard / idx) * P = qCard * (P / idx) := by
        obtain ⟨a, ha⟩ := hdvd1
        obtain ⟨b, hb⟩ := hdvd2
        rw [ha, hb, Nat.mul_div_cancel_left _ hidx_pos, Nat.mul_div_cancel_left _ hidx_pos]
        ring
      have hint : ((qCard / idx : ℕ) : ℤ) * (P : ℤ) = (qCard : ℤ) * ((P / idx : ℕ) : ℤ) := by
        exact_mod_cast hnat
      calc (-1 : ℤ) ^ J.card * ((qCard / idx : ℕ) : ℤ) * (P : ℤ)
          = (-1 : ℤ) ^ J.card * (((qCard / idx : ℕ) : ℤ) * (P : ℤ)) := by ring
        _ = (-1 : ℤ) ^ J.card * ((qCard : ℤ) * ((P / idx : ℕ) : ℤ)) := by rw [hint]
        _ = (qCard : ℤ) * ((-1 : ℤ) ^ J.card * ((P / idx : ℕ) : ℤ)) := by ring
    · simp
  constructor
  · intro hpos
    have hposZ : (0 : ℤ) < (((Finset.univ \ Finset.univ.biUnion QS).card : ℤ)) * (P : ℤ) :=
      mul_pos (Int.natCast_pos.2 hpos) (Int.natCast_pos.2 hP_pos)
    rw [hmul] at hposZ
    exact pos_of_mul_pos_right hposZ (Int.natCast_nonneg qCard)
  · intro hpos
    have hposZ : (0 : ℤ) < (qCard : ℤ) * ∑ J : Finset (Fin n),
        if (∃ x, x - x₀ ∈ H ∧ ∀ j ∈ J, x ∈ S j) then
          (-1 : ℤ) ^ J.card * ((P / (addSubgroupIndex H (HJ J)).toNat : ℕ) : ℤ)
        else 0 := mul_pos (Int.natCast_pos.2 hqCard_pos) hpos
    rw [← hmul] at hposZ
    exact Int.natCast_pos.1 (pos_of_mul_pos_left hposZ (Int.natCast_nonneg P))

end Neumann

/-! ### Baur–Monk pp-quantifier elimination (`AGF`) -/

section BaurMonk

/-- Quantifier-free abelian group formulas: Boolean combinations of divisibility atoms `d ∣ L(x)`
and 1-variable pp-index sentences. -/
inductive AGF
  | tt
  | ff
  | div (d : ℕ) (L : ZLin)
  | indexGe (H K : SubPP) (m : ℕ)
  | idxSumPos (H : SubPP) (terms : List (ℤ × SubPP)) (B : ℕ)
  | not (φ : AGF)
  | and (φ ψ : AGF)
  | or (φ ψ : AGF)

namespace AGF

/-- Smart constructors. -/
def mkNot : AGF → AGF
  | .tt => .ff
  | .ff => .tt
  | .not a => a
  | a => .not a

def mkAnd : AGF → AGF → AGF
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, b => b
  | a, .tt => a
  | a, b => .and a b

def mkOr : AGF → AGF → AGF
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, b => b
  | a, .ff => a
  | a, b => .or a b

def conjAGF : List AGF → AGF
  | [] => .tt
  | φ :: rest => mkAnd φ (conjAGF rest)

def disjAGF : List AGF → AGF
  | [] => .ff
  | φ :: rest => mkOr φ (disjAGF rest)

def ofPP (φ : PP) : AGF :=
  conjAGF (φ.map fun a => .div a.1 a.2)

/-- Semantics of `AGF` in an abelian group `A` under environment `ρ`. -/
def eval {A : Type*} [AddCommGroup A] (ρ : ℕ → A) : AGF → Prop
  | .tt => True
  | .ff => False
  | .div d L => ∃ y : A, d • y = L.eval ρ
  | .indexGe H K m => (m : ℕ∞) ≤ addSubgroupIndex (H.toAddSubgroup A) (K.toAddSubgroup A)
  | .idxSumPos H terms B =>
      (∀ t ∈ terms, addSubgroupIndex (H.toAddSubgroup A) (t.2.toAddSubgroup A) ≤ B) ∧
      let P : ℕ :=
        (terms.map fun t => (addSubgroupIndex (H.toAddSubgroup A) (t.2.toAddSubgroup A)).toNat).prod
      0 < (terms.map fun t =>
        t.1 * ((P / (addSubgroupIndex (H.toAddSubgroup A) (t.2.toAddSubgroup A)).toNat : ℕ) : ℤ)).sum
  | .not a => ¬ eval ρ a
  | .and a b => eval ρ a ∧ eval ρ b
  | .or a b => eval ρ a ∨ eval ρ b

theorem eval_mkNot {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (a : AGF) :
    (mkNot a).eval ρ ↔ ¬ a.eval ρ := by
  cases a <;> simp [mkNot, eval]

theorem eval_mkAnd {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (a b : AGF) :
    (mkAnd a b).eval ρ ↔ a.eval ρ ∧ b.eval ρ := by
  cases a <;> cases b <;> simp [mkAnd, eval]

theorem eval_mkOr {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (a b : AGF) :
    (mkOr a b).eval ρ ↔ a.eval ρ ∨ b.eval ρ := by
  cases a <;> cases b <;> simp [mkOr, eval]

theorem eval_conjAGF {A : Type*} [AddCommGroup A] (ρ : ℕ → A) :
    ∀ ls : List AGF, (conjAGF ls).eval ρ ↔ ∀ φ ∈ ls, φ.eval ρ
  | [] => by simp [conjAGF, eval]
  | φ :: rest => by simp [conjAGF, eval_mkAnd, eval_conjAGF ρ rest]

theorem eval_disjAGF {A : Type*} [AddCommGroup A] (ρ : ℕ → A) :
    ∀ ls : List AGF, (disjAGF ls).eval ρ ↔ ∃ φ ∈ ls, φ.eval ρ
  | [] => by simp [disjAGF, eval]
  | φ :: rest => by simp [disjAGF, eval_mkOr, eval_disjAGF ρ rest]

theorem eval_ofPP {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (φ : PP) :
    (ofPP φ).eval ρ ↔ φ.eval ρ := by
  unfold ofPP
  rw [eval_conjAGF]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    AGF.eval, PP.eval, DivAtom.eval]

end AGF

/-- A literal for DNF: either a divisibility atom (with polarity) or a sentence-level atom
(independent of `x_0`). -/
inductive AGLit
  | div (pos : Bool) (a : DivAtom)
  | sent (φ : AGF) -- sentence-level (no free variables; `eval` ignores `ρ`)

def AGLit.eval {A : Type*} [AddCommGroup A] (ρ : ℕ → A) : AGLit → Prop
  | .div true a => a.eval ρ
  | .div false a => ¬ a.eval ρ
  | .sent φ => φ.eval ρ

/-- Convert an `AGF` with polarity `pol` to DNF. -/
def toDNF (pol : Bool) : AGF → List (List AGLit)
  | .tt => if pol then [ [] ] else []
  | .ff => if pol then [] else [ [] ]
  | .div d L => [ [.div pol (d, L)] ]
  | .indexGe H K m => [ [.sent (if pol then .indexGe H K m else .mkNot (.indexGe H K m))] ]
  | .idxSumPos H terms B =>
      [ [.sent (if pol then .idxSumPos H terms B else .mkNot (.idxSumPos H terms B))] ]
  | .not a => toDNF (!pol) a
  | .and a b =>
      if pol then
        (toDNF true a).flatMap fun c₁ => (toDNF true b).map fun c₂ => c₁ ++ c₂
      else
        toDNF false a ++ toDNF false b
  | .or a b =>
      if pol then
        toDNF true a ++ toDNF true b
      else
        (toDNF false a).flatMap fun c₁ => (toDNF false b).map fun c₂ => c₁ ++ c₂

theorem toDNF_iff {A : Type*} [AddCommGroup A] (ρ : ℕ → A) :
    ∀ (pol : Bool) (φ : AGF),
      (∃ c ∈ toDNF pol φ, ∀ l ∈ c, l.eval ρ) ↔ (if pol then φ.eval ρ else ¬ φ.eval ρ)
  | pol, .tt => by cases pol <;> simp [toDNF, AGF.eval]
  | pol, .ff => by cases pol <;> simp [toDNF, AGF.eval]
  | pol, .div d L => by cases pol <;> simp [toDNF, AGLit.eval, DivAtom.eval, AGF.eval]
  | pol, .indexGe H K m => by cases pol <;> simp [toDNF, AGLit.eval, AGF.eval_mkNot]
  | pol, .idxSumPos H terms B => by cases pol <;> simp [toDNF, AGLit.eval, AGF.eval_mkNot]
  | pol, .not a => by
    rw [toDNF, toDNF_iff ρ (!pol) a]
    cases pol <;> simp [AGF.eval]
  | pol, .and a b => by
    cases pol
    · simp only [toDNF, Bool.false_eq_true, ↓reduceIte, List.mem_append, or_and_right, exists_or,
        toDNF_iff ρ false a, toDNF_iff ρ false b, AGF.eval]
      tauto
    · simp only [toDNF, ↓reduceIte, List.mem_flatMap, List.mem_map, AGF.eval]
      constructor
      · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
        exact ⟨(toDNF_iff ρ true a).1 ⟨c₁, hc₁, fun l hl => hall l (List.mem_append_left _ hl)⟩,
          (toDNF_iff ρ true b).1 ⟨c₂, hc₂, fun l hl => hall l (List.mem_append_right _ hl)⟩⟩
      · rintro ⟨ha, hb⟩
        obtain ⟨c₁, hc₁, h1⟩ := (toDNF_iff ρ true a).2 ha
        obtain ⟨c₂, hc₂, h2⟩ := (toDNF_iff ρ true b).2 hb
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun l hl => ?_⟩
        rcases List.mem_append.1 hl with hl | hl
        · exact h1 l hl
        · exact h2 l hl
  | pol, .or a b => by
    cases pol
    · simp only [toDNF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map, AGF.eval]
      constructor
      · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
        have h1 : ¬ a.eval ρ :=
          (toDNF_iff ρ false a).1 ⟨c₁, hc₁, fun l hl => hall l (List.mem_append_left _ hl)⟩
        have h2 : ¬ b.eval ρ :=
          (toDNF_iff ρ false b).1 ⟨c₂, hc₂, fun l hl => hall l (List.mem_append_right _ hl)⟩
        tauto
      · intro h
        have h1 : ¬ a.eval ρ := fun ha => h (Or.inl ha)
        have h2 : ¬ b.eval ρ := fun hb => h (Or.inr hb)
        obtain ⟨c₁, hc₁, hc1⟩ := (toDNF_iff ρ false a).2 h1
        obtain ⟨c₂, hc₂, hc2⟩ := (toDNF_iff ρ false b).2 h2
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun l hl => ?_⟩
        rcases List.mem_append.1 hl with hl | hl
        · exact hc1 l hl
        · exact hc2 l hl
    · simp only [toDNF, ↓reduceIte, List.mem_append, or_and_right, exists_or,
        toDNF_iff ρ true a, toDNF_iff ρ true b, AGF.eval]

theorem toDNF_sent_indep {A : Type*} [AddCommGroup A] :
    ∀ (pol : Bool) (φ : AGF) (c : List AGLit), c ∈ toDNF pol φ →
      ∀ ψ, AGLit.sent ψ ∈ c → ∀ ρ₁ ρ₂ : ℕ → A, ψ.eval ρ₁ ↔ ψ.eval ρ₂
  | pol, .tt, c, hc, ψ, hψ => by cases pol <;> simp [toDNF] at hc <;> subst hc <;> simp at hψ
  | pol, .ff, c, hc, ψ, hψ => by cases pol <;> simp [toDNF] at hc <;> subst hc <;> simp at hψ
  | pol, .div _ _, c, hc, ψ, hψ => by simp [toDNF] at hc; subst hc; simp at hψ
  | pol, .indexGe H K m, c, hc, ψ, hψ => by
    simp [toDNF] at hc; subst hc; simp at hψ; subst hψ
    cases pol <;> intro ρ₁ ρ₂ <;> simp [AGF.eval_mkNot, AGF.eval]
  | pol, .idxSumPos H terms B, c, hc, ψ, hψ => by
    simp [toDNF] at hc; subst hc; simp at hψ; subst hψ
    cases pol <;> intro ρ₁ ρ₂ <;> simp [AGF.eval_mkNot, AGF.eval]
  | pol, .not a, c, hc, ψ, hψ => toDNF_sent_indep (!pol) a c hc ψ hψ
  | pol, .and a b, c, hc, ψ, hψ => by
    cases pol
    · simp only [toDNF, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hc
      rcases hc with hc | hc
      · exact toDNF_sent_indep false a c hc ψ hψ
      · exact toDNF_sent_indep false b c hc ψ hψ
    · simp only [toDNF, ↓reduceIte, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
      rcases List.mem_append.1 hψ with hψ | hψ
      · exact toDNF_sent_indep true a c₁ hc₁ ψ hψ
      · exact toDNF_sent_indep true b c₂ hc₂ ψ hψ
  | pol, .or a b, c, hc, ψ, hψ => by
    cases pol
    · simp only [toDNF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
      rcases List.mem_append.1 hψ with hψ | hψ
      · exact toDNF_sent_indep false a c₁ hc₁ ψ hψ
      · exact toDNF_sent_indep false b c₂ hc₂ ψ hψ
    · simp only [toDNF, ↓reduceIte, List.mem_append] at hc
      rcases hc with hc | hc
      · exact toDNF_sent_indep true a c hc ψ hψ
      · exact toDNF_sent_indep true b c hc ψ hψ

/-- All bit-lists of length `k`. -/
def allMasks : ℕ → List (List Bool)
  | 0 => [ [] ]
  | k + 1 => (allMasks k).flatMap fun m => [false :: m, true :: m]

theorem mem_allMasks : ∀ {k : ℕ} {m : List Bool}, m.length = k → m ∈ allMasks k
  | 0, [], _ => by simp [allMasks]
  | k + 1, b :: rest, h => by
    simp only [allMasks, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨rest, mem_allMasks (by simpa using h), ?_⟩
    cases b <;> simp

theorem length_of_mem_allMasks : ∀ {k : ℕ} {m : List Bool}, m ∈ allMasks k → m.length = k
  | 0, m, h => by simp [allMasks] at h; simp [h]
  | k + 1, m, h => by
    simp only [allMasks, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨r, hr, rfl | rfl⟩ := h <;> simp [length_of_mem_allMasks hr]

/-- Select elements of a list according to a boolean mask. -/
def filterByMask {α : Type*} : List α → List Bool → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, true :: bs => x :: filterByMask xs bs
  | _ :: xs, false :: bs => filterByMask xs bs

/-- All sublists of a list (in a fixed deterministic order matching `allMasks ls.length`). -/
def allSublists {α : Type*} (ls : List α) : List (List α) :=
  (allMasks ls.length).map (filterByMask ls)

/-- Eliminate `∃ x_0` from `pos(x_0, ρ) ∧ ⋀_{a ∈ neg} ¬ a(x_0, ρ)`. -/
def elimExPPNeg (pos : PP) (neg : List DivAtom) : AGF :=
  match neg with
  | [] => AGF.ofPP (elimExPP pos)
  | [a] =>
      AGF.mkAnd (AGF.ofPP (elimExPP pos))
        (AGF.mkOr (AGF.mkNot (AGF.ofPP (elimExPP (a :: pos))))
          (.indexGe pos.hom [(a.1, a.2.head)] 2))
  | _ =>
      let r := neg.length
      let B := neumannBound r
      let H := pos.hom
      AGF.disjAGF <| (allMasks r).map fun maskI =>
        let selNeg := filterByMask neg maskI
        let unselNeg := filterByMask neg (maskI.map (!·))
        let idxGuard :=
          AGF.mkAnd
            (AGF.conjAGF (selNeg.map fun a => AGF.mkNot (.indexGe H [(a.1, a.2.head)] (B + 1))))
            (AGF.conjAGF (unselNeg.map fun a => .indexGe H [(a.1, a.2.head)] (B + 1)))
        let subJs := allSublists selNeg
        let M_I := B ^ selNeg.length
        let ieDisj := AGF.disjAGF <| (allMasks subJs.length).map fun maskT =>
          let truthGuard := AGF.conjAGF <|
            (subJs.zip maskT).map fun (J, b) =>
              if b then AGF.ofPP (elimExPP (J ++ pos))
              else AGF.mkNot (AGF.ofPP (elimExPP (J ++ pos)))
          let terms : List (ℤ × SubPP) :=
            (subJs.zip maskT).filterMap fun (J, b) =>
              if b then some ((-1 : ℤ) ^ J.length, J.map fun a => (a.1, a.2.head))
              else none
          AGF.mkAnd truthGuard (.idxSumPos H terms M_I)
        AGF.mkAnd (AGF.ofPP (elimExPP pos)) (AGF.mkAnd idxGuard ieDisj)

/-- Eliminate `∃ x_0` from a single DNF clause. -/
def elimExClause (cls : List AGLit) : AGF :=
  let sents := cls.filterMap fun
    | .sent φ => some φ
    | _ => none
  let pos := cls.filterMap fun
    | .div true a => some a
    | _ => none
  let neg := cls.filterMap fun
    | .div false a => some a
    | _ => none
  AGF.mkAnd (AGF.conjAGF sents) (elimExPPNeg pos neg)

/-- Eliminate `∃ x_0` from an `AGF`. -/
def elimExAGF (φ : AGF) : AGF :=
  AGF.disjAGF ((toDNF true φ).map elimExClause)

/-! ### Correctness of `elimExPPNeg` and `elimExAGF` -/

theorem filterByMask_spec {α : Type*} (ls : List α) (mask : List Bool) (h : ls.length = mask.length) :
    (∀ x ∈ filterByMask ls mask, x ∈ ls) ∧
    (∀ i : Fin ls.length, mask[i.val]'(h ▸ i.isLt) = true → ls[i.val] ∈ filterByMask ls mask) ∧
    (∀ i : Fin ls.length, mask[i.val]'(h ▸ i.isLt) = false →
      ls[i.val] ∈ filterByMask ls (mask.map (!·))) := by
  induction ls generalizing mask with
  | nil => cases mask <;> simp_all [filterByMask]
  | cons x xs ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨h1, h2, h3⟩ := ih bs (by simpa using h)
      cases b
      · refine ⟨fun y hy => List.mem_cons_of_mem _ (h1 y hy), ?_, ?_⟩
        · intro i hi
          refine Fin.cases (fun h => by simp at h) (fun j hj => h2 j hj) i hi
        · intro i hi
          refine Fin.cases (fun _ => List.mem_cons_self ..)
            (fun j hj => List.mem_cons_of_mem _ (h3 j hj)) i hi
      · refine ⟨fun y hy => (List.mem_cons.1 hy).elim (· ▸ List.mem_cons_self ..)
            (fun h => List.mem_cons_of_mem _ (h1 y h)), ?_, ?_⟩
        · intro i hi
          refine Fin.cases (fun _ => List.mem_cons_self ..)
            (fun j hj => List.mem_cons_of_mem _ (h2 j hj)) i hi
        · intro i hi
          refine Fin.cases (fun h => by simp at h) (fun j hj => h3 j hj) i hi

/-- Bijection between `Fin (allMasks n).length` and `Finset (Fin n)`, matching `filterByMask`. -/
theorem allMasks_finset_equiv (n : ℕ) :
    ∃ e : Fin (allMasks n).length ≃ Finset (Fin n),
      ∀ (idx : Fin (allMasks n).length) (i : Fin n),
        i ∈ e idx ↔ ((allMasks n)[idx.val])[i.val]'(by
          rw [length_of_mem_allMasks (List.getElem_mem _)]; exact i.isLt) = true := by
  classical
  have hnodup : ∀ k, (allMasks k).Nodup := by
    intro k
    induction k with
    | zero => simp [allMasks]
    | succ k ih =>
      simp only [allMasks, List.nodup_flatMap]
      refine ⟨fun m _ => by simp, ?_⟩
      exact ih.pairwise_of_forall_ne fun m₁ _ m₂ _ hne => by
        simp [List.disjoint_left, hne]
  let f : Fin (allMasks n).length → Finset (Fin n) := fun idx =>
    Finset.univ.filter fun i =>
      ((allMasks n)[idx.val])[i.val]'(by
        rw [length_of_mem_allMasks (List.getElem_mem _)]; exact i.isLt) = true
  have hf_bij : Function.Bijective f := by
    constructor
    · intro idx₁ idx₂ heq
      have hlist : (allMasks n)[idx₁.val] = (allMasks n)[idx₂.val] := by
        apply List.ext_getElem
        · rw [length_of_mem_allMasks (List.getElem_mem _),
            length_of_mem_allMasks (List.getElem_mem _)]
        · intro k hk₁ hk₂
          have hk : k < n := by rwa [length_of_mem_allMasks (List.getElem_mem _)] at hk₁
          have hmem := Finset.ext_iff.1 heq ⟨k, hk⟩
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          cases h1 : ((allMasks n)[idx₁.val])[k]'hk₁ <;>
            cases h2 : ((allMasks n)[idx₂.val])[k]'hk₂ <;> simp_all
      exact (List.nodup_iff_injective_getElem.1 (hnodup n)) hlist
    · intro J
      let m : List Bool := (List.finRange n).map fun i => decide (i ∈ J)
      have hm_len : m.length = n := by simp [m]
      have hm_mem : m ∈ allMasks n := mem_allMasks hm_len
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.1 hm_mem
      refine ⟨⟨idx, hidx⟩, ?_⟩
      ext i
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
      have hget : ((allMasks n)[idx])[i.val]'(by
          rw [length_of_mem_allMasks (List.getElem_mem _)]; exact i.isLt) = m[i.val]'(by omega) := by
        simp [heq]
      rw [hget]
      simp [m]
  exact ⟨Equiv.ofBijective f hf_bij, fun idx i => by
    simp [Equiv.ofBijective_apply, f]⟩

theorem filterByMask_length_eq_card {α : Type*} :
    ∀ (ls : List α) (mask : List Bool) (h : ls.length = mask.length),
      (filterByMask ls mask).length =
        (Finset.univ.filter fun i : Fin ls.length => mask[i.val]'(h ▸ i.isLt) = true).card
  | [], [], _ => by simp [filterByMask]
  | x :: xs, b :: bs, h => by
    have h' : xs.length = bs.length := by simpa using h
    let S' : Finset (Fin xs.length) := Finset.univ.filter fun i => bs[i.val]'(h' ▸ i.isLt) = true
    have hsplit : (Finset.univ.filter fun i : Fin (x :: xs).length =>
          (b :: bs)[i.val]'(h ▸ i.isLt) = true) =
        if b = true then insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective _⟩)
        else S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> cases b <;> simp [S']
    rw [hsplit]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, filterByMask, Finset.card_map]
      exact filterByMask_length_eq_card xs bs h'
    · have h0_not : (0 : Fin (xs.length + 1)) ∉ S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp
      simp only [↓reduceIte, filterByMask, List.length_cons]
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_map]
      exact congrArg (· + 1) (filterByMask_length_eq_card xs bs h')

theorem filterByMask_mem_iff {α : Type*} (ls : List α) (mask : List Bool) (h : ls.length = mask.length)
    (a : α) :
    a ∈ filterByMask ls mask ↔
      ∃ i : Fin ls.length, mask[i.val]'(h ▸ i.isLt) = true ∧ ls[i.val] = a := by
  induction ls generalizing mask with
  | nil => cases mask <;> simp_all [filterByMask]
  | cons x xs ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      have h' : xs.length = bs.length := by simpa using h
      cases b
      · simp only [filterByMask, ih bs h']
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j.succ, hj, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact Fin.cases (fun h => by simp at h) (fun j hj => ⟨j, hj, rfl⟩) i hi
      · simp only [filterByMask, List.mem_cons, ih bs h']
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨0, rfl, rfl⟩
          · exact ⟨j.succ, hj, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact Fin.cases (fun _ => Or.inl rfl) (fun j hj => Or.inr ⟨j, hj, rfl⟩) i hi

theorem filterByMask_toAddSubgroup {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (ls : List DivAtom) (mask : List Bool) (h : ls.length = mask.length) :
    H ⊓ SubPP.toAddSubgroup A ((filterByMask ls mask).map fun a => (a.1, a.2.head)) =
      infSubgroups H
        ((Finset.univ.filter fun i : Fin ls.length => mask[i.val]'(h ▸ i.isLt) = true).toList.map
          fun i => SubPP.toAddSubgroup A [((ls[i.val]).1, (ls[i.val]).2.head)]) := by
  have hinf_mem : ∀ (L : List (AddSubgroup A)) (x : A),
      x ∈ infSubgroups H L ↔ x ∈ H ∧ ∀ K ∈ L, x ∈ K := by
    intro L x
    induction L with
    | nil => simp [infSubgroups]
    | cons K rest ih =>
      simp only [infSubgroups, AddSubgroup.mem_inf, ih, List.mem_cons, forall_eq_or_imp]
      tauto
  ext x
  rw [AddSubgroup.mem_inf, hinf_mem]
  simp only [SubPP.mem_toAddSubgroup, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_singleton, forall_eq, filterByMask_mem_iff ls mask h]

set_option maxHeartbeats 800000 in
theorem elimExPPNeg_iff {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (pos : PP) (neg : List DivAtom) :
    (elimExPPNeg pos neg).eval ρ ↔ ∃ x : A, pos.eval (cons x ρ) ∧ ∀ a ∈ neg, ¬ a.eval (cons x ρ) := by
  classical
  cases neg with
  | nil =>
    simp [elimExPPNeg, AGF.eval_ofPP, elimExPP_iff]
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [elimExPPNeg, AGF.eval_mkAnd, AGF.eval_mkOr, AGF.eval_mkNot, AGF.eval_ofPP,
        elimExPP_iff, AGF.eval, List.mem_singleton, forall_eq]
      constructor
      · rintro ⟨⟨x₀, hx₀⟩, hno | hidx⟩
        · refine ⟨x₀, hx₀, fun ha => hno ⟨x₀, fun b hb => ?_⟩⟩
          rcases List.mem_cons.1 hb with rfl | hpos
          · exact ha
          · exact hx₀ b hpos
        · by_cases hex : ∃ x, PP.eval (cons x ρ) (a :: pos)
          · obtain ⟨x₁, hx₁⟩ := hex
            have hx₁_a : a.eval (cons x₁ ρ) := hx₁ a (List.mem_cons_self ..)
            have hx₁_pos : pos.eval (cons x₁ ρ) := fun b hb => hx₁ b (List.mem_cons_of_mem _ hb)
            have hnotle : ¬ pos.hom.toAddSubgroup A ≤ SubPP.toAddSubgroup A [(a.1, a.2.head)] := by
              intro hle
              have h1 := (addSubgroupIndex_eq_one_iff _ _).2 hle
              rw [h1] at hidx
              exact absurd hidx (by decide)
            rw [SetLike.not_le_iff_exists] at hnotle
            obtain ⟨h, hhH, hhNotK⟩ := hnotle
            refine ⟨x₁ + h, ?_, ?_⟩
            · exact (PP.eval_coset pos ρ hx₁_pos (x₁ + h)).2 (by simpa using hhH)
            · intro ha'
              apply hhNotK
              have hcos := (PP.eval_coset [a] ρ (by simpa [PP.eval] using hx₁_a) (x₁ + h)).1
                (by simpa [PP.eval] using ha')
              simpa [PP.hom] using hcos
          · refine ⟨x₀, hx₀, fun ha => hex ⟨x₀, fun b hb => ?_⟩⟩
            rcases List.mem_cons.1 hb with rfl | hpos
            · exact ha
            · exact hx₀ b hpos
      · rintro ⟨x, hxpos, hxna⟩
        refine ⟨⟨x, hxpos⟩, ?_⟩
        by_cases hex : ∃ x₁, PP.eval (cons x₁ ρ) (a :: pos)
        · right
          obtain ⟨x₁, hx₁⟩ := hex
          have hx₁_a : a.eval (cons x₁ ρ) := hx₁ a (List.mem_cons_self ..)
          have hx₁_pos : pos.eval (cons x₁ ρ) := fun b hb => hx₁ b (List.mem_cons_of_mem _ hb)
          have hne1 : addSubgroupIndex (pos.hom.toAddSubgroup A)
              (SubPP.toAddSubgroup A [(a.1, a.2.head)]) ≠ 1 := by
            intro h1
            have hle := (addSubgroupIndex_eq_one_iff _ _).1 h1
            have hdiffH : x - x₁ ∈ pos.hom.toAddSubgroup A :=
              (PP.eval_coset pos ρ hx₁_pos x).1 hxpos
            have hdiffK : x - x₁ ∈ SubPP.toAddSubgroup A [(a.1, a.2.head)] := hle hdiffH
            have hcos := (PP.eval_coset [a] ρ (by simpa [PP.eval] using hx₁_a) x).2
              (by simpa [PP.hom] using hdiffK)
            exact hxna (hcos a (List.mem_cons_self ..))
          have hpos_idx := addSubgroupIndex_pos (pos.hom.toAddSubgroup A)
            (SubPP.toAddSubgroup A [(a.1, a.2.head)])
          cases hval : addSubgroupIndex (pos.hom.toAddSubgroup A)
              (SubPP.toAddSubgroup A [(a.1, a.2.head)]) with
          | top => exact le_top
          | coe k =>
            rw [hval] at hpos_idx hne1
            have hk0 : 0 < k := Nat.cast_pos.1 hpos_idx
            have hk1 : k ≠ 1 := fun h => hne1 (by simp [h])
            exact Nat.cast_le.2 (by omega)
        · exact Or.inl hex
    | cons a₂ rest₂ =>
      set neg' := a :: a₂ :: rest₂
      set r := neg'.length
      set B := neumannBound r
      set H := pos.hom
      set HA := H.toAddSubgroup A
      have hsub_eq : ∀ (x₀ : A) (hx₀ : pos.eval (cons x₀ ρ)) (b : DivAtom),
          {x : A | pos.eval (cons x ρ) ∧ b.eval (cons x ρ)} = ∅ ∨
          ∃ c, c - x₀ ∈ HA ∧ ∀ x, (pos.eval (cons x ρ) ∧ b.eval (cons x ρ)) ↔
            x - c ∈ HA ⊓ SubPP.toAddSubgroup A [(b.1, b.2.head)] := by
        intro x₀ hx₀ b
        by_cases hex : ∃ c, pos.eval (cons c ρ) ∧ b.eval (cons c ρ)
        · right
          obtain ⟨c, hcpos, hcb⟩ := hex
          refine ⟨c, (PP.eval_coset pos ρ hx₀ c).1 hcpos, fun x => ?_⟩
          rw [AddSubgroup.mem_inf, ← PP.eval_coset pos ρ hcpos x]
          have hb_iff : b.eval (cons x ρ) ↔ x - c ∈ SubPP.toAddSubgroup A [(b.1, b.2.head)] := by
            have := PP.eval_coset [b] ρ (by simpa [PP.eval] using hcb) x
            simpa [PP.eval, PP.hom] using this
          exact and_congr Iff.rfl hb_iff
        · left
          ext x; simpa using fun h1 h2 => hex ⟨x, h1, h2⟩
      -- Helper: `addSubgroupIndex HA (HA ⊓ K) = addSubgroupIndex HA K`
      have hidx_inf : ∀ K : AddSubgroup A,
          addSubgroupIndex HA (HA ⊓ K) = addSubgroupIndex HA K := by
        intro K; unfold addSubgroupIndex
        have : (HA ⊓ K).addSubgroupOf HA = K.addSubgroupOf HA := by
          ext x; simp [AddSubgroup.mem_addSubgroupOf]
        rw [this]
      -- Main equivalence for `elimExPPNeg pos neg'`
      dsimp only [elimExPPNeg, neg']
      simp only [AGF.eval_disjAGF, List.mem_map, exists_exists_and_eq_and,
        AGF.eval_mkAnd, AGF.eval_ofPP, elimExPP_iff, AGF.eval_conjAGF, AGF.eval]
      constructor
      · rintro ⟨maskI, hmaskI, ⟨x₀, hx₀⟩, ⟨hsel_le, hunsel_gt⟩, maskT, hmaskT, htruth, hidx_le, hsum_pos⟩
        have hmaskI_len : maskI.length = r := length_of_mem_allMasks hmaskI
        set selNeg := filterByMask neg' maskI
        set unselNeg := filterByMask neg' (maskI.map (!·))
        set subJs := allSublists selNeg
        have hmaskT_len : maskT.length = subJs.length := length_of_mem_allMasks hmaskT
        -- First show `∃ x, pos(x) ∧ ∀ b ∈ selNeg, ¬ b(x)` via `coset_not_covered_iff`!
        let Ks : Fin selNeg.length → AddSubgroup A :=
          fun j => SubPP.toAddSubgroup A [(selNeg[j.val].1, selNeg[j.val].2.head)]
        have hfin_sel : ∀ j : Fin selNeg.length, addSubgroupIndex HA (Ks j) ≠ ⊤ := by
          intro j
          have hlt := hsel_le _ ⟨selNeg[j.val], List.getElem_mem _, rfl⟩
          rw [AGF.eval_mkNot, AGF.eval] at hlt
          intro htop; rw [htop] at hlt; exact hlt le_top
        let S : Fin selNeg.length → Set A :=
          fun j => {x : A | pos.eval (cons x ρ) ∧ selNeg[j.val].eval (cons x ρ)}
        have hS_spec : ∀ j : Fin selNeg.length,
            S j = ∅ ∨ ∃ c, c - x₀ ∈ HA ∧ ∀ x, x ∈ S j ↔ x - c ∈ HA ⊓ Ks j :=
          fun j => hsub_eq x₀ hx₀ selNeg[j.val]
        -- Connect `terms` to the `Finset (Fin selNeg.length)` sum in `coset_not_covered_iff`!
        obtain ⟨e, he⟩ := allMasks_finset_equiv selNeg.length
        have hsubJs_len : subJs.length = (allMasks selNeg.length).length := by simp [subJs, allSublists]
        have hzip_len : (subJs.zip maskT).length = (allMasks selNeg.length).length := by
          simp [hsubJs_len, hmaskT_len]
        -- For each `idx : Fin (allMasks selNeg.length).length`, check what `subJs[idx]` and `maskT[idx]` give!
        have htruth_idx : ∀ idx : Fin (allMasks selNeg.length).length,
            let J := e idx
            (maskT[idx.val]'(by omega) = true ↔
              ∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ J, x ∈ S j) := by
          intro idx
          have hmem_zip : (subJs[idx.val]'(by omega), maskT[idx.val]'(by omega)) ∈ subJs.zip maskT := by
            have h1 := List.getElem_mem (l := subJs.zip maskT) (n := idx.val) (h := by omega)
            rwa [List.getElem_zip] at h1
          have ht := htruth _ ⟨_, hmem_zip, rfl⟩
          have hJ_iff : (∃ x, PP.eval (cons x ρ) (subJs[idx.val]'(by omega) ++ pos)) ↔
              ∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ e idx, x ∈ S j := by
            constructor
            · rintro ⟨x, hx⟩
              have hxpos : pos.eval (cons x ρ) := fun b hb => hx b (List.mem_append_right _ hb)
              refine ⟨x, (PP.eval_coset pos ρ hx₀ x).1 hxpos, fun j hj => ⟨hxpos, ?_⟩⟩
              have hbit : ((allMasks selNeg.length)[idx.val])[j.val]'(by
                  rw [length_of_mem_allMasks (List.getElem_mem _)]; exact j.isLt) = true :=
                (he idx j).1 hj
              have hmem_sub : selNeg[j.val] ∈ subJs[idx.val]'(by omega) := by
                simp only [subJs, allSublists, List.getElem_map]
                exact (filterByMask_mem_iff selNeg _ (length_of_mem_allMasks (List.getElem_mem _)).symm _).2
                  ⟨j, hbit, rfl⟩
              exact hx _ (List.mem_append_left _ hmem_sub)
            · rintro ⟨x, hxH, hxS⟩
              have hxpos : pos.eval (cons x ρ) := (PP.eval_coset pos ρ hx₀ x).2 hxH
              refine ⟨x, fun b hb => ?_⟩
              rcases List.mem_append.1 hb with hbJ | hbpos
              · simp only [subJs, allSublists, List.getElem_map] at hbJ
                obtain ⟨j, hjbit, rfl⟩ :=
                  (filterByMask_mem_iff selNeg _ (length_of_mem_allMasks (List.getElem_mem _)).symm _).1 hbJ
                exact (hxS j ((he idx j).2 hjbit)).2
              · exact hxpos b hbpos
          cases hmb : maskT[idx.val]'(by omega) <;>
            simp only [hmb, Bool.false_eq_true, ↓reduceIte, false_iff, true_iff,
              AGF.eval_mkNot, AGF.eval_ofPP, elimExPP_iff] at ht ⊢
          · exact fun h => ht (hJ_iff.2 h)
          · exact hJ_iff.1 ht
        -- Show `terms` gives the exact same sign as `coset_not_covered_iff`!
        have hex_sel : ∃ x, x - x₀ ∈ HA ∧ ∀ j : Fin selNeg.length, x ∉ S j := by
          rw [coset_not_covered_iff HA x₀ selNeg.length Ks hfin_sel S hS_spec]
          -- Relate `terms` to `∑ J : Finset (Fin selNeg.length), ...`!
          set terms : List (ℤ × SubPP) := (subJs.zip maskT).filterMap fun p =>
            if p.2 = true then some ((-1 : ℤ) ^ p.1.length, p.1.map fun a => (a.1, a.2.head)) else none
          set P_terms : ℕ := (terms.map fun t => (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat).prod
          set P_all : ℕ := ∏ J : Finset (Fin selNeg.length),
            (addSubgroupIndex HA (infSubgroups HA (J.toList.map Ks))).toNat
          have hidx_eq : ∀ idx : Fin (allMasks selNeg.length).length,
              addSubgroupIndex HA (SubPP.toAddSubgroup A ((subJs[idx.val]'(by omega)).map (fun a => (a.1, a.2.head)))) =
                addSubgroupIndex HA (infSubgroups HA ((e idx).toList.map Ks)) := by
            intro idx
            rw [← hidx_inf]
            have hmask_len := length_of_mem_allMasks (List.getElem_mem (l := allMasks selNeg.length) (n := idx.val) (h := idx.isLt))
            have heq_sub : subJs[idx.val]'(by omega) = filterByMask selNeg (allMasks selNeg.length)[idx.val] := by
              simp [subJs, allSublists]
            rw [heq_sub, filterByMask_toAddSubgroup HA selNeg _ hmask_len.symm]
            congr 1
            have hset_eq : (Finset.univ.filter fun i : Fin selNeg.length =>
                ((allMasks selNeg.length)[idx.val])[i.val]'(by rw [hmask_len]; exact i.isLt) = true) = e idx := by
              ext i; simp [he idx i]
            rw [hset_eq]
          have hlen_eq : ∀ idx : Fin (allMasks selNeg.length).length,
              (subJs[idx.val]'(by omega)).length = (e idx).card := by
            intro idx
            have hmask_len := length_of_mem_allMasks (List.getElem_mem (l := allMasks selNeg.length) (n := idx.val) (h := idx.isLt))
            have heq_sub : subJs[idx.val]'(by omega) = filterByMask selNeg (allMasks selNeg.length)[idx.val] := by
              simp [subJs, allSublists]
            rw [heq_sub, filterByMask_length_eq_card selNeg _ hmask_len.symm]
            congr 1; ext i; simp [he idx i]
          -- Multiply `sum_terms` by `P_all` and `sum_all` by `P_terms`: they are EQUAL!
          have hP_terms_pos : 0 < P_terms := by
            have haux : ∀ L : List (ℤ × SubPP),
                (∀ t ∈ L, addSubgroupIndex HA (SubPP.toAddSubgroup A t.2) ≠ ⊤) →
                0 < (L.map fun t => (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat).prod := by
              intro L hL
              induction L with
              | nil => simp
              | cons t rest ih =>
                simp only [List.map_cons, List.prod_cons]
                have hne := hL t (List.mem_cons_self ..)
                have hpos : 0 < (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat :=
                  Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero HA (SubPP.toAddSubgroup A t.2) (by
                    rw [← ENat.natCast_toNat hne]; exact congrArg Nat.cast h0)
                exact Nat.mul_pos hpos (ih fun t' ht' => hL t' (List.mem_cons_of_mem _ ht'))
            exact haux terms fun t ht => ne_top_of_le_ne_top (ENat.coe_ne_top _) (hidx_le t ht)
          have hP_all_pos : 0 < P_all := by
            refine Finset.prod_pos fun J _ => ?_
            have hJ_fin : addSubgroupIndex HA (infSubgroups HA (J.toList.map Ks)) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ?_ (addSubgroupIndex_infSubgroups_le_prod HA (J.toList.map Ks))
              refine list_prod_enat_ne_top _ fun x hx => ?_
              obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
              obtain ⟨j, -, rfl⟩ := List.mem_map.1 hK
              exact hfin_sel j
            exact Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero HA _ (by
              rw [← ENat.natCast_toNat hJ_fin]; exact congrArg Nat.cast h0)
          -- Compare the two sums by multiplying by `P_all` and `P_terms`!
          have hsum_eq :
              (terms.map fun t =>
                t.1 * ((P_terms / (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat : ℕ) : ℤ)).sum *
                (P_all : ℤ) =
              (∑ J : Finset (Fin selNeg.length),
                if (∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ J, x ∈ S j) then
                  (-1 : ℤ) ^ J.card *
                    ((P_all / (addSubgroupIndex HA (infSubgroups HA (J.toList.map Ks))).toNat : ℕ) : ℤ)
                else 0) * (P_terms : ℤ) := by
            have hlist_filterMap_sum : ∀ (L : List (PP × Bool)) (f : ℤ × SubPP → ℤ),
                ((L.filterMap fun p => if p.2 = true then
                    some ((-1 : ℤ) ^ p.1.length, p.1.map fun a => (a.1, a.2.head)) else none).map f).sum =
                ∑ k : Fin L.length, if L[k.val].2 = true then
                    f ((-1 : ℤ) ^ L[k.val].1.length, L[k.val].1.map fun a => (a.1, a.2.head)) else 0 := by
              intro L f
              induction L with
              | nil => simp
              | cons p rest ih =>
                symm
                refine (Fin.sum_univ_succ (fun k : Fin (rest.length + 1) =>
                  if (p :: rest)[k.val].2 = true then
                    f ((-1 : ℤ) ^ (p :: rest)[k.val].1.length,
                       (p :: rest)[k.val].1.map fun a => (a.1, a.2.head)) else 0)).trans ?_
                cases hp : p.2 <;> simp [hp, ih]
            rw [hlist_filterMap_sum, Finset.sum_mul, ← Equiv.sum_comp e, Finset.sum_mul]
            let eLen : Fin (subJs.zip maskT).length ≃ Fin (allMasks selNeg.length).length :=
              finCongr hzip_len
            rw [← Equiv.sum_comp eLen.symm]
            refine Finset.sum_congr rfl fun idx _ => ?_
            have hzip_idx : (subJs.zip maskT)[(eLen.symm idx).val] =
                (subJs[idx.val]'(by omega), maskT[idx.val]'(by omega)) := by
              simp [eLen, List.getElem_zip]
            rw [hzip_idx]
            dsimp only
            by_cases hb : maskT[idx.val]'(by omega) = true
            · have hexJ : ∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ e idx, x ∈ S j := (htruth_idx idx).1 hb
              rw [if_pos hb, if_pos hexJ, hlen_eq idx, hidx_eq idx]
              set d := (addSubgroupIndex HA (infSubgroups HA ((e idx).toList.map Ks))).toNat
              have hd_pos : 0 < d := by
                have hJ_fin : addSubgroupIndex HA (infSubgroups HA ((e idx).toList.map Ks)) ≠ ⊤ := by
                  refine ne_top_of_le_ne_top ?_ (addSubgroupIndex_infSubgroups_le_prod HA _)
                  refine list_prod_enat_ne_top _ fun x hx => ?_
                  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
                  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hK
                  exact hfin_sel j
                exact Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero HA _ (by
                  rw [← ENat.natCast_toNat hJ_fin]; exact congrArg Nat.cast h0)
              have hd_dvd_Pall : d ∣ P_all := Finset.dvd_prod_of_mem _ (Finset.mem_univ (e idx))
              have hd_dvd_Pterms : d ∣ P_terms := by
                have hmem_t : ((-1 : ℤ) ^ (subJs[idx.val]'(by omega)).length,
                    (subJs[idx.val]'(by omega)).map fun a => (a.1, a.2.head)) ∈ terms := by
                  refine List.mem_filterMap.2 ⟨(subJs[idx.val]'(by omega), maskT[idx.val]'(by omega)),
                    ?_, by simp [hb]⟩
                  have h1 := List.getElem_mem (l := subJs.zip maskT) (n := idx.val) (h := by omega)
                  rwa [List.getElem_zip] at h1
                have hmem_d : d ∈ terms.map fun t => (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat :=
                  List.mem_map.2 ⟨_, hmem_t, by rw [hidx_eq idx]⟩
                exact List.dvd_prod hmem_d
              have hnat : (P_terms / d) * P_all = (P_all / d) * P_terms := by
                obtain ⟨u, hu⟩ := hd_dvd_Pterms
                obtain ⟨v, hv⟩ := hd_dvd_Pall
                rw [hu, hv, Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos]
                ring
              have hint : ((P_terms / d : ℕ) : ℤ) * (P_all : ℤ) =
                  ((P_all / d : ℕ) : ℤ) * (P_terms : ℤ) := by exact_mod_cast hnat
              calc (-1 : ℤ) ^ (e idx).card * ((P_terms / d : ℕ) : ℤ) * (P_all : ℤ)
                  = (-1 : ℤ) ^ (e idx).card * (((P_terms / d : ℕ) : ℤ) * (P_all : ℤ)) := by ring
                _ = (-1 : ℤ) ^ (e idx).card * (((P_all / d : ℕ) : ℤ) * (P_terms : ℤ)) := by rw [hint]
                _ = (-1 : ℤ) ^ (e idx).card * ((P_all / d : ℕ) : ℤ) * (P_terms : ℤ) := by ring
            · have hnexJ : ¬ ∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ e idx, x ∈ S j := fun h => hb ((htruth_idx idx).2 h)
              rw [if_neg hb, if_neg hnexJ]; simp
          have hposZ : (0 : ℤ) < (terms.map fun t =>
              t.1 * ((P_terms / (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat : ℕ) : ℤ)).sum *
              (P_all : ℤ) := mul_pos hsum_pos (Int.natCast_pos.2 hP_all_pos)
          rw [hsum_eq] at hposZ
          exact pos_of_mul_pos_left hposZ (Int.natCast_nonneg P_terms)
        -- Now use `neumann_bound`: if `x₀ + HA` were covered by `neg'`, it would be covered by `selNeg`!
        by_contra hcov_all
        push Not at hcov_all
        -- Build coset list `cs` of length `≤ r` covering `HA`!
        let cs : List (A × AddSubgroup A) := neg'.filterMap fun b =>
          if h : ∃ c, pos.eval (cons c ρ) ∧ b.eval (cons c ρ) then
            some (h.choose - x₀, SubPP.toAddSubgroup A [(b.1, b.2.head)])
          else none
        have hcs_len : cs.length ≤ r := List.length_filterMap_le _ _
        have hcs_cov : ∀ h ∈ HA, ∃ p ∈ cs, h - p.1 ∈ p.2 := by
          intro h hh
          have hxpos : pos.eval (cons (x₀ + h) ρ) :=
            (PP.eval_coset pos ρ hx₀ (x₀ + h)).2 (by simpa using hh)
          obtain ⟨b, hb_mem, hxb⟩ := hcov_all (x₀ + h) hxpos
          have hex : ∃ c, pos.eval (cons c ρ) ∧ b.eval (cons c ρ) := ⟨x₀ + h, hxpos, hxb⟩
          refine ⟨(hex.choose - x₀, SubPP.toAddSubgroup A [(b.1, b.2.head)]),
            List.mem_filterMap.2 ⟨b, hb_mem, by rw [dif_pos hex]⟩, ?_⟩
          have hpos_b : PP.eval (cons hex.choose ρ) [b] :=
            fun x hx => by rw [List.mem_singleton.1 hx]; exact hex.choose_spec.2
          have hxb_b : PP.eval (cons (x₀ + h) ρ) [b] :=
            fun x hx => by rw [List.mem_singleton.1 hx]; exact hxb
          have hcos := (PP.eval_coset [b] ρ hpos_b (x₀ + h)).1 hxb_b
          have hsub : h - (hex.choose - x₀) = x₀ + h - hex.choose := by abel
          rw [hsub]; exact hcos
        have hB_mono : neumannBound cs.length ≤ B := by
          by_cases hcs0 : cs.length = 0
          · simp [neumannBound, hcs0, B]
            have hr0 : r ≠ 0 := by simp [r, neg']
            simp [hr0]
            exact Nat.one_le_pow _ _ (by omega)
          · have hr0 : r ≠ 0 := by simp [r, neg']
            simp [neumannBound, hcs0, B, hr0]
            calc cs.length ^ 2 ^ (cs.length - 1)
                ≤ r ^ 2 ^ (cs.length - 1) := Nat.pow_le_pow_left hcs_len _
              _ ≤ r ^ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega)
                    (Nat.pow_le_pow_right (by omega) (by omega))
        have hcov_B := neumann_bound HA cs hcs_cov
        obtain ⟨x, hxH, hx_miss⟩ := hex_sel
        obtain ⟨p, hp_cs, hp_le, hxp⟩ := hcov_B (x - x₀) hxH
        obtain ⟨b, hb_mem, hp_eq⟩ := List.mem_filterMap.1 hp_cs
        split_ifs at hp_eq with hex
        cases hp_eq
        -- Since `[HA : K_b] ≤ neumannBound cs.length ≤ B`, `b` CANNOT be in `unselNeg`, so `b ∈ selNeg`!
        have hb_le_B : addSubgroupIndex HA (SubPP.toAddSubgroup A [(b.1, b.2.head)]) ≤ B :=
          hp_le.trans (Nat.cast_le.2 hB_mono)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb_mem
        have hbit : maskI[k]'(by omega) = true := by
          by_contra hfalse
          have hbf : maskI[k]'(by omega) = false := Bool.eq_false_iff.2 hfalse
          have hmem_u : neg'[k] ∈ unselNeg :=
            (filterByMask_spec neg' maskI hmaskI_len.symm).2.2 ⟨k, hk⟩ hbf
          have hgt := hunsel_gt _ ⟨neg'[k], hmem_u, rfl⟩
          rw [AGF.eval] at hgt
          have hlt : (B : ℕ∞) < B + 1 := by exact_mod_cast Nat.lt_succ_self B
          exact not_le_of_gt hlt (hgt.trans hb_le_B)
        have hmem_s : neg'[k] ∈ selNeg :=
          (filterByMask_spec neg' maskI hmaskI_len.symm).2.1 ⟨k, hk⟩ hbit
        obtain ⟨j, hj, heq_j⟩ := List.mem_iff_getElem.1 hmem_s
        apply hx_miss ⟨j, hj⟩
        refine ⟨(PP.eval_coset pos ρ hx₀ x).2 hxH, ?_⟩
        rw [heq_j]
        have hsub : x - hex.choose = x - x₀ - (hex.choose - x₀) := by abel
        have hpos_one : PP.eval (cons hex.choose ρ) [neg'[k] ] :=
          fun b hb => by rw [List.mem_singleton.1 hb]; exact hex.choose_spec.2
        have hcos := (PP.eval_coset [neg'[k] ] ρ hpos_one x).2
          (show x - hex.choose ∈ SubPP.toAddSubgroup A [(neg'[k].1, neg'[k].2.head)] by
            rw [hsub]; exact hxp)
        exact hcos neg'[k] (List.mem_cons_self ..)
      · -- Backward: from `x` satisfying `pos` and avoiding all `neg'`, build `maskI` and `maskT`!
        rintro ⟨x₀, hx₀, hx₀_miss⟩
        let maskI : List Bool := neg'.map fun b =>
          decide (addSubgroupIndex HA (SubPP.toAddSubgroup A [(b.1, b.2.head)]) ≤ B)
        have hmaskI_len : maskI.length = r := by simp [maskI, r]
        set selNeg := filterByMask neg' maskI
        set unselNeg := filterByMask neg' (maskI.map (!·))
        set subJs := allSublists selNeg
        let maskT : List Bool := subJs.map fun J => decide (∃ x, (J ++ pos).eval (cons x ρ))
        have hmaskT_len : maskT.length = subJs.length := by simp [maskT]
        refine ⟨maskI, mem_allMasks hmaskI_len, ⟨x₀, hx₀⟩, ⟨?_, ?_⟩, maskT, mem_allMasks hmaskT_len,
          ?_, ?_, ?_⟩
        · rintro _ ⟨b, hb, rfl⟩
          rw [AGF.eval_mkNot, AGF.eval]
          obtain ⟨k, hk_bit, rfl⟩ :=
            (filterByMask_mem_iff neg' maskI hmaskI_len.symm b).1 hb
          simp only [maskI, List.getElem_map, decide_eq_true_eq] at hk_bit
          intro hge
          have hlt : (B : ℕ∞) < B + 1 := by exact_mod_cast Nat.lt_succ_self B
          exact not_le_of_gt hlt (hge.trans hk_bit)
        · rintro _ ⟨b, hb, rfl⟩
          rw [AGF.eval]
          obtain ⟨k, hk_bit, rfl⟩ :=
            (filterByMask_mem_iff neg' (maskI.map (!·)) (by simp [hmaskI_len, r]) b).1 hb
          simp only [List.getElem_map, Bool.not_eq_true', maskI, decide_eq_false_iff_not, not_le] at hk_bit
          cases hval : addSubgroupIndex HA (SubPP.toAddSubgroup A [(neg'[k.val].1, neg'[k.val].2.head)]) with
          | top => exact le_top
          | coe m =>
            rw [hval, Nat.cast_lt] at hk_bit
            exact_mod_cast Nat.succ_le_of_lt hk_bit
        · rintro _ ⟨⟨J, b⟩, hJb, rfl⟩
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hJb
          rw [List.getElem_zip] at hget
          have hJ_eq : subJs[k]'(by simp at hk; omega) = J := congrArg Prod.fst hget
          have hb_eq : maskT[k]'(by simp at hk; omega) = b := congrArg Prod.snd hget
          simp only [maskT, List.getElem_map, hJ_eq] at hb_eq
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, AGF.eval_mkNot, AGF.eval_ofPP, elimExPP_iff]
            exact of_decide_eq_false hb_eq
          · simp only [↓reduceIte, AGF.eval_ofPP, elimExPP_iff]
            exact of_decide_eq_true hb_eq
        · -- Bound every `t ∈ terms` by `M_I = B ^ selNeg.length`!
          intro t ht
          obtain ⟨⟨J, b⟩, hJb, hteq⟩ := List.mem_filterMap.1 ht
          cases b
          · simp at hteq
          · simp only [↓reduceIte, Option.some.injEq] at hteq
            subst hteq
            have hJ_sub : J ∈ subJs := (List.of_mem_zip hJb).1
            obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hJ_sub
            have hJ_le_len : (filterByMask selNeg m).length ≤ selNeg.length := by
              rw [filterByMask_length_eq_card selNeg m (length_of_mem_allMasks hm).symm]
              exact (Finset.card_le_univ _).trans (by simp)
            have hEach_le : ∀ a ∈ filterByMask selNeg m,
                addSubgroupIndex HA (SubPP.toAddSubgroup A [(a.1, a.2.head)]) ≤ B := by
              intro a ha
              have ha_sel : a ∈ selNeg :=
                (filterByMask_spec selNeg m (length_of_mem_allMasks hm).symm).1 a ha
              obtain ⟨k, hk_bit, rfl⟩ :=
                (filterByMask_mem_iff neg' maskI hmaskI_len.symm a).1 ha_sel
              simpa [maskI] using hk_bit
            have hB_pos : 1 ≤ B := by
              have hr0 : r ≠ 0 := by simp [r, neg']
              simp [B, neumannBound, hr0]
              exact Nat.one_le_pow _ _ (by omega)
            have hprod_bound : ∀ L : List DivAtom,
                (∀ a ∈ L, addSubgroupIndex HA (SubPP.toAddSubgroup A [(a.1, a.2.head)]) ≤ B) →
                addSubgroupIndex HA (SubPP.toAddSubgroup A (L.map fun a => (a.1, a.2.head))) ≤ (B ^ L.length : ℕ) := by
              intro L hL
              induction L with
              | nil =>
                have : SubPP.toAddSubgroup A ([] : SubPP) = ⊤ := by ext x; simp [SubPP.mem_toAddSubgroup]
                simp [this, addSubgroupIndex_top]
              | cons a rest ih =>
                have hcons : SubPP.toAddSubgroup A ((a :: rest).map fun a => (a.1, a.2.head)) =
                    SubPP.toAddSubgroup A [(a.1, a.2.head)] ⊓
                      SubPP.toAddSubgroup A (rest.map fun a => (a.1, a.2.head)) := by
                  ext x; simp [SubPP.mem_toAddSubgroup]
                rw [hcons, List.length_cons, pow_succ, Nat.cast_mul, mul_comm ((B ^ rest.length : ℕ) : ℕ∞)]
                exact (addSubgroupIndex_inf_le_mul HA _ _).trans
                  (mul_le_mul' (hL a (List.mem_cons_self ..))
                    (ih fun b hb => hL b (List.mem_cons_of_mem _ hb)))
            exact (hprod_bound _ hEach_le).trans
              (Nat.cast_le.2 (Nat.pow_le_pow_right hB_pos hJ_le_len))
        · -- Positivity of the inclusion-exclusion sum via `coset_not_covered_iff`!
          let Ks : Fin selNeg.length → AddSubgroup A :=
            fun j => SubPP.toAddSubgroup A [(selNeg[j.val].1, selNeg[j.val].2.head)]
          have hfin_sel : ∀ j : Fin selNeg.length, addSubgroupIndex HA (Ks j) ≠ ⊤ := by
            intro j
            obtain ⟨k, hk_bit, heq⟩ :=
              (filterByMask_mem_iff neg' maskI hmaskI_len.symm selNeg[j.val]).1 (List.getElem_mem _)
            simp only [maskI, List.getElem_map, decide_eq_true_eq] at hk_bit
            rw [heq] at hk_bit
            exact ne_top_of_le_ne_top (ENat.coe_ne_top B) hk_bit
          let S : Fin selNeg.length → Set A :=
            fun j => {x : A | pos.eval (cons x ρ) ∧ selNeg[j.val].eval (cons x ρ)}
          have hS_spec : ∀ j : Fin selNeg.length,
              S j = ∅ ∨ ∃ c, c - x₀ ∈ HA ∧ ∀ x, x ∈ S j ↔ x - c ∈ HA ⊓ Ks j :=
            fun j => hsub_eq x₀ hx₀ selNeg[j.val]
          have hnot_cov : ∃ x, x - x₀ ∈ HA ∧ ∀ j : Fin selNeg.length, x ∉ S j :=
            ⟨x₀, by simp, fun j ⟨_, hxj⟩ =>
              hx₀_miss selNeg[j.val] ((filterByMask_spec neg' maskI hmaskI_len.symm).1 _ (List.getElem_mem _)) hxj⟩
          have hIE_pos := (coset_not_covered_iff HA x₀ selNeg.length Ks hfin_sel S hS_spec).1 hnot_cov
          -- Now compare `terms` sum with `hIE_pos` (identical argument to forward direction!)
          obtain ⟨e, he⟩ := allMasks_finset_equiv selNeg.length
          have hsubJs_len : subJs.length = (allMasks selNeg.length).length := by simp [subJs, allSublists]
          have hzip_len : (subJs.zip maskT).length = (allMasks selNeg.length).length := by
            simp [hsubJs_len, hmaskT_len]
          set terms : List (ℤ × SubPP) := (subJs.zip maskT).filterMap fun p =>
            if p.2 = true then some ((-1 : ℤ) ^ p.1.length, p.1.map fun a => (a.1, a.2.head)) else none
          set P_terms : ℕ := (terms.map fun t => (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat).prod
          set P_all : ℕ := ∏ J : Finset (Fin selNeg.length),
            (addSubgroupIndex HA (infSubgroups HA (J.toList.map Ks))).toNat
          have hidx_eq : ∀ idx : Fin (allMasks selNeg.length).length,
              addSubgroupIndex HA (SubPP.toAddSubgroup A ((subJs[idx.val]'(by omega)).map (fun a => (a.1, a.2.head)))) =
                addSubgroupIndex HA (infSubgroups HA ((e idx).toList.map Ks)) := by
            intro idx
            rw [← hidx_inf]
            have hmask_len := length_of_mem_allMasks (List.getElem_mem (l := allMasks selNeg.length) (n := idx.val) (h := idx.isLt))
            have heq_sub : subJs[idx.val]'(by omega) = filterByMask selNeg (allMasks selNeg.length)[idx.val] := by
              simp [subJs, allSublists]
            rw [heq_sub, filterByMask_toAddSubgroup HA selNeg _ hmask_len.symm]
            congr 1
            have hset_eq : (Finset.univ.filter fun i : Fin selNeg.length =>
                ((allMasks selNeg.length)[idx.val])[i.val]'(by rw [hmask_len]; exact i.isLt) = true) = e idx := by
              ext i; simp [he idx i]
            rw [hset_eq]
          have hlen_eq : ∀ idx : Fin (allMasks selNeg.length).length,
              (subJs[idx.val]'(by omega)).length = (e idx).card := by
            intro idx
            have hmask_len := length_of_mem_allMasks (List.getElem_mem (l := allMasks selNeg.length) (n := idx.val) (h := idx.isLt))
            have heq_sub : subJs[idx.val]'(by omega) = filterByMask selNeg (allMasks selNeg.length)[idx.val] := by
              simp [subJs, allSublists]
            rw [heq_sub, filterByMask_length_eq_card selNeg _ hmask_len.symm]
            congr 1; ext i; simp [he idx i]
          have htruth_idx : ∀ idx : Fin (allMasks selNeg.length).length,
              maskT[idx.val]'(by omega) = true ↔ ∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ e idx, x ∈ S j := by
            intro idx
            simp only [maskT, List.getElem_map, decide_eq_true_eq]
            constructor
            · rintro ⟨x, hx⟩
              have hxpos : pos.eval (cons x ρ) := fun b hb => hx b (List.mem_append_right _ hb)
              refine ⟨x, (PP.eval_coset pos ρ hx₀ x).1 hxpos, fun j hj => ⟨hxpos, ?_⟩⟩
              have hbit : ((allMasks selNeg.length)[idx.val])[j.val]'(by
                  rw [length_of_mem_allMasks (List.getElem_mem _)]; exact j.isLt) = true :=
                (he idx j).1 hj
              have hmem_sub : selNeg[j.val] ∈ subJs[idx.val]'(by omega) := by
                simp only [subJs, allSublists, List.getElem_map]
                exact (filterByMask_mem_iff selNeg _ (length_of_mem_allMasks (List.getElem_mem _)).symm _).2
                  ⟨j, hbit, rfl⟩
              exact hx _ (List.mem_append_left _ hmem_sub)
            · rintro ⟨x, hxH, hxS⟩
              have hxpos : pos.eval (cons x ρ) := (PP.eval_coset pos ρ hx₀ x).2 hxH
              refine ⟨x, fun b hb => ?_⟩
              rcases List.mem_append.1 hb with hbJ | hbpos
              · simp only [subJs, allSublists, List.getElem_map] at hbJ
                obtain ⟨j, hjbit, rfl⟩ :=
                  (filterByMask_mem_iff selNeg _ (length_of_mem_allMasks (List.getElem_mem _)).symm _).1 hbJ
                exact (hxS j ((he idx j).2 hjbit)).2
              · exact hxpos b hbpos
          have hP_terms_pos : 0 < P_terms := by
            have haux : ∀ L : List (ℤ × SubPP),
                (∀ t ∈ L, addSubgroupIndex HA (SubPP.toAddSubgroup A t.2) ≠ ⊤) →
                0 < (L.map fun t => (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat).prod := by
              intro L hL
              induction L with
              | nil => simp
              | cons t rest ih =>
                simp only [List.map_cons, List.prod_cons]
                have hne := hL t (List.mem_cons_self ..)
                have hpos : 0 < (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat :=
                  Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero HA (SubPP.toAddSubgroup A t.2) (by
                    rw [← ENat.natCast_toNat hne]; exact congrArg Nat.cast h0)
                exact Nat.mul_pos hpos (ih fun t' ht' => hL t' (List.mem_cons_of_mem _ ht'))
            refine haux terms fun t ht => ?_
            obtain ⟨⟨J, b⟩, hJb, hteq⟩ := List.mem_filterMap.1 ht
            cases b
            · simp at hteq
            · simp only [↓reduceIte, Option.some.injEq] at hteq
              subst hteq
              obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hJb
              rw [List.getElem_zip] at hget
              have hJ_eq : subJs[k]'(by simp at hk; omega) = J := congrArg Prod.fst hget
              rw [← hJ_eq, hidx_eq ⟨k, by omega⟩]
              refine ne_top_of_le_ne_top ?_ (addSubgroupIndex_infSubgroups_le_prod HA _)
              refine list_prod_enat_ne_top _ fun x hx => ?_
              obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
              obtain ⟨j, -, rfl⟩ := List.mem_map.1 hK
              exact hfin_sel j
          have hP_all_pos : 0 < P_all := by
            refine Finset.prod_pos fun J _ => ?_
            have hJ_fin : addSubgroupIndex HA (infSubgroups HA (J.toList.map Ks)) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ?_ (addSubgroupIndex_infSubgroups_le_prod HA (J.toList.map Ks))
              refine list_prod_enat_ne_top _ fun x hx => ?_
              obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
              obtain ⟨j, -, rfl⟩ := List.mem_map.1 hK
              exact hfin_sel j
            exact Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero HA _ (by
              rw [← ENat.natCast_toNat hJ_fin]; exact congrArg Nat.cast h0)
          have hsum_eq :
              (terms.map fun t =>
                t.1 * ((P_terms / (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat : ℕ) : ℤ)).sum *
                (P_all : ℤ) =
              (∑ J : Finset (Fin selNeg.length),
                if (∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ J, x ∈ S j) then
                  (-1 : ℤ) ^ J.card *
                    ((P_all / (addSubgroupIndex HA (infSubgroups HA (J.toList.map Ks))).toNat : ℕ) : ℤ)
                else 0) * (P_terms : ℤ) := by
            have hlist_filterMap_sum : ∀ (L : List (PP × Bool)) (f : ℤ × SubPP → ℤ),
                ((L.filterMap fun p => if p.2 = true then
                    some ((-1 : ℤ) ^ p.1.length, p.1.map fun a => (a.1, a.2.head)) else none).map f).sum =
                ∑ k : Fin L.length, if L[k.val].2 = true then
                    f ((-1 : ℤ) ^ L[k.val].1.length, L[k.val].1.map fun a => (a.1, a.2.head)) else 0 := by
              intro L f
              induction L with
              | nil => simp
              | cons p rest ih =>
                symm
                refine (Fin.sum_univ_succ (fun k : Fin (rest.length + 1) =>
                  if (p :: rest)[k.val].2 = true then
                    f ((-1 : ℤ) ^ (p :: rest)[k.val].1.length,
                       (p :: rest)[k.val].1.map fun a => (a.1, a.2.head)) else 0)).trans ?_
                cases hp : p.2 <;> simp [hp, ih]
            rw [hlist_filterMap_sum, Finset.sum_mul, ← Equiv.sum_comp e, Finset.sum_mul]
            let eLen : Fin (subJs.zip maskT).length ≃ Fin (allMasks selNeg.length).length :=
              finCongr hzip_len
            rw [← Equiv.sum_comp eLen.symm]
            refine Finset.sum_congr rfl fun idx _ => ?_
            have hzip_idx : (subJs.zip maskT)[(eLen.symm idx).val] =
                (subJs[idx.val]'(by omega), maskT[idx.val]'(by omega)) := by
              simp [eLen, List.getElem_zip]
            rw [hzip_idx]
            dsimp only
            by_cases hb : maskT[idx.val]'(by omega) = true
            · have hexJ : ∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ e idx, x ∈ S j := (htruth_idx idx).1 hb
              rw [if_pos hb, if_pos hexJ, hlen_eq idx, hidx_eq idx]
              set d := (addSubgroupIndex HA (infSubgroups HA ((e idx).toList.map Ks))).toNat
              have hd_pos : 0 < d := by
                have hJ_fin : addSubgroupIndex HA (infSubgroups HA ((e idx).toList.map Ks)) ≠ ⊤ := by
                  refine ne_top_of_le_ne_top ?_ (addSubgroupIndex_infSubgroups_le_prod HA _)
                  refine list_prod_enat_ne_top _ fun x hx => ?_
                  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
                  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hK
                  exact hfin_sel j
                exact Nat.pos_of_ne_zero fun h0 => addSubgroupIndex_ne_zero HA _ (by
                  rw [← ENat.natCast_toNat hJ_fin]; exact congrArg Nat.cast h0)
              have hd_dvd_Pall : d ∣ P_all := Finset.dvd_prod_of_mem _ (Finset.mem_univ (e idx))
              have hd_dvd_Pterms : d ∣ P_terms := by
                have hmem_t : ((-1 : ℤ) ^ (subJs[idx.val]'(by omega)).length,
                    (subJs[idx.val]'(by omega)).map fun a => (a.1, a.2.head)) ∈ terms := by
                  refine List.mem_filterMap.2 ⟨(subJs[idx.val]'(by omega), maskT[idx.val]'(by omega)),
                    ?_, by simp [hb]⟩
                  have h1 := List.getElem_mem (l := subJs.zip maskT) (n := idx.val) (h := by omega)
                  rwa [List.getElem_zip] at h1
                have hmem_d : d ∈ terms.map fun t => (addSubgroupIndex HA (SubPP.toAddSubgroup A t.2)).toNat :=
                  List.mem_map.2 ⟨_, hmem_t, by rw [hidx_eq idx]⟩
                exact List.dvd_prod hmem_d
              have hnat : (P_terms / d) * P_all = (P_all / d) * P_terms := by
                obtain ⟨u, hu⟩ := hd_dvd_Pterms
                obtain ⟨v, hv⟩ := hd_dvd_Pall
                rw [hu, hv, Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos]
                ring
              have hint : ((P_terms / d : ℕ) : ℤ) * (P_all : ℤ) =
                  ((P_all / d : ℕ) : ℤ) * (P_terms : ℤ) := by exact_mod_cast hnat
              calc (-1 : ℤ) ^ (e idx).card * ((P_terms / d : ℕ) : ℤ) * (P_all : ℤ)
                  = (-1 : ℤ) ^ (e idx).card * (((P_terms / d : ℕ) : ℤ) * (P_all : ℤ)) := by ring
                _ = (-1 : ℤ) ^ (e idx).card * (((P_all / d : ℕ) : ℤ) * (P_terms : ℤ)) := by rw [hint]
                _ = (-1 : ℤ) ^ (e idx).card * ((P_all / d : ℕ) : ℤ) * (P_terms : ℤ) := by ring
            · have hnexJ : ¬ ∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ e idx, x ∈ S j := fun h => hb ((htruth_idx idx).2 h)
              rw [if_neg hb, if_neg hnexJ]; simp
          have hposZ : (0 : ℤ) < (∑ J : Finset (Fin selNeg.length),
              if (∃ x, x - x₀ ∈ HA ∧ ∀ j ∈ J, x ∈ S j) then
                (-1 : ℤ) ^ J.card *
                  ((P_all / (addSubgroupIndex HA (infSubgroups HA (J.toList.map Ks))).toNat : ℕ) : ℤ)
              else 0) * (P_terms : ℤ) := mul_pos hIE_pos (Int.natCast_pos.2 hP_terms_pos)
          rw [← hsum_eq] at hposZ
          exact pos_of_mul_pos_left hposZ (Int.natCast_nonneg P_all)

theorem elimExAGF_iff {A : Type*} [AddCommGroup A] (ρ : ℕ → A) (φ : AGF) :
    (elimExAGF φ).eval ρ ↔ ∃ x : A, φ.eval (cons x ρ) := by
  unfold elimExAGF
  rw [AGF.eval_disjAGF]
  simp only [List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨cls, hcls, hev⟩
    unfold elimExClause at hev
    simp only [AGF.eval_mkAnd, AGF.eval_conjAGF, elimExPPNeg_iff] at hev
    obtain ⟨hsents, x, hxpos, hxneg⟩ := hev
    refine ⟨x, (toDNF_iff (cons x ρ) true φ).1 ⟨cls, hcls, fun l hl => ?_⟩⟩
    cases l with
    | div b a =>
      cases b
      · exact hxneg a (List.mem_filterMap.2 ⟨.div false a, hl, rfl⟩)
      · exact hxpos a (List.mem_filterMap.2 ⟨.div true a, hl, rfl⟩)
    | sent ψ =>
      have hψ := hsents ψ (List.mem_filterMap.2 ⟨.sent ψ, hl, rfl⟩)
      exact (toDNF_sent_indep true φ cls hcls ψ hl ρ (cons x ρ)).1 hψ
  · rintro ⟨x, hx⟩
    obtain ⟨cls, hcls, hlit⟩ := (toDNF_iff (cons x ρ) true φ).2 hx
    refine ⟨cls, hcls, ?_⟩
    unfold elimExClause
    simp only [AGF.eval_mkAnd, AGF.eval_conjAGF, elimExPPNeg_iff]
    refine ⟨fun ψ hψ => ?_, x, fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨l, hl, heq⟩ := List.mem_filterMap.1 hψ
      cases l with
      | div _ _ => cases heq
      | sent ψ' =>
        cases heq
        exact (toDNF_sent_indep true φ cls hcls ψ hl (cons x ρ) ρ).1 (hlit _ hl)
    · obtain ⟨l, hl, heq⟩ := List.mem_filterMap.1 ha
      cases l with
      | div b a' => cases b <;> cases heq; exact hlit _ hl
      | sent _ => cases heq
    · obtain ⟨l, hl, heq⟩ := List.mem_filterMap.1 ha
      cases l with
      | div b a' => cases b <;> cases heq; exact hlit _ hl
      | sent _ => cases heq

/-! ### Translating `addGroupLang` formulas to `AGF` -/

/-- Translate an `addGroupLang` term to a `ZLin`. -/
def termZLin {n : ℕ} : addGroupLang.Term (Empty ⊕ Fin n) → ZLin
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => ZLin.var (n - 1 - i.val)
  | .func .zero _ => []
  | .func .add ts => (termZLin (ts 0)).add (termZLin (ts 1))
  | .func .neg ts => (termZLin (ts 0)).neg

theorem eval_termZLin {A : Type*} [AddCommGroup A] {n : ℕ} (xs : Fin n → A)
    (t : addGroupLang.Term (Empty ⊕ Fin n)) :
    (termZLin t).eval (envOf xs) = t.realize (Sum.elim Empty.elim xs) := by
  induction t with
  | var v =>
    cases v with
    | inl e => exact Empty.elim e
    | inr i => exact ZLin.eval_var_envOf xs i
  | func f ts ih =>
    cases f with
    | zero => rfl
    | add =>
      change ZLin.eval (envOf xs) ((termZLin (ts 0)).add (termZLin (ts 1))) =
        (ts 0).realize (Sum.elim Empty.elim xs) + (ts 1).realize (Sum.elim Empty.elim xs)
      rw [ZLin.eval_add, ih 0, ih 1]
    | neg =>
      change (termZLin (ts 0)).neg.eval (envOf xs) = -(ts 0).realize (Sum.elim Empty.elim xs)
      rw [ZLin.eval_neg, ih 0]

/-- Translate an `addGroupLang` bounded formula to a quantifier-free `AGF`. -/
def toAGF : {n : ℕ} → addGroupLang.BoundedFormula Empty n → AGF
  | _, .falsum => .ff
  | _, .equal t₁ t₂ => .div 0 ((termZLin t₁).sub (termZLin t₂))
  | _, .rel r _ => Empty.elim r
  | _, .imp φ ψ => AGF.mkOr (AGF.mkNot (toAGF φ)) (toAGF ψ)
  | _, .all φ => AGF.mkNot (elimExAGF (AGF.mkNot (toAGF φ)))

theorem toAGF_iff {A : Type*} [AddCommGroup A] :
    ∀ {n : ℕ} (φ : addGroupLang.BoundedFormula Empty n) (xs : Fin n → A),
      (toAGF φ).eval (envOf xs) ↔ φ.Realize Empty.elim xs
  | _, .falsum, _ => by simp [toAGF, AGF.eval, BoundedFormula.Realize]
  | _, .equal t₁ t₂, xs => by
    simp only [toAGF, AGF.eval, zero_smul, ZLin.eval_sub, eval_termZLin,
      BoundedFormula.Realize, exists_const]
    rw [eq_comm, sub_eq_zero]
  | _, .rel r _, _ => Empty.elim r
  | _, .imp φ ψ, xs => by
    simp only [toAGF, AGF.eval_mkOr, AGF.eval_mkNot, toAGF_iff φ xs, toAGF_iff ψ xs,
      BoundedFormula.realize_imp]
    tauto
  | _, .all φ, xs => by
    simp only [toAGF, AGF.eval_mkNot, elimExAGF_iff, BoundedFormula.realize_all]
    constructor
    · intro h x
      by_contra hnx
      apply h
      refine ⟨x, ?_⟩
      rw [← envOf_snoc, toAGF_iff φ (Fin.snoc xs x)]
      exact hnx
    · rintro h ⟨x, hnx⟩
      rw [← envOf_snoc, toAGF_iff φ (Fin.snoc xs x)] at hnx
      exact hnx (h x)

end BaurMonk

/-! ## Szmielew building blocks, exact pp-index formulas, and finite profiles -/

section Szmielew

/-! ### Computable `p`-adic valuation and prime factor list -/

/-- Structurally recursive helper for `p`-adic valuation. -/
def vpAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if p ≤ 1 || n == 0 || n % p != 0 then 0
    else 1 + vpAux p fuel (n / p)

/-- Computable `p`-adic valuation of `n` (returns `0` if `n = 0` or `p ≤ 1`). -/
def vp (p n : ℕ) : ℕ := vpAux p n n

theorem vpAux_eq_zero_of_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ (fuel n : ℕ), ¬ p ∣ n → vpAux p fuel n = 0
  | 0, _, _ => rfl
  | fuel + 1, n, hnd => by
    unfold vpAux
    have hmod : n % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hcond : (p ≤ 1 || n == 0 || n % p != 0) = true := by simp [hmod]
    rw [hcond, if_pos rfl]

theorem vpAux_indep {p : ℕ} (hp : p.Prime) :
    ∀ (f₁ f₂ n : ℕ), n ≤ f₁ → n ≤ f₂ → vpAux p f₁ n = vpAux p f₂ n
  | 0, f₂, n, h₁, _ => by
    have hn : n = 0 := by omega
    subst hn
    cases f₂ <;> simp [vpAux]
  | f₁ + 1, 0, n, _, h₂ => by
    have hn : n = 0 := by omega
    subst hn; simp [vpAux]
  | f₁ + 1, f₂ + 1, n, h₁, h₂ => by
    unfold vpAux
    by_cases hcond : (p ≤ 1 || n == 0 || n % p != 0) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hn0 : n ≠ 0 := by
        intro h; subst h; simp at hcond
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      rw [vpAux_indep hp f₁ f₂ (n / p) (by omega) (by omega)]

theorem vp_zero (p : ℕ) : vp p 0 = 0 := rfl

theorem vp_eq_zero_of_not_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} (hnd : ¬ p ∣ n) : vp p n = 0 :=
  vpAux_eq_zero_of_not_dvd hp n n hnd

theorem vp_mul_self {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    vp p (p * n) = 1 + vp p n := by
  unfold vp
  have hpos : 0 < p * n := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hn)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm]
  conv_lhs => unfold vpAux
  rw [← hm]
  have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
  have hcond : (p ≤ 1 || p * n == 0 || p * n % p != 0) = false := by
    simp [hp1, hpos.ne', Nat.mul_mod_right]
  rw [hcond, if_neg (by decide), Nat.mul_div_cancel_left n hp.pos]
  have hle : n ≤ m := by
    have : n < p * n := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn) hp.one_lt
    omega
  rw [vpAux_indep hp m n n hle le_rfl]

theorem pow_vp_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) : p ^ vp p n ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn; exact dvd_zero _
    · by_cases hdvd : p ∣ n
      · obtain ⟨k, rfl⟩ := hdvd
        have hk0 : k ≠ 0 := fun h => hn (by simp [h])
        have hklt : k < p * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
        rw [vp_mul_self hp hk0, pow_add, pow_one]
        exact mul_dvd_mul_left p (ih k hklt)
      · rw [vp_eq_zero_of_not_dvd hp hdvd, pow_zero]; exact one_dvd _

theorem not_dvd_div_pow_vp {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ¬ p ∣ (n / p ^ vp p n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hdvd : p ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk0 : k ≠ 0 := fun h => hn (by simp [h])
      have hklt : k < p * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
      rw [vp_mul_self hp hk0, pow_add, pow_one, Nat.mul_div_mul_left _ _ hp.pos]
      exact ih k hklt hk0
    · rw [vp_eq_zero_of_not_dvd hp hdvd, pow_zero, Nat.div_one]
      exact hdvd

theorem pow_dvd_iff_le_vp {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    p ^ k ∣ n ↔ k ≤ vp p n := by
  constructor
  · intro hdvd
    by_contra hlt
    set v := vp p n with hv_def
    have hge : v + 1 ≤ k := by omega
    have h1 : p ^ (v + 1) ∣ n := (Nat.pow_dvd_pow p hge).trans hdvd
    have hfac : n = p ^ v * (n / p ^ v) := (Nat.mul_div_cancel' (pow_vp_dvd hp n)).symm
    have h1' : p ^ v * p ∣ p ^ v * (n / p ^ v) := by
      rw [← pow_succ, ← hfac]; exact h1
    exact not_dvd_div_pow_vp hp hn ((mul_dvd_mul_iff_left (pow_ne_zero v hp.ne_zero)).1 h1')
  · intro hle
    exact (Nat.pow_dvd_pow p hle).trans (pow_vp_dvd hp n)

theorem vp_mul {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vp p (a * b) = vp p a + vp p b := by
  apply le_antisymm
  · by_contra hgt
    set va := vp p a
    set vb := vp p b
    have hge : va + vb + 1 ≤ vp p (a * b) := by omega
    have h1 : p ^ (va + vb + 1) ∣ a * b := (pow_dvd_iff_le_vp hp (Nat.mul_ne_zero ha hb) _).2 hge
    have ha_eq : a = p ^ va * (a / p ^ va) := (Nat.mul_div_cancel' (pow_vp_dvd hp a)).symm
    have hb_eq : b = p ^ vb * (b / p ^ vb) := (Nat.mul_div_cancel' (pow_vp_dvd hp b)).symm
    have hprod_eq : a * b = p ^ (va + vb) * ((a / p ^ va) * (b / p ^ vb)) := by
      conv_lhs => rw [ha_eq, hb_eq]
      rw [pow_add]; ring
    have h2 : p ^ (va + vb) * p ∣ p ^ (va + vb) * ((a / p ^ va) * (b / p ^ vb)) := by
      rw [← pow_succ, ← hprod_eq]; exact h1
    have h3 : p ∣ (a / p ^ va) * (b / p ^ vb) :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).1 h2
    rcases hp.dvd_mul.1 h3 with h4 | h5
    · exact not_dvd_div_pow_vp hp ha h4
    · exact not_dvd_div_pow_vp hp hb h5
  · rw [← pow_dvd_iff_le_vp hp (Nat.mul_ne_zero ha hb), pow_add]
    exact mul_dvd_mul (pow_vp_dvd hp a) (pow_vp_dvd hp b)

/-- Strip all factors of `d` from `n` using structural recursion on `fuel`. -/
def stripFactorAux (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    if d ≤ 1 || n == 0 || n % d != 0 then n
    else stripFactorAux d fuel (n / d)

theorem stripFactorAux_le (d : ℕ) : ∀ fuel n, stripFactorAux d fuel n ≤ n
  | 0, _ => le_rfl
  | fuel + 1, n => by
    unfold stripFactorAux
    split_ifs
    · exact le_rfl
    · exact (stripFactorAux_le d fuel (n / d)).trans (Nat.div_le_self n d)

theorem stripFactorAux_dvd (d : ℕ) : ∀ fuel n, stripFactorAux d fuel n ∣ n
  | 0, _ => dvd_rfl
  | fuel + 1, n => by
    unfold stripFactorAux
    split_ifs with h
    · exact dvd_rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, not_or,
        not_le, not_not] at h
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h.2
      exact (stripFactorAux_dvd d fuel (n / d)).trans (Nat.div_dvd_of_dvd hdvd)

theorem stripFactorAux_pos (d : ℕ) : ∀ fuel n, 0 < n → 0 < stripFactorAux d fuel n
  | 0, _, hn => hn
  | fuel + 1, n, hn => by
    unfold stripFactorAux
    split_ifs with h
    · exact hn
    · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, not_or,
        not_le, not_not] at h
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h.2
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      exact stripFactorAux_pos d fuel (n / d) hpos

theorem stripFactorAux_not_dvd (d : ℕ) (hd : 1 < d) :
    ∀ fuel n, n ≤ fuel → 0 < n → ¬ d ∣ stripFactorAux d fuel n
  | 0, n, hle, hn => by omega
  | fuel + 1, n, hle, hn => by
    unfold stripFactorAux
    by_cases hdvd : d ∣ n
    · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hcond : (d ≤ 1 || n == 0 || n % d != 0) = false := by
        have hd1 : ¬ d ≤ 1 := by omega
        have hn0 : n ≠ 0 := by omega
        simp [hd1, hn0, hmod]
      rw [hcond, if_neg (by decide)]
      have hlt : n / d < n := Nat.div_lt_self hn hd
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      exact stripFactorAux_not_dvd d hd fuel (n / d) (by omega) hpos
    · have hmod : n % d ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      have hcond : (d ≤ 1 || n == 0 || n % d != 0) = true := by simp [hmod]
      rw [hcond, if_pos rfl]
      exact hdvd

theorem prime_dvd_stripFactorAux_iff {d p : ℕ} (hp : p.Prime) (hpd : p ≠ d) (hd : d.Prime) :
    ∀ fuel n, p ∣ stripFactorAux d fuel n ↔ p ∣ n
  | 0, _ => Iff.rfl
  | fuel + 1, n => by
    unfold stripFactorAux
    split_ifs with h
    · exact Iff.rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, not_or,
        not_le, not_not] at h
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h.2
      rw [prime_dvd_stripFactorAux_iff hp hpd hd fuel (n / d)]
      obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left k hd.pos, hp.dvd_mul]
      have hnd : ¬ p ∣ d := fun h1 => hpd ((Nat.prime_dvd_prime_iff_eq hp hd).1 h1)
      simp [hnd]

/-- Structurally recursive prime factor list extractor (trial division from `d` up to `d + steps`). -/
def primeFactorsAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, n => if n > 1 then [n] else []
  | steps + 1, d, n =>
    if n ≤ 1 then []
    else if n % d == 0 then
      d :: primeFactorsAux steps (d + 1) (stripFactorAux d n n)
    else
      primeFactorsAux steps (d + 1) n

/-- Sorted, duplicate-free list of prime factors of `n` (empty if `n ≤ 1`). -/
def primeFactorsList (n : ℕ) : List ℕ := primeFactorsAux n 2 n

theorem primeFactorsAux_spec : ∀ (steps d n : ℕ),
    2 ≤ d → 0 < n → n ≤ d + steps → (∀ q, q.Prime → q ∣ n → d ≤ q) →
    (∀ p, p ∈ primeFactorsAux steps d n ↔ p.Prime ∧ p ∣ n) ∧
    (∀ p ∈ primeFactorsAux steps d n, d ≤ p) ∧
    (primeFactorsAux steps d n).Nodup
  | 0, d, n, hd, hn, hle, hmin => by
    unfold primeFactorsAux
    by_cases h1 : n > 1
    · rw [if_pos h1]
      have hne : n ≠ 1 := by omega
      have hnd : d ≤ n := by
        have hmf := Nat.minFac_prime hne
        exact (hmin n.minFac hmf (Nat.minFac_dvd n)).trans (Nat.minFac_le hn)
      have heq : n = d := by omega
      have hp_n : n.Prime := by
        have hmf := Nat.minFac_prime hne
        have h1' : d ≤ n.minFac := hmin n.minFac hmf (Nat.minFac_dvd n)
        have h2' : n.minFac ≤ n := Nat.minFac_le hn
        have : n.minFac = n := by omega
        rwa [← this]
      refine ⟨fun p => ?_, by simp [heq], by simp⟩
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hp_n, dvd_rfl⟩
      · rintro ⟨hp, hdvd⟩
        exact (Nat.prime_dvd_prime_iff_eq hp hp_n).1 hdvd
    · rw [if_neg h1]
      have hn1 : n = 1 := by omega
      subst hn1
      refine ⟨fun p => ?_, by simp, by simp⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hp hdvd
      exact hp.ne_one (Nat.dvd_one.1 hdvd)
  | steps + 1, d, n, hd, hn, hle, hmin => by
    unfold primeFactorsAux
    by_cases hn1 : n ≤ 1
    · rw [if_pos hn1]
      have : n = 1 := by omega
      subst this
      refine ⟨fun p => ?_, by simp, by simp⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hp hdvd
      exact hp.ne_one (Nat.dvd_one.1 hdvd)
    · rw [if_neg hn1]
      by_cases hmod : n % d = 0
      · rw [if_pos (beq_iff_eq.2 hmod)]
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hd_prime : d.Prime := by
          have hd_ne1 : d ≠ 1 := by omega
          have hmf := Nat.minFac_prime hd_ne1
          have hmf_dvd : d.minFac ∣ n := (Nat.minFac_dvd d).trans hdvd
          have hge : d ≤ d.minFac := hmin d.minFac hmf hmf_dvd
          have hle' : d.minFac ≤ d := Nat.minFac_le (by omega)
          have : d.minFac = d := by omega
          rwa [← this]
        set n' := stripFactorAux d n n
        have hn'_pos : 0 < n' := stripFactorAux_pos d n n hn
        have hn'_le : n' ≤ d + 1 + steps := by
          have := stripFactorAux_le d n n; omega
        have hn'_not_dvd : ¬ d ∣ n' := stripFactorAux_not_dvd d hd_prime.one_lt n n le_rfl hn
        have hn'_min : ∀ q, q.Prime → q ∣ n' → d + 1 ≤ q := by
          intro q hq hqd
          have hqn : q ∣ n := hqd.trans (stripFactorAux_dvd d n n)
          have hge : d ≤ q := hmin q hq hqn
          have hne : q ≠ d := fun h => hn'_not_dvd (h ▸ hqd)
          omega
        obtain ⟨ih_mem, ih_ge, ih_nd⟩ :=
          primeFactorsAux_spec steps (d + 1) n' (by omega) hn'_pos hn'_le hn'_min
        refine ⟨fun p => ?_, ?_, ?_⟩
        · simp only [List.mem_cons, ih_mem]
          constructor
          · rintro (rfl | ⟨hp, hpn'⟩)
            · exact ⟨hd_prime, hdvd⟩
            · exact ⟨hp, hpn'.trans (stripFactorAux_dvd d n n)⟩
          · rintro ⟨hp, hpn⟩
            by_cases hpd : p = d
            · exact Or.inl hpd
            · exact Or.inr ⟨hp, (prime_dvd_stripFactorAux_iff hp hpd hd_prime n n).2 hpn⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp'
          · exact le_rfl
          · have := ih_ge p hp'; omega
        · rw [List.nodup_cons]
          refine ⟨fun hmem => ?_, ih_nd⟩
          have := ih_ge d hmem; omega
      · rw [if_neg (by simp [hmod])]
        have hndvd : ¬ d ∣ n := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
        have hmin' : ∀ q, q.Prime → q ∣ n → d + 1 ≤ q := by
          intro q hq hqn
          have hge := hmin q hq hqn
          have hne : q ≠ d := fun h => hndvd (h ▸ hqn)
          omega
        obtain ⟨ih_mem, ih_ge, ih_nd⟩ :=
          primeFactorsAux_spec steps (d + 1) n (by omega) hn (by omega) hmin'
        exact ⟨ih_mem, fun p hp => by have := ih_ge p hp; omega, ih_nd⟩

theorem mem_primeFactorsList_iff {n : ℕ} (hn : 0 < n) (p : ℕ) :
    p ∈ primeFactorsList n ↔ p.Prime ∧ p ∣ n :=
  (primeFactorsAux_spec n 2 n le_rfl hn (by omega) fun _ hq _ => hq.two_le).1 p

theorem primeFactorsList_nodup {n : ℕ} (hn : 0 < n) : (primeFactorsList n).Nodup :=
  (primeFactorsAux_spec n 2 n le_rfl hn (by omega) fun _ hq _ => hq.two_le).2.2

/-! ### Multiplicativity of `addSubgroupIndex` over equivalences and products -/

theorem SubPP.toAddSubgroup_comap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (H : SubPP) :
    (SubPP.toAddSubgroup B H).comap e.toAddMonoidHom = SubPP.toAddSubgroup A H := by
  ext x
  simp only [AddSubgroup.mem_comap, SubPP.mem_toAddSubgroup, AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro h p hp
    obtain ⟨y, hy⟩ := h p hp
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zsmul, hy]
  · intro h p hp
    obtain ⟨y, hy⟩ := h p hp
    refine ⟨e y, ?_⟩
    rw [← map_nsmul, hy, map_zsmul]

theorem addSubgroupIndex_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K) =
      addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B K) := by
  unfold addSubgroupIndex
  have hH : SubPP.toAddSubgroup A H = (SubPP.toAddSubgroup B H).comap e.toAddMonoidHom :=
    (SubPP.toAddSubgroup_comap e H).symm
  have hK : SubPP.toAddSubgroup A K = (SubPP.toAddSubgroup B K).comap e.toAddMonoidHom :=
    (SubPP.toAddSubgroup_comap e K).symm
  let eH : SubPP.toAddSubgroup A H ≃+ SubPP.toAddSubgroup B H :=
    { toFun := fun x => ⟨e x.1, by
        have hx : x.1 ∈ (SubPP.toAddSubgroup B H).comap e.toAddMonoidHom := by rw [← hH]; exact x.2
        exact hx⟩
      invFun := fun y => ⟨e.symm y.1, by
        rw [hH, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
  have hmap : ((SubPP.toAddSubgroup A K).addSubgroupOf (SubPP.toAddSubgroup A H)).map
      eH.toAddMonoidHom = (SubPP.toAddSubgroup B K).addSubgroupOf (SubPP.toAddSubgroup B H) := by
    ext ⟨y, hy⟩
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨x, hxK, hxy⟩
      have hy_eq : e x.1 = y := congrArg Subtype.val hxy
      rw [← hy_eq]
      rw [hK] at hxK
      exact hxK
    · intro hyK
      refine ⟨eH.symm ⟨y, hy⟩, ?_, eH.apply_symm_apply ⟨y, hy⟩⟩
      rw [hK, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
      simpa [eH] using hyK
  exact ENat.card_congr (QuotientAddGroup.congr _ _ eH hmap).toEquiv

theorem SubPP.toAddSubgroup_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B] (H : SubPP) :
    SubPP.toAddSubgroup (A × B) H =
      (SubPP.toAddSubgroup A H).prod (SubPP.toAddSubgroup B H) := by
  ext ⟨x, y⟩
  simp only [SubPP.mem_toAddSubgroup, AddSubgroup.mem_prod]
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨⟨u, v⟩, huv⟩ := h p hp
      exact ⟨u, congrArg Prod.fst huv⟩
    · obtain ⟨⟨u, v⟩, huv⟩ := h p hp
      exact ⟨v, congrArg Prod.snd huv⟩
  · rintro ⟨hx, hy⟩ p hp
    obtain ⟨u, hu⟩ := hx p hp
    obtain ⟨v, hv⟩ := hy p hp
    exact ⟨(u, v), Prod.ext hu hv⟩

theorem addSubgroupIndex_prod_subgroups {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (H₁ K₁ : AddSubgroup A) (H₂ K₂ : AddSubgroup B) :
    addSubgroupIndex (H₁.prod H₂) (K₁.prod K₂) =
      addSubgroupIndex H₁ K₁ * addSubgroupIndex H₂ K₂ := by
  unfold addSubgroupIndex
  let eProd : (H₁.prod H₂) ≃+ H₁ × H₂ :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hmap : ((K₁.prod K₂).addSubgroupOf (H₁.prod H₂)).map eProd.toAddMonoidHom =
      (K₁.addSubgroupOf H₁).prod (K₂.addSubgroupOf H₂) := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod,
      AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨z, hz, hzeq⟩
      have h1 : z.1.1 = x := congrArg (fun p => p.1.1) hzeq
      have h2 : z.1.2 = y := congrArg (fun p => p.2.1) hzeq
      rw [← h1, ← h2]; exact hz
    · rintro ⟨hxK, hyK⟩
      exact ⟨⟨(x, y), ⟨hx, hy⟩⟩, ⟨hxK, hyK⟩, rfl⟩
  let e1 := QuotientAddGroup.congr _ _ eProd hmap
  let f : H₁ × H₂ →+ (H₁ ⧸ K₁.addSubgroupOf H₁) × (H₂ ⧸ K₂.addSubgroupOf H₂) :=
    (QuotientAddGroup.mk' (K₁.addSubgroupOf H₁)).prodMap (QuotientAddGroup.mk' (K₂.addSubgroupOf H₂))
  have hf_surj : Function.Surjective f := fun ⟨q₁, q₂⟩ => by
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    exact ⟨(x₁, x₂), rfl⟩
  have hf_ker : f.ker = (K₁.addSubgroupOf H₁).prod (K₂.addSubgroupOf H₂) := by
    ext ⟨x₁, x₂⟩
    simp [f, AddMonoidHom.mem_ker, Prod.ext_iff, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_prod]
  let e2 := (QuotientAddGroup.quotientAddEquivOfEq hf_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj)
  rw [ENat.card_congr (e1.trans e2).toEquiv, ENat.card_prod]

theorem addSubgroupIndex_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B] (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (A × B) H) (SubPP.toAddSubgroup (A × B) K) =
      addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K) *
        addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B K) := by
  rw [SubPP.toAddSubgroup_prod, SubPP.toAddSubgroup_prod, addSubgroupIndex_prod_subgroups]

theorem addSubgroupIndex_unit (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup Unit H) (SubPP.toAddSubgroup Unit K) = 1 := by
  rw [addSubgroupIndex_eq_one_iff]
  intro ⟨⟩ _
  simp [SubPP.mem_toAddSubgroup]

theorem addSubgroupIndex_fin_pi {A : Type*} [AddCommGroup A] (n : ℕ) (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (Fin n → A) H) (SubPP.toAddSubgroup (Fin n → A) K) =
      (addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K)) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    let e : (Fin 0 → A) ≃+ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => Fin.elim0
        left_inv := fun f => funext fun i => i.elim0
        right_inv := fun ⟨⟩ => rfl
        map_add' := fun _ _ => rfl }
    rw [addSubgroupIndex_congr e H K, addSubgroupIndex_unit]
  | succ n ih =>
    let e : (Fin (n + 1) → A) ≃+ A × (Fin n → A) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, g⟩ => Prod.ext rfl (funext fun _ => rfl)
        map_add' := fun _ _ => rfl }
    rw [addSubgroupIndex_congr e H K, addSubgroupIndex_prod, ih, pow_succ']

/-! ### Exact index formula on `ZMod (p ^ k)` -/

/-- Exponent `r ≤ k` such that `{x : ZMod (p^k) | ∃ y, d • y = a • x} = p^r • ZMod (p^k)`. -/
def zmodConstraintExp (p k d : ℕ) (a : ℤ) : ℕ :=
  if a == 0 then 0
  else
    let u := if d == 0 then k else min k (vp p d)
    u - vp p a.natAbs

/-- Exponent `r ≤ k` such that `SubPP.toAddSubgroup (ZMod (p^k)) H = p^r • ZMod (p^k)`. -/
def zmodExp (p k : ℕ) (H : SubPP) : ℕ :=
  H.foldl (fun acc c => max acc (zmodConstraintExp p k c.1 c.2)) 0

/-- Exact index `[H : H ∩ K]` on `ZMod (p ^ k)`. -/
def idxZMod (p k : ℕ) (H K : SubPP) : ℕ :=
  p ^ (zmodExp p k K - zmodExp p k H)

theorem zmodConstraintExp_le (p k d : ℕ) (a : ℤ) : zmodConstraintExp p k d a ≤ k := by
  unfold zmodConstraintExp
  dsimp only
  split_ifs <;> omega

theorem zmodExp_le (p k : ℕ) (H : SubPP) : zmodExp p k H ≤ k := by
  unfold zmodExp
  have haux : ∀ (acc : ℕ) (L : SubPP), acc ≤ k →
      L.foldl (fun a c => max a (zmodConstraintExp p k c.1 c.2)) acc ≤ k := by
    intro acc L hacc
    induction L generalizing acc with
    | nil => exact hacc
    | cons c rest ih =>
      exact ih _ (max_le hacc (zmodConstraintExp_le p k c.1 c.2))
  exact haux 0 H (Nat.zero_le k)

theorem zmodExp_le_iff (p k : ℕ) (H : SubPP) (m : ℕ) :
    zmodExp p k H ≤ m ↔ ∀ c ∈ H, zmodConstraintExp p k c.1 c.2 ≤ m := by
  unfold zmodExp
  have haux : ∀ (acc : ℕ) (L : SubPP),
      L.foldl (fun a c => max a (zmodConstraintExp p k c.1 c.2)) acc ≤ m ↔
        acc ≤ m ∧ ∀ c ∈ L, zmodConstraintExp p k c.1 c.2 ≤ m := by
    intro acc L
    induction L generalizing acc with
    | nil => simp
    | cons c rest ih =>
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto
  simpa using haux 0 H

/-- The subgroup `p ^ r • ZMod (p ^ k)`. -/
def zmodSub (p k r : ℕ) : AddSubgroup (ZMod (p ^ k)) where
  carrier := {x | ∃ y : ZMod (p ^ k), p ^ r • y = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, smul_add _ _ _⟩
  neg_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, smul_neg _ _⟩

theorem mem_zmodSub_iff {p : ℕ} (hp : p.Prime) {k r : ℕ} (hr : r ≤ k) (x : ZMod (p ^ k)) :
    x ∈ zmodSub p k r ↔ p ^ r ∣ x.val := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  constructor
  · rintro ⟨y, rfl⟩
    have hcast : (p ^ r • y : ZMod (p ^ k)) = ((p ^ r * y.val : ℕ) : ZMod (p ^ k)) := by
      rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hr)).2 (dvd_mul_right _ _)
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ k)), ?_⟩
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

theorem zmodSub_inf {p : ℕ} (hp : p.Prime) {k r₁ r₂ : ℕ} (h₁ : r₁ ≤ k) (h₂ : r₂ ≤ k) :
    zmodSub p k r₁ ⊓ zmodSub p k r₂ = zmodSub p k (max r₁ r₂) := by
  ext x
  rw [AddSubgroup.mem_inf, mem_zmodSub_iff hp h₁, mem_zmodSub_iff hp h₂,
    mem_zmodSub_iff hp (max_le h₁ h₂)]
  rcases le_total r₁ r₂ with h | h
  · rw [max_eq_right h]
    exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨(Nat.pow_dvd_pow p h).trans h2, h2⟩⟩
  · rw [max_eq_left h]
    exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, (Nat.pow_dvd_pow p h).trans h1⟩⟩

theorem natCard_zmodSub {p : ℕ} (hp : p.Prime) {k r : ℕ} (hr : r ≤ k) :
    Nat.card (zmodSub p k r) = p ^ (k - r) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hmul : p ^ r * p ^ (k - r) = p ^ k := by rw [← pow_add, Nat.add_sub_of_le hr]
  let e : Fin (p ^ (k - r)) ≃ zmodSub p k r :=
    { toFun := fun j => ⟨((p ^ r * j.val : ℕ) : ZMod (p ^ k)), ⟨(j.val : ZMod (p ^ k)), by
        rw [nsmul_eq_mul, Nat.cast_mul]⟩⟩
      invFun := fun x => ⟨x.1.val / p ^ r, by
        have hlt : x.1.val < p ^ r * p ^ (k - r) := by rw [hmul]; exact ZMod.val_lt x.1
        exact Nat.div_lt_of_lt_mul hlt⟩
      left_inv := fun j => by
        ext
        have hlt : p ^ r * j.val < p ^ k := by
          rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left j.isLt (pow_pos hp.pos r)
        change ((p ^ r * j.val : ℕ) : ZMod (p ^ k)).val / p ^ r = j.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ (pow_pos hp.pos r)]
      right_inv := fun x => by
        ext
        have hdvd : p ^ r ∣ x.1.val := (mem_zmodSub_iff hp hr x.1).1 x.2
        change ((p ^ r * (x.1.val / p ^ r) : ℕ) : ZMod (p ^ k)) = x.1
        rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem addSubgroupIndex_zmodSub {p : ℕ} (hp : p.Prime) {k r₁ r₂ : ℕ} (h₁ : r₁ ≤ k) (h₂ : r₂ ≤ k) :
    addSubgroupIndex (zmodSub p k r₁) (zmodSub p k r₂) = (p ^ (r₂ - r₁) : ℕ) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold addSubgroupIndex
  rw [ENat.card_eq_coe_natCard]
  congr 1
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((zmodSub p k r₂).addSubgroupOf (zmodSub p k r₁))
  have hsub_eq : Nat.card ((zmodSub p k r₂).addSubgroupOf (zmodSub p k r₁)) =
      Nat.card (zmodSub p k (max r₁ r₂)) := by
    rw [← zmodSub_inf hp h₁ h₂]
    let e : ((zmodSub p k r₂).addSubgroupOf (zmodSub p k r₁)) ≃
        (zmodSub p k r₁ ⊓ zmodSub p k r₂ : AddSubgroup (ZMod (p ^ k))) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  rw [natCard_zmodSub hp h₁, hsub_eq, natCard_zmodSub hp (max_le h₁ h₂)] at hlag
  have hpow : p ^ (k - r₁) = p ^ (r₂ - r₁) * p ^ (k - max r₁ r₂) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at hlag
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hlag.symm

theorem zmod_single_constraint {p : ℕ} (hp : p.Prime) (k d : ℕ) (a : ℤ) (x : ZMod (p ^ k)) :
    (∃ y : ZMod (p ^ k), d • y = a • x) ↔ x ∈ zmodSub p k (zmodConstraintExp p k d a) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [mem_zmodSub_iff hp (zmodConstraintExp_le p k d a)]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_zsmul, zmodConstraintExp, beq_self_eq_true, ↓reduceIte, pow_zero, one_dvd, iff_true]
    exact ⟨0, smul_zero _⟩
  · have hana0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha0
    set u := if d = 0 then k else min k (vp p d) with hu_def
    have hu_le : u ≤ k := by simp only [hu_def]; split_ifs <;> omega
    have hstep1 : (∃ y : ZMod (p ^ k), d • y = a • x) ↔ p ^ u ∣ (a • x).val := by
      by_cases hd0 : d = 0
      · subst hd0
        have hu_eq : u = k := by simp [hu_def]
        rw [hu_eq]
        constructor
        · rintro ⟨_, hy⟩
          have hax0 : a • x = 0 := by simpa using hy.symm
          rw [hax0, ZMod.val_zero]; exact dvd_zero _
        · intro hdvd
          have hval0 : (a • x).val = 0 := by
            by_contra hne
            exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (not_le_of_gt (ZMod.val_lt _))
          exact ⟨0, by rw [zero_smul]; symm; exact (ZMod.val_eq_zero _).1 hval0⟩
      · have hu_eq : u = min k (vp p d) := by simp [hu_def, hd0]
        rw [← mem_zmodSub_iff hp hu_le]
        have hd_eq : d = p ^ vp p d * (d / p ^ vp p d) :=
          (Nat.mul_div_cancel' (pow_vp_dvd hp d)).symm
        set m := d / p ^ vp p d
        have hpm : ¬ p ∣ m := not_dvd_div_pow_vp hp hd0
        have hcop : Nat.Coprime m (p ^ k) :=
          Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm))
        let unitM := ZMod.unitOfCoprime m hcop
        constructor
        · rintro ⟨y, hy⟩
          refine ⟨(p ^ (vp p d - u) * m) • y, ?_⟩
          rw [← hy, smul_smul, ← mul_assoc, ← pow_add]
          have : u + (vp p d - u) = vp p d := by rw [hu_eq]; omega
          rw [this, ← hd_eq]
        · rintro ⟨y, hy⟩
          by_cases hle : vp p d ≤ k
          · have hu_v : u = vp p d := by rw [hu_eq, min_eq_right hle]
            refine ⟨(unitM⁻¹ : (ZMod (p ^ k))ˣ).val * y, ?_⟩
            rw [nsmul_eq_mul, hd_eq, Nat.cast_mul, ← hu_v, mul_assoc,
              ← ZMod.coe_unitOfCoprime m hcop, ← mul_assoc (unitM : ZMod (p ^ k)),
              Units.mul_inv, one_mul, ← nsmul_eq_mul, hy]
          · have hu_k : u = k := by rw [hu_eq, min_eq_left (by omega)]
            rw [hu_k] at hy
            have hy0 : a • x = 0 := by
              rw [← hy, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
            exact ⟨0, by rw [smul_zero, hy0]⟩
    have hstep2 : p ^ u ∣ (a • x).val ↔ p ^ (u - vp p a.natAbs) ∣ x.val := by
      have ha_dvd : (p ^ u ∣ (a • x).val) ↔ (p ^ u ∣ a.natAbs * x.val) := by
        have h1 : p ^ u ∣ (a • x).val ↔ ((a • x : ZMod (p ^ k)).val : ZMod (p ^ u)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
        have h2 : p ^ u ∣ a.natAbs * x.val ↔ ((a.natAbs * x.val : ℕ) : ZMod (p ^ u)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
        rw [h1, h2]
        have hmap : ZMod.castHom (Nat.pow_dvd_pow p hu_le) (ZMod (p ^ u)) (a • x) =
            ((a • x).val : ZMod (p ^ u)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (a • x)]
          rw [map_natCast]
        rw [← hmap, map_zsmul, zsmul_eq_mul, ← ZMod.natCast_zmod_val x, map_natCast, Nat.cast_mul]
        rcases Int.natAbs_eq a with ha_pos | ha_neg
        · conv_lhs => rw [ha_pos]
          simp
        · conv_lhs => rw [ha_neg]
          simp
      rw [ha_dvd]
      by_cases hx0 : x.val = 0
      · simp [hx0]
      · rw [pow_dvd_iff_le_vp hp (Nat.mul_ne_zero hana0 hx0),
          vp_mul hp hana0 hx0, pow_dvd_iff_le_vp hp hx0]
        omega
    rw [hstep1, hstep2]
    have ha_beq : (a == 0) = false := beq_false_of_ne ha0
    simp only [zmodConstraintExp, ha_beq, Bool.false_eq_true, ↓reduceIte, hu_def]
    by_cases hd0 : d = 0 <;> simp [hd0]

theorem SubPP.toAddSubgroup_zmod {p : ℕ} (hp : p.Prime) (k : ℕ) (H : SubPP) :
    SubPP.toAddSubgroup (ZMod (p ^ k)) H = zmodSub p k (zmodExp p k H) := by
  ext x
  rw [SubPP.mem_toAddSubgroup, mem_zmodSub_iff hp (zmodExp_le p k H)]
  simp only [zmod_single_constraint hp k, mem_zmodSub_iff hp (zmodConstraintExp_le p k _ _)]
  constructor
  · intro h
    by_cases hx0 : x.val = 0
    · rw [hx0]; exact dvd_zero _
    · rw [pow_dvd_iff_le_vp hp hx0, zmodExp_le_iff]
      intro c hc
      exact (pow_dvd_iff_le_vp hp hx0 _).1 (h c hc)
  · intro h c hc
    have hle : zmodConstraintExp p k c.1 c.2 ≤ zmodExp p k H :=
      (zmodExp_le_iff p k H (zmodExp p k H)).1 le_rfl c hc
    exact (Nat.pow_dvd_pow p hle).trans h

theorem addSubgroupIndex_zmod {p : ℕ} (hp : p.Prime) (k : ℕ) (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (ZMod (p ^ k)) H)
      (SubPP.toAddSubgroup (ZMod (p ^ k)) K) = (idxZMod p k H K : ℕ) := by
  rw [SubPP.toAddSubgroup_zmod hp, SubPP.toAddSubgroup_zmod hp,
    addSubgroupIndex_zmodSub hp (zmodExp_le p k H) (zmodExp_le p k K)]
  rfl

/-! ### Exact index formula on `ZLoc p := ℤ_{(p)}` -/

/-- The localization of `ℤ` at a prime `p`: `{q : ℚ | ¬ p ∣ q.den}`. -/
def ZLoc (p : ℕ) (hp : p.Prime) : AddSubgroup ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  zero_mem' := by simp [hp.not_dvd_one]
  add_mem' := by
    intro a b ha hb hdiv
    have hle : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    rcases hp.dvd_mul.1 (hdiv.trans hle) with h1 | h2
    · exact ha h1
    · exact hb h2
  neg_mem' := by intro a ha; simpa using ha

/-- `zlocState p H = none` if `H(ℤ_{(p)}) = {0}`, or `some r` if `H(ℤ_{(p)}) = p^r • ℤ_{(p)}`. -/
def zlocState (p : ℕ) (H : SubPP) : Option ℕ :=
  H.foldl (fun (acc : Option ℕ) c =>
    match acc with
    | none => none
    | some r =>
      if c.2 == (0 : ℤ) then some r
      else if c.1 == (0 : ℕ) then none
      else some (max r (vp p c.1 - vp p c.2.natAbs))) (some 0)

/-- Exact index `[H : H ∩ K]` on `ℤ_{(p)}` (`none` means `⊤`). -/
def idxZLoc (p : ℕ) (H K : SubPP) : Option ℕ :=
  match zlocState p H, zlocState p K with
  | none, _ => some 1
  | some _, none => none
  | some rH, some rK => some (p ^ (rK - rH))

/-- Convert `Option ℕ` (`none = ⊤`) to `ℕ∞`. -/
def optToENat : Option ℕ → ℕ∞
  | none => ⊤
  | some n => n

theorem zlocState_eq_none_iff (p : ℕ) (H : SubPP) :
    zlocState p H = none ↔ ∃ c ∈ H, c.1 = 0 ∧ c.2 ≠ 0 := by
  unfold zlocState
  have haux : ∀ (acc : Option ℕ) (L : SubPP),
      L.foldl (fun (a : Option ℕ) c =>
        match a with
        | none => none
        | some r =>
          if c.2 == (0 : ℤ) then some r
          else if c.1 == (0 : ℕ) then none
          else some (max r (vp p c.1 - vp p c.2.natAbs))) acc = none ↔
      acc = none ∨ ∃ c ∈ L, c.1 = 0 ∧ c.2 ≠ 0 := by
    intro acc L
    induction L generalizing acc with
    | nil => simp
    | cons c rest ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases acc with
      | none => simp
      | some r =>
        by_cases hc2 : c.2 = 0
        · simp [hc2]
        · by_cases hc1 : c.1 = 0
          · simp [hc1, hc2]
          · simp [hc1, hc2]
  simpa using haux (some 0) H

theorem zlocState_eq_some_iff (p : ℕ) (H : SubPP) (r : ℕ) :
    zlocState p H = some r →
      (∀ c ∈ H, c.1 = 0 → c.2 = 0) ∧
      (∀ c ∈ H, c.1 ≠ 0 → c.2 ≠ 0 → vp p c.1 - vp p c.2.natAbs ≤ r) ∧
      (r = 0 ∨ ∃ c ∈ H, c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ vp p c.1 - vp p c.2.natAbs = r) := by
  unfold zlocState
  have haux : ∀ (acc : ℕ) (L : SubPP),
      L.foldl (fun (a : Option ℕ) c =>
        match a with
        | none => none
        | some r =>
          if c.2 == (0 : ℤ) then some r
          else if c.1 == (0 : ℕ) then none
          else some (max r (vp p c.1 - vp p c.2.natAbs))) (some acc) = some r →
      (∀ c ∈ L, c.1 = 0 → c.2 = 0) ∧
      acc ≤ r ∧
      (∀ c ∈ L, c.1 ≠ 0 → c.2 ≠ 0 → vp p c.1 - vp p c.2.natAbs ≤ r) ∧
      (r = acc ∨ ∃ c ∈ L, c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ vp p c.1 - vp p c.2.natAbs = r) := by
    intro acc L
    induction L generalizing acc with
    | nil =>
      intro h; cases h; simp
    | cons c rest ih =>
      simp only [List.foldl_cons]
      by_cases hc2 : c.2 = 0
      · simp only [hc2, beq_self_eq_true, ↓reduceIte]
        intro h
        obtain ⟨h1, h2, h3, h4⟩ := ih acc h
        refine ⟨fun c' hc' => ?_, h2, fun c' hc' => ?_, ?_⟩
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · intro _; exact hc2
          · exact h1 c' hc'
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · intro _ hne; exact absurd hc2 hne
          · exact h3 c' hc'
        · rcases h4 with rfl | ⟨c', hc', hrest⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hrest⟩
      · have hc2b : (c.2 == 0) = false := beq_false_of_ne hc2
        by_cases hc1 : c.1 = 0
        · simp only [hc2b, Bool.false_eq_true, ↓reduceIte, hc1, beq_self_eq_true]
          intro h
          have hnone : rest.foldl (fun (a : Option ℕ) c =>
              match a with
              | none => none
              | some r =>
                if c.2 == (0 : ℤ) then some r
                else if c.1 == (0 : ℕ) then none
                else some (max r (vp p c.1 - vp p c.2.natAbs))) none = none := by
            clear h ih; induction rest with | nil => rfl | cons _ _ ih' => exact ih'
          rw [hnone] at h; cases h
        · have hc1b : (c.1 == 0) = false := beq_false_of_ne hc1
          simp only [hc2b, hc1b, Bool.false_eq_true, ↓reduceIte]
          intro h
          obtain ⟨h1, h2, h3, h4⟩ := ih (max acc (vp p c.1 - vp p c.2.natAbs)) h
          refine ⟨fun c' hc' => ?_, le_trans (le_max_left _ _) h2, fun c' hc' => ?_, ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · intro h0; exact absurd h0 hc1
            · exact h1 c' hc'
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · intro _ _; exact le_trans (le_max_right _ _) h2
            · exact h3 c' hc'
          · rcases h4 with heq | ⟨c', hc', hrest⟩
            · rcases max_choice acc (vp p c.1 - vp p c.2.natAbs) with hm | hm
              · exact Or.inl (heq.trans hm)
              · exact Or.inr ⟨c, List.mem_cons_self .., hc1, hc2, (heq.trans hm).symm⟩
            · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hrest⟩
  intro h
  obtain ⟨h1, _, h3, h4⟩ := haux 0 H h
  exact ⟨h1, h3, h4⟩

/-- The subgroup `p ^ r • ℤ_{(p)}` inside `ZLoc p`. -/
def zlocSub (p : ℕ) (hp : p.Prime) (r : ℕ) : AddSubgroup (ZLoc p hp) where
  carrier := {x | ∃ y : ZLoc p hp, p ^ r • y = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, smul_add _ _ _⟩
  neg_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, smul_neg _ _⟩

theorem mem_zlocSub_iff {p : ℕ} (hp : p.Prime) (r : ℕ) (x : ZLoc p hp) :
    x ∈ zlocSub p hp r ↔ (p ^ r : ℤ) ∣ x.1.num := by
  have hp0 : (p ^ r : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero r hp.ne_zero
  constructor
  · rintro ⟨y, hy⟩
    have hq : (p ^ r : ℚ) * y.1 = x.1 := by
      have := congrArg Subtype.val hy
      simpa [nsmul_eq_mul] using this
    have hmul : (p ^ r : ℤ) * y.1.num * x.1.den = x.1.num * y.1.den := by
      have hy_eq : (y.1 : ℚ) = (y.1.num : ℚ) / y.1.den := (Rat.num_div_den y.1).symm
      have hx_eq : (x.1 : ℚ) = (x.1.num : ℚ) / x.1.den := (Rat.num_div_den x.1).symm
      have hy_den0 : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 y.1.den_nz
      have hx_den0 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.1.den_nz
      have hq' : ((p ^ r : ℤ) * y.1.num * x.1.den : ℚ) = (x.1.num * y.1.den : ℚ) := by
        have := hq
        rw [hy_eq, hx_eq] at this
        field_simp [hy_den0, hx_den0] at this
        push_cast at this ⊢; linarith
      exact_mod_cast hq'
    have hcop : IsCoprime (p ^ r : ℤ) (y.1.den : ℤ) := by
      have hcopN : Nat.Coprime (p ^ r) y.1.den :=
        ((Nat.Prime.coprime_iff_not_dvd hp).2 y.2).pow_left r
      exact_mod_cast hcopN.isCoprime
    exact hcop.dvd_of_dvd_mul_right ⟨y.1.num * x.1.den, by linarith⟩
  · rintro ⟨m, hm⟩
    have hmem : (x.1 / (p ^ r : ℚ)) ∈ ZLoc p hp := by
      have hdiv_eq : x.1 / (p ^ r : ℚ) = (m : ℚ) / (x.1.den : ℕ) := by
        have hx_eq : x.1 = (x.1.num : ℚ) / x.1.den := (Rat.num_div_den x.1).symm
        conv_lhs => rw [hx_eq]
        rw [hm]; push_cast; field_simp [hp0]
      rw [hdiv_eq]
      intro hdiv
      have hdvd_den : ((m : ℚ) / (x.1.den : ℕ)).den ∣ x.1.den := by
        have hdi : (m : ℚ) / (x.1.den : ℕ) = Rat.divInt m (x.1.den : ℤ) := by
          rw [Rat.divInt_eq_div]; simp
        rw [hdi]
        have := Rat.den_dvd m (x.1.den : ℤ)
        exact_mod_cast this
      exact x.2 (hdiv.trans hdvd_den)
    refine ⟨⟨x.1 / (p ^ r : ℚ), hmem⟩, Subtype.ext ?_⟩
    have hcoe : ((p ^ r • (⟨x.1 / (p ^ r : ℚ), hmem⟩ : ZLoc p hp) : ZLoc p hp) : ℚ) =
        (p ^ r : ℕ) • (x.1 / (p ^ r : ℚ)) := rfl
    rw [hcoe, nsmul_eq_mul, Nat.cast_pow]
    field_simp [hp0]

theorem zloc_single_constraint {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : d ≠ 0) {a : ℤ} (ha : a ≠ 0)
    (x : ZLoc p hp) :
    (∃ y : ZLoc p hp, d • y = a • x) ↔ x ∈ zlocSub p hp (vp p d - vp p a.natAbs) := by
  rw [mem_zlocSub_iff hp]
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hana0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha
  constructor
  · rintro ⟨y, hy⟩
    have hq : (d : ℚ) * y.1 = (a : ℚ) * x.1 := by
      have := congrArg Subtype.val hy
      simpa [nsmul_eq_mul, zsmul_eq_mul] using this
    by_cases hx0 : x.1.num = 0
    · rw [hx0]; exact dvd_zero _
    · have hmul : (d : ℤ) * y.1.num * x.1.den = a * x.1.num * y.1.den := by
        have hy_eq : (y.1 : ℚ) = (y.1.num : ℚ) / y.1.den := (Rat.num_div_den y.1).symm
        have hx_eq : (x.1 : ℚ) = (x.1.num : ℚ) / x.1.den := (Rat.num_div_den x.1).symm
        have hy_den0 : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 y.1.den_nz
        have hx_den0 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.1.den_nz
        have hq' : ((d : ℤ) * y.1.num * x.1.den : ℚ) = (a * x.1.num * y.1.den : ℚ) := by
          rw [hy_eq, hx_eq] at hq
          field_simp [hy_den0, hx_den0] at hq
          push_cast at hq ⊢; linarith
        exact_mod_cast hq'
      have hdvd_nat : d ∣ a.natAbs * x.1.num.natAbs * y.1.den := by
        have hnat : d * y.1.num.natAbs * x.1.den = a.natAbs * x.1.num.natAbs * y.1.den := by
          have := congrArg Int.natAbs hmul
          simpa [Int.natAbs_mul] using this
        exact ⟨y.1.num.natAbs * x.1.den, by linarith⟩
      have hcop : Nat.Coprime (p ^ vp p d) y.1.den :=
        ((Nat.Prime.coprime_iff_not_dvd hp).2 y.2).pow_left _
      have hp_dvd : p ^ vp p d ∣ a.natAbs * x.1.num.natAbs :=
        hcop.dvd_of_dvd_mul_right ((pow_vp_dvd hp d).trans hdvd_nat)
      have hx_nat0 : x.1.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hx0
      have hv_le : vp p d ≤ vp p a.natAbs + vp p x.1.num.natAbs := by
        rw [← vp_mul hp hana0 hx_nat0]
        exact (pow_dvd_iff_le_vp hp (Nat.mul_ne_zero hana0 hx_nat0) _).1 hp_dvd
      have hpow_dvd : p ^ (vp p d - vp p a.natAbs) ∣ x.1.num.natAbs :=
        (pow_dvd_iff_le_vp hp hx_nat0 _).2 (by omega)
      exact_mod_cast Int.natCast_dvd.2 hpow_dvd
  · rintro ⟨m, hm⟩
    have hmem : ((a : ℚ) * x.1 / d) ∈ ZLoc p hp := by
      have hd_fact : d = p ^ vp p d * (d / p ^ vp p d) :=
        (Nat.mul_div_cancel' (pow_vp_dvd hp d)).symm
      set d' := d / p ^ vp p d
      have hpd' : ¬ p ∣ d' := not_dvd_div_pow_vp hp hd
      have ha_pow : (p ^ vp p a.natAbs : ℤ) ∣ a := by
        exact_mod_cast Int.natCast_dvd.2 (pow_vp_dvd hp a.natAbs)
      obtain ⟨a', ha'⟩ := ha_pow
      set extra := vp p a.natAbs + (vp p d - vp p a.natAbs) - vp p d
      have hnum_eq : a * x.1.num = (p ^ vp p d : ℤ) * ((p ^ extra : ℤ) * a' * m) := by
        rw [ha', hm]
        have hexp : vp p a.natAbs + (vp p d - vp p a.natAbs) = vp p d + extra := by omega
        have hpow_z : (p ^ vp p a.natAbs : ℤ) * (p ^ (vp p d - vp p a.natAbs) : ℤ) =
            (p ^ vp p d : ℤ) * (p ^ extra : ℤ) := by
          rw [← pow_add, ← pow_add, hexp]
        calc (p ^ vp p a.natAbs : ℤ) * a' * ((p ^ (vp p d - vp p a.natAbs) : ℤ) * m)
            = ((p ^ vp p a.natAbs : ℤ) * (p ^ (vp p d - vp p a.natAbs) : ℤ)) * (a' * m) := by ring
          _ = (p ^ vp p d : ℤ) * (p ^ extra : ℤ) * (a' * m) := by rw [hpow_z]
          _ = _ := by ring
      set num' : ℤ := (p ^ extra : ℤ) * a' * m
      have hdiv_eq : (a : ℚ) * x.1 / d = (num' : ℚ) / (d' * x.1.den : ℕ) := by
        have hx_eq : (x.1 : ℚ) = (x.1.num : ℚ) / x.1.den := (Rat.num_div_den x.1).symm
        have hp_pow0 : (p ^ vp p d : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
        have hd'_pos : d' ≠ 0 := fun h => hd (by rw [hd_fact, h, mul_zero])
        have hd'_q : (d' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd'_pos
        have hx_den0 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.1.den_nz
        have hd_q_fact : (d : ℚ) = (p ^ vp p d : ℚ) * (d' : ℚ) := by exact_mod_cast hd_fact
        have hnum_q : (a : ℚ) * (x.1.num : ℚ) = (p ^ vp p d : ℚ) * (num' : ℚ) := by
          exact_mod_cast hnum_eq
        conv_lhs => rw [hx_eq, hd_q_fact]
        push_cast
        field_simp [hp_pow0, hd'_q, hx_den0]
        linear_combination hnum_q
      rw [hdiv_eq]
      intro hdiv
      have hdvd_den : ((num' : ℚ) / (d' * x.1.den : ℕ)).den ∣ d' * x.1.den := by
        have hdi : (num' : ℚ) / (d' * x.1.den : ℕ) = Rat.divInt num' ((d' * x.1.den : ℕ) : ℤ) := by
          rw [Rat.divInt_eq_div]; simp
        rw [hdi]
        have := Rat.den_dvd num' ((d' * x.1.den : ℕ) : ℤ)
        exact_mod_cast this
      rcases hp.dvd_mul.1 (hdiv.trans hdvd_den) with h1 | h2
      · exact hpd' h1
      · exact x.2 h2
    refine ⟨⟨(a : ℚ) * x.1 / d, hmem⟩, Subtype.ext ?_⟩
    change (d : ℕ) • ((a : ℚ) * x.1 / d) = a • x.1
    rw [nsmul_eq_mul, zsmul_eq_mul]
    field_simp [hd_q]

theorem SubPP.toAddSubgroup_zloc {p : ℕ} (hp : p.Prime) (H : SubPP) :
    SubPP.toAddSubgroup (ZLoc p hp) H =
      match zlocState p H with
      | none => ⊥
      | some r => zlocSub p hp r := by
  cases hs : zlocState p H with
  | none =>
    obtain ⟨c, hcH, hc1, hc2⟩ := (zlocState_eq_none_iff p H).1 hs
    ext x
    simp only [SubPP.mem_toAddSubgroup, AddSubgroup.mem_bot]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := h c hcH
      rw [hc1, zero_smul] at hy
      have hq : (c.2 : ℚ) * x.1 = 0 := by
        have := congrArg Subtype.val hy.symm
        simpa [zsmul_eq_mul] using this
      have hc2q : (c.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc2
      exact Subtype.ext ((mul_eq_zero.1 hq).resolve_left hc2q)
    · rintro rfl c' _; exact ⟨0, by simp⟩
  | some r =>
    obtain ⟨hzero, hle, hmax⟩ := zlocState_eq_some_iff p H r hs
    ext x
    simp only [SubPP.mem_toAddSubgroup]
    constructor
    · intro h
      rcases hmax with rfl | ⟨c, hcH, hc1, hc2, hceq⟩
      · exact ⟨x, by simp⟩
      · rw [← hceq]
        exact (zloc_single_constraint hp hc1 hc2 x).1 (h c hcH)
    · intro hx c hcH
      by_cases hc2 : c.2 = 0
      · exact ⟨0, by simp [hc2]⟩
      · have hc1 : c.1 ≠ 0 := fun h0 => hc2 (hzero c hcH h0)
        rw [zloc_single_constraint hp hc1 hc2 x]
        rw [mem_zlocSub_iff hp] at hx ⊢
        exact (pow_dvd_pow (p : ℤ) (hle c hcH hc1 hc2)).trans hx

theorem addSubgroupIndex_zlocSub_top {p : ℕ} (hp : p.Prime) (m : ℕ) :
    addSubgroupIndex (⊤ : AddSubgroup (ZLoc p hp)) (zlocSub p hp m) = (p ^ m : ℕ) := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold addSubgroupIndex
  -- Surjective homomorphism `ZLoc p →+ ZMod (p^m)` with kernel `zlocSub p m`
  let φ : ZLoc p hp →+ ZMod (p ^ m) :=
    { toFun := fun q => (q.1.num : ZMod (p ^ m)) * (q.1.den : ZMod (p ^ m))⁻¹
      map_zero' := by simp
      map_add' := fun a b => by
        have ha_cop : Nat.Coprime a.1.den (p ^ m) :=
          ((Nat.Prime.coprime_iff_not_dvd hp).2 a.2).symm.pow_right m
        have hb_cop : Nat.Coprime b.1.den (p ^ m) :=
          ((Nat.Prime.coprime_iff_not_dvd hp).2 b.2).symm.pow_right m
        have hab_cop : Nat.Coprime (a.1 + b.1).den (p ^ m) :=
          ((Nat.Prime.coprime_iff_not_dvd hp).2 (ZLoc p hp |>.add_mem a.2 b.2)).symm.pow_right m
        have ha_inv : (a.1.den : ZMod (p ^ m)) * (a.1.den : ZMod (p ^ m))⁻¹ = 1 :=
          ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime _ _ |>.2 ha_cop)
        have hb_inv : (b.1.den : ZMod (p ^ m)) * (b.1.den : ZMod (p ^ m))⁻¹ = 1 :=
          ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime _ _ |>.2 hb_cop)
        have hab_inv : ((a.1 + b.1).den : ZMod (p ^ m)) * ((a.1 + b.1).den : ZMod (p ^ m))⁻¹ = 1 :=
          ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime _ _ |>.2 hab_cop)
        -- Multiply both sides by `(a + b).den * a.den * b.den`
        have hrel : ((a.1 + b.1).num : ℤ) * a.1.den * b.1.den =
            (a.1.num * b.1.den + b.1.num * a.1.den) * (a.1 + b.1).den := by
          have ha_eq : (a.1 : ℚ) = (a.1.num : ℚ) / a.1.den := (Rat.num_div_den a.1).symm
          have hb_eq : (b.1 : ℚ) = (b.1.num : ℚ) / b.1.den := (Rat.num_div_den b.1).symm
          have hab_eq : (a.1 + b.1 : ℚ) = ((a.1 + b.1).num : ℚ) / (a.1 + b.1).den :=
            (Rat.num_div_den (a.1 + b.1)).symm
          have h1 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.1.den_nz
          have h2 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.1.den_nz
          have h3 : ((a.1 + b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (a.1 + b.1).den_nz
          have hq : (((a.1 + b.1).num : ℤ) * a.1.den * b.1.den : ℚ) =
              ((a.1.num * b.1.den + b.1.num * a.1.den) * (a.1 + b.1).den : ℚ) := by
            have hsum : ((a.1 + b.1).num : ℚ) / (a.1 + b.1).den =
                (a.1.num : ℚ) / a.1.den + (b.1.num : ℚ) / b.1.den := by
              rw [← hab_eq, ← ha_eq, ← hb_eq]
            field_simp [h1, h2, h3] at hsum
            push_cast; linarith
          exact_mod_cast hq
        have hrelZ : ((a.1 + b.1).num : ZMod (p ^ m)) * a.1.den * b.1.den =
            (a.1.num * b.1.den + b.1.num * a.1.den) * (a.1 + b.1).den := by
          have := congrArg (Int.cast (R := ZMod (p ^ m))) hrel
          push_cast at this; exact this
        have hmul_eq : ((a.1 + b.1).num : ZMod (p ^ m)) * ((a.1 + b.1).den : ZMod (p ^ m))⁻¹ =
            ((a.1.num : ZMod (p ^ m)) * (a.1.den : ZMod (p ^ m))⁻¹ +
              (b.1.num : ZMod (p ^ m)) * (b.1.den : ZMod (p ^ m))⁻¹) := by
          calc ((a.1 + b.1).num : ZMod (p ^ m)) * ((a.1 + b.1).den : ZMod (p ^ m))⁻¹
              = (((a.1 + b.1).num : ZMod (p ^ m)) * a.1.den * b.1.den) *
                  (((a.1 + b.1).den : ZMod (p ^ m))⁻¹ * (a.1.den : ZMod (p ^ m))⁻¹ *
                    (b.1.den : ZMod (p ^ m))⁻¹) := by
                have h1 : (a.1.den : ZMod (p ^ m)) * (a.1.den : ZMod (p ^ m))⁻¹ = 1 := ha_inv
                have h2 : (b.1.den : ZMod (p ^ m)) * (b.1.den : ZMod (p ^ m))⁻¹ = 1 := hb_inv
                calc _ = ((a.1 + b.1).num : ZMod (p ^ m)) * ((a.1 + b.1).den : ZMod (p ^ m))⁻¹ *
                    ((a.1.den : ZMod (p ^ m)) * (a.1.den : ZMod (p ^ m))⁻¹) *
                    ((b.1.den : ZMod (p ^ m)) * (b.1.den : ZMod (p ^ m))⁻¹) := by rw [h1, h2]; ring
                  _ = _ := by ring
            _ = ((a.1.num * b.1.den + b.1.num * a.1.den) * (a.1 + b.1).den) *
                  (((a.1 + b.1).den : ZMod (p ^ m))⁻¹ * (a.1.den : ZMod (p ^ m))⁻¹ *
                    (b.1.den : ZMod (p ^ m))⁻¹) := by rw [hrelZ]
            _ = (a.1.num : ZMod (p ^ m)) * (a.1.den : ZMod (p ^ m))⁻¹ *
                  (((a.1 + b.1).den : ZMod (p ^ m)) * ((a.1 + b.1).den : ZMod (p ^ m))⁻¹) *
                  ((b.1.den : ZMod (p ^ m)) * (b.1.den : ZMod (p ^ m))⁻¹) +
                (b.1.num : ZMod (p ^ m)) * (b.1.den : ZMod (p ^ m))⁻¹ *
                  (((a.1 + b.1).den : ZMod (p ^ m)) * ((a.1 + b.1).den : ZMod (p ^ m))⁻¹) *
                  ((a.1.den : ZMod (p ^ m)) * (a.1.den : ZMod (p ^ m))⁻¹) := by ring
            _ = _ := by rw [hab_inv, ha_inv, hb_inv]; ring
        exact hmul_eq }
  have hsurj : Function.Surjective φ := fun z => by
    refine ⟨⟨((z.val : ℕ) : ℚ), ?_⟩, ?_⟩
    · show ¬ p ∣ ((z.val : ℕ) : ℚ).den
      rw [Rat.den_natCast]; exact hp.not_dvd_one
    · show ((((z.val : ℕ) : ℚ).num : ZMod (p ^ m)) * (((z.val : ℕ) : ℚ).den : ZMod (p ^ m))⁻¹) = z
      rw [Rat.num_natCast, Rat.den_natCast, Int.cast_natCast, Nat.cast_one, ZMod.inv_one, mul_one,
        ZMod.natCast_zmod_val]
  have hker : φ.ker = zlocSub p hp m := by
    ext q
    rw [AddMonoidHom.mem_ker, mem_zlocSub_iff hp]
    have hcop : Nat.Coprime q.1.den (p ^ m) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 q.2).symm.pow_right m
    have hunit : IsUnit (q.1.den : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime _ _).2 hcop
    have hinv_unit : IsUnit (q.1.den : ZMod (p ^ m))⁻¹ := by
      have hu := (ZMod.isUnit_iff_coprime q.1.den (p ^ m)).2 hcop
      obtain ⟨u, hu_eq⟩ := hu
      have hinv : (q.1.den : ZMod (p ^ m))⁻¹ = (u⁻¹ : (ZMod (p ^ m))ˣ) := by
        have h1 : (q.1.den : ZMod (p ^ m)) * (q.1.den : ZMod (p ^ m))⁻¹ = 1 :=
          ZMod.mul_inv_of_unit _ (hu_eq ▸ u.isUnit)
        calc (q.1.den : ZMod (p ^ m))⁻¹
            = (u⁻¹ : (ZMod (p ^ m))ˣ) * ((u : ZMod (p ^ m)) * (q.1.den : ZMod (p ^ m))⁻¹) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u⁻¹ : (ZMod (p ^ m))ˣ) * 1 := by rw [hu_eq, h1]
          _ = (u⁻¹ : (ZMod (p ^ m))ˣ) := mul_one _
      rw [hinv]
      exact u⁻¹.isUnit
    change (q.1.num : ZMod (p ^ m)) * (q.1.den : ZMod (p ^ m))⁻¹ = 0 ↔ (p ^ m : ℤ) ∣ q.1.num
    rw [IsUnit.mul_left_eq_zero hinv_unit, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rfl
  let eTop : (⊤ : AddSubgroup (ZLoc p hp)) ≃+ ZLoc p hp := AddSubgroup.topEquiv
  have hmap : ((zlocSub p hp m).addSubgroupOf ⊤).map eTop.toAddMonoidHom = φ.ker := by
    rw [hker]
    ext x
    simp [eTop, AddSubgroup.mem_addSubgroupOf]
  let e1 := QuotientAddGroup.congr _ _ eTop hmap
  let e2 := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  rw [ENat.card_congr (e1.trans e2).toEquiv, ENat.card_eq_coe_natCard, Nat.card_zmod]

theorem addSubgroupIndex_zlocSub {p : ℕ} (hp : p.Prime) (r₁ r₂ : ℕ) :
    addSubgroupIndex (zlocSub p hp r₁) (zlocSub p hp r₂) = (p ^ (r₂ - r₁) : ℕ) := by
  by_cases hle : r₁ ≤ r₂
  · -- Multiplication by `p^r₁` maps `⊤ ≃+ zlocSub p r₁` and `zlocSub p (r₂ - r₁)` onto `zlocSub p r₂`
    have hp0 : (p ^ r₁ : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero r₁ hp.ne_zero
    let mulE : ZLoc p hp ≃+ zlocSub p hp r₁ :=
      { toFun := fun x => ⟨p ^ r₁ • x, ⟨x, rfl⟩⟩
        invFun := fun y => ⟨y.1.1 / (p ^ r₁ : ℚ), by
          obtain ⟨z, hz⟩ := y.2
          have hqz : (p ^ r₁ : ℚ) * z.1 = y.1.1 := by
            have := congrArg Subtype.val hz; simpa [nsmul_eq_mul] using this
          have : y.1.1 / (p ^ r₁ : ℚ) = z.1 := by rw [← hqz]; field_simp [hp0]
          rw [this]; exact z.2⟩
        left_inv := fun x => Subtype.ext (by simp [nsmul_eq_mul]; field_simp [hp0])
        right_inv := fun y => Subtype.ext (Subtype.ext (by simp [nsmul_eq_mul]; field_simp [hp0]))
        map_add' := fun x y => Subtype.ext (smul_add _ _ _) }
    have hmap : ((zlocSub p hp (r₂ - r₁)).addSubgroupOf ⊤).map (AddSubgroup.topEquiv.trans mulE).toAddMonoidHom =
        (zlocSub p hp r₂).addSubgroupOf (zlocSub p hp r₁) := by
      ext ⟨y, hy⟩
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.trans_apply]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨z, hz⟩, hxy⟩
        have hy_eq : p ^ r₁ • x = y := congrArg Subtype.val hxy
        dsimp only at hz
        refine ⟨z, ?_⟩
        rw [← hy_eq, ← hz, smul_smul, ← pow_add, Nat.add_sub_of_le hle]
      · rintro ⟨z, hz⟩
        refine ⟨⟨p ^ (r₂ - r₁) • z, trivial⟩, ⟨z, rfl⟩, Subtype.ext ?_⟩
        change p ^ r₁ • (p ^ (r₂ - r₁) • z) = y
        rw [smul_smul, ← pow_add, Nat.add_sub_of_le hle, hz]
    unfold addSubgroupIndex
    have e := QuotientAddGroup.congr _ _ (AddSubgroup.topEquiv.trans mulE) hmap
    rw [← ENat.card_congr e.toEquiv]
    exact addSubgroupIndex_zlocSub_top hp (r₂ - r₁)
  · have hsub : r₂ - r₁ = 0 := by omega
    rw [hsub, pow_zero, Nat.cast_one, addSubgroupIndex_eq_one_iff]
    intro x hx
    rw [mem_zlocSub_iff hp] at hx ⊢
    exact (pow_dvd_pow (p : ℤ) (by omega : r₂ ≤ r₁)).trans hx

theorem addSubgroupIndex_zloc {p : ℕ} (hp : p.Prime) (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (ZLoc p hp) H)
      (SubPP.toAddSubgroup (ZLoc p hp) K) = optToENat (idxZLoc p H K) := by
  rw [SubPP.toAddSubgroup_zloc hp H, SubPP.toAddSubgroup_zloc hp K]
  unfold idxZLoc
  cases hH : zlocState p H with
  | none =>
    simp only [optToENat, Nat.cast_one]
    rw [addSubgroupIndex_eq_one_iff]; exact bot_le
  | some rH =>
    cases hK : zlocState p K with
    | none =>
      simp only [optToENat]
      -- `zlocSub p hp rH` is infinite (contains `n ↦ p^rH * n`), and `⊥.addSubgroupOf _` is trivial
      unfold addSubgroupIndex
      have hinf : Infinite (zlocSub p hp rH) := by
        refine Infinite.of_injective (fun n : ℕ => ⟨⟨((p ^ rH * n : ℕ) : ℚ), by
          show ¬ p ∣ ((p ^ rH * n : ℕ) : ℚ).den
          rw [Rat.den_natCast]; exact hp.not_dvd_one⟩, ⟨⟨(n : ℚ), by
          show ¬ p ∣ ((n : ℕ) : ℚ).den
          rw [Rat.den_natCast]; exact hp.not_dvd_one⟩,
          Subtype.ext (by
            show ((p ^ rH : ℕ) : ℚ) * (n : ℚ) = ((p ^ rH * n : ℕ) : ℚ)
            push_cast; rfl)⟩⟩) ?_
        intro a b hab
        have h1 : ((p ^ rH * a : ℕ) : ℚ) = ((p ^ rH * b : ℕ) : ℚ) := congrArg (fun x => x.1.1) hab
        have h2 : p ^ rH * a = p ^ rH * b := by exact_mod_cast h1
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos rH) h2
      have hbot : (⊥ : AddSubgroup (ZLoc p hp)).addSubgroupOf (zlocSub p hp rH) = ⊥ := by
        ext ⟨x, _⟩; simp [AddSubgroup.mem_addSubgroupOf]
      rw [hbot]
      have e : (zlocSub p hp rH ⧸ (⊥ : AddSubgroup (zlocSub p hp rH))) ≃+ zlocSub p hp rH :=
        QuotientAddGroup.quotientBot
      rw [ENat.card_congr e.toEquiv, ENat.card_eq_top_of_infinite]
    | some rK =>
      simp only [optToENat]
      exact addSubgroupIndex_zlocSub hp rH rK

/-! ### Exact index formula on the Prüfer `p`-group `ℤ(p^∞)` -/

/-- `ℚ ⧸ ℤ`. -/
abbrev QModZ := ℚ ⧸ (Int.castAddHom ℚ).range

/-- The Prüfer `p`-group `ℤ(p^∞)`: the `p`-primary torsion subgroup of `ℚ ⧸ ℤ`. -/
def Prufer (p : ℕ) : AddSubgroup QModZ where
  carrier := {x : QModZ | ∃ k : ℕ, p ^ k • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨max k₁ k₂, ?_⟩
    rw [smul_add]
    have hx : p ^ max k₁ k₂ • x = 0 := by
      have : p ^ max k₁ k₂ = p ^ (max k₁ k₂ - k₁) * p ^ k₁ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
      rw [this, mul_smul, h₁, smul_zero]
    have hy : p ^ max k₁ k₂ • y = 0 := by
      have : p ^ max k₁ k₂ = p ^ (max k₁ k₂ - k₂) * p ^ k₂ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
      rw [this, mul_smul, h₂, smul_zero]
    rw [hx, hy, add_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

/-- `pruferState p H = none` if `H(ℤ(p^∞)) = ℤ(p^∞)`, or `some e` if `H(ℤ(p^∞)) = ℤ(p^∞)[p^e]`. -/
def pruferState (p : ℕ) (H : SubPP) : Option ℕ :=
  H.foldl (fun (acc : Option ℕ) c =>
    if c.1 == (0 : ℕ) && c.2 != (0 : ℤ) then
      let v := vp p c.2.natAbs
      match acc with
      | none => some v
      | some e => some (min e v)
    else acc) none

/-- Exact index `[H : H ∩ K]` on `ℤ(p^∞)` (`none` means `⊤`). -/
def idxPrufer (p : ℕ) (H K : SubPP) : Option ℕ :=
  match pruferState p H, pruferState p K with
  | none, none => some 1
  | none, some _ => none
  | some _, none => some 1
  | some eH, some eK => some (p ^ (eH - eK))

theorem prufer_divisible {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : d ≠ 0) (x : Prufer p) :
    ∃ y : Prufer p, d • y = x := by
  obtain ⟨k, hk⟩ := x.2
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective x.1
  have hpk_q : (p ^ k : ℚ) * q ∈ (Int.castAddHom ℚ).range := by
    rw [← QuotientAddGroup.eq_zero_iff]
    have h1 : (p ^ k : ℕ) • (QuotientAddGroup.mk q : QModZ) = 0 := by rw [hq]; exact hk
    rwa [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_pow] at h1
  obtain ⟨m, hm⟩ := hpk_q
  set u := vp p d
  set d' := d / p ^ u
  have hd_eq : d = p ^ u * d' := (Nat.mul_div_cancel' (pow_vp_dvd hp d)).symm
  have hpd' : ¬ p ∣ d' := not_dvd_div_pow_vp hp hd
  have hcop : Nat.Coprime d' (p ^ (k + u)) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd').symm.pow_right (k + u)
  have hbez : (Nat.gcdA d' (p ^ (k + u)) : ℤ) * d' +
      (Nat.gcdB d' (p ^ (k + u)) : ℤ) * (p ^ (k + u) : ℕ) = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab d' (p ^ (k + u))
    rw [hcop.gcd_eq_one] at h1
    push_cast at h1 ⊢; linarith
  set a := Nat.gcdA d' (p ^ (k + u))
  set b := Nat.gcdB d' (p ^ (k + u))
  let yq : ℚ := (a * m : ℚ) / (p ^ (k + u) : ℚ)
  have hpku0 : (p ^ (k + u) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero (k + u) hp.ne_zero
  have hpk0 : (p ^ k : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.ne_zero
  have hy_mem : (QuotientAddGroup.mk yq : QModZ) ∈ Prufer p := by
    refine ⟨k + u, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨a * m, ?_⟩
    change ((a * m : ℤ) : ℚ) = (p ^ (k + u) : ℕ) • yq
    simp only [nsmul_eq_mul, yq, Nat.cast_pow]
    field_simp [hpku0]
    push_cast; ring
  refine ⟨⟨QuotientAddGroup.mk yq, hy_mem⟩, Subtype.ext ?_⟩
  change d • (QuotientAddGroup.mk yq : QModZ) = x.1
  rw [← hq, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
  refine ⟨b * m * (p ^ u : ℕ), ?_⟩
  change ((b * m * (p ^ u : ℕ) : ℤ) : ℚ) = -(d • yq) + q
  rw [nsmul_eq_mul]
  have hq_eq : q = (m : ℚ) / (p ^ k : ℚ) := by
    have : (m : ℚ) = (p ^ k : ℚ) * q := hm
    field_simp [hpk0]; linarith
  have hbez_q : (a : ℚ) * (d' : ℚ) + (b : ℚ) * (p ^ (k + u) : ℚ) = 1 := by
    exact_mod_cast hbez
  have hd_q : (d : ℚ) = (p ^ u : ℚ) * (d' : ℚ) := by exact_mod_cast hd_eq
  rw [hq_eq, hd_q]
  simp only [yq, pow_add] at hbez_q ⊢
  have hpu0 : (p ^ u : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero u hp.ne_zero
  field_simp [hpk0, hpu0]
  push_cast
  linear_combination (m : ℚ) * hbez_q

theorem prufer_tors_eq {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) (x : Prufer p) :
    a • x = 0 ↔ p ^ vp p a.natAbs • x = 0 := by
  have hana0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha
  set v := vp p a.natAbs
  set m := a.natAbs / p ^ v
  have ha_eq : a.natAbs = p ^ v * m := (Nat.mul_div_cancel' (pow_vp_dvd hp a.natAbs)).symm
  have hpm : ¬ p ∣ m := not_dvd_div_pow_vp hp hana0
  have habs_iff : a • x = 0 ↔ a.natAbs • x = 0 := by
    rcases Int.natAbs_eq a with h | h
    · conv_lhs => rw [h]
      rw [natCast_zsmul]
    · conv_lhs => rw [h]
      rw [neg_zsmul, neg_eq_zero, natCast_zsmul]
  rw [habs_iff, ha_eq, mul_comm, mul_smul]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := x.2
    have hkx : p ^ k • x = 0 := Subtype.ext hk
    have hcop : Nat.Coprime m (p ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm.pow_right k
    have hbez : (Nat.gcdA m (p ^ k) : ℤ) * m + (Nat.gcdB m (p ^ k) : ℤ) * (p ^ k : ℕ) = 1 := by
      have h1 := Nat.gcd_eq_gcd_ab m (p ^ k)
      rw [hcop.gcd_eq_one] at h1
      push_cast at h1 ⊢; linarith
    have h1 : ((Nat.gcdA m (p ^ k) : ℤ) * m + (Nat.gcdB m (p ^ k) : ℤ) * (p ^ k : ℕ)) •
        (p ^ v • x) = p ^ v • x := by rw [hbez, one_zsmul]
    rw [← h1, add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, h, zsmul_zero,
      zero_add, ← mul_smul, mul_comm (p ^ k), mul_smul, hkx, smul_zero, zsmul_zero]
  · intro h; rw [h, smul_zero]

/-- The `p^e`-torsion subgroup of `Prufer p`. -/
def pruferTors (p e : ℕ) : AddSubgroup (Prufer p) where
  carrier := {x | p ^ e • x = 0}
  zero_mem' := smul_zero _
  add_mem' := fun {a b} hx hy => by
    show p ^ e • (a + b) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {a} hx => by
    show p ^ e • (-a) = 0
    rw [smul_neg, hx, neg_zero]

theorem natCard_pruferTors {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.card (pruferTors p e) = p ^ e := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpe0 : (p ^ e : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero e hp.ne_zero
  let f : ZMod (p ^ e) → pruferTors p e := fun n =>
    ⟨⟨QuotientAddGroup.mk ((n.val : ℚ) / p ^ e), ⟨e, by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      refine ⟨(n.val : ℤ), ?_⟩
      change ((n.val : ℤ) : ℚ) = (p ^ e : ℕ) • ((n.val : ℚ) / p ^ e)
      simp only [nsmul_eq_mul, Nat.cast_pow, Int.cast_natCast]
      field_simp [hpe0]⟩⟩, Subtype.ext (by
      change p ^ e • (QuotientAddGroup.mk ((n.val : ℚ) / p ^ e) : QModZ) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      refine ⟨(n.val : ℤ), ?_⟩
      change ((n.val : ℤ) : ℚ) = (p ^ e : ℕ) • ((n.val : ℚ) / p ^ e)
      simp only [nsmul_eq_mul, Nat.cast_pow, Int.cast_natCast]
      field_simp [hpe0])⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hq : (QuotientAddGroup.mk ((a.val : ℚ) / p ^ e) : QModZ) =
          QuotientAddGroup.mk ((b.val : ℚ) / p ^ e) := congrArg (fun x => x.1.1) hab
      rw [QuotientAddGroup.eq] at hq
      obtain ⟨m, hm⟩ := hq
      have hmul : (m : ℤ) * (p ^ e : ℤ) = (b.val : ℤ) - (a.val : ℤ) := by
        have h1 : (m : ℚ) = -((a.val : ℚ) / p ^ e) + (b.val : ℚ) / p ^ e := hm
        have h2 : (m : ℚ) * (p ^ e : ℚ) = (b.val : ℚ) - (a.val : ℚ) := by
          field_simp [hpe0] at h1; linarith
        exact_mod_cast h2
      have ha_lt : (a.val : ℤ) < (p ^ e : ℤ) := by exact_mod_cast ZMod.val_lt a
      have hb_lt : (b.val : ℤ) < (p ^ e : ℤ) := by exact_mod_cast ZMod.val_lt b
      have hm0 : m = 0 := by nlinarith
      have hval : a.val = b.val := by
        have : (b.val : ℤ) - (a.val : ℤ) = 0 := by rw [← hmul, hm0, zero_mul]
        omega
      exact ZMod.val_injective (p ^ e) hval
    · rintro ⟨⟨x, hxP⟩, hxT⟩
      obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective x
      have hpe_q : (p ^ e : ℚ) * q ∈ (Int.castAddHom ℚ).range := by
        rw [← QuotientAddGroup.eq_zero_iff]
        have h1 : p ^ e • (QuotientAddGroup.mk q : QModZ) = 0 := by
          rw [hq]; exact congrArg Subtype.val hxT
        rwa [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_pow] at h1
      obtain ⟨m, hm⟩ := hpe_q
      refine ⟨(m : ZMod (p ^ e)), Subtype.ext (Subtype.ext ?_)⟩
      change (QuotientAddGroup.mk (((m : ZMod (p ^ e)).val : ℚ) / p ^ e) : QModZ) = x
      rw [← hq, QuotientAddGroup.eq]
      have hmod : ((m : ZMod (p ^ e)).val : ℤ) ≡ m [ZMOD ((p ^ e : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod
      refine ⟨k, ?_⟩
      change (k : ℚ) = -(((m : ZMod (p ^ e)).val : ℚ) / p ^ e) + q
      have hq_eq : q = (m : ℚ) / p ^ e := by
        have : (m : ℚ) = (p ^ e : ℚ) * q := hm
        field_simp [hpe0]; linarith
      rw [hq_eq]
      have hk_q : (m : ℚ) - ((m : ZMod (p ^ e)).val : ℚ) = (p ^ e : ℚ) * (k : ℚ) := by
        exact_mod_cast hk
      field_simp [hpe0]; linarith
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_zmod]

theorem pruferState_spec (p : ℕ) (H : SubPP) :
    match pruferState p H with
    | none => ∀ c ∈ H, c.1 = 0 → c.2 = 0
    | some e =>
      (∀ c ∈ H, c.1 = 0 → c.2 ≠ 0 → e ≤ vp p c.2.natAbs) ∧
      (∃ c ∈ H, c.1 = 0 ∧ c.2 ≠ 0 ∧ vp p c.2.natAbs = e) := by
  unfold pruferState
  let step : Option ℕ → ℕ × ℤ → Option ℕ := fun a c =>
    if c.1 == (0 : ℕ) && c.2 != (0 : ℤ) then
      let v := vp p c.2.natAbs
      match a with | none => some v | some e => some (min e v)
    else a
  have haux : ∀ (acc : Option ℕ) (L : SubPP),
      match L.foldl step acc with
      | none => acc = none ∧ ∀ c ∈ L, c.1 = 0 → c.2 = 0
      | some e =>
        (∀ e₀, acc = some e₀ → e ≤ e₀) ∧
        (∀ c ∈ L, c.1 = 0 → c.2 ≠ 0 → e ≤ vp p c.2.natAbs) ∧
        (acc = some e ∨ ∃ c ∈ L, c.1 = 0 ∧ c.2 ≠ 0 ∧ vp p c.2.natAbs = e) := by
    intro acc L
    induction L generalizing acc with
    | nil =>
      cases acc <;> simp
    | cons c rest ih =>
      simp only [List.foldl_cons]
      by_cases hcond : c.1 = 0 ∧ c.2 ≠ 0
      · have hstep : step acc c = match acc with
            | none => some (vp p c.2.natAbs)
            | some e => some (min e (vp p c.2.natAbs)) := by
          simp [step, hcond.1, hcond.2]
        rw [hstep]
        cases acc with
        | none =>
          have h := ih (some (vp p c.2.natAbs))
          cases hres : rest.foldl step (some (vp p c.2.natAbs)) with
          | none => rw [hres] at h; exact absurd h.1 (by simp)
          | some e =>
            rw [hres] at h
            obtain ⟨h1, h2, h3⟩ := h
            refine ⟨fun _ h => (by cases h), fun c' hc' hc1' hc2' => ?_, ?_⟩
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · exact h1 _ rfl
              · exact h2 c' hc' hc1' hc2'
            · rcases h3 with heq | ⟨c', hc', hrest⟩
              · cases heq; exact Or.inr ⟨c, List.mem_cons_self .., hcond.1, hcond.2, rfl⟩
              · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hrest⟩
        | some e₀ =>
          have h := ih (some (min e₀ (vp p c.2.natAbs)))
          cases hres : rest.foldl step (some (min e₀ (vp p c.2.natAbs))) with
          | none => rw [hres] at h; exact absurd h.1 (by simp)
          | some e =>
            rw [hres] at h
            obtain ⟨h1, h2, h3⟩ := h
            refine ⟨fun _ heq => ?_, fun c' hc' hc1' hc2' => ?_, ?_⟩
            · cases heq; exact (h1 _ rfl).trans (min_le_left _ _)
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · exact (h1 _ rfl).trans (min_le_right _ _)
              · exact h2 c' hc' hc1' hc2'
            · rcases h3 with heq | ⟨c', hc', hrest⟩
              · cases heq
                rcases min_choice e₀ (vp p c.2.natAbs) with hm | hm
                · exact Or.inl (congrArg some hm.symm)
                · exact Or.inr ⟨c, List.mem_cons_self .., hcond.1, hcond.2, hm.symm⟩
              · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hrest⟩
      · have hstep : step acc c = acc := by
          have hcb : (c.1 == (0 : ℕ) && c.2 != (0 : ℤ)) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases h1 : c.1 = 0
            · right; have hc2 : c.2 = 0 := by by_contra hne; exact hcond ⟨h1, hne⟩
              simp [hc2]
            · left; simp [h1]
          simp only [step, hcb, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        have h := ih acc
        cases hres : rest.foldl step acc with
        | none =>
          rw [hres] at h
          refine ⟨h.1, fun c' hc' hc1' => ?_⟩
          rcases List.mem_cons.1 hc' with rfl | hc'
          · by_contra hc2'; exact hcond ⟨hc1', hc2'⟩
          · exact h.2 c' hc' hc1'
        | some e =>
          rw [hres] at h
          obtain ⟨h1, h2, h3⟩ := h
          refine ⟨h1, fun c' hc' hc1' hc2' => ?_, ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact absurd ⟨hc1', hc2'⟩ hcond
            · exact h2 c' hc' hc1' hc2'
          · rcases h3 with heq | ⟨c', hc', hrest⟩
            · exact Or.inl heq
            · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hrest⟩
  have h := haux none H
  change match H.foldl step none with
    | none => ∀ c ∈ H, c.1 = 0 → c.2 = 0
    | some e => (∀ c ∈ H, c.1 = 0 → c.2 ≠ 0 → e ≤ vp p c.2.natAbs) ∧
        (∃ c ∈ H, c.1 = 0 ∧ c.2 ≠ 0 ∧ vp p c.2.natAbs = e)
  cases hres : H.foldl step none with
  | none => rw [hres] at h; exact h.2
  | some e =>
    rw [hres] at h
    refine ⟨h.2.1, ?_⟩
    rcases h.2.2 with h1 | h2
    · cases h1
    · exact h2

theorem SubPP.toAddSubgroup_prufer {p : ℕ} (hp : p.Prime) (H : SubPP) :
    SubPP.toAddSubgroup (Prufer p) H =
      match pruferState p H with
      | none => ⊤
      | some e => pruferTors p e := by
  have hspec := pruferState_spec p H
  cases hs : pruferState p H with
  | none =>
    rw [hs] at hspec
    ext x
    simp only [SubPP.mem_toAddSubgroup, AddSubgroup.mem_top, iff_true]
    intro c hc
    by_cases hc1 : c.1 = 0
    · rw [hc1, hspec c hc hc1]; exact ⟨0, by simp⟩
    · exact prufer_divisible hp hc1 (c.2 • x)
  | some e =>
    rw [hs] at hspec
    obtain ⟨hle, ⟨c₀, hc₀H, hc₀1, hc₀2, hc₀v⟩⟩ := hspec
    ext x
    rw [SubPP.mem_toAddSubgroup]
    have hmem_tors : x ∈ pruferTors p e ↔ p ^ e • x = 0 := Iff.rfl
    rw [hmem_tors]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := h c₀ hc₀H
      rw [hc₀1, zero_smul] at hy
      rw [← hc₀v]
      exact (prufer_tors_eq hp hc₀2 x).1 hy.symm
    · intro hx c hc
      by_cases hc1 : c.1 = 0
      · by_cases hc2 : c.2 = 0
        · exact ⟨0, by simp [hc1, hc2]⟩
        · refine ⟨0, ?_⟩
          rw [hc1, zero_smul]
          symm
          rw [prufer_tors_eq hp hc2 x]
          have hv : e ≤ vp p c.2.natAbs := hle c hc hc1 hc2
          have hpow : p ^ vp p c.2.natAbs = p ^ (vp p c.2.natAbs - e) * p ^ e := by
            rw [← pow_add, Nat.sub_add_cancel hv]
          rw [hpow, mul_smul, hx, smul_zero]
      · exact prufer_divisible hp hc1 (c.2 • x)

theorem addSubgroupIndex_prufer {p : ℕ} (hp : p.Prime) (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (Prufer p) H)
      (SubPP.toAddSubgroup (Prufer p) K) = optToENat (idxPrufer p H K) := by
  rw [SubPP.toAddSubgroup_prufer hp H, SubPP.toAddSubgroup_prufer hp K]
  unfold idxPrufer
  cases hH : pruferState p H with
  | none =>
    cases hK : pruferState p K with
    | none =>
      simp only [optToENat, Nat.cast_one]
      rw [addSubgroupIndex_eq_one_iff]
    | some eK =>
      simp only [optToENat]
      -- `Prufer p` is infinite, `pruferTors p eK` is finite, so quotient is infinite!
      unfold addSubgroupIndex
      by_contra hne
      have hfin_q : Finite ((⊤ : AddSubgroup (Prufer p)) ⧸
          (pruferTors p eK).addSubgroupOf ⊤) := ENat.card_lt_top.1 (lt_top_iff_ne_top.2 hne)
      have hfin_sub : Finite ((pruferTors p eK).addSubgroupOf (⊤ : AddSubgroup (Prufer p))) := by
        let e : ((pruferTors p eK).addSubgroupOf (⊤ : AddSubgroup (Prufer p))) ≃ pruferTors p eK :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, trivial⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        haveI : Finite (pruferTors p eK) :=
          Nat.finite_of_card_ne_zero (by rw [natCard_pruferTors hp]; exact pow_ne_zero _ hp.ne_zero)
        exact Finite.of_equiv _ e.symm
      have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        ((pruferTors p eK).addSubgroupOf (⊤ : AddSubgroup (Prufer p)))
      have hfin_top : Finite (⊤ : AddSubgroup (Prufer p)) :=
        Nat.finite_of_card_ne_zero (by
          rw [hlag]
          exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
      have hfin_P : Finite (Prufer p) := Finite.of_equiv _ AddSubgroup.topEquiv.toEquiv
      -- But `Prufer p` has `pruferTors p e` of size `p^e` for every `e`!
      set N := Nat.card (Prufer p)
      have hle : p ^ (N + 1) ≤ N := by
        rw [← natCard_pruferTors hp (N + 1)]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hlt : N < p ^ (N + 1) := by
        have h1 : N < 2 ^ (N + 1) := (Nat.lt_two_pow_self (n := N)).trans
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self N))
        exact h1.trans_le (Nat.pow_le_pow_left hp.two_le _)
      omega
  | some eH =>
    cases hK : pruferState p K with
    | none =>
      simp only [optToENat, Nat.cast_one]
      rw [addSubgroupIndex_eq_one_iff]; exact le_top
    | some eK =>
      simp only [optToENat]
      unfold addSubgroupIndex
      haveI : Finite (pruferTors p eH) :=
        Nat.finite_of_card_ne_zero (by rw [natCard_pruferTors hp]; exact pow_ne_zero _ hp.ne_zero)
      rw [ENat.card_eq_coe_natCard]
      congr 1
      have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        ((pruferTors p eK).addSubgroupOf (pruferTors p eH))
      have hinf : pruferTors p eH ⊓ pruferTors p eK = pruferTors p (min eH eK) := by
        ext x
        rw [AddSubgroup.mem_inf]
        have h1 : x ∈ pruferTors p eH ↔ p ^ eH • x = 0 := Iff.rfl
        have h2 : x ∈ pruferTors p eK ↔ p ^ eK • x = 0 := Iff.rfl
        have h3 : x ∈ pruferTors p (min eH eK) ↔ p ^ min eH eK • x = 0 := Iff.rfl
        rw [h1, h2, h3]
        rcases le_total eH eK with h | h
        · rw [min_eq_left h]
          exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, by
            have : p ^ eK = p ^ (eK - eH) * p ^ eH := by rw [← pow_add, Nat.sub_add_cancel h]
            rw [this, mul_smul, h1, smul_zero]⟩⟩
        · rw [min_eq_right h]
          exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨by
            have : p ^ eH = p ^ (eH - eK) * p ^ eK := by rw [← pow_add, Nat.sub_add_cancel h]
            rw [this, mul_smul, h2, smul_zero], h2⟩⟩
      have hsub_eq : Nat.card ((pruferTors p eK).addSubgroupOf (pruferTors p eH)) =
          Nat.card (pruferTors p (min eH eK)) := by
        rw [← hinf]
        let e : ((pruferTors p eK).addSubgroupOf (pruferTors p eH)) ≃
            (pruferTors p eH ⊓ pruferTors p eK : AddSubgroup (Prufer p)) :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Nat.card_congr e
      rw [natCard_pruferTors hp eH, hsub_eq, natCard_pruferTors hp (min eH eK)] at hlag
      have hpow : p ^ eH = p ^ (eH - eK) * p ^ min eH eK := by
        rw [← pow_add]; congr 1; omega
      rw [hpow] at hlag
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hlag.symm

/-! ### Exact index formula on `ℚ` -/

/-- `ratState H = false` if `H(ℚ) = {0}`, `true` if `H(ℚ) = ℚ`. -/
def ratState (H : SubPP) : Bool :=
  H.all fun c => c.1 != 0 || c.2 == 0

/-- Exact index `[H : H ∩ K]` on `ℚ` (`none` means `⊤`). -/
def idxRat (H K : SubPP) : Option ℕ :=
  if ratState H && !ratState K then none else some 1

theorem SubPP.toAddSubgroup_rat (H : SubPP) :
    SubPP.toAddSubgroup ℚ H = if ratState H then ⊤ else ⊥ := by
  by_cases hr : ratState H = true
  · rw [if_pos hr]
    ext x
    simp only [SubPP.mem_toAddSubgroup, AddSubgroup.mem_top, iff_true]
    intro c hc
    have hc' := List.all_eq_true.1 hr c hc
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc'
    rcases hc' with hc1 | hc2
    · refine ⟨(c.2 : ℚ) * x / c.1, ?_⟩
      simp only [nsmul_eq_mul, zsmul_eq_mul]
      have hc1q : (c.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hc1
      field_simp [hc1q]
    · exact ⟨0, by simp [hc2]⟩
  · have hrf : ratState H = false := Bool.eq_false_iff.2 hr
    rw [if_neg hr]
    obtain ⟨c, hcH, hc'⟩ := List.all_eq_false.1 hrf
    have hc1 : c.1 = 0 := by
      by_contra hne
      have : (c.1 != 0 || c.2 == 0) = true := by simp [hne]
      rw [this] at hc'; exact hc' rfl
    have hc2 : c.2 ≠ 0 := by
      intro h0
      have : (c.1 != 0 || c.2 == 0) = true := by simp [h0]
      rw [this] at hc'; exact hc' rfl
    ext x
    simp only [SubPP.mem_toAddSubgroup, AddSubgroup.mem_bot]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := h c hcH
      rw [hc1, zero_smul] at hy
      have hq : (c.2 : ℚ) * x = 0 := by simpa [zsmul_eq_mul] using hy.symm
      exact (mul_eq_zero.1 hq).resolve_left (Int.cast_ne_zero.2 hc2)
    · rintro rfl c' _; exact ⟨0, by simp⟩

theorem addSubgroupIndex_rat (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup ℚ H) (SubPP.toAddSubgroup ℚ K) =
      optToENat (idxRat H K) := by
  rw [SubPP.toAddSubgroup_rat H, SubPP.toAddSubgroup_rat K]
  unfold idxRat
  cases hH : ratState H <;> cases hK : ratState K <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, optToENat, Nat.cast_one]
  · rw [addSubgroupIndex_eq_one_iff]
  · rw [addSubgroupIndex_eq_one_iff]; exact bot_le
  · unfold addSubgroupIndex
    have hbot : (⊥ : AddSubgroup ℚ).addSubgroupOf (⊤ : AddSubgroup ℚ) = ⊥ := by
      ext ⟨x, _⟩; simp
    rw [hbot]
    let e : ((⊤ : AddSubgroup ℚ) ⧸ (⊥ : AddSubgroup (⊤ : AddSubgroup ℚ))) ≃+ ℚ :=
      QuotientAddGroup.quotientBot.trans AddSubgroup.topEquiv
    rw [ENat.card_congr e.toEquiv, ENat.card_eq_top_of_infinite]
  · rw [addSubgroupIndex_eq_one_iff]

/-! ### Finite Szmielew profiles, concrete model realization, and computable evaluator -/

/-- Multiplication on `Option ℕ` (`none = ⊤`), matching `ℕ∞` multiplication for nonzero values. -/
def optMul : Option ℕ → Option ℕ → Option ℕ
  | none, _ => none
  | _, none => none
  | some a, some b => some (a * b)

/-- Exponentiation on `Option ℕ` (`none = ⊤`), matching `ℕ∞` exponentiation. -/
def optPow : Option ℕ → ℕ → Option ℕ
  | _, 0 => some 1
  | none, _ + 1 => none
  | some a, n => some (a ^ n)

theorem optToENat_optMul {x y : Option ℕ} (hx : optToENat x ≠ 0) (hy : optToENat y ≠ 0) :
    optToENat (optMul x y) = optToENat x * optToENat y := by
  cases x with
  | none =>
    cases y with
    | none => simp [optMul, optToENat]
    | some b =>
      simp only [optMul, optToENat] at hy ⊢
      exact (WithTop.top_mul hy).symm
  | some a =>
    cases y with
    | none =>
      simp only [optMul, optToENat] at hx ⊢
      exact (WithTop.mul_top hx).symm
    | some b =>
      simp [optMul, optToENat]

theorem optToENat_optPow (x : Option ℕ) (n : ℕ) :
    optToENat (optPow x n) = (optToENat x) ^ n := by
  cases n with
  | zero => simp [optPow, optToENat]
  | succ k =>
    cases x with
    | none =>
      simp only [optPow, optToENat]
      exact (ENat.top_pow (Nat.succ_ne_zero k)).symm
    | some a =>
      simp [optPow, optToENat]

/-- Multiplicity block for a single prime `p`:
    - `u` lists `(k, c)` meaning `c` copies of `ZMod (p ^ k)`
    - `d` copies of `ℤ_{(p)}`
    - `t` copies of `ℤ(p^∞)`. -/
structure PrimeBlock where
  p : ℕ
  u : List (ℕ × ℕ)
  d : ℕ
  t : ℕ

/-- A finite Szmielew profile: optional `ℚ` summand plus prime blocks. -/
structure Profile where
  hasRat : Bool
  blocks : List PrimeBlock

/-- Exact index `[H : H ∩ K]` on the `ZMod` list of a prime block. -/
def zmodListIdx (p : ℕ) (u : List (ℕ × ℕ)) (H K : SubPP) : ℕ :=
  u.foldl (fun acc kc => acc * (idxZMod p kc.1 H K) ^ kc.2) 1

/-- Exact index `[H : H ∩ K]` on a single `PrimeBlock` (`none = ⊤`). -/
def PrimeBlock.idx (b : PrimeBlock) (H K : SubPP) : Option ℕ :=
  optMul (some (zmodListIdx b.p b.u H K))
    (optMul (optPow (idxZLoc b.p H K) b.d) (optPow (idxPrufer b.p H K) b.t))

/-- Exact index `[H : H ∩ K]` on a `Profile` (`none = ⊤`). -/
def Profile.idx (prof : Profile) (H K : SubPP) : Option ℕ :=
  prof.blocks.foldl (fun acc b => optMul acc (b.idx H K))
    (if prof.hasRat then idxRat H K else some 1)

/-- Evaluate a closed `AGF` formula on a `Profile`. -/
def Profile.evalAGF (prof : Profile) : AGF → Bool
  | .tt => true
  | .ff => false
  | .div _ _ => true
  | .indexGe H K m =>
    match prof.idx H K with
    | none => true
    | some v => decide (m ≤ v)
  | .idxSumPos H terms B =>
    let vals := terms.map fun t => prof.idx H t.2
    if vals.all (fun v => match v with | none => false | some n => decide (n ≤ B)) then
      let nats := vals.map (fun v => v.getD 1)
      let P := nats.prod
      let s : ℤ := (terms.zip nats).foldl (fun acc tn => acc + tn.1.1 * ((P / tn.2 : ℕ) : ℤ)) 0
      decide ((0 : ℤ) < s)
    else false
  | .not φ => !(prof.evalAGF φ)
  | .and φ ψ => prof.evalAGF φ && prof.evalAGF ψ
  | .or φ ψ => prof.evalAGF φ || prof.evalAGF ψ

/-! ### Concrete abelian group model for any `Profile` with prime blocks -/

/-- Concrete `AddCommGroup` realizing `u : List (ℕ × ℕ)` of `ZMod (p ^ k)` summands. -/
def zmodListModel (p : ℕ) : List (ℕ × ℕ) → Type
  | [] => Unit
  | (k, c) :: rest => (Fin c → ZMod (p ^ k)) × zmodListModel p rest

instance instAddCommGroupZmodListModel (p : ℕ) : ∀ u : List (ℕ × ℕ), AddCommGroup (zmodListModel p u)
  | [] => inferInstanceAs (AddCommGroup Unit)
  | (k, c) :: rest =>
    letI : AddCommGroup (zmodListModel p rest) := instAddCommGroupZmodListModel p rest
    inferInstanceAs (AddCommGroup ((Fin c → ZMod (p ^ k)) × zmodListModel p rest))

theorem addSubgroupIndex_zmodListModel {p : ℕ} (hp : p.Prime) (u : List (ℕ × ℕ)) (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (zmodListModel p u) H)
      (SubPP.toAddSubgroup (zmodListModel p u) K) = (zmodListIdx p u H K : ℕ) := by
  have hfold : ∀ (acc : ℕ) (L : List (ℕ × ℕ)),
      ((L.foldl (fun a kc => a * (idxZMod p kc.1 H K) ^ kc.2) acc : ℕ) : ℕ∞) =
        (acc : ℕ∞) * addSubgroupIndex (SubPP.toAddSubgroup (zmodListModel p L) H)
          (SubPP.toAddSubgroup (zmodListModel p L) K) := by
    intro acc L
    induction L generalizing acc with
    | nil =>
      change (acc : ℕ∞) = (acc : ℕ∞) * addSubgroupIndex (SubPP.toAddSubgroup Unit H)
        (SubPP.toAddSubgroup Unit K)
      rw [addSubgroupIndex_unit, mul_one]
    | cons kc rest ih =>
      rcases kc with ⟨k, c⟩
      simp only [List.foldl_cons]
      rw [ih (acc * (idxZMod p k H K) ^ c)]
      change ((acc * idxZMod p k H K ^ c : ℕ) : ℕ∞) * _ =
        (acc : ℕ∞) * addSubgroupIndex
          (SubPP.toAddSubgroup ((Fin c → ZMod (p ^ k)) × zmodListModel p rest) H)
          (SubPP.toAddSubgroup ((Fin c → ZMod (p ^ k)) × zmodListModel p rest) K)
      rw [addSubgroupIndex_prod, addSubgroupIndex_fin_pi, addSubgroupIndex_zmod hp k H K]
      push_cast; ring
  have h := hfold 1 u
  simpa [zmodListIdx] using h.symm

/-- Concrete `AddCommGroup` realizing a single `PrimeBlock`. -/
def PrimeBlock.Model (b : PrimeBlock) (hp : b.p.Prime) : Type :=
  zmodListModel b.p b.u × (Fin b.d → ZLoc b.p hp) × (Fin b.t → Prufer b.p)

instance instAddCommGroupPrimeBlockModel (b : PrimeBlock) (hp : b.p.Prime) :
    AddCommGroup (b.Model hp) :=
  inferInstanceAs (AddCommGroup (zmodListModel b.p b.u × (Fin b.d → ZLoc b.p hp) × (Fin b.t → Prufer b.p)))

theorem addSubgroupIndex_primeBlockModel (b : PrimeBlock) (hp : b.p.Prime) (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (b.Model hp) H)
      (SubPP.toAddSubgroup (b.Model hp) K) = optToENat (b.idx H K) := by
  change addSubgroupIndex
    (SubPP.toAddSubgroup (zmodListModel b.p b.u × (Fin b.d → ZLoc b.p hp) × (Fin b.t → Prufer b.p)) H)
    (SubPP.toAddSubgroup (zmodListModel b.p b.u × (Fin b.d → ZLoc b.p hp) × (Fin b.t → Prufer b.p)) K) = _
  rw [addSubgroupIndex_prod, addSubgroupIndex_prod,
    addSubgroupIndex_zmodListModel hp,
    addSubgroupIndex_fin_pi, addSubgroupIndex_zloc hp,
    addSubgroupIndex_fin_pi, addSubgroupIndex_prufer hp]
  unfold PrimeBlock.idx
  have h1 : optToENat (some (zmodListIdx b.p b.u H K)) ≠ 0 := by
    change ((zmodListIdx b.p b.u H K : ℕ) : ℕ∞) ≠ 0
    rw [← addSubgroupIndex_zmodListModel hp]; exact addSubgroupIndex_ne_zero _ _
  have h2 : optToENat (optPow (idxZLoc b.p H K) b.d) ≠ 0 := by
    rw [optToENat_optPow, ← addSubgroupIndex_zloc hp, ← addSubgroupIndex_fin_pi]
    exact addSubgroupIndex_ne_zero _ _
  have h3 : optToENat (optPow (idxPrufer b.p H K) b.t) ≠ 0 := by
    rw [optToENat_optPow, ← addSubgroupIndex_prufer hp, ← addSubgroupIndex_fin_pi]
    exact addSubgroupIndex_ne_zero _ _
  have h23 : optToENat (optMul (optPow (idxZLoc b.p H K) b.d) (optPow (idxPrufer b.p H K) b.t)) ≠ 0 := by
    rw [optToENat_optMul h2 h3]; exact mul_ne_zero h2 h3
  rw [optToENat_optMul h1 h23, optToENat_optMul h2 h3, optToENat_optPow, optToENat_optPow]
  rfl

/-- Concrete `AddCommGroup` realizing a list of prime blocks. -/
def blockListModel : (bs : List PrimeBlock) → (∀ b ∈ bs, b.p.Prime) → Type
  | [], _ => Unit
  | b :: rest, hp => b.Model (hp b (List.mem_cons_self ..)) ×
      blockListModel rest (fun b' hb' => hp b' (List.mem_cons_of_mem _ hb'))

instance instAddCommGroupBlockListModel :
    ∀ (bs : List PrimeBlock) (hp : ∀ b ∈ bs, b.p.Prime), AddCommGroup (blockListModel bs hp)
  | [], _ => inferInstanceAs (AddCommGroup Unit)
  | b :: rest, hp =>
    letI : AddCommGroup (blockListModel rest fun b' hb' => hp b' (List.mem_cons_of_mem _ hb')) :=
      instAddCommGroupBlockListModel rest _
    inferInstanceAs (AddCommGroup (b.Model _ × blockListModel rest _))

/-- Concrete `AddCommGroup` realizing the optional `ℚ` factor. -/
def ratFactorModel : Bool → Type
  | true => ℚ
  | false => Unit

instance instAddCommGroupRatFactorModel : ∀ b : Bool, AddCommGroup (ratFactorModel b)
  | true => inferInstanceAs (AddCommGroup ℚ)
  | false => inferInstanceAs (AddCommGroup Unit)

/-- Concrete `AddCommGroup` realizing a `Profile`. -/
def Profile.Model (prof : Profile) (hp : ∀ b ∈ prof.blocks, b.p.Prime) : Type :=
  ratFactorModel prof.hasRat × blockListModel prof.blocks hp

instance instAddCommGroupProfileModel (prof : Profile) (hp : ∀ b ∈ prof.blocks, b.p.Prime) :
    AddCommGroup (prof.Model hp) :=
  inferInstanceAs (AddCommGroup (ratFactorModel prof.hasRat × blockListModel prof.blocks hp))

theorem addSubgroupIndex_profileModel (prof : Profile) (hp : ∀ b ∈ prof.blocks, b.p.Prime)
    (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (prof.Model hp) H)
      (SubPP.toAddSubgroup (prof.Model hp) K) = optToENat (prof.idx H K) := by
  have hfold : ∀ (acc : Option ℕ) (hacc : optToENat acc ≠ 0)
      (bs : List PrimeBlock) (hbs : ∀ b ∈ bs, b.p.Prime),
      optToENat (bs.foldl (fun a b => optMul a (b.idx H K)) acc) =
        optToENat acc * addSubgroupIndex (SubPP.toAddSubgroup (blockListModel bs hbs) H)
          (SubPP.toAddSubgroup (blockListModel bs hbs) K) := by
    intro acc hacc bs hbs
    induction bs generalizing acc with
    | nil =>
      change optToENat acc = optToENat acc *
        addSubgroupIndex (SubPP.toAddSubgroup Unit H) (SubPP.toAddSubgroup Unit K)
      rw [addSubgroupIndex_unit, mul_one]
    | cons b rest ih =>
      simp only [List.foldl_cons]
      have hb_ne : optToENat (b.idx H K) ≠ 0 := by
        rw [← addSubgroupIndex_primeBlockModel b (hbs b (List.mem_cons_self ..)) H K]
        exact addSubgroupIndex_ne_zero _ _
      have hacc' : optToENat (optMul acc (b.idx H K)) ≠ 0 := by
        rw [optToENat_optMul hacc hb_ne]; exact mul_ne_zero hacc hb_ne
      rw [ih (optMul acc (b.idx H K)) hacc' (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')),
        optToENat_optMul hacc hb_ne]
      change optToENat acc * optToENat (b.idx H K) * _ =
        optToENat acc * addSubgroupIndex
          (SubPP.toAddSubgroup (b.Model (hbs b (List.mem_cons_self ..)) ×
            blockListModel rest (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))) H)
          (SubPP.toAddSubgroup (b.Model (hbs b (List.mem_cons_self ..)) ×
            blockListModel rest (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))) K)
      rw [addSubgroupIndex_prod, addSubgroupIndex_primeBlockModel, mul_assoc]
  have hrat : addSubgroupIndex (SubPP.toAddSubgroup (ratFactorModel prof.hasRat) H)
      (SubPP.toAddSubgroup (ratFactorModel prof.hasRat) K) =
      optToENat (if prof.hasRat then idxRat H K else some 1) := by
    cases prof.hasRat
    · simp only [ratFactorModel, Bool.false_eq_true, ↓reduceIte, optToENat, Nat.cast_one]
      exact addSubgroupIndex_unit H K
    · simp only [ratFactorModel, ↓reduceIte]
      exact addSubgroupIndex_rat H K
  have hrat_ne : optToENat (if prof.hasRat then idxRat H K else some 1) ≠ 0 := by
    rw [← hrat]; exact addSubgroupIndex_ne_zero _ _
  change addSubgroupIndex
    (SubPP.toAddSubgroup (ratFactorModel prof.hasRat × blockListModel prof.blocks hp) H)
    (SubPP.toAddSubgroup (ratFactorModel prof.hasRat × blockListModel prof.blocks hp) K) = _
  rw [addSubgroupIndex_prod, hrat]
  exact (hfold _ hrat_ne prof.blocks hp).symm

theorem Profile.evalAGF_iff (prof : Profile) (hp : ∀ b ∈ prof.blocks, b.p.Prime) (φ : AGF) :
    prof.evalAGF φ = true ↔ φ.eval (A := prof.Model hp) (fun _ => 0) := by
  induction φ with
  | tt => simp [Profile.evalAGF, AGF.eval]
  | ff => simp [Profile.evalAGF, AGF.eval]
  | div d L =>
    simp only [Profile.evalAGF, AGF.eval, true_iff]
    refine ⟨0, ?_⟩
    rw [smul_zero]
    have hzero : ∀ (L : ZLin), ZLin.eval (A := prof.Model hp) (fun _ => 0) L = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons a rest ih => simp [ZLin.eval, ih]
    exact (hzero L).symm
  | indexGe H K m =>
    simp only [Profile.evalAGF, AGF.eval, addSubgroupIndex_profileModel prof hp H K]
    cases prof.idx H K with
    | none => simp [optToENat]
    | some v => simp [optToENat]
  | idxSumPos H terms B =>
    simp only [Profile.evalAGF, AGF.eval]
    have hidx : ∀ t : ℤ × SubPP,
        addSubgroupIndex (SubPP.toAddSubgroup (prof.Model hp) H)
          (SubPP.toAddSubgroup (prof.Model hp) t.2) = optToENat (prof.idx H t.2) :=
      fun t => addSubgroupIndex_profileModel prof hp H t.2
    have hall_iff :
        ((terms.map fun t => prof.idx H t.2).all fun v =>
          match v with | none => false | some n => decide (n ≤ B)) = true ↔
        ∀ t ∈ terms, addSubgroupIndex (SubPP.toAddSubgroup (prof.Model hp) H)
          (SubPP.toAddSubgroup (prof.Model hp) t.2) ≤ B := by
      simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, hidx]
      constructor
      · intro h t ht
        have ht' := h t ht
        cases hval : prof.idx H t.2 with
        | none => rw [hval] at ht'; cases ht'
        | some n =>
          rw [hval] at ht'
          simp only [decide_eq_true_eq] at ht'
          simp [optToENat, ht']
      · intro h t ht
        have ht' := h t ht
        cases hval : prof.idx H t.2 with
        | none =>
          rw [hval] at ht'
          simp only [optToENat, top_le_iff] at ht'
          exact absurd ht' (ENat.natCast_ne_top B)
        | some n =>
          rw [hval] at ht'
          simp only [optToENat, Nat.cast_le] at ht'
          simp [ht']
    by_cases hall : ((terms.map fun t => prof.idx H t.2).all fun v =>
        match v with | none => false | some n => decide (n ≤ B)) = true
    · rw [if_pos hall]
      have hallP := hall_iff.1 hall
      simp only [decide_eq_true_eq, hallP, true_and]
      have hnats_eq : ((terms.map fun t => prof.idx H t.2).map fun v => v.getD 1) =
          terms.map fun t => (addSubgroupIndex (SubPP.toAddSubgroup (prof.Model hp) H)
            (SubPP.toAddSubgroup (prof.Model hp) t.2)).toNat := by
        rw [List.map_map]
        refine List.map_congr_left fun t ht => ?_
        have ht_le := hallP t ht
        rw [hidx t] at ht_le ⊢
        cases hval : prof.idx H t.2 with
        | none =>
          rw [hval] at ht_le
          exact absurd (top_le_iff.1 ht_le) (ENat.natCast_ne_top B)
        | some n => simp only [Function.comp_apply, hval, Option.getD_some, optToENat, ENat.toNat_coe]
      rw [hnats_eq]
      set P := (terms.map fun t => (addSubgroupIndex (SubPP.toAddSubgroup (prof.Model hp) H)
        (SubPP.toAddSubgroup (prof.Model hp) t.2)).toNat).prod
      have hfold_sum : ∀ (L : List (ℤ × SubPP)) (acc : ℤ),
          (L.zip (L.map fun t => (addSubgroupIndex (SubPP.toAddSubgroup (prof.Model hp) H)
            (SubPP.toAddSubgroup (prof.Model hp) t.2)).toNat)).foldl
              (fun a tn => a + tn.1.1 * ((P / tn.2 : ℕ) : ℤ)) acc =
          acc + (L.map fun t => t.1 * ((P / (addSubgroupIndex (SubPP.toAddSubgroup (prof.Model hp) H)
            (SubPP.toAddSubgroup (prof.Model hp) t.2)).toNat : ℕ) : ℤ)).sum := by
        intro L
        induction L with
        | nil => intro acc; simp
        | cons t rest ih =>
          intro acc
          simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, List.sum_cons, ih]
          ring
      rw [hfold_sum terms 0, zero_add]
      exact ⟨fun h => ⟨hallP, h⟩, fun ⟨_, h⟩ => h⟩
    · rw [if_neg hall]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro h
      exact absurd (hall_iff.2 h) hall
  | not φ ih =>
    simp only [Profile.evalAGF, AGF.eval, Bool.not_eq_true', ← ih, Bool.eq_false_iff]
  | and φ ψ ih₁ ih₂ =>
    simp [Profile.evalAGF, AGF.eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp [Profile.evalAGF, AGF.eval, ih₁, ih₂]

/-! ### Computable parameter extraction and finite profile enumeration -/

/-- Extract `(L, m_max)` from a `SubPP` (both `≥ 1`):
    - `L` is the lcm of all nonzero divisors `d`
    - `m_max` is the lcm of all `|a|` for torsion constraints `(0, a)` with `a ≠ 0`. -/
def subPPParams (H : SubPP) : ℕ × ℕ :=
  H.foldl (fun (acc : ℕ × ℕ) c =>
    if c.1 == (0 : ℕ) then
      if c.2 == (0 : ℤ) then acc else (acc.1, Nat.lcm acc.2 c.2.natAbs)
    else (Nat.lcm acc.1 c.1, acc.2)) (1, 1)

/-- Extract `(M, L, m_max)` from an `AGF` (all `≥ 1`). -/
def agfParams : AGF → ℕ × ℕ × ℕ
  | .tt | .ff | .div _ _ => (1, 1, 1)
  | .indexGe H K m =>
    let pH := subPPParams H
    let pK := subPPParams K
    (max 1 m, Nat.lcm pH.1 pK.1, Nat.lcm pH.2 pK.2)
  | .idxSumPos H terms B =>
    let pH := subPPParams H
    let pT := terms.foldl (fun (acc : ℕ × ℕ) t =>
      let pt := subPPParams t.2
      (Nat.lcm acc.1 pt.1, Nat.lcm acc.2 pt.2)) pH
    (max 1 B, pT.1, pT.2)
  | .not φ => agfParams φ
  | .and φ ψ | .or φ ψ =>
    let p₁ := agfParams φ
    let p₂ := agfParams ψ
    (max p₁.1 p₂.1, Nat.lcm p₁.2.1 p₂.2.1, Nat.lcm p₁.2.2 p₂.2.2)

/-- All assignments of values in `0..cap` to each element of `ks`. -/
def allAssignments (cap : ℕ) : List ℕ → List (List (ℕ × ℕ))
  | [] => [ [] ]
  | k :: rest =>
    let tails := allAssignments cap rest
    (List.range (cap + 1)).flatMap fun c => tails.map fun tl => (k, c) :: tl

/-- Cartesian product of a list of lists. -/
def listCartesian {α : Type} : List (List α) → List (List α)
  | [] => [ [] ]
  | xs :: rest =>
    let tails := listCartesian rest
    xs.flatMap fun x => tails.map fun tl => x :: tl

/-- Enumerate all Subcase A (bounded exponent dividing `N₁`) profiles for `(M, L, m_max)`. -/
def subcaseAProfiles (M L m_max : ℕ) : List Profile :=
  let N₁ := M.factorial * (m_max * L)
  let cap := Nat.log2 M + 1
  let ps := primeFactorsList N₁
  let perPrime : List (List PrimeBlock) := ps.map fun p =>
    let E := vp p N₁
    let ks := (List.range E).map (· + 1)
    (allAssignments cap ks).map fun u => { p := p, u := u, d := 0, t := 0 }
  (listCartesian perPrime).map fun bs => { hasRat := false, blocks := bs }

/-- Enumerate all Subcase B (unbounded exponent, with `ℚ`, `ℤ_{(p)}`, `ℤ(p^∞)`) profiles. -/
def subcaseBProfiles (M L m_max : ℕ) : List Profile :=
  let N₀ := m_max * L
  let cap := Nat.log2 M + 1
  let ps := primeFactorsList N₀
  let perPrime : List (List PrimeBlock) := ps.map fun p =>
    let e := vp p N₀
    let ks := (List.range (e - 1)).map (· + 1)
    (allAssignments cap ks).flatMap fun u =>
      (List.range (cap + 1)).flatMap fun d =>
        (List.range (cap + 1)).map fun t => { p := p, u := u, d := d, t := t }
  (listCartesian perPrime).map fun bs => { hasRat := true, blocks := bs }

/-- All finite Szmielew test profiles for a closed `AGF` formula. -/
def allProfiles (φ : AGF) : List Profile :=
  let p := agfParams φ
  subcaseAProfiles p.1 p.2.1 p.2.2 ++ subcaseBProfiles p.1 p.2.1 p.2.2

/-- Computable decision procedure on closed `AGF` formulas. -/
def decideAGF (φ : AGF) : Bool :=
  (allProfiles φ).all fun prof => prof.evalAGF φ

theorem mem_allAssignments_iff {cap : ℕ} {ks : List ℕ} {u : List (ℕ × ℕ)} :
    u ∈ allAssignments cap ks ↔
      u.map Prod.fst = ks ∧ ∀ p ∈ u, p.2 ≤ cap := by
  induction ks generalizing u with
  | nil =>
    simp only [allAssignments, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hmap, _⟩
      cases u with
      | nil => rfl
      | cons _ _ => simp at hmap
  | cons k rest ih =>
    simp only [allAssignments, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨c, hc, tl, htl, rfl⟩
      obtain ⟨hmap, hle⟩ := ih.1 htl
      refine ⟨by simp [hmap], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp'
      · omega
      · exact hle p hp'
    · rintro ⟨hmap, hle⟩
      cases u with
      | nil => simp at hmap
      | cons kc tl =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        refine ⟨kc.2, ?_, tl, ih.2 ⟨hmap.2, fun p hp => hle p (List.mem_cons_of_mem _ hp)⟩, ?_⟩
        · have := hle kc (List.mem_cons_self ..); omega
        · rw [← hmap.1]

theorem mem_listCartesian_iff {α : Type} {xss : List (List α)} {ys : List α} :
    ys ∈ listCartesian xss ↔ List.Forall₂ (· ∈ ·) ys xss := by
  induction xss generalizing ys with
  | nil =>
    simp only [listCartesian, List.mem_singleton, List.forall₂_nil_right_iff]
  | cons xs rest ih =>
    simp only [listCartesian, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      exact List.Forall₂.cons hx (ih.1 htl)
    · intro h
      cases h with
      | cons hx htl =>
        exact ⟨_, hx, _, ih.2 htl, rfl⟩

theorem subPPParams_pos (H : SubPP) : 0 < (subPPParams H).1 ∧ 0 < (subPPParams H).2 := by
  unfold subPPParams
  have haux : ∀ (acc : ℕ × ℕ) (L : SubPP), 0 < acc.1 → 0 < acc.2 →
      let r := L.foldl (fun (a : ℕ × ℕ) c =>
        if c.1 == (0 : ℕ) then
          if c.2 == (0 : ℤ) then a else (a.1, Nat.lcm a.2 c.2.natAbs)
        else (Nat.lcm a.1 c.1, a.2)) acc
      0 < r.1 ∧ 0 < r.2 := by
    intro acc L h1 h2
    induction L generalizing acc with
    | nil => exact ⟨h1, h2⟩
    | cons c rest ih =>
      simp only [List.foldl_cons]
      by_cases hc1 : c.1 = 0
      · simp only [hc1, beq_self_eq_true, ↓reduceIte]
        by_cases hc2 : c.2 = 0
        · simp only [hc2, beq_self_eq_true, ↓reduceIte]; exact ih acc h1 h2
        · have hc2b : (c.2 == (0 : ℤ)) = false := beq_false_of_ne hc2
          simp only [hc2b, Bool.false_eq_true, ↓reduceIte]
          exact ih _ h1 (Nat.pos_of_ne_zero (Nat.lcm_ne_zero h2.ne' (Int.natAbs_ne_zero.2 hc2)))
      · have hc1b : (c.1 == (0 : ℕ)) = false := beq_false_of_ne hc1
        simp only [hc1b, Bool.false_eq_true, ↓reduceIte]
        exact ih _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1.ne' hc1)) h2
  exact haux (1, 1) H Nat.one_pos Nat.one_pos

theorem subPPParams_dvd (H : SubPP) :
    (∀ c ∈ H, c.1 ≠ 0 → c.1 ∣ (subPPParams H).1) ∧
    (∀ c ∈ H, c.1 = 0 → c.2 ≠ 0 → c.2.natAbs ∣ (subPPParams H).2) := by
  unfold subPPParams
  have haux : ∀ (acc : ℕ × ℕ) (L : SubPP),
      let r := L.foldl (fun (a : ℕ × ℕ) c =>
        if c.1 == (0 : ℕ) then
          if c.2 == (0 : ℤ) then a else (a.1, Nat.lcm a.2 c.2.natAbs)
        else (Nat.lcm a.1 c.1, a.2)) acc
      acc.1 ∣ r.1 ∧ acc.2 ∣ r.2 ∧
      (∀ c ∈ L, c.1 ≠ 0 → c.1 ∣ r.1) ∧
      (∀ c ∈ L, c.1 = 0 → c.2 ≠ 0 → c.2.natAbs ∣ r.2) := by
    intro acc L
    induction L generalizing acc with
    | nil => simp
    | cons c rest ih =>
      simp only [List.foldl_cons]
      by_cases hc1 : c.1 = 0
      · simp only [hc1, beq_self_eq_true, ↓reduceIte]
        by_cases hc2 : c.2 = 0
        · simp only [hc2, beq_self_eq_true, ↓reduceIte]
          obtain ⟨h1, h2, h3, h4⟩ := ih acc
          refine ⟨h1, h2, fun c' hc' hc1' => ?_, fun c' hc' hc1' hc2' => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact absurd hc1 hc1'
            · exact h3 c' hc' hc1'
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact absurd hc2 hc2'
            · exact h4 c' hc' hc1' hc2'
        · have hc2b : (c.2 == (0 : ℤ)) = false := beq_false_of_ne hc2
          simp only [hc2b, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h1, h2, h3, h4⟩ := ih (acc.1, Nat.lcm acc.2 c.2.natAbs)
          refine ⟨h1, (Nat.dvd_lcm_left _ _).trans h2, fun c' hc' hc1' => ?_, fun c' hc' hc1' hc2' => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact absurd hc1 hc1'
            · exact h3 c' hc' hc1'
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact (Nat.dvd_lcm_right _ _).trans h2
            · exact h4 c' hc' hc1' hc2'
      · have hc1b : (c.1 == (0 : ℕ)) = false := beq_false_of_ne hc1
        simp only [hc1b, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih (Nat.lcm acc.1 c.1, acc.2)
        refine ⟨(Nat.dvd_lcm_left _ _).trans h1, h2, fun c' hc' hc1' => ?_, fun c' hc' hc1' hc2' => ?_⟩
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · exact (Nat.dvd_lcm_right _ _).trans h1
          · exact h3 c' hc' hc1'
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · exact absurd hc1' hc1
          · exact h4 c' hc' hc1' hc2'
  obtain ⟨_, _, h3, h4⟩ := haux (1, 1) H
  exact ⟨h3, h4⟩

theorem agfParams_pos (φ : AGF) :
    0 < (agfParams φ).1 ∧ 0 < (agfParams φ).2.1 ∧ 0 < (agfParams φ).2.2 := by
  induction φ with
  | tt | ff | div _ _ => simp [agfParams]
  | indexGe H K m =>
    have hH := subPPParams_pos H
    have hK := subPPParams_pos K
    refine ⟨by simp [agfParams], ?_, ?_⟩
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hH.1.ne' hK.1.ne')
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hH.2.ne' hK.2.ne')
  | idxSumPos H terms B =>
    have hH := subPPParams_pos H
    have haux : ∀ (acc : ℕ × ℕ) (L : List (ℤ × SubPP)), 0 < acc.1 → 0 < acc.2 →
        let r := L.foldl (fun (a : ℕ × ℕ) t =>
          let pt := subPPParams t.2
          (Nat.lcm a.1 pt.1, Nat.lcm a.2 pt.2)) acc
        0 < r.1 ∧ 0 < r.2 := by
      intro acc L h1 h2
      induction L generalizing acc with
      | nil => exact ⟨h1, h2⟩
      | cons t rest ih =>
        have ht := subPPParams_pos t.2
        exact ih _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1.ne' ht.1.ne'))
          (Nat.pos_of_ne_zero (Nat.lcm_ne_zero h2.ne' ht.2.ne'))
    have hres := haux (subPPParams H) terms hH.1 hH.2
    exact ⟨by simp [agfParams], hres.1, hres.2⟩
  | not φ ih => exact ih
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
    refine ⟨by simp [agfParams, ih₁.1], ?_, ?_⟩
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ih₁.2.1.ne' ih₂.2.1.ne')
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ih₁.2.2.ne' ih₂.2.2.ne')

theorem allProfiles_prime {φ : AGF} {prof : Profile} (hprof : prof ∈ allProfiles φ) :
    ∀ b ∈ prof.blocks, b.p.Prime := by
  have hp := agfParams_pos φ
  set M := (agfParams φ).1
  set L := (agfParams φ).2.1
  set m_max := (agfParams φ).2.2
  have hN₀_pos : 0 < m_max * L := Nat.mul_pos hp.2.2 hp.2.1
  have hN₁_pos : 0 < M.factorial * (m_max * L) := Nat.mul_pos (Nat.factorial_pos M) hN₀_pos
  rcases List.mem_append.1 hprof with hA | hB
  · obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 hA
    have hfa := mem_listCartesian_iff.1 hbs
    intro b hb
    obtain ⟨p, hp_mem, hb_in⟩ := by
      have : ∀ {L₁ : List PrimeBlock} {L₂ : List ℕ},
          List.Forall₂ (· ∈ ·) L₁ (L₂.map fun p =>
            (allAssignments (Nat.log2 M + 1) ((List.range (vp p (M.factorial * (m_max * L)))).map (· + 1))).map
              fun u => ({ p := p, u := u, d := 0, t := 0 } : PrimeBlock)) →
          ∀ b ∈ L₁, ∃ p ∈ L₂, b.p = p := by
        intro L₁ L₂ h
        induction L₁ generalizing L₂ with
        | nil => intro b hb; cases hb
        | cons x xs ih =>
          cases L₂ with
          | nil => cases h
          | cons p ps =>
            cases h with
            | cons hx hxs =>
              intro b hb
              rcases List.mem_cons.1 hb with rfl | hb'
              · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
                exact ⟨p, List.mem_cons_self .., rfl⟩
              · obtain ⟨q, hq, hbq⟩ := ih hxs b hb'
                exact ⟨q, List.mem_cons_of_mem _ hq, hbq⟩
      exact this hfa b hb
    rw [hb_in]
    exact ((mem_primeFactorsList_iff hN₁_pos p).1 hp_mem).1
  · obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 hB
    have hfa := mem_listCartesian_iff.1 hbs
    intro b hb
    obtain ⟨p, hp_mem, hb_in⟩ := by
      have : ∀ {L₁ : List PrimeBlock} {L₂ : List ℕ},
          List.Forall₂ (· ∈ ·) L₁ (L₂.map fun p =>
            (allAssignments (Nat.log2 M + 1) ((List.range (vp p (m_max * L) - 1)).map (· + 1))).flatMap fun u =>
              (List.range (Nat.log2 M + 1 + 1)).flatMap fun d =>
                (List.range (Nat.log2 M + 1 + 1)).map fun t => ({ p := p, u := u, d := d, t := t } : PrimeBlock)) →
          ∀ b ∈ L₁, ∃ p ∈ L₂, b.p = p := by
        intro L₁ L₂ h
        induction L₁ generalizing L₂ with
        | nil => intro b hb; cases hb
        | cons x xs ih =>
          cases L₂ with
          | nil => cases h
          | cons p ps =>
            cases h with
            | cons hx hxs =>
              intro b hb
              rcases List.mem_cons.1 hb with rfl | hb'
              · obtain ⟨u, _, hx1⟩ := List.mem_flatMap.1 hx
                obtain ⟨d, _, hx2⟩ := List.mem_flatMap.1 hx1
                obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx2
                exact ⟨p, List.mem_cons_self .., rfl⟩
              · obtain ⟨q, hq, hbq⟩ := ih hxs b hb'
                exact ⟨q, List.mem_cons_of_mem _ hq, hbq⟩
      exact this hfa b hb
    rw [hb_in]
    exact ((mem_primeFactorsList_iff hN₀_pos p).1 hp_mem).1

/-- If `decideAGF φ = false`, there is a concrete abelian group where `φ` fails. -/
theorem decideAGF_false_counterexample {φ : AGF} (hf : decideAGF φ = false) :
    ∃ (A : Type) (_ : AddCommGroup A), ¬ φ.eval (A := A) (fun _ => 0) := by
  unfold decideAGF at hf
  obtain ⟨prof, hprof, hfalse⟩ := List.all_eq_false.1 hf
  have hp := allProfiles_prime hprof
  refine ⟨prof.Model hp, inferInstance, ?_⟩
  rw [← Profile.evalAGF_iff prof hp φ]
  exact hfalse

/-! ### Completeness of `decideAGF` for arbitrary abelian groups -/

/-- A `SubPP` is bounded by `(L, m_max)` if every nonzero divisor divides `L` and every nonzero
    torsion coefficient's `natAbs` divides `m_max`. -/
def subPPBoundedBy (L m_max : ℕ) (H : SubPP) : Prop :=
  (∀ c ∈ H, c.1 ≠ 0 → c.1 ∣ L) ∧ (∀ c ∈ H, c.1 = 0 → c.2 ≠ 0 → c.2.natAbs ∣ m_max)

/-- An `AGF` is bounded by `(M, L, m_max)` if all index thresholds are `≤ M` and all `SubPP`s are
    bounded by `(L, m_max)`. -/
def agfBoundedBy (M L m_max : ℕ) : AGF → Prop
  | .tt | .ff | .div _ _ => True
  | .indexGe H K m => m ≤ M ∧ subPPBoundedBy L m_max H ∧ subPPBoundedBy L m_max K
  | .idxSumPos H terms B =>
    B ≤ M ∧ subPPBoundedBy L m_max H ∧ ∀ t ∈ terms, subPPBoundedBy L m_max t.2
  | .not φ => agfBoundedBy M L m_max φ
  | .and φ ψ | .or φ ψ => agfBoundedBy M L m_max φ ∧ agfBoundedBy M L m_max ψ

theorem subPPBoundedBy_mono {L₁ L₂ m₁ m₂ : ℕ} (hL : L₁ ∣ L₂) (hm : m₁ ∣ m₂) {H : SubPP}
    (h : subPPBoundedBy L₁ m₁ H) : subPPBoundedBy L₂ m₂ H :=
  ⟨fun c hc hc1 => (h.1 c hc hc1).trans hL, fun c hc hc1 hc2 => (h.2 c hc hc1 hc2).trans hm⟩

theorem agfBoundedBy_mono {M₁ M₂ L₁ L₂ m₁ m₂ : ℕ} (hM : M₁ ≤ M₂) (hL : L₁ ∣ L₂) (hm : m₁ ∣ m₂)
    {φ : AGF} (h : agfBoundedBy M₁ L₁ m₁ φ) : agfBoundedBy M₂ L₂ m₂ φ := by
  induction φ with
  | tt | ff | div _ _ => trivial
  | indexGe H K m =>
    exact ⟨h.1.trans hM, subPPBoundedBy_mono hL hm h.2.1, subPPBoundedBy_mono hL hm h.2.2⟩
  | idxSumPos H terms B =>
    exact ⟨h.1.trans hM, subPPBoundedBy_mono hL hm h.2.1,
      fun t ht => subPPBoundedBy_mono hL hm (h.2.2 t ht)⟩
  | not φ ih => exact ih h
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem agfBoundedBy_agfParams (φ : AGF) :
    agfBoundedBy (agfParams φ).1 (agfParams φ).2.1 (agfParams φ).2.2 φ := by
  induction φ with
  | tt | ff | div _ _ => trivial
  | indexGe H K m =>
    refine ⟨le_max_right 1 m,
      subPPBoundedBy_mono (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _) (subPPParams_dvd H),
      subPPBoundedBy_mono (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _) (subPPParams_dvd K)⟩
  | idxSumPos H terms B =>
    have haux : ∀ (acc : ℕ × ℕ) (L : List (ℤ × SubPP)),
        let r := L.foldl (fun (a : ℕ × ℕ) t =>
          let pt := subPPParams t.2
          (Nat.lcm a.1 pt.1, Nat.lcm a.2 pt.2)) acc
        acc.1 ∣ r.1 ∧ acc.2 ∣ r.2 ∧
        ∀ t ∈ L, subPPBoundedBy r.1 r.2 t.2 := by
      intro acc L
      induction L generalizing acc with
      | nil => simp
      | cons t rest ih =>
        simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := ih (Nat.lcm acc.1 (subPPParams t.2).1, Nat.lcm acc.2 (subPPParams t.2).2)
        refine ⟨(Nat.dvd_lcm_left _ _).trans h1, (Nat.dvd_lcm_left _ _).trans h2, fun t' ht' => ?_⟩
        rcases List.mem_cons.1 ht' with rfl | ht'
        · exact subPPBoundedBy_mono ((Nat.dvd_lcm_right _ _).trans h1)
            ((Nat.dvd_lcm_right _ _).trans h2) (subPPParams_dvd t'.2)
        · exact h3 t' ht'
    obtain ⟨h1, h2, h3⟩ := haux (subPPParams H) terms
    exact ⟨le_max_right 1 B, subPPBoundedBy_mono h1 h2 (subPPParams_dvd H), h3⟩
  | not φ ih => exact ih
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
    exact ⟨agfBoundedBy_mono (le_max_left _ _) (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _) ih₁,
      agfBoundedBy_mono (le_max_right _ _) (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _) ih₂⟩

/-- If two abelian groups agree on `min [H : H ∩ K] (M + 1)` for all `(L, m_max)`-bounded `H, K`,
    they agree on every `(M, L, m_max)`-bounded closed `AGF`. -/
theorem agf_eval_congr_capped {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {M L m_max : ℕ} (φ : AGF) (hφ : agfBoundedBy M L m_max φ)
    (hcap : ∀ H K : SubPP, subPPBoundedBy L m_max H → subPPBoundedBy L m_max K →
      min (addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K)) ((M + 1 : ℕ) : ℕ∞) =
      min (addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B K)) ((M + 1 : ℕ) : ℕ∞)) :
    φ.eval (A := A) (fun _ => 0) ↔ φ.eval (A := B) (fun _ => 0) := by
  have hle_iff : ∀ {x y : ℕ∞} {k : ℕ}, k ≤ M →
      min x ((M + 1 : ℕ) : ℕ∞) = min y ((M + 1 : ℕ) : ℕ∞) → (x ≤ k ↔ y ≤ k) := by
    intro x y k hk hmin
    have hklt : (k : ℕ∞) < ((M + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le hk
    constructor
    · intro hx
      have h1 : min x ((M + 1 : ℕ) : ℕ∞) = x := min_eq_left (hx.trans hklt.le)
      rw [h1] at hmin
      have h2 : min y ((M + 1 : ℕ) : ℕ∞) < ((M + 1 : ℕ) : ℕ∞) := hmin ▸ hx.trans_lt hklt
      have h3 : y < ((M + 1 : ℕ) : ℕ∞) := by
        by_contra hge
        rw [min_eq_right (not_lt.1 hge)] at h2
        exact lt_irrefl _ h2
      rw [min_eq_left h3.le] at hmin
      exact hmin ▸ hx
    · intro hy
      have h1 : min y ((M + 1 : ℕ) : ℕ∞) = y := min_eq_left (hy.trans hklt.le)
      rw [h1] at hmin
      have h2 : min x ((M + 1 : ℕ) : ℕ∞) < ((M + 1 : ℕ) : ℕ∞) := hmin.symm ▸ hy.trans_lt hklt
      have h3 : x < ((M + 1 : ℕ) : ℕ∞) := by
        by_contra hge
        rw [min_eq_right (not_lt.1 hge)] at h2
        exact lt_irrefl _ h2
      rw [min_eq_left h3.le] at hmin
      exact hmin.symm ▸ hy
  have hge_iff : ∀ {x y : ℕ∞} {k : ℕ}, k ≤ M →
      min x ((M + 1 : ℕ) : ℕ∞) = min y ((M + 1 : ℕ) : ℕ∞) → ((k : ℕ∞) ≤ x ↔ (k : ℕ∞) ≤ y) := by
    intro x y k hk hmin
    have hk_le : (k : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by exact_mod_cast hk.trans (Nat.le_succ M)
    have h1 : (k : ℕ∞) ≤ min x ((M + 1 : ℕ) : ℕ∞) ↔ (k : ℕ∞) ≤ x :=
      ⟨fun h => (le_min_iff.1 h).1, fun h => le_min h hk_le⟩
    have h2 : (k : ℕ∞) ≤ min y ((M + 1 : ℕ) : ℕ∞) ↔ (k : ℕ∞) ≤ y :=
      ⟨fun h => (le_min_iff.1 h).1, fun h => le_min h hk_le⟩
    rw [← h1, hmin, h2]
  have heq_of_le : ∀ {x y : ℕ∞} {k : ℕ}, k ≤ M →
      min x ((M + 1 : ℕ) : ℕ∞) = min y ((M + 1 : ℕ) : ℕ∞) → x ≤ k → x = y := by
    intro x y k hk hmin hx
    have hy : y ≤ k := (hle_iff hk hmin).1 hx
    have hklt : (k : ℕ∞) < ((M + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le hk
    rw [min_eq_left (hx.trans hklt.le), min_eq_left (hy.trans hklt.le)] at hmin
    exact hmin
  induction φ with
  | tt => simp [AGF.eval]
  | ff => simp [AGF.eval]
  | div d L =>
    have hzA : ZLin.eval (A := A) (fun _ => 0) L = 0 := by
      clear hφ; induction L with
      | nil => rfl
      | cons a rest ih =>
        change a • (0 : A) + ZLin.eval (fun _ => 0) rest = 0
        rw [smul_zero, zero_add, ih]
    have hzB : ZLin.eval (A := B) (fun _ => 0) L = 0 := by
      clear hφ hzA; induction L with
      | nil => rfl
      | cons a rest ih =>
        change a • (0 : B) + ZLin.eval (fun _ => 0) rest = 0
        rw [smul_zero, zero_add, ih]
    simp only [AGF.eval, hzA, hzB]
    exact ⟨fun _ => ⟨0, smul_zero d⟩, fun _ => ⟨0, smul_zero d⟩⟩
  | indexGe H K m =>
    exact hge_iff hφ.1 (hcap H K hφ.2.1 hφ.2.2)
  | idxSumPos H terms Bnd =>
    simp only [AGF.eval]
    have hall : (∀ t ∈ terms, addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2) ≤ Bnd) ↔
        (∀ t ∈ terms, addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B t.2) ≤ Bnd) :=
      forall₂_congr fun t ht => hle_iff hφ.1 (hcap H t.2 hφ.2.1 (hφ.2.2 t ht))
    have hEq_under : (∀ t ∈ terms, addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2) ≤ Bnd) →
        ∀ t ∈ terms, addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2) =
          addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B t.2) :=
      fun hA t ht => heq_of_le hφ.1 (hcap H t.2 hφ.2.1 (hφ.2.2 t ht)) (hA t ht)
    constructor
    · rintro ⟨hA, hsum⟩
      refine ⟨hall.1 hA, ?_⟩
      have hmap : terms.map (fun t => (addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2)).toNat) =
          terms.map (fun t => (addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B t.2)).toNat) :=
        List.map_congr_left fun t ht => congrArg ENat.toNat (hEq_under hA t ht)
      have hsum_eq : terms.map (fun t => t.1 * (((terms.map fun t => (addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2)).toNat).prod /
            (addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2)).toNat : ℕ) : ℤ)) =
          terms.map (fun t => t.1 * (((terms.map fun t => (addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B t.2)).toNat).prod /
            (addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B t.2)).toNat : ℕ) : ℤ)) :=
        List.map_congr_left fun t ht => by rw [hmap, hEq_under hA t ht]
      rwa [← hsum_eq]
    · rintro ⟨hB, hsum⟩
      have hA := hall.2 hB
      refine ⟨hA, ?_⟩
      have hmap : terms.map (fun t => (addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2)).toNat) =
          terms.map (fun t => (addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B t.2)).toNat) :=
        List.map_congr_left fun t ht => congrArg ENat.toNat (hEq_under hA t ht)
      have hsum_eq : terms.map (fun t => t.1 * (((terms.map fun t => (addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2)).toNat).prod /
            (addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A t.2)).toNat : ℕ) : ℤ)) =
          terms.map (fun t => t.1 * (((terms.map fun t => (addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B t.2)).toNat).prod /
            (addSubgroupIndex (SubPP.toAddSubgroup B H) (SubPP.toAddSubgroup B t.2)).toNat : ℕ) : ℤ)) :=
        List.map_congr_left fun t ht => by rw [hmap, hEq_under hA t ht]
      rwa [hsum_eq]
  | not φ ih => exact not_congr (ih hφ)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ hφ.1) (ih₂ hφ.2)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ hφ.1) (ih₂ hφ.2)

/-- Capped cardinality of a type `α`: `min (ENat.card α) cap`. -/
noncomputable def cappedCard (α : Type*) (cap : ℕ) : ℕ :=
  if ENat.card α < cap then (ENat.card α).toNat else cap

theorem cappedCard_le (α : Type*) (cap : ℕ) : cappedCard α cap ≤ cap := by
  unfold cappedCard
  split_ifs with h
  · have hfin : ENat.card α ≠ ⊤ := ne_top_of_lt h
    have hlt : (ENat.card α).toNat < cap := by
      have := h; rw [← ENat.natCast_toNat hfin] at this; exact_mod_cast this
    omega
  · exact le_rfl

/-- Helper: `c ^ (cappedCard α cap)` capped at `M + 1` equals `(c : ℕ∞) ^ (ENat.card α)` capped at
    `M + 1`, when `M < 2 ^ cap` and `c ≥ 1`. -/
theorem pow_cappedCard_min {M cap c : ℕ} (hcap : M < 2 ^ cap) (hc : 1 ≤ c) (α : Type*) :
    ∀ (e : ℕ∞),
      (c = 1 → e = 1) →
      (2 ≤ c → (∀ n : ℕ, n ≤ ENat.card α → ((c ^ n : ℕ) : ℕ∞) ≤ e) ∧
        (ENat.card α < cap → e = ((c ^ (ENat.card α).toNat : ℕ) : ℕ∞))) →
      min e (M + 1 : ℕ) = min ((c ^ cappedCard α cap : ℕ) : ℕ∞) (M + 1 : ℕ) := by
  intro e h1 h2
  by_cases hc1 : c = 1
  · subst hc1; simp [h1 rfl]
  · have hc2 : 2 ≤ c := by omega
    obtain ⟨hge, heq⟩ := h2 hc2
    unfold cappedCard
    split_ifs with hlt
    · rw [heq hlt]
    · have hle : (cap : ℕ∞) ≤ ENat.card α := not_lt.1 hlt
      have he_ge : ((c ^ cap : ℕ) : ℕ∞) ≤ e := hge cap hle
      have hM_le : M + 1 ≤ c ^ cap :=
        (Nat.succ_le_of_lt hcap).trans (Nat.pow_le_pow_left hc2 cap)
      have hM_e : ((M + 1 : ℕ) : ℕ∞) ≤ e := (Nat.cast_le.2 hM_le).trans he_ge
      rw [min_eq_right hM_e, min_eq_right (Nat.cast_le.2 hM_le)]

/-- `min (x * y) (M + 1) = min (min x (M + 1) * min y (M + 1)) (M + 1)` for nonzero `x, y : ℕ∞`. -/
theorem min_mul_eq_min_min_mul (x y : ℕ∞) (hx : x ≠ 0) (hy : y ≠ 0) (M : ℕ) :
    min (x * y) (M + 1 : ℕ) = min (min x (M + 1 : ℕ) * min y (M + 1 : ℕ)) (M + 1 : ℕ) := by
  have hx1 : (1 : ℕ∞) ≤ x := ENat.one_le_iff_ne_zero.2 hx
  have hy1 : (1 : ℕ∞) ≤ y := ENat.one_le_iff_ne_zero.2 hy
  by_cases hxm : x ≤ (M + 1 : ℕ)
  · by_cases hym : y ≤ (M + 1 : ℕ)
    · rw [min_eq_left hxm, min_eq_left hym]
    · have hygt : (M + 1 : ℕ) ≤ y := le_of_not_ge hym
      rw [min_eq_left hxm, min_eq_right hygt]
      have h1 : ((M + 1 : ℕ) : ℕ∞) ≤ x * y := by
        calc ((M + 1 : ℕ) : ℕ∞) = 1 * ((M + 1 : ℕ) : ℕ∞) := by simp
          _ ≤ x * y := mul_le_mul' hx1 hygt
      have h2 : ((M + 1 : ℕ) : ℕ∞) ≤ x * ((M + 1 : ℕ) : ℕ∞) := by
        calc ((M + 1 : ℕ) : ℕ∞) = 1 * ((M + 1 : ℕ) : ℕ∞) := by simp
          _ ≤ x * ((M + 1 : ℕ) : ℕ∞) := mul_le_mul' hx1 le_rfl
      rw [min_eq_right h1, min_eq_right h2]
  · have hxgt : ((M + 1 : ℕ) : ℕ∞) ≤ x := le_of_not_ge hxm
    rw [min_eq_right hxgt]
    have h1 : ((M + 1 : ℕ) : ℕ∞) ≤ x * y := by
      calc ((M + 1 : ℕ) : ℕ∞) = ((M + 1 : ℕ) : ℕ∞) * 1 := by simp
        _ ≤ x * y := mul_le_mul' hxgt hy1
    have h2 : ((M + 1 : ℕ) : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) * min y ((M + 1 : ℕ) : ℕ∞) := by
      have hmin1 : (1 : ℕ∞) ≤ min y ((M + 1 : ℕ) : ℕ∞) := le_min hy1 (by exact_mod_cast Nat.succ_pos M)
      calc ((M + 1 : ℕ) : ℕ∞) = ((M + 1 : ℕ) : ℕ∞) * 1 := by simp
        _ ≤ ((M + 1 : ℕ) : ℕ∞) * min y ((M + 1 : ℕ) : ℕ∞) := mul_le_mul' le_rfl hmin1
    rw [min_eq_right h1, min_eq_right h2]

/-- Single coordinate of `BoundedGroups.K N ι τ` is isomorphic to `ZMod (τ i)`. -/
noncomputable def zmodTorsEquiv {N m : ℕ} [NeZero N] (hm : m ∣ N) (hm0 : m ≠ 0) :
    BoundedGroups.tors (ZMod N) m ≃+ ZMod m := by
  haveI : NeZero m := ⟨hm0⟩
  have hN0 : N ≠ 0 := NeZero.ne N
  have hq_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hm) (Nat.pos_of_ne_zero hm0)
  have hmul : (N / m) * m = N := Nat.div_mul_cancel hm
  refine
    { toFun := fun x => (x.1.val / (N / m) : ℕ)
      invFun := fun y => ⟨((N / m) * y.val : ℕ), by
        change m • (((N / m) * y.val : ℕ) : ZMod N) = 0
        rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, mul_comm m (N / m), hmul,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
      left_inv := fun x => by
        ext
        have hdvd : N / m ∣ x.1.val := by
          have h1 : N ∣ m * x.1.val := by
            have hx0 : ((m * x.1.val : ℕ) : ZMod N) = 0 := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact x.2
            exact (ZMod.natCast_eq_zero_iff _ _).1 hx0
          have h1' : m * (N / m) ∣ m * x.1.val := by rw [mul_comm, hmul]; exact h1
          exact (mul_dvd_mul_iff_left hm0).1 h1'
        have hlt : x.1.val / (N / m) < m := by
          have hlt_N : x.1.val < (N / m) * m := by rw [hmul]; exact ZMod.val_lt x.1
          exact Nat.div_lt_of_lt_mul hlt_N
        change ((N / m * ((x.1.val / (N / m) : ℕ) : ZMod m).val : ℕ) : ZMod N) = x.1
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
      right_inv := fun y => by
        have hlt : (N / m) * y.val < N := by
          have := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hq_pos
          rwa [hmul] at this
        change ((((N / m * y.val : ℕ) : ZMod N).val / (N / m) : ℕ) : ZMod m) = y
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ hq_pos,
          ZMod.natCast_zmod_val]
      map_add' := fun a b => by
        have ha_dvd : N / m ∣ a.1.val := by
          have h1 : N ∣ m * a.1.val := (ZMod.natCast_eq_zero_iff _ _).1 (by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact a.2)
          have h1' : m * (N / m) ∣ m * a.1.val := by rw [mul_comm, hmul]; exact h1
          exact (mul_dvd_mul_iff_left hm0).1 h1'
        have hb_dvd : N / m ∣ b.1.val := by
          have h1 : N ∣ m * b.1.val := (ZMod.natCast_eq_zero_iff _ _).1 (by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact b.2)
          have h1' : m * (N / m) ∣ m * b.1.val := by rw [mul_comm, hmul]; exact h1
          exact (mul_dvd_mul_iff_left hm0).1 h1'
        obtain ⟨qa, hqa⟩ := ha_dvd
        obtain ⟨qb, hqb⟩ := hb_dvd
        have hadd_val : (a.1 + b.1).val = (N / m) * ((qa + qb) % m) := by
          rw [ZMod.val_add, hqa, hqb, ← mul_add]
          calc ((N / m) * (qa + qb)) % N
              = ((N / m) * (qa + qb)) % ((N / m) * m) := by rw [hmul]
            _ = (N / m) * ((qa + qb) % m) := Nat.mul_mod_mul_left (N / m) (qa + qb) m
        change (((a.1 + b.1).val / (N / m) : ℕ) : ZMod m) =
          ((a.1.val / (N / m) : ℕ) : ZMod m) + ((b.1.val / (N / m) : ℕ) : ZMod m)
        rw [hadd_val, hqa, hqb, Nat.mul_div_cancel_left _ hq_pos,
          Nat.mul_div_cancel_left _ hq_pos, Nat.mul_div_cancel_left _ hq_pos,
          ← Nat.cast_add, ZMod.natCast_mod] }

/-- `BoundedGroups.K N ι τ` is isomorphic to `Π₀ i : ι, ZMod (τ i)` when every `τ i ∣ N` and `τ i ≠ 0`. -/
noncomputable def KEquivDFinsupp (N : ℕ) [NeZero N] (ι : Type) (τ : ι → ℕ)
    (hτ : ∀ i, τ i ∣ N ∧ τ i ≠ 0) :
    K N ι τ ≃+ Π₀ i : ι, ZMod (τ i) := by
  classical
  let e : ∀ i, BoundedGroups.tors (ZMod N) (τ i) ≃+ ZMod (τ i) :=
    fun i => zmodTorsEquiv (hτ i).1 (hτ i).2
  refine
    { toFun := fun f =>
        DFinsupp.mk f.1.support (fun i => e i ⟨f.1 i, by
          change τ i • f.1 i = 0; have h := f.2 i; rwa [nsmul_eq_mul]⟩)
      invFun := fun g =>
        ⟨Finsupp.onFinset g.support (fun i => ((e i).symm (g i)).1) (fun i hi => by
          rw [DFinsupp.mem_support_iff]
          intro h0
          apply hi
          have : (e i).symm (g i) = 0 := by rw [h0, map_zero]
          exact congrArg Subtype.val this),
        fun i => by
          change (τ i : ZMod N) * ((e i).symm (g i)).1 = 0
          rw [← nsmul_eq_mul]; exact ((e i).symm (g i)).2⟩
      left_inv := fun f => by
        ext i
        simp only [Finsupp.onFinset_apply, DFinsupp.mk_apply]
        by_cases hi : i ∈ f.1.support
        · rw [dif_pos hi, AddEquiv.symm_apply_apply]
        · rw [dif_neg hi, map_zero]
          exact (Finsupp.notMem_support_iff.1 hi).symm
      right_inv := fun g => by
        ext i
        simp only [DFinsupp.mk_apply]
        by_cases hi : g i = 0
        · have hni : i ∉ (Finsupp.onFinset g.support (fun i => ((e i).symm (g i)).1) (fun i hi' => by
              rw [DFinsupp.mem_support_iff]
              intro h0; apply hi'
              have : (e i).symm (g i) = 0 := by rw [h0, map_zero]
              exact congrArg Subtype.val this)).support := by
            rw [Finsupp.mem_support_iff, not_not, Finsupp.onFinset_apply]
            have : (e i).symm (g i) = 0 := by rw [hi, map_zero]
            exact congrArg Subtype.val this
          rw [dif_neg hni, hi]
        · have hmem : i ∈ (Finsupp.onFinset g.support (fun i => ((e i).symm (g i)).1) (fun i hi' => by
              rw [DFinsupp.mem_support_iff]
              intro h0; apply hi'
              have : (e i).symm (g i) = 0 := by rw [h0, map_zero]
              exact congrArg Subtype.val this)).support := by
            rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply]
            intro h0; apply hi
            have : (e i).symm (g i) = 0 := Subtype.ext h0
            have := congrArg (e i) this
            simpa using this
          rw [dif_pos hmem]
          exact AddEquiv.apply_symm_apply (e i) (g i)
      map_add' := fun f₁ f₂ => by
        ext i
        simp only [DFinsupp.coe_add, Pi.add_apply, DFinsupp.mk_apply]
        have hmk : ∀ (f : K N ι τ),
            (if h : i ∈ f.1.support then e i ⟨f.1 i, by change τ i • f.1 i = 0; have := f.2 i; rwa [nsmul_eq_mul]⟩ else 0) =
            e i ⟨f.1 i, by change τ i • f.1 i = 0; have := f.2 i; rwa [nsmul_eq_mul]⟩ := by
          intro f
          split_ifs with h
          · rfl
          · have h0 : f.1 i = 0 := Finsupp.notMem_support_iff.1 h
            symm
            have : (⟨f.1 i, by change τ i • f.1 i = 0; have := f.2 i; rwa [nsmul_eq_mul]⟩ :
                BoundedGroups.tors (ZMod N) (τ i)) = 0 := Subtype.ext h0
            rw [this, map_zero]
        rw [hmk f₁, hmk f₂, hmk (f₁ + f₂), ← map_add]
        rfl }

/-- Exact `addSubgroupIndex` on a `DFinsupp` direct sum of abelian groups! -/
theorem addSubgroupIndex_dfinsupp {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (H K : SubPP) :
    addSubgroupIndex (SubPP.toAddSubgroup (Π₀ i, G i) H) (SubPP.toAddSubgroup (Π₀ i, G i) K) =
      ENat.card (Π₀ i : ι,
        (SubPP.toAddSubgroup (G i) H) ⧸
          (SubPP.toAddSubgroup (G i) K).addSubgroupOf (SubPP.toAddSubgroup (G i) H)) := by
  classical
  unfold addSubgroupIndex
  -- Quotient map from `H(Π₀ G i)` onto `Π₀ (H(G i) ⧸ (K(G i).addSubgroupOf H(G i)))`
  let Q := fun i => (SubPP.toAddSubgroup (G i) H) ⧸
    (SubPP.toAddSubgroup (G i) K).addSubgroupOf (SubPP.toAddSubgroup (G i) H)
  have hmem_iff : ∀ (S : SubPP) (f : Π₀ i, G i),
      f ∈ SubPP.toAddSubgroup (Π₀ i, G i) S ↔ ∀ i, f i ∈ SubPP.toAddSubgroup (G i) S := by
    intro S f
    simp only [SubPP.mem_toAddSubgroup]
    constructor
    · intro h i c hc
      obtain ⟨g, hg⟩ := h c hc
      exact ⟨g i, by have := congrArg (fun x : Π₀ i, G i => x i) hg; simpa using this⟩
    · intro h c hc
      choose g hg using fun i => h i c hc
      refine ⟨DFinsupp.mk f.support (fun i => g i), ?_⟩
      ext i
      simp only [DFinsupp.coe_nsmul, DFinsupp.coe_zsmul, Pi.smul_apply, DFinsupp.mk_apply]
      by_cases hi : i ∈ f.support
      · rw [dif_pos hi]; exact hg i
      · rw [dif_neg hi, smul_zero, DFinsupp.notMem_support_iff.1 hi, smul_zero]
  let φ : SubPP.toAddSubgroup (Π₀ i, G i) H →+ Π₀ i, Q i :=
    { toFun := fun f => DFinsupp.mk f.1.support (fun i =>
        QuotientAddGroup.mk ⟨f.1 i, (hmem_iff H f.1).1 f.2 i⟩)
      map_zero' := by ext i; simp
      map_add' := fun f₁ f₂ => by
        ext i
        simp only [DFinsupp.coe_add, Pi.add_apply, DFinsupp.mk_apply]
        have hmk : ∀ (f : SubPP.toAddSubgroup (Π₀ i, G i) H),
            (if h : i ∈ f.1.support then
              (QuotientAddGroup.mk ⟨f.1 i, (hmem_iff H f.1).1 f.2 i⟩ : Q i) else 0) =
            QuotientAddGroup.mk ⟨f.1 i, (hmem_iff H f.1).1 f.2 i⟩ := by
          intro f
          split_ifs with h
          · rfl
          · have h0 : f.1 i = 0 := DFinsupp.notMem_support_iff.1 h
            symm
            have : (⟨f.1 i, (hmem_iff H f.1).1 f.2 i⟩ : SubPP.toAddSubgroup (G i) H) = 0 :=
              Subtype.ext h0
            rw [this, QuotientAddGroup.mk_zero]
        rw [hmk f₁, hmk f₂, hmk (f₁ + f₂)]
        rfl }
  have hsurj : Function.Surjective φ := fun q => by
    choose rep hrep using fun i => QuotientAddGroup.mk_surjective (q i)
    let f : Π₀ i, G i := DFinsupp.mk q.support (fun i => (rep i).1)
    have hfH : f ∈ SubPP.toAddSubgroup (Π₀ i, G i) H := by
      rw [hmem_iff H f]
      intro i
      simp only [f, DFinsupp.mk_apply]
      split_ifs
      · exact (rep i).2
      · exact (SubPP.toAddSubgroup (G i) H).zero_mem
    refine ⟨⟨f, hfH⟩, ?_⟩
    ext i
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DFinsupp.mk_apply]
    by_cases hi : i ∈ q.support
    · by_cases hfi : i ∈ f.support
      · rw [dif_pos hfi]
        have hval : (⟨f i, (hmem_iff H f).1 hfH i⟩ : SubPP.toAddSubgroup (G i) H) = rep i := by
          ext; simp [f, hi]
        rw [hval, hrep i]
      · rw [dif_neg hfi]
        have hf0 : (rep i).1 = 0 := by
          have := DFinsupp.notMem_support_iff.1 hfi
          simpa [f, hi] using this
        have : rep i = 0 := Subtype.ext hf0
        rw [← hrep i, this, QuotientAddGroup.mk_zero]
    · have hf0 : f i = 0 := by simp [f, hi]
      have hni : i ∉ f.support := DFinsupp.notMem_support_iff.2 hf0
      rw [dif_neg hni, (DFinsupp.notMem_support_iff.1 hi).symm]
  have hker : φ.ker = (SubPP.toAddSubgroup (Π₀ i, G i) K).addSubgroupOf
      (SubPP.toAddSubgroup (Π₀ i, G i) H) := by
    ext f
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hmem_iff K f.1]
    constructor
    · intro h i
      have hi := congrArg (fun x : Π₀ i, Q i => x i) h
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DFinsupp.mk_apply, DFinsupp.zero_apply] at hi
      by_cases hsup : i ∈ f.1.support
      · rw [dif_pos hsup, QuotientAddGroup.eq_zero_iff] at hi
        exact hi
      · rw [DFinsupp.notMem_support_iff.1 hsup]
        exact (SubPP.toAddSubgroup (G i) K).zero_mem
    · intro h
      ext i
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DFinsupp.mk_apply, DFinsupp.zero_apply]
      split_ifs
      · rw [QuotientAddGroup.eq_zero_iff]; exact h i
      · rfl
  let e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  exact ENat.card_congr e.toEquiv

/-- Capped profile of a bounded direct sum `BoundedGroups.K N ι τ` (with `τ i` prime powers dividing `m ∣ N`). -/
noncomputable def boundedCappedProfile (m cap : ℕ) (ι : Type) (τ : ι → ℕ) : Profile :=
  { hasRat := false
    blocks := (primeFactorsList m).map fun p =>
      { p := p
        u := ((List.range (vp p m)).map (· + 1)).map fun k =>
          (k, cappedCard {i : ι // τ i = p ^ k} cap)
        d := 0
        t := 0 } }

theorem boundedCappedProfile_mem_subcaseA {M L m_max : ℕ} (ι : Type) (τ : ι → ℕ) :
    boundedCappedProfile (M.factorial * (m_max * L)) (Nat.log2 M + 1) ι τ ∈
      subcaseAProfiles M L m_max := by
  unfold boundedCappedProfile subcaseAProfiles
  refine List.mem_map.2 ⟨_, mem_listCartesian_iff.2 ?_, rfl⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun p _ => ?_
  refine List.mem_map.2 ⟨_, mem_allAssignments_iff.2 ⟨?_, ?_⟩, rfl⟩
  · simp [List.map_map]
  · intro kc hkc
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hkc
    exact cappedCard_le _ _

/-- Key bounded-group capping theorem: `BoundedGroups.K N ι τ` agrees with
    `boundedCappedProfile m cap ι τ` on `min [H : H ∩ K] (M + 1)` whenever `M < 2 ^ cap`. -/
theorem addSubgroupIndex_K_capped {N m M cap : ℕ} [NeZero N] (hm_pos : 0 < m) (hmN : m ∣ N)
    (hcap : M < 2 ^ cap) (ι : Type) (τ : ι → ℕ)
    (hτ : ∀ i, IsPrimePow (τ i) ∧ τ i ∣ m) (H K : SubPP) :
    min (addSubgroupIndex (SubPP.toAddSubgroup (BoundedGroups.K N ι τ) H)
        (SubPP.toAddSubgroup (BoundedGroups.K N ι τ) K)) (M + 1 : ℕ) =
    min (optToENat ((boundedCappedProfile m cap ι τ).idx H K)) (M + 1 : ℕ) := by
  classical
  have hτN : ∀ i, τ i ∣ N ∧ τ i ≠ 0 := fun i =>
    ⟨(hτ i).2.trans hmN, (hτ i).1.ne_zero⟩
  rw [addSubgroupIndex_congr (KEquivDFinsupp N ι τ hτN) H K, addSubgroupIndex_dfinsupp]
  let Q := fun i : ι => (SubPP.toAddSubgroup (ZMod (τ i)) H) ⧸
    (SubPP.toAddSubgroup (ZMod (τ i)) K).addSubgroupOf (SubPP.toAddSubgroup (ZMod (τ i)) H)
  -- Every `τ i` is `p ^ k` for a unique `p ∈ primeFactorsList m` and `1 ≤ k ≤ vp p m`!
  have hτ_pk : ∀ i : ι, ∃ p ∈ primeFactorsList m, ∃ k ∈ (List.range (vp p m)).map (· + 1),
      τ i = p ^ k := by
    intro i
    obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := (hτ i).1
    have hp : p.Prime := Nat.prime_iff.2 hp_nat
    have hpk_dvd : p ^ k ∣ m := hpk ▸ (hτ i).2
    have hp_dvd : p ∣ m := (dvd_pow_self p hk_pos.ne').trans hpk_dvd
    have hk_le : k ≤ vp p m := (pow_dvd_iff_le_vp hp hm_pos.ne' k).1 hpk_dvd
    refine ⟨p, (mem_primeFactorsList_iff hm_pos p).2 ⟨hp, hp_dvd⟩, k, ?_, hpk.symm⟩
    refine List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega), by omega⟩
  -- For any `i` with `τ i = p ^ k` (`p.Prime`), `ENat.card (Q i) = idxZMod p k H K`!
  have hcard_Q : ∀ (i : ι) (p k : ℕ), p.Prime → τ i = p ^ k →
      ENat.card (Q i) = (idxZMod p k H K : ℕ) := by
    intro i p k hp heq
    have h1 : addSubgroupIndex (SubPP.toAddSubgroup (ZMod (τ i)) H)
        (SubPP.toAddSubgroup (ZMod (τ i)) K) = (idxZMod p k H K : ℕ) := by
      rw [heq]; exact addSubgroupIndex_zmod hp k H K
    exact h1
  -- All `(p, k)` pairs in `boundedCappedProfile`
  let pairs : List (ℕ × ℕ) := (primeFactorsList m).flatMap fun p =>
    ((List.range (vp p m)).map (· + 1)).map fun k => (p, k)
  have hpairs_nodup : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · refine (List.nodup_range.map (fun a b h => by omega)).map (fun a b h => ?_)
      exact congrArg Prod.snd h
    · refine (primeFactorsList_nodup hm_pos).imp fun {p₁ p₂} hne x hx₁ hx₂ => ?_
      obtain ⟨k₁, _, rfl⟩ := List.mem_map.1 hx₁
      obtain ⟨k₂, _, heq⟩ := List.mem_map.1 hx₂
      exact hne (congrArg Prod.fst heq).symm
  have hpairs_prime : ∀ pk ∈ pairs, pk.1.Prime := by
    intro pk hpk
    obtain ⟨p, hp, hpk'⟩ := List.mem_flatMap.1 hpk
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hpk'
    exact ((mem_primeFactorsList_iff hm_pos p).1 hp).1
  -- Compute `optToENat ((boundedCappedProfile m cap ι τ).idx H K)` as product over `pairs`
  have hprof_idx : optToENat ((boundedCappedProfile m cap ι τ).idx H K) =
      ((pairs.map fun pk => idxZMod pk.1 pk.2 H K ^ cappedCard {i : ι // τ i = pk.1 ^ pk.2} cap).prod : ℕ) := by
    let mkBlock : ℕ → PrimeBlock := fun p =>
      PrimeBlock.mk p (((List.range (vp p m)).map (· + 1)).map fun k =>
        (k, cappedCard {i : ι // τ i = p ^ k} cap)) 0 0
    have hfold_b : ∀ (acc : ℕ) (ps : List ℕ),
        (ps.map mkBlock).foldl (fun a b => optMul a (b.idx H K)) (some acc) =
        some (acc * ((ps.flatMap fun p => ((List.range (vp p m)).map (· + 1)).map fun k => (p, k)).map
          fun pk => idxZMod pk.1 pk.2 H K ^ cappedCard {i : ι // τ i = pk.1 ^ pk.2} cap).prod) := by
      intro acc ps
      induction ps generalizing acc with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.foldl_cons, List.flatMap_cons, List.map_append, List.prod_append]
        have hb_idx : (mkBlock p).idx H K = some ((((List.range (vp p m)).map (· + 1)).map fun k => (p, k)).map
            fun pk => idxZMod pk.1 pk.2 H K ^ cappedCard {i : ι // τ i = pk.1 ^ pk.2} cap).prod := by
          unfold PrimeBlock.idx zmodListIdx
          simp only [mkBlock, optPow, optMul, mul_one]
          congr 1
          have h1 : ∀ (a : ℕ) (ks : List ℕ),
              (ks.map fun k => (k, cappedCard {i : ι // τ i = p ^ k} cap)).foldl
                (fun x kc => x * idxZMod p kc.1 H K ^ kc.2) a =
              a * (ks.map fun k => idxZMod p k H K ^ cappedCard {i : ι // τ i = p ^ k} cap).prod := by
            intro a ks
            induction ks generalizing a with
            | nil => simp
            | cons k ks' ih' => simp [ih', mul_assoc]
          rw [h1 1, one_mul]
          simp only [List.map_map]
          rfl
        rw [hb_idx]
        change (rest.map mkBlock).foldl (fun a b => optMul a (b.idx H K))
            (some (acc * ((((List.range (vp p m)).map (· + 1)).map fun k => (p, k)).map
              fun pk => idxZMod pk.1 pk.2 H K ^ cappedCard {i : ι // τ i = pk.1 ^ pk.2} cap).prod)) = _
        rw [ih, mul_assoc]
    have h := hfold_b 1 (primeFactorsList m)
    rw [one_mul] at h
    have hdef : optToENat ((boundedCappedProfile m cap ι τ).idx H K) =
        optToENat (((primeFactorsList m).map mkBlock).foldl (fun a b => optMul a (b.idx H K)) (some 1)) := rfl
    rw [hdef, h]; rfl
  rw [hprof_idx]
  -- Now split on whether some `pk ∈ pairs` has `2 ≤ idxZMod pk.1 pk.2 H K` and `cap ≤ ENat.card {i // τ i = pk.1^pk.2}`!
  by_cases hbig : ∃ pk ∈ pairs, 2 ≤ idxZMod pk.1 pk.2 H K ∧
      (cap : ℕ∞) ≤ ENat.card {i : ι // τ i = pk.1 ^ pk.2}
  · obtain ⟨pk, hpk_mem, hidx_ge2, hcard_ge⟩ := hbig
    have hM_le_pow : M + 1 ≤ idxZMod pk.1 pk.2 H K ^ cap :=
      (Nat.succ_le_of_lt hcap).trans (Nat.pow_le_pow_left hidx_ge2 cap)
    -- Show RHS ≥ M + 1
    have hRHS_ge : M + 1 ≤ (pairs.map fun pk' =>
        idxZMod pk'.1 pk'.2 H K ^ cappedCard {i : ι // τ i = pk'.1 ^ pk'.2} cap).prod := by
      have hc_eq : cappedCard {i : ι // τ i = pk.1 ^ pk.2} cap = cap := by
        unfold cappedCard; rw [if_neg (not_lt.2 hcard_ge)]
      have hpos : ∀ x ∈ pairs.map fun pk' =>
          idxZMod pk'.1 pk'.2 H K ^ cappedCard {i : ι // τ i = pk'.1 ^ pk'.2} cap, 0 < x := by
        intro x hx
        obtain ⟨pk', hpk', rfl⟩ := List.mem_map.1 hx
        have hp' := hpairs_prime pk' hpk'
        exact pow_pos (pow_pos hp'.pos _) _
      have hprod_pos : 0 < (pairs.map fun pk' =>
          idxZMod pk'.1 pk'.2 H K ^ cappedCard {i : ι // τ i = pk'.1 ^ pk'.2} cap).prod :=
        List.prod_pos hpos
      have hdvd : idxZMod pk.1 pk.2 H K ^ cap ∣ (pairs.map fun pk' =>
          idxZMod pk'.1 pk'.2 H K ^ cappedCard {i : ι // τ i = pk'.1 ^ pk'.2} cap).prod :=
        List.dvd_prod (List.mem_map.2 ⟨pk, hpk_mem, by rw [hc_eq]⟩)
      exact hM_le_pow.trans (Nat.le_of_dvd hprod_pos hdvd)
    -- Show LHS ≥ M + 1 by embedding `Fin cap → {i // τ i = pk.1^pk.2}` -> `Π₀ i, Q i`!
    have hLHS_ge : ((M + 1 : ℕ) : ℕ∞) ≤ ENat.card (Π₀ i : ι, Q i) := by
      -- Since `cap ≤ ENat.card {i // τ i = pk.1 ^ pk.2}`, there is an injection `f : Fin cap ↪ {i // τ i = pk.1 ^ pk.2}`
      have hex_inj : ∃ f : Fin cap → {i : ι // τ i = pk.1 ^ pk.2}, Function.Injective f := by
        by_cases hfin : Finite {i : ι // τ i = pk.1 ^ pk.2}
        · have hle : cap ≤ Nat.card {i : ι // τ i = pk.1 ^ pk.2} := by
            rw [ENat.card_eq_coe_natCard] at hcard_ge; exact_mod_cast hcard_ge
          have e := Finite.equivFin {i : ι // τ i = pk.1 ^ pk.2}
          exact ⟨fun j => e.symm ⟨j.val, j.isLt.trans_le hle⟩,
            fun a b h => Fin.ext (by simpa using congrArg Fin.val (e.symm.injective h))⟩
        · haveI : Infinite {i : ι // τ i = pk.1 ^ pk.2} := not_finite_iff_infinite.1 hfin
          exact ⟨fun j => Infinite.natEmbedding _ j.val,
            fun a b h => Fin.ext ((Infinite.natEmbedding _).injective h)⟩
      obtain ⟨f, hf_inj⟩ := hex_inj
      let S : Finset ι := Finset.univ.image (fun j : Fin cap => (f j).1)
      have hS_card : S.card = cap := by
        rw [Finset.card_image_of_injective _ (fun a b h => hf_inj (Subtype.ext h)), Finset.card_fin]
      -- Inject `Π i : S, Q i.1` into `Π₀ i : ι, Q i`
      let emb : (∀ i : S, Q i.1) → (Π₀ i : ι, Q i) := fun g => DFinsupp.mk S g
      have hemb_inj : Function.Injective emb := by
        intro g₁ g₂ h
        ext ⟨i, hi⟩
        have := congrArg (fun x : Π₀ i, Q i => x i) h
        simpa [emb, hi] using this
      have hle_emb : ENat.card (∀ i : S, Q i.1) ≤ ENat.card (Π₀ i : ι, Q i) :=
        ENat.card_le_card_of_injective hemb_inj
      have hcard_pi : ENat.card (∀ i : S, Q i.1) = ((idxZMod pk.1 pk.2 H K ^ cap : ℕ) : ℕ∞) := by
        have hEach : ∀ i : S, ENat.card (Q i.1) = (idxZMod pk.1 pk.2 H K : ℕ) := by
          rintro ⟨i, hi⟩
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
          exact hcard_Q (f j).1 pk.1 pk.2 (hpairs_prime pk hpk_mem) (f j).2
        have hfinQ : ∀ i : S, Finite (Q i.1) := fun i =>
          ENat.card_lt_top.1 (by rw [hEach i]; exact ENat.natCast_lt_top _)
        rw [ENat.card_eq_coe_natCard, Nat.card_pi]
        have hnat : ∀ i : S, Nat.card (Q i.1) = idxZMod pk.1 pk.2 H K := fun i => by
          have := hEach i; rw [ENat.card_eq_coe_natCard] at this; exact_mod_cast this
        simp only [hnat, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS_card]
      rw [hcard_pi] at hle_emb
      exact (Nat.cast_le.2 hM_le_pow).trans hle_emb
    rw [min_eq_right hLHS_ge, min_eq_right (Nat.cast_le.2 hRHS_ge)]
  · -- Small case: every `pk ∈ pairs` with `2 ≤ idxZMod pk.1 pk.2 H K` has `ENat.card < cap`!
    -- So the set of coordinates `i` with `2 ≤ ENat.card (Q i)` is FINITE, and the two sides are EQUAL!
    push_neg at hbig
    have hfin_pk : ∀ pk ∈ pairs, 2 ≤ idxZMod pk.1 pk.2 H K →
        Finite {i : ι // τ i = pk.1 ^ pk.2} := fun pk hpk hge =>
      ENat.card_lt_top.1 ((hbig pk hpk hge).trans (ENat.natCast_lt_top cap))
    -- Let `S` be the finite union of `{i : ι | τ i = pk.1 ^ pk.2}` over `pk ∈ pairs` with `2 ≤ idxZMod`
    let activePairs := pairs.filter fun pk => decide (2 ≤ idxZMod pk.1 pk.2 H K)
    have hact_nodup : activePairs.Nodup := hpairs_nodup.filter _
    -- Build finite set `S : Set ι` of active coordinates
    let Sset : Set ι := {i : ι | ∃ pk ∈ activePairs, τ i = pk.1 ^ pk.2}
    have hS_fin : Sset.Finite := by
      have hEq : Sset = ⋃ pk ∈ activePairs, {i : ι | τ i = pk.1 ^ pk.2} := by
        ext i; simp [Sset]
      rw [hEq]
      refine Set.Finite.biUnion (List.finite_toSet activePairs) fun pk hpk => ?_
      have hpk' := List.mem_filter.1 hpk
      have hfin := hfin_pk pk hpk'.1 (of_decide_eq_true hpk'.2)
      exact Set.finite_coe_iff.1 hfin
    let S : Finset ι := hS_fin.toFinset
    -- Every `i ∉ S` has `Subsingleton (Q i)` (so `Q i` is trivial)!
    have hsub_out : ∀ i ∉ S, ∀ q : Q i, q = 0 := by
      intro i hi q
      obtain ⟨p, hp, k, hk, hτi⟩ := hτ_pk i
      have hpk_mem : (p, k) ∈ pairs := List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨k, hk, rfl⟩⟩
      have hcard_i := hcard_Q i p k (hpairs_prime (p, k) hpk_mem) hτi
      have hidx_le1 : idxZMod p k H K ≤ 1 := by
        by_contra hgt
        apply hi
        rw [Set.Finite.mem_toFinset]
        exact ⟨(p, k), List.mem_filter.2 ⟨hpk_mem, decide_eq_true (by dsimp only; omega)⟩, hτi⟩
      have hidx_pos : 0 < idxZMod p k H K := pow_pos (hpairs_prime (p, k) hpk_mem).pos _
      have hcard1 : ENat.card (Q i) = 1 := by
        rw [hcard_i]; have : idxZMod p k H K = 1 := by omega
        simp [this]
      haveI : Finite (Q i) := ENat.card_lt_top.1 (by rw [hcard1]; exact ENat.one_lt_top)
      rw [ENat.card_eq_coe_natCard] at hcard1
      have hnat1 : Nat.card (Q i) = 1 := by exact_mod_cast hcard1
      haveI : Subsingleton (Q i) := Finite.card_le_one_iff_subsingleton.1 hnat1.le
      exact Subsingleton.elim q 0
    -- Therefore `(Π₀ i : ι, Q i) ≃ (∀ i : S, Q i.1)`!
    let eDF : (Π₀ i : ι, Q i) ≃ (∀ i : S, Q i.1) :=
      { toFun := fun g i => g i.1
        invFun := fun g => DFinsupp.mk S g
        left_inv := fun g => by
          ext i
          simp only [DFinsupp.mk_apply]
          by_cases hi : i ∈ S
          · simp [hi]
          · simp [hi, hsub_out i hi (g i)]
        right_inv := fun g => by ext ⟨i, hi⟩; simp [hi] }
    rw [ENat.card_congr eDF]
    have hfin_S : ∀ i : S, Finite (Q i.1) := fun i => by
      obtain ⟨p, hp, k, hk, hτi⟩ := hτ_pk i.1
      have hcard_i := hcard_Q i.1 p k ((mem_primeFactorsList_iff hm_pos p).1 hp).1 hτi
      exact ENat.card_lt_top.1 (by rw [hcard_i]; exact ENat.natCast_lt_top _)
    rw [ENat.card_eq_coe_natCard, Nat.card_pi]
    congr 1; congr 1
    -- Show `∏ i : S, Nat.card (Q i.1) = (pairs.map fun pk => idxZMod pk.1 pk.2 H K ^ cappedCard ...).prod`!
    have hS_prod : (∏ i : S, Nat.card (Q i.1)) =
        (activePairs.map fun pk => idxZMod pk.1 pk.2 H K ^ (S.filter fun i => τ i = pk.1 ^ pk.2).card).prod := by
      -- Partition `S` by `pk ∈ activePairs`!
      have hdisj : ∀ (L : List (ℕ × ℕ)), L.Nodup → (∀ pk ∈ L, pk.1.Prime ∧ 1 ≤ pk.2) →
          ∀ (T : Finset ι), (∀ i ∈ T, ∃ pk ∈ L, τ i = pk.1 ^ pk.2) →
          (∀ i ∈ T, ∀ pk ∈ L, τ i = pk.1 ^ pk.2 → Nat.card (Q i) = idxZMod pk.1 pk.2 H K) →
          (∏ i ∈ T, Nat.card (Q i)) =
            (L.map fun pk => idxZMod pk.1 pk.2 H K ^ (T.filter fun i => τ i = pk.1 ^ pk.2).card).prod := by
        intro L hnd hL
        induction L with
        | nil =>
          intro T hT _
          have hTe : T = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi => by
            obtain ⟨_, hmem, _⟩ := hT i hi; cases hmem
          subst hTe; simp
        | cons pk rest ih =>
          intro T hT hcardT
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons]
          set T₁ := T.filter fun i => τ i = pk.1 ^ pk.2
          set T₂ := T.filter fun i => ¬ τ i = pk.1 ^ pk.2
          have hpart : (∏ i ∈ T, Nat.card (Q i)) = (∏ i ∈ T₁, Nat.card (Q i)) * (∏ i ∈ T₂, Nat.card (Q i)) :=
            (Finset.prod_filter_mul_prod_filter_not T (fun i => τ i = pk.1 ^ pk.2) _).symm
          rw [hpart]
          have hT₁ : (∏ i ∈ T₁, Nat.card (Q i)) = idxZMod pk.1 pk.2 H K ^ T₁.card := by
            rw [← Finset.prod_const]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi' := Finset.mem_filter.1 hi
            exact hcardT i hi'.1 pk (List.mem_cons_self ..) hi'.2
          rw [hT₁]; congr 1
          have hT₂_sub : ∀ i ∈ T₂, ∃ pk' ∈ rest, τ i = pk'.1 ^ pk'.2 := by
            intro i hi
            have hi' := Finset.mem_filter.1 hi
            obtain ⟨pk', hpk', hτi⟩ := hT i hi'.1
            rcases List.mem_cons.1 hpk' with rfl | hrest
            · exact absurd hτi hi'.2
            · exact ⟨pk', hrest, hτi⟩
          rw [ih hnd.2 (fun pk' hpk' => hL pk' (List.mem_cons_of_mem _ hpk')) T₂ hT₂_sub
            (fun i hi pk' hpk' hτi => hcardT i (Finset.mem_filter.1 hi).1 pk' (List.mem_cons_of_mem _ hpk') hτi)]
          congr 1
          refine List.map_congr_left fun pk' hpk' => ?_
          congr 2
          ext i
          simp only [Finset.mem_filter, T₂]
          constructor
          · rintro ⟨⟨hiT, _⟩, hτi⟩; exact ⟨hiT, hτi⟩
          · rintro ⟨hiT, hτi⟩
            refine ⟨⟨hiT, fun hEq => ?_⟩, hτi⟩
            -- Two distinct prime powers `pk.1 ^ pk.2` and `pk'.1 ^ pk'.2` cannot be equal!
            have h1 := hL pk (List.mem_cons_self ..)
            have h2 := hL pk' (List.mem_cons_of_mem _ hpk')
            have heq_pow : pk.1 ^ pk.2 = pk'.1 ^ pk'.2 := hEq.symm.trans hτi
            have hp_eq : pk.1 = pk'.1 := by
              have hdvd : pk.1 ∣ pk'.1 ^ pk'.2 := heq_pow ▸ dvd_pow_self pk.1 (by omega)
              exact (Nat.prime_dvd_prime_iff_eq h1.1 h2.1).1 (h1.1.dvd_of_dvd_pow hdvd)
            rw [hp_eq] at heq_pow
            have hk_eq : pk.2 = pk'.2 := Nat.pow_right_injective h2.1.two_le heq_pow
            exact hnd.1 (Prod.ext hp_eq hk_eq ▸ hpk')
      rw [Finset.prod_coe_sort S (fun i => Nat.card (Q i))]
      refine hdisj activePairs hact_nodup (fun pk hpk => ?_) S ?_ ?_
      · have hpk' := (List.mem_filter.1 hpk).1
        obtain ⟨p, hp, hpk''⟩ := List.mem_flatMap.1 hpk'
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hpk''
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hk
        exact ⟨((mem_primeFactorsList_iff hm_pos p).1 hp).1, by omega⟩
      · intro i hi
        exact (Set.Finite.mem_toFinset _).1 hi
      · intro i hi pk hpk hτi
        haveI : Finite (Q i) := hfin_S ⟨i, hi⟩
        have h1 := hcard_Q i pk.1 pk.2 (hpairs_prime pk (List.mem_filter.1 hpk).1) hτi
        rw [ENat.card_eq_coe_natCard] at h1
        exact_mod_cast h1
    rw [hS_prod]
    -- Show each active `pk` has `(S.filter ...).card = cappedCard {i // τ i = pk.1^pk.2} cap`,
    -- and each inactive `pk` has `idxZMod pk.1 pk.2 H K = 1`!
    have hact_eq : (activePairs.map fun pk =>
        idxZMod pk.1 pk.2 H K ^ (S.filter fun i => τ i = pk.1 ^ pk.2).card).prod =
        (activePairs.map fun pk =>
        idxZMod pk.1 pk.2 H K ^ cappedCard {i : ι // τ i = pk.1 ^ pk.2} cap).prod := by
      congr 1
      refine List.map_congr_left fun pk hpk => ?_
      have hpk' := List.mem_filter.1 hpk
      have hlt : ENat.card {i : ι // τ i = pk.1 ^ pk.2} < cap :=
        hbig pk hpk'.1 (of_decide_eq_true hpk'.2)
      have hfin := hfin_pk pk hpk'.1 (of_decide_eq_true hpk'.2)
      have hcap_eq : cappedCard {i : ι // τ i = pk.1 ^ pk.2} cap = Nat.card {i : ι // τ i = pk.1 ^ pk.2} := by
        unfold cappedCard
        rw [if_pos hlt, ENat.card_eq_coe_natCard, ENat.toNat_coe]
      rw [hcap_eq]
      congr 1
      let eSub : (S.filter fun i => τ i = pk.1 ^ pk.2) ≃ {i : ι // τ i = pk.1 ^ pk.2} :=
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.1 x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.2
            ⟨(Set.Finite.mem_toFinset _).2 ⟨pk, hpk, x.2⟩, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_congr eSub, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hact_eq]
    -- Finally, filtering out factors equal to `1` does not change `List.prod`!
    have hfilter_prod : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ → Bool),
        (∀ x ∈ L, p x = false → f x = 1) →
        ((L.filter p).map f).prod = (L.map f).prod := by
      intro L f p hp1
      induction L with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons, List.map_cons, List.prod_cons]
        cases hpx : p x
        · simp [hp1 x (List.mem_cons_self ..) hpx, ih fun y hy => hp1 y (List.mem_cons_of_mem _ hy)]
        · simp [ih fun y hy => hp1 y (List.mem_cons_of_mem _ hy)]
    refine hfilter_prod pairs _ _ fun pk hpk hfalse => ?_
    have hlt2 : ¬ 2 ≤ idxZMod pk.1 pk.2 H K := of_decide_eq_false hfalse
    have hpos : 0 < idxZMod pk.1 pk.2 H K := pow_pos (hpairs_prime pk hpk).pos _
    have h1 : idxZMod pk.1 pk.2 H K = 1 := by omega
    rw [h1, one_pow]

/-! ### Subcase B: Unbounded abelian groups (`N₁ • A ≠ 0`) -/

/-- The subgroup `n • A = {x : A | ∃ y : A, n • y = x}`. -/
def mulRange (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {x | ∃ y : A, n • y = x}
  zero_mem' := ⟨0, smul_zero n⟩
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, smul_add n y₁ y₂⟩
  neg_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, smul_neg n y⟩

theorem mem_mulRange_iff {A : Type*} [AddCommGroup A] (n : ℕ) (x : A) :
    x ∈ mulRange A n ↔ ∃ y : A, n • y = x := Iff.rfl

theorem ratState_eq_true_iff (H : SubPP) :
    ratState H = true ↔ ∀ c ∈ H, c.1 ≠ 0 ∨ c.2 = 0 := by
  unfold ratState
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]

theorem ratState_eq_false_iff (H : SubPP) :
    ratState H = false ↔ ∃ c ∈ H, c.1 = 0 ∧ c.2 ≠ 0 := by
  rw [Bool.eq_false_iff, ne_eq, ratState_eq_true_iff]
  push Not
  rfl

/-- **Case 1**: When `ratState H = true` and `ratState K = true`, `[H(A) : H(A) ∩ K(A)]` equals
    the index in the bounded quotient `A ⧸ N₀ A` (where `N₀ = m_max * L`). -/
theorem addSubgroupIndex_quotient_of_ratState_true (A : Type*) [AddCommGroup A]
    {L m_max : ℕ} (H K : SubPP)
    (hH : subPPBoundedBy L m_max H) (hK : subPPBoundedBy L m_max K)
    (hrH : ratState H = true) (hrK : ratState K = true) :
    addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K) =
      addSubgroupIndex (SubPP.toAddSubgroup (A ⧸ mulRange A (m_max * L)) H)
        (SubPP.toAddSubgroup (A ⧸ mulRange A (m_max * L)) K) := by
  set N₀ := m_max * L
  let π := QuotientAddGroup.mk' (mulRange A N₀)
  have hcomap : ∀ (S : SubPP), subPPBoundedBy L m_max S → ratState S = true →
      (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) S).comap π = SubPP.toAddSubgroup A S := by
    intro S hS hrS
    ext x
    simp only [AddSubgroup.mem_comap, SubPP.mem_toAddSubgroup]
    constructor
    · intro h c hc
      rcases (ratState_eq_true_iff S).1 hrS c hc with hc1 | hc2
      · obtain ⟨q, hq⟩ := h c hc
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        have hdiff : c.2 • x - c.1 • y ∈ mulRange A N₀ := by
          have h1 : π (c.1 • y) = π (c.2 • x) := by
            rw [map_nsmul, map_zsmul]; exact hq
          have h2 : QuotientAddGroup.mk (c.1 • y) = QuotientAddGroup.mk (c.2 • x) := h1
          rw [QuotientAddGroup.eq] at h2
          simpa [sub_eq_neg_add, add_comm] using h2
        obtain ⟨z, hz⟩ := hdiff
        have hdvd : c.1 ∣ N₀ := (hS.1 c hc hc1).trans (dvd_mul_left L m_max)
        obtain ⟨q', hq'⟩ := hdvd
        refine ⟨y + q' • z, ?_⟩
        rw [smul_add, ← mul_smul, ← hq', hz, add_sub_cancel]
      · exact ⟨0, by simp [hc2]⟩
    · intro h c hc
      obtain ⟨y, hy⟩ := h c hc
      exact ⟨π y, by rw [← map_nsmul, hy, map_zsmul]⟩
  have hH_eq := hcomap H hH hrH
  have hK_eq := hcomap K hK hrK
  unfold addSubgroupIndex
  let φ : SubPP.toAddSubgroup A H →+
      (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) H) ⧸
        (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) K).addSubgroupOf
          (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) H) :=
    { toFun := fun x => QuotientAddGroup.mk ⟨π x.1, by
        have hx : x.1 ∈ (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) H).comap π := hH_eq.symm ▸ x.2
        exact hx⟩
      map_zero' := by
        change QuotientAddGroup.mk
          (⟨π 0, _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) H) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        change π 0 ∈ SubPP.toAddSubgroup (A ⧸ mulRange A N₀) K
        rw [map_zero]; exact (SubPP.toAddSubgroup _ K).zero_mem
      map_add' := fun x y => by
        change QuotientAddGroup.mk (⟨π (x.1 + y.1), _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) H) =
          QuotientAddGroup.mk (⟨π x.1, _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) H) +
          QuotientAddGroup.mk (⟨π y.1, _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) H)
        rw [← QuotientAddGroup.mk_add]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (map_add π x.1 y.1)) }
  have hsurj : Function.Surjective φ := fun q => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hxH : x ∈ SubPP.toAddSubgroup A H := by
      rw [← hH_eq]; exact hy
    exact ⟨⟨x, hxH⟩, rfl⟩
  have hker : φ.ker = (SubPP.toAddSubgroup A K).addSubgroupOf (SubPP.toAddSubgroup A H) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, ← hK_eq, AddSubgroup.mem_comap]
    change QuotientAddGroup.mk (s := (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) K).addSubgroupOf _)
      ⟨π x.1, _⟩ = 0 ↔ π x.1 ∈ SubPP.toAddSubgroup (A ⧸ mulRange A N₀) K
    rw [QuotientAddGroup.eq_zero_iff]
    rfl
  let e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  exact ENat.card_congr e.toEquiv

/-- **Case 2**: When `ratState H = false`, `[H(A) : H(A) ∩ K(A)]` equals the index in the bounded
    torsion subgroup `BoundedGroups.tors A (m_max * L)`. -/
theorem addSubgroupIndex_tors_of_ratState_false (A : Type*) [AddCommGroup A]
    {L m_max : ℕ} (H K : SubPP)
    (hH : subPPBoundedBy L m_max H) (hK : subPPBoundedBy L m_max K)
    (hrH : ratState H = false) :
    addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K) =
      addSubgroupIndex (SubPP.toAddSubgroup (BoundedGroups.tors A (m_max * L)) H)
        (SubPP.toAddSubgroup (BoundedGroups.tors A (m_max * L)) K) := by
  set N₀ := m_max * L
  obtain ⟨c₀, hc₀H, hc₀1, hc₀2⟩ := (ratState_eq_false_iff H).1 hrH
  have hm_kill : ∀ x ∈ SubPP.toAddSubgroup A H, m_max • x = 0 := by
    intro x hx
    obtain ⟨_, hy⟩ := (SubPP.mem_toAddSubgroup H x).1 hx c₀ hc₀H
    rw [hc₀1, zero_smul] at hy
    have hkill_abs : c₀.2.natAbs • x = 0 := by
      have h0 : c₀.2 • x = 0 := hy.symm
      rcases Int.natAbs_eq c₀.2 with h | h
      · rw [h, natCast_zsmul] at h0; exact h0
      · rw [h, neg_zsmul, neg_eq_zero, natCast_zsmul] at h0; exact h0
    obtain ⟨q, hq⟩ := hH.2 c₀ hc₀H hc₀1 hc₀2
    rw [hq, mul_comm, mul_smul, hkill_abs, smul_zero]
  have hlift : ∀ (S : SubPP), subPPBoundedBy L m_max S →
      ∀ (x : BoundedGroups.tors A N₀), m_max • x.1 = 0 →
      (x ∈ SubPP.toAddSubgroup (BoundedGroups.tors A N₀) S ↔ x.1 ∈ SubPP.toAddSubgroup A S) := by
    intro S hS x hxm
    simp only [SubPP.mem_toAddSubgroup]
    constructor
    · intro h c hc
      obtain ⟨y, hy⟩ := h c hc
      exact ⟨y.1, congrArg Subtype.val hy⟩
    · intro h c hc
      obtain ⟨y, hy⟩ := h c hc
      by_cases hc1 : c.1 = 0
      · refine ⟨0, Subtype.ext ?_⟩
        rw [hc1, zero_smul] at hy ⊢; exact hy
      · have hyN₀ : N₀ • y = 0 := by
          obtain ⟨q, hq⟩ := hS.1 c hc hc1
          have hmul : N₀ = q * (m_max * c.1) := by dsimp only [N₀]; rw [hq]; ring
          rw [hmul, mul_smul, mul_smul, hy, smul_comm m_max c.2 x.1, hxm, zsmul_zero, smul_zero]
        exact ⟨⟨y, hyN₀⟩, Subtype.ext hy⟩
  -- Equivalence `H(tors A N₀) ≃+ H(A)` via `Subtype.val`
  let eH : SubPP.toAddSubgroup (BoundedGroups.tors A N₀) H ≃+ SubPP.toAddSubgroup A H :=
    { toFun := fun x => ⟨x.1.1, by
        rw [SubPP.mem_toAddSubgroup]
        intro c hc
        obtain ⟨y, hy⟩ := (SubPP.mem_toAddSubgroup H x.1).1 x.2 c hc
        exact ⟨y.1, congrArg Subtype.val hy⟩⟩
      invFun := fun x =>
        have hxm : m_max • x.1 = 0 := hm_kill x.1 x.2
        have hxN : x.1 ∈ BoundedGroups.tors A N₀ := by
          change (m_max * L) • x.1 = 0
          rw [mul_comm, mul_smul, hxm, smul_zero]
        ⟨⟨x.1, hxN⟩, (hlift H hH ⟨x.1, hxN⟩ hxm).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hmap : ((SubPP.toAddSubgroup (BoundedGroups.tors A N₀) K).addSubgroupOf
      (SubPP.toAddSubgroup (BoundedGroups.tors A N₀) H)).map eH.toAddMonoidHom =
      (SubPP.toAddSubgroup A K).addSubgroupOf (SubPP.toAddSubgroup A H) := by
    ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨y, hyK, rfl⟩
      have hxm : m_max • (eH y).1 = 0 := hm_kill _ (eH y).2
      exact (hlift K hK y.1 hxm).1 hyK
    · intro hxK
      refine ⟨eH.symm x, ?_, eH.apply_symm_apply x⟩
      have hxm : m_max • x.1 = 0 := hm_kill x.1 x.2
      exact (hlift K hK (eH.symm x).1 hxm).2 hxK
  unfold addSubgroupIndex
  exact (ENat.card_congr (QuotientAddGroup.congr _ _ eH hmap).toEquiv).symm

/-- **Case 3**: When `ratState H = true`, `ratState K = false`, and `N₁ • A ≠ 0`
    (with `N₁ = M! * (m_max * L)`), we have `[H(A) : H(A) ∩ K(A)] ≥ M + 1`. -/
theorem addSubgroupIndex_ge_of_unbounded (A : Type*) [AddCommGroup A]
    {M L m_max : ℕ} (H K : SubPP)
    (hH : subPPBoundedBy L m_max H) (hK : subPPBoundedBy L m_max K)
    (hrH : ratState H = true) (hrK : ratState K = false)
    (hunb : ∃ a : A, (M.factorial * (m_max * L)) • a ≠ 0) :
    ((M + 1 : ℕ) : ℕ∞) ≤ addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K) := by
  by_contra hlt
  have hle : addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K) ≤ M := by
    have hlt' := lt_of_not_ge hlt
    have hfin : addSubgroupIndex (SubPP.toAddSubgroup A H) (SubPP.toAddSubgroup A K) ≠ ⊤ :=
      ne_top_of_lt hlt'
    rw [← ENat.natCast_toNat hfin] at hlt' ⊢
    exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.1 hlt')
  set Q := (SubPP.toAddSubgroup A H) ⧸
    (SubPP.toAddSubgroup A K).addSubgroupOf (SubPP.toAddSubgroup A H)
  haveI : Finite Q := ENat.card_lt_top.1 (hle.trans_lt (ENat.natCast_lt_top M))
  have hcard_le : Nat.card Q ≤ M := by
    change ENat.card Q ≤ M at hle
    rw [ENat.card_eq_coe_natCard] at hle
    exact_mod_cast hle
  have hcard_pos : 0 < Nat.card Q := Nat.card_pos
  have hdvd_fact : Nat.card Q ∣ M.factorial := Nat.dvd_factorial hcard_pos hcard_le
  -- Every `q : Q` is killed by `M!` (Lagrange's theorem)
  have hkill_Q : ∀ q : Q, M.factorial • q = 0 := by
    intro q
    obtain ⟨r, hr⟩ := hdvd_fact
    have hlag : Nat.card Q • q = 0 := by
      haveI : Fintype Q := Fintype.ofFinite Q
      rw [Nat.card_eq_fintype_card]
      exact card_nsmul_eq_zero
    rw [hr, mul_comm, mul_smul, hlag, smul_zero]
  -- For every `a : A`, `L • a ∈ H(A)`, so `M! • (L • a) ∈ K(A)`, so `m_max • (M! • (L • a)) = 0`!
  obtain ⟨c₀, hc₀K, hc₀1, hc₀2⟩ := (ratState_eq_false_iff K).1 hrK
  obtain ⟨a, ha⟩ := hunb
  apply ha
  have hLa_H : L • a ∈ SubPP.toAddSubgroup A H := by
    rw [SubPP.mem_toAddSubgroup]
    intro c hc
    rcases (ratState_eq_true_iff H).1 hrH c hc with hc1 | hc2
    · obtain ⟨q, hq⟩ := hH.1 c hc hc1
      refine ⟨c.2 • (q • a), ?_⟩
      rw [smul_comm c.1 c.2 (q • a), ← mul_smul, ← hq]
    · exact ⟨0, by simp [hc2]⟩
  have hMLa_K : M.factorial • (L • a) ∈ SubPP.toAddSubgroup A K := by
    have h0 : M.factorial • (QuotientAddGroup.mk ⟨L • a, hLa_H⟩ : Q) = 0 := hkill_Q _
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    exact h0
  obtain ⟨_, hy⟩ := (SubPP.mem_toAddSubgroup K _).1 hMLa_K c₀ hc₀K
  rw [hc₀1, zero_smul] at hy
  have hkill_abs : c₀.2.natAbs • (M.factorial • (L • a)) = 0 := by
    have h0 : c₀.2 • (M.factorial • (L • a)) = 0 := hy.symm
    rcases Int.natAbs_eq c₀.2 with h | h
    · rw [h, natCast_zsmul] at h0; exact h0
    · rw [h, neg_zsmul, neg_eq_zero, natCast_zsmul] at h0; exact h0
  obtain ⟨q, hq⟩ := hK.2 c₀ hc₀K hc₀1 hc₀2
  have hmul : M.factorial * (m_max * L) = q * (c₀.2.natAbs * (M.factorial * L)) := by
    rw [hq]; ring
  rw [hmul, mul_smul, mul_smul, mul_smul, hkill_abs, smul_zero]

/-! ### Ulm–Kaplansky invariant agreement between `A ⧸ N₀ A` and `tors A N₀` -/

/-- The `k`-th Ulm–Kaplansky `SubPP` pair `(p^{k-1} A ∩ A[p], p^k A ∩ A[p])`. -/
def ulmH (p k : ℕ) : SubPP := [(p ^ (k - 1), 1), (0, (p : ℤ))]
def ulmK (p k : ℕ) : SubPP := [(p ^ k, 1), (0, (p : ℤ))]

theorem idxZMod_ulm {p q j k : ℕ} (hp : p.Prime) (hq : q.Prime) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    idxZMod q j (ulmH p k) (ulmK p k) = if q = p ∧ j = k then p else 1 := by
  unfold idxZMod zmodExp ulmH ulmK zmodConstraintExp
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max]
  have hp0 : ((p : ℤ) == 0) = false := beq_false_of_ne (Int.natCast_ne_zero.2 hp.ne_zero)
  have h10 : ((1 : ℤ) == 0) = false := by decide
  have hpk0 : (p ^ k == 0) = false := beq_false_of_ne (pow_ne_zero k hp.ne_zero)
  have hpk10 : (p ^ (k - 1) == 0) = false := beq_false_of_ne (pow_ne_zero (k - 1) hp.ne_zero)
  have hvp1 : vp q 1 = 0 := vp_eq_zero_of_not_dvd hq hq.not_dvd_one
  simp only [hp0, h10, hpk0, hpk10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Int.natAbs_one, Int.natAbs_natCast, hvp1, Nat.sub_zero]
  by_cases hqp : q = p
  · subst hqp
    have hvpp : vp q q = 1 := by
      have h := vp_mul_self hq Nat.one_ne_zero
      rw [mul_one, hvp1] at h; exact h
    have hvppow : ∀ n, vp q (q ^ n) = n := by
      intro n
      induction n with
      | zero => simpa using hvp1
      | succ n ih =>
        rw [pow_succ', vp_mul_self hq (pow_ne_zero n hq.ne_zero), ih]; omega
    rw [hvpp, hvppow k, hvppow (k - 1)]
    by_cases hjk : j = k
    · subst hjk
      have hsub : max (min j j) (j - 1) - max (min j (j - 1)) (j - 1) = 1 := by omega
      rw [hsub]; simp
    · have hsub : max (min j k) (j - 1) - max (min j (k - 1)) (j - 1) = 0 := by omega
      rw [hsub]; simp [hjk]
  · have hnd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 h)
    have hvp_p : vp q p = 0 := vp_eq_zero_of_not_dvd hq hnd
    have hvp_pow : ∀ n, vp q (p ^ n) = 0 := fun n =>
      vp_eq_zero_of_not_dvd hq (fun h => hnd (hq.dvd_of_dvd_pow h))
    rw [hvp_p, hvp_pow k, hvp_pow (k - 1)]
    have hsub : max (min j 0) (j - 0) - max (min j 0) (j - 0) = 0 := by omega
    rw [hsub]; simp [hqp]

/-- For `1 ≤ k < vp p N₀` (so `p^{k+1} ∣ N₀`), the `k`-th Ulm invariant of `A` equals that of
    `tors A N₀`. -/
theorem addSubgroupIndex_ulm_tors (A : Type*) [AddCommGroup A] {N₀ p k : ℕ}
    (hp : p.Prime) (hk1 : 1 ≤ k) (hdvd : p ^ (k + 1) ∣ N₀) :
    addSubgroupIndex (SubPP.toAddSubgroup A (ulmH p k)) (SubPP.toAddSubgroup A (ulmK p k)) =
      addSubgroupIndex (SubPP.toAddSubgroup (BoundedGroups.tors A N₀) (ulmH p k))
        (SubPP.toAddSubgroup (BoundedGroups.tors A N₀) (ulmK p k)) := by
  have hpk1_eq : p * p ^ k = p ^ (k + 1) := by rw [pow_succ']
  have hlift : ∀ (S : SubPP), (∀ c ∈ S, c.1 = 0 ∨ c.1 = p ^ (k - 1) ∨ c.1 = p ^ k) →
      ∀ (x : BoundedGroups.tors A N₀), p • x.1 = 0 →
      (x ∈ SubPP.toAddSubgroup (BoundedGroups.tors A N₀) S ↔ x.1 ∈ SubPP.toAddSubgroup A S) := by
    intro S hS x hxp
    simp only [SubPP.mem_toAddSubgroup]
    constructor
    · intro h c hc; obtain ⟨y, hy⟩ := h c hc; exact ⟨y.1, congrArg Subtype.val hy⟩
    · intro h c hc
      obtain ⟨y, hy⟩ := h c hc
      rcases hS c hc with hc0 | hck1 | hck
      · refine ⟨0, Subtype.ext ?_⟩; rw [hc0, zero_smul] at hy ⊢; exact hy
      · have hyN : N₀ • y = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          have hp_pow : p ^ (k + 1) = p * (p * p ^ (k - 1)) := by
            rw [← pow_succ', ← pow_succ']; congr 1; omega
          rw [hq, hp_pow, mul_comm _ q, mul_smul, mul_smul, mul_smul, ← hck1, hy,
            smul_comm p c.2 x.1, hxp, zsmul_zero, smul_zero, smul_zero]
        exact ⟨⟨y, hyN⟩, Subtype.ext hy⟩
      · have hyN : N₀ • y = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, ← hpk1_eq, mul_comm _ q, mul_smul, mul_smul, ← hck, hy,
            smul_comm p c.2 x.1, hxp, zsmul_zero, smul_zero]
        exact ⟨⟨y, hyN⟩, Subtype.ext hy⟩
  have hkill : ∀ x ∈ SubPP.toAddSubgroup A (ulmH p k), p • x = 0 := by
    intro x hx
    obtain ⟨_, hy⟩ := (SubPP.mem_toAddSubgroup (ulmH p k) x).1 hx (0, (p : ℤ)) (by simp [ulmH])
    simpa [natCast_zsmul] using hy.symm
  let eH : SubPP.toAddSubgroup (BoundedGroups.tors A N₀) (ulmH p k) ≃+
      SubPP.toAddSubgroup A (ulmH p k) :=
    { toFun := fun x => ⟨x.1.1, by
        rw [SubPP.mem_toAddSubgroup]
        intro c hc
        obtain ⟨y, hy⟩ := (SubPP.mem_toAddSubgroup (ulmH p k) x.1).1 x.2 c hc
        exact ⟨y.1, congrArg Subtype.val hy⟩⟩
      invFun := fun x =>
        have hxp := hkill x.1 x.2
        have hxN : x.1 ∈ BoundedGroups.tors A N₀ := by
          obtain ⟨q, hq⟩ := hdvd
          have h1 : N₀ = (q * p ^ k) * p := by rw [hq, pow_succ]; ring
          change N₀ • x.1 = 0
          rw [h1, mul_smul, hxp, smul_zero]
        ⟨⟨x.1, hxN⟩, (hlift (ulmH p k) (by simp [ulmH]) ⟨x.1, hxN⟩ hxp).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hmap : ((SubPP.toAddSubgroup (BoundedGroups.tors A N₀) (ulmK p k)).addSubgroupOf
      (SubPP.toAddSubgroup (BoundedGroups.tors A N₀) (ulmH p k))).map eH.toAddMonoidHom =
      (SubPP.toAddSubgroup A (ulmK p k)).addSubgroupOf (SubPP.toAddSubgroup A (ulmH p k)) := by
    ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨y, hyK, rfl⟩
      exact (hlift (ulmK p k) (by simp [ulmK]) y.1 (hkill _ (eH y).2)).1 hyK
    · intro hxK
      refine ⟨eH.symm x, ?_, eH.apply_symm_apply x⟩
      exact (hlift (ulmK p k) (by simp [ulmK]) (eH.symm x).1 (hkill x.1 x.2)).2 hxK
  unfold addSubgroupIndex
  exact (ENat.card_congr (QuotientAddGroup.congr _ _ eH hmap).toEquiv).symm

/-- For `1 ≤ k < vp p N₀` (so `p^{k+1} ∣ N₀`), the `k`-th Ulm invariant of `A` equals that of
    `A ⧸ N₀ A`. -/
theorem addSubgroupIndex_ulm_quot (A : Type*) [AddCommGroup A] {N₀ p k : ℕ}
    (hk1 : 1 ≤ k) (hdvd : p ^ (k + 1) ∣ N₀) :
    addSubgroupIndex (SubPP.toAddSubgroup A (ulmH p k)) (SubPP.toAddSubgroup A (ulmK p k)) =
      addSubgroupIndex (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k))
        (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmK p k)) := by
  let π := QuotientAddGroup.mk' (mulRange A N₀)
  obtain ⟨q, hq⟩ := hdvd
  -- Map `H(A) →+ H(A ⧸ N₀ A) ⧸ (K(A ⧸ N₀ A).addSubgroupOf H(A ⧸ N₀ A))`
  let φ : SubPP.toAddSubgroup A (ulmH p k) →+
      (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k)) ⧸
        (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmK p k)).addSubgroupOf
          (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k)) :=
    { toFun := fun x => QuotientAddGroup.mk ⟨π x.1, by
        rw [SubPP.mem_toAddSubgroup]
        intro c hc
        obtain ⟨y, hy⟩ := (SubPP.mem_toAddSubgroup (ulmH p k) x.1).1 x.2 c hc
        exact ⟨π y, by rw [← map_nsmul, hy, map_zsmul]⟩⟩
      map_zero' := by
        change QuotientAddGroup.mk
          (⟨π 0, _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        change π 0 ∈ SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmK p k)
        rw [map_zero]; exact (SubPP.toAddSubgroup _ (ulmK p k)).zero_mem
      map_add' := fun x y => by
        change QuotientAddGroup.mk (⟨π (x.1 + y.1), _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k)) =
          QuotientAddGroup.mk (⟨π x.1, _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k)) +
          QuotientAddGroup.mk (⟨π y.1, _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k))
        rw [← QuotientAddGroup.mk_add]
        have hsub : (⟨π (x.1 + y.1), by
            rw [SubPP.mem_toAddSubgroup]; intro c hc
            obtain ⟨z, hz⟩ := (SubPP.mem_toAddSubgroup (ulmH p k) (x.1 + y.1)).1 (x + y).2 c hc
            exact ⟨π z, by rw [← map_nsmul, hz, map_zsmul]⟩⟩ :
            SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k)) =
          ⟨π x.1, by
            rw [SubPP.mem_toAddSubgroup]; intro c hc
            obtain ⟨z, hz⟩ := (SubPP.mem_toAddSubgroup (ulmH p k) x.1).1 x.2 c hc
            exact ⟨π z, by rw [← map_nsmul, hz, map_zsmul]⟩⟩ +
          ⟨π y.1, by
            rw [SubPP.mem_toAddSubgroup]; intro c hc
            obtain ⟨z, hz⟩ := (SubPP.mem_toAddSubgroup (ulmH p k) y.1).1 y.2 c hc
            exact ⟨π z, by rw [← map_nsmul, hz, map_zsmul]⟩⟩ := Subtype.ext (map_add π x.1 y.1)
        exact congrArg
          (QuotientAddGroup.mk (s := (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmK p k)).addSubgroupOf
            (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k)))) hsub }
  have hsurj : Function.Surjective φ := fun cls => by
    obtain ⟨⟨qx, hqx⟩, rfl⟩ := QuotientAddGroup.mk_surjective cls
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective qx
    have hqx_mem := (SubPP.mem_toAddSubgroup (ulmH p k) _).1 hqx
    obtain ⟨qy, hqy⟩ := hqx_mem (p ^ (k - 1), 1) (by simp [ulmH])
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective qy
    obtain ⟨_, hqp⟩ := hqx_mem (0, (p : ℤ)) (by simp [ulmH])
    -- From `π (p^(k-1) • y) = π x`, `x - p^(k-1) • y = N₀ • z`
    have hz_ex : ∃ z : A, x - p ^ (k - 1) • y = N₀ • z := by
      have h1 : (QuotientAddGroup.mk (p ^ (k - 1) • y) : A ⧸ mulRange A N₀) =
          QuotientAddGroup.mk x := by
        simpa [one_zsmul] using hqy
      rw [QuotientAddGroup.eq] at h1
      obtain ⟨z, hz⟩ := h1
      exact ⟨z, by rw [hz]; abel⟩
    obtain ⟨z, hz⟩ := hz_ex
    -- From `p • π x = 0`, `p • x = N₀ • w`
    have hw_ex : ∃ w : A, p • x = N₀ • w := by
      have h1 : QuotientAddGroup.mk (p • x) = (0 : A ⧸ mulRange A N₀) := by
        simpa [natCast_zsmul] using hqp.symm
      rw [QuotientAddGroup.eq_zero_iff] at h1
      obtain ⟨w, hw⟩ := h1
      exact ⟨w, hw.symm⟩
    obtain ⟨w, hw⟩ := hw_ex
    -- Set `t = (p * q) • (w - p • z)` and `x' = p^(k-1) • (y - t)`!
    let t : A := (p * q) • (w - p • z)
    let x' : A := p ^ (k - 1) • (y - t)
    have hpk_eq : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ']; congr 1; omega
    have hpx' : p • x' = 0 := by
      have h1 : p • (p ^ (k - 1) • y) = N₀ • (w - p • z) := by
        have hx_eq : x = p ^ (k - 1) • y + N₀ • z := by rw [← hz]; abel
        have hpx : p • x = p • (p ^ (k - 1) • y) + N₀ • (p • z) := by
          conv_lhs => rw [hx_eq]
          rw [smul_add, smul_comm p N₀ z]
        rw [smul_sub, ← hw, hpx]; abel
      have h2 : p • (p ^ (k - 1) • t) = N₀ • (w - p • z) := by
        dsimp only [t]
        rw [← mul_smul, hpk_eq, ← mul_smul]
        have : p ^ k * (p * q) = N₀ := by rw [hq, pow_succ]; ring
        rw [this]
      dsimp only [x']
      rw [smul_sub, smul_sub, h1, h2, sub_self]
    have hx'H : x' ∈ SubPP.toAddSubgroup A (ulmH p k) := by
      rw [SubPP.mem_toAddSubgroup]
      intro c hc
      simp only [ulmH, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨y - t, by simp [x']⟩
      · exact ⟨0, by simp [natCast_zsmul, hpx']⟩
    refine ⟨⟨x', hx'H⟩, ?_⟩
    change QuotientAddGroup.mk (⟨π x', _⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k)) =
      QuotientAddGroup.mk (⟨π x, hqx⟩ : SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmH p k))
    rw [QuotientAddGroup.eq]
    change -(π x') + π x ∈ SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmK p k)
    have hdiff : -(π x') + π x = π (p ^ (k - 1) • t) := by
      rw [← map_neg, ← map_add]
      have hsub : -x' + x = p ^ (k - 1) • t + N₀ • z := by
        have hx_eq : x = p ^ (k - 1) • y + N₀ • z := by rw [← hz]; abel
        dsimp only [x']; rw [smul_sub, hx_eq]; abel
      rw [hsub, map_add]
      have hNz : π (N₀ • z) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨z, rfl⟩
      rw [hNz, add_zero]
    rw [hdiff, SubPP.mem_toAddSubgroup]
    intro c hc
    simp only [ulmK, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨π (q • (w - p • z)), ?_⟩
      dsimp only
      rw [one_zsmul, ← map_nsmul]
      congr 1
      dsimp only [t]
      rw [← mul_smul, ← mul_smul, ← mul_assoc, mul_comm (p ^ (k - 1)) p, hpk_eq]
    · refine ⟨0, ?_⟩
      dsimp only
      rw [zero_smul, natCast_zsmul, ← map_nsmul]
      symm
      change QuotientAddGroup.mk (p • p ^ (k - 1) • t) = (0 : A ⧸ mulRange A N₀)
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨w - p • z, ?_⟩
      dsimp only [t]
      rw [← mul_smul, hpk_eq, ← mul_smul]
      have : p ^ k * (p * q) = N₀ := by rw [hq, pow_succ]; ring
      rw [this]
  have hker : φ.ker = (SubPP.toAddSubgroup A (ulmK p k)).addSubgroupOf
      (SubPP.toAddSubgroup A (ulmH p k)) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change QuotientAddGroup.mk (s := (SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmK p k)).addSubgroupOf _)
      ⟨π x.1, _⟩ = 0 ↔ x.1 ∈ SubPP.toAddSubgroup A (ulmK p k)
    rw [QuotientAddGroup.eq_zero_iff]
    change π x.1 ∈ SubPP.toAddSubgroup (A ⧸ mulRange A N₀) (ulmK p k) ↔
      x.1 ∈ SubPP.toAddSubgroup A (ulmK p k)
    simp only [SubPP.mem_toAddSubgroup]
    constructor
    · intro h c hc
      simp only [ulmK, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · obtain ⟨qy, hqy⟩ := h (p ^ k, 1) (by simp [ulmK])
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective qy
        have h1 : (QuotientAddGroup.mk (p ^ k • y) : A ⧸ mulRange A N₀) =
            QuotientAddGroup.mk x.1 := by
          simpa [one_zsmul, π] using hqy
        rw [QuotientAddGroup.eq] at h1
        obtain ⟨z, hz⟩ := h1
        refine ⟨y + (p * q) • z, ?_⟩
        rw [one_zsmul, smul_add, ← mul_smul]
        have hpk : p ^ k * (p * q) = N₀ := by rw [hq, pow_succ]; ring
        rw [hpk, hz]; abel
      · exact (SubPP.mem_toAddSubgroup (ulmH p k) x.1).1 x.2 (0, (p : ℤ)) (by simp [ulmH])
    · intro h c hc
      obtain ⟨y, hy⟩ := h c hc
      exact ⟨π y, by rw [← map_nsmul, hy, map_zsmul]⟩
  unfold addSubgroupIndex
  let e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  exact ENat.card_congr e.toEquiv

/-- On `BoundedGroups.K N₀ ι τ`, the `k`-th Ulm invariant determines `cappedCard {i // τ i = p^k} cap`! -/
theorem ulm_eq_imp_cappedCard_eq {N₀ p k cap : ℕ} [NeZero N₀] (hN₀ : 0 < N₀)
    (hp : p.Prime) (hk1 : 1 ≤ k) (hk_le : k ≤ vp p N₀)
    {ι₁ ι₂ : Type} {τ₁ : ι₁ → ℕ} {τ₂ : ι₂ → ℕ}
    (hτ₁ : ∀ i, IsPrimePow (τ₁ i) ∧ τ₁ i ∣ N₀)
    (hτ₂ : ∀ i, IsPrimePow (τ₂ i) ∧ τ₂ i ∣ N₀)
    (heq : addSubgroupIndex (SubPP.toAddSubgroup (BoundedGroups.K N₀ ι₁ τ₁) (ulmH p k))
        (SubPP.toAddSubgroup (BoundedGroups.K N₀ ι₁ τ₁) (ulmK p k)) =
      addSubgroupIndex (SubPP.toAddSubgroup (BoundedGroups.K N₀ ι₂ τ₂) (ulmH p k))
        (SubPP.toAddSubgroup (BoundedGroups.K N₀ ι₂ τ₂) (ulmK p k))) :
    cappedCard {i : ι₁ // τ₁ i = p ^ k} cap = cappedCard {i : ι₂ // τ₂ i = p ^ k} cap := by
  -- Use `addSubgroupIndex_K_capped` with `M' := p ^ cap` and `cap' := Nat.log2 (p ^ cap) + 1`?
  -- Even simpler: compute `min (idx) (p ^ cap)` directly via `addSubgroupIndex_K_capped`!
  -- Since `p ^ cap < 2 ^ (Nat.log2 (p ^ cap) + 1)`, apply `addSubgroupIndex_K_capped` with `M := p ^ cap - 1`
  -- NO: `cap' := Nat.log2 (p ^ cap) + 1 ≥ cap`, so `cappedCard α cap = min (cappedCard α cap') cap`!
  set M' := p ^ cap
  set cap' := Nat.log2 M' + 1
  have hM'_lt : M' < 2 ^ cap' := by
    dsimp only [cap']; rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) M'
  have hcap_le : cap ≤ cap' := by
    have h1 : 2 ^ cap ≤ M' := Nat.pow_le_pow_left hp.two_le cap
    have h2 : cap ≤ Nat.log2 M' := (Nat.le_log2 (pow_ne_zero cap hp.ne_zero)).2 h1
    omega
  have hmin_eq : min (optToENat ((boundedCappedProfile N₀ cap' ι₁ τ₁).idx (ulmH p k) (ulmK p k)))
      ((M' + 1 : ℕ) : ℕ∞) =
    min (optToENat ((boundedCappedProfile N₀ cap' ι₂ τ₂).idx (ulmH p k) (ulmK p k)))
      ((M' + 1 : ℕ) : ℕ∞) := by
    rw [← addSubgroupIndex_K_capped hN₀ dvd_rfl hM'_lt ι₁ τ₁ hτ₁,
      ← addSubgroupIndex_K_capped hN₀ dvd_rfl hM'_lt ι₂ τ₂ hτ₂, heq]
  -- Evaluate `(boundedCappedProfile N₀ cap' ι τ).idx (ulmH p k) (ulmK p k)` = `some (p ^ cappedCard {i // τ i = p^k} cap')`!
  have heval_ulm : ∀ (ι : Type) (τ : ι → ℕ),
      optToENat ((boundedCappedProfile N₀ cap' ι τ).idx (ulmH p k) (ulmK p k)) =
        ((p ^ cappedCard {i : ι // τ i = p ^ k} cap' : ℕ) : ℕ∞) := by
    intro ι τ
    unfold boundedCappedProfile Profile.idx PrimeBlock.idx zmodListIdx
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfold_b : ∀ (acc : ℕ) (ps : List ℕ), ps.Nodup → (∀ q ∈ ps, q.Prime) →
        (ps.map fun q => PrimeBlock.mk q
          (((List.range (vp q N₀)).map (· + 1)).map fun j => (j, cappedCard {i : ι // τ i = q ^ j} cap'))
          0 0).foldl (fun a b => optMul a (optMul (some (b.u.foldl (fun x jc => x * idxZMod b.p jc.1 (ulmH p k) (ulmK p k) ^ jc.2) 1))
            (optMul (optPow (idxZLoc b.p (ulmH p k) (ulmK p k)) b.d) (optPow (idxPrufer b.p (ulmH p k) (ulmK p k)) b.t))))
          (some acc) =
        some (acc * if p ∈ ps then p ^ cappedCard {i : ι // τ i = p ^ k} cap' else 1) := by
      intro acc ps hnd hps
      induction ps generalizing acc with
      | nil => simp
      | cons q rest ih =>
        rw [List.nodup_cons] at hnd
        have hq := hps q (List.mem_cons_self ..)
        simp only [List.map_cons, List.foldl_cons, optPow, optMul, mul_one]
        have hu : (((List.range (vp q N₀)).map (· + 1)).map fun j => (j, cappedCard {i : ι // τ i = q ^ j} cap')).foldl
            (fun x jc => x * idxZMod q jc.1 (ulmH p k) (ulmK p k) ^ jc.2) 1 =
            if q = p then p ^ cappedCard {i : ι // τ i = p ^ k} cap' else 1 := by
          have haux : ∀ (a : ℕ) (ks : List ℕ), ks.Nodup → (∀ j ∈ ks, 1 ≤ j) →
              (ks.map fun j => (j, cappedCard {i : ι // τ i = q ^ j} cap')).foldl
                (fun x jc => x * idxZMod q jc.1 (ulmH p k) (ulmK p k) ^ jc.2) a =
              a * if q = p ∧ k ∈ ks then p ^ cappedCard {i : ι // τ i = p ^ k} cap' else 1 := by
            intro a ks hknd hks
            induction ks generalizing a with
            | nil => simp
            | cons j jrest ihj =>
              rw [List.nodup_cons] at hknd
              have hj := hks j (List.mem_cons_self ..)
              simp only [List.map_cons, List.foldl_cons, idxZMod_ulm hp hq hj hk1]
              by_cases hcond : q = p ∧ j = k
              · rcases hcond with ⟨rfl, rfl⟩
                rw [if_pos ⟨rfl, rfl⟩, ihj _ hknd.2 (fun j' hj' => hks j' (List.mem_cons_of_mem _ hj'))]
                simp [hknd.1]
              · rw [if_neg hcond, one_pow, mul_one,
                  ihj a hknd.2 (fun j' hj' => hks j' (List.mem_cons_of_mem _ hj'))]
                by_cases hqp : q = p
                · subst hqp
                  have hjk : j ≠ k := fun h => hcond ⟨rfl, h⟩
                  simp [hjk.symm]
                · simp [hqp]
          have hk_mem : k ∈ (List.range (vp q N₀)).map (· + 1) ↔ k ≤ vp q N₀ := by
            simp only [List.mem_map, List.mem_range]
            exact ⟨fun ⟨j, hj, heq⟩ => by omega, fun hle => ⟨k - 1, by omega, by omega⟩⟩
          rw [haux 1 _ (List.nodup_range.map fun a b h => by omega) (fun j hj => by
            obtain ⟨x, _, rfl⟩ := List.mem_map.1 hj; omega), one_mul]
          by_cases hqp : q = p
          · subst hqp; simp [hk_mem.2 hk_le]
          · simp [hqp]
        rw [hu]
        have hstep := ih (acc * if q = p then p ^ cappedCard {i : ι // τ i = p ^ k} cap' else 1)
          hnd.2 (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq'))
        change (rest.map fun q => PrimeBlock.mk q
            (((List.range (vp q N₀)).map (· + 1)).map fun j => (j, cappedCard {i : ι // τ i = q ^ j} cap'))
            0 0).foldl (fun a b => optMul a (optMul (some (b.u.foldl (fun x jc => x * idxZMod b.p jc.1 (ulmH p k) (ulmK p k) ^ jc.2) 1))
              (optMul (optPow (idxZLoc b.p (ulmH p k) (ulmK p k)) b.d) (optPow (idxPrufer b.p (ulmH p k) (ulmK p k)) b.t))))
            (some (acc * if q = p then p ^ cappedCard {i : ι // τ i = p ^ k} cap' else 1)) = _
        rw [hstep]
        by_cases hqp : q = p
        · subst hqp; simp [hnd.1]
        · have hpq : p ≠ q := fun h => hqp h.symm
          simp [hqp, hpq]
    have hp_dvd : p ∣ N₀ := (dvd_pow_self p (by omega)).trans ((pow_dvd_iff_le_vp hp hN₀.ne' k).2 hk_le)
    have hp_mem : p ∈ primeFactorsList N₀ := (mem_primeFactorsList_iff hN₀ p).2 ⟨hp, hp_dvd⟩
    have h := hfold_b 1 (primeFactorsList N₀) (primeFactorsList_nodup hN₀)
      (fun q hq => ((mem_primeFactorsList_iff hN₀ q).1 hq).1)
    rw [if_pos hp_mem, one_mul] at h
    change optToENat (((primeFactorsList N₀).map _).foldl _ (some 1)) = _
    rw [h]; rfl
  rw [heval_ulm ι₁ τ₁, heval_ulm ι₂ τ₂] at hmin_eq
  -- From `min (p ^ c₁) (p ^ cap + 1) = min (p ^ c₂) (p ^ cap + 1)`, conclude `min c₁ cap = min c₂ cap`!
  set c₁ := cappedCard {i : ι₁ // τ₁ i = p ^ k} cap'
  set c₂ := cappedCard {i : ι₂ // τ₂ i = p ^ k} cap'
  have hnat_min : min (p ^ c₁) (p ^ cap + 1) = min (p ^ c₂) (p ^ cap + 1) := by
    have h1 : ((min (p ^ c₁) (p ^ cap + 1) : ℕ) : ℕ∞) = ((min (p ^ c₂) (p ^ cap + 1) : ℕ) : ℕ∞) := by
      rw [(Nat.mono_cast (α := ℕ∞)).map_min, (Nat.mono_cast (α := ℕ∞)).map_min]
      exact hmin_eq
    exact_mod_cast h1
  have hmin_c : min c₁ cap = min c₂ cap := by
    by_cases h1 : c₁ ≤ cap
    · have hp1 : p ^ c₁ ≤ p ^ cap + 1 := (Nat.pow_le_pow_right hp.pos h1).trans (Nat.le_succ _)
      rw [min_eq_left hp1] at hnat_min
      have h2 : c₂ ≤ cap := by
        by_contra hgt
        have hge : cap + 1 ≤ c₂ := by omega
        have hp2 : p ^ cap + 1 ≤ p ^ c₂ := by
          have hmul2 : p ^ cap * 2 ≤ p ^ cap * p := Nat.mul_le_mul_left _ hp.two_le
          have hpow : p ^ cap * p ≤ p ^ c₂ := by
            rw [← pow_succ]; exact Nat.pow_le_pow_right hp.pos hge
          have hpos : 1 ≤ p ^ cap := Nat.one_le_pow _ _ hp.pos
          omega
        rw [min_eq_right hp2] at hnat_min
        have : p ^ c₁ ≤ p ^ cap := Nat.pow_le_pow_right hp.pos h1
        omega
      have hp2 : p ^ c₂ ≤ p ^ cap + 1 := (Nat.pow_le_pow_right hp.pos h2).trans (Nat.le_succ _)
      rw [min_eq_left hp2] at hnat_min
      have heq_c : c₁ = c₂ := Nat.pow_right_injective hp.two_le hnat_min
      rw [heq_c]
    · by_cases h2 : c₂ ≤ cap
      · have hp2 : p ^ c₂ ≤ p ^ cap + 1 := (Nat.pow_le_pow_right hp.pos h2).trans (Nat.le_succ _)
        rw [min_eq_left hp2] at hnat_min
        have hge : cap + 1 ≤ c₁ := by omega
        have hp1 : p ^ cap + 1 ≤ p ^ c₁ := by
          have hmul2 : p ^ cap * 2 ≤ p ^ cap * p := Nat.mul_le_mul_left _ hp.two_le
          have hpow : p ^ cap * p ≤ p ^ c₁ := by
            rw [← pow_succ]; exact Nat.pow_le_pow_right hp.pos hge
          have hpos : 1 ≤ p ^ cap := Nat.one_le_pow _ _ hp.pos
          omega
        rw [min_eq_right hp1] at hnat_min
        have : p ^ c₂ ≤ p ^ cap := Nat.pow_le_pow_right hp.pos h2
        omega
      · rw [min_eq_right (by omega), min_eq_right (by omega)]
  have hcap_min : ∀ (α : Type), min (cappedCard α cap') cap = cappedCard α cap := by
    intro α
    unfold cappedCard
    split_ifs with h₁ h₂ h₃
    · have hfin : ENat.card α ≠ ⊤ := ne_top_of_lt h₁
      have hlt2 : (ENat.card α).toNat < cap := by
        rw [← ENat.natCast_toNat hfin] at h₂; exact_mod_cast h₂
      exact min_eq_left hlt2.le
    · have hfin : ENat.card α ≠ ⊤ := ne_top_of_lt h₁
      have hge2 : cap ≤ (ENat.card α).toNat := by
        have := not_lt.1 h₂; rw [← ENat.natCast_toNat hfin] at this; exact_mod_cast this
      exact min_eq_right hge2
    · exact absurd (h₃.trans_le (Nat.cast_le.2 hcap_le)) h₁
    · exact min_eq_right hcap_le
  rw [← hcap_min, ← hcap_min]
  exact hmin_c

/-! ### Relating `idxZLoc` and `idxPrufer` to `idxZMod` at top exponent `e = vp p N₀` -/

theorem idxZLoc_eq_idxZMod_of_ratState_true {p L m_max : ℕ} (hp : p.Prime)
    (hL : 0 < L) (hm : 0 < m_max) {H K : SubPP}
    (hH : subPPBoundedBy L m_max H) (hK : subPPBoundedBy L m_max K)
    (hrH : ratState H = true) (hrK : ratState K = true) :
    idxZLoc p H K = some (idxZMod p (vp p (m_max * L)) H K) := by
  set e := vp p (m_max * L)
  have hstate : ∀ (S : SubPP), subPPBoundedBy L m_max S → ratState S = true →
      zlocState p S = some (zmodExp p e S) := by
    intro S hS hrS
    have hnot_none : zlocState p S ≠ none := by
      intro hnone
      rw [zlocState_eq_none_iff] at hnone
      obtain ⟨c, hcS, hc1, hc2⟩ := hnone
      rcases (ratState_eq_true_iff S).1 hrS c hcS with h1 | h2
      · exact h1 hc1
      · exact hc2 h2
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hnot_none
    rw [hr]; congr 1
    obtain ⟨_, hle, hmax⟩ := zlocState_eq_some_iff p S r hr
    have hce_eq : ∀ c ∈ S, zmodConstraintExp p e c.1 c.2 =
        if c.2 == (0 : ℤ) then 0 else vp p c.1 - vp p c.2.natAbs := by
      intro c hcS
      unfold zmodConstraintExp
      by_cases hc2 : c.2 = 0
      · simp [hc2]
      · have hc1 : c.1 ≠ 0 := ((ratState_eq_true_iff S).1 hrS c hcS).resolve_right hc2
        have hdvd : c.1 ∣ m_max * L := (hS.1 c hcS hc1).trans (dvd_mul_left L m_max)
        have hvle : vp p c.1 ≤ e :=
          (pow_dvd_iff_le_vp hp (Nat.mul_pos hm hL).ne' _).1 ((pow_vp_dvd hp c.1).trans hdvd)
        have hc2b : (c.2 == (0 : ℤ)) = false := beq_false_of_ne hc2
        have hc1b : (c.1 == (0 : ℕ)) = false := beq_false_of_ne hc1
        simp only [hc2b, hc1b, Bool.false_eq_true, ↓reduceIte, min_eq_right hvle]
    apply le_antisymm
    · rcases hmax with rfl | ⟨c, hcS, hc1, hc2, rfl⟩
      · exact Nat.zero_le _
      · have hle_z := (zmodExp_le_iff p e S (zmodExp p e S)).1 le_rfl c hcS
        rw [hce_eq c hcS] at hle_z
        simpa [hc2] using hle_z
    · rw [zmodExp_le_iff]
      intro c hcS
      rw [hce_eq c hcS]
      by_cases hc2 : c.2 = 0
      · simp [hc2]
      · have hc1 : c.1 ≠ 0 := ((ratState_eq_true_iff S).1 hrS c hcS).resolve_right hc2
        simp only [beq_false_of_ne hc2, Bool.false_eq_true, ↓reduceIte]
        exact hle c hcS hc1 hc2
  unfold idxZLoc idxZMod
  rw [hstate H hH hrH, hstate K hK hrK]

theorem pruferState_eq_none_of_ratState_true {p : ℕ} {H : SubPP} (hr : ratState H = true) :
    pruferState p H = none := by
  have hspec := pruferState_spec p H
  cases hs : pruferState p H with
  | none => rfl
  | some e =>
    rw [hs] at hspec
    obtain ⟨_, c, hcH, hc1, hc2, _⟩ := hspec
    rcases (ratState_eq_true_iff H).1 hr c hcH with h1 | h2
    · exact absurd hc1 h1
    · exact absurd h2 hc2

theorem idxPrufer_eq_idxZMod_of_ratState_false {p L m_max : ℕ} (hp : p.Prime)
    (hL : 0 < L) (hm : 0 < m_max) {H K : SubPP}
    (hH : subPPBoundedBy L m_max H) (hK : subPPBoundedBy L m_max K)
    (hrH : ratState H = false) :
    idxPrufer p H K = some (idxZMod p (vp p (m_max * L)) H K) := by
  set e := vp p (m_max * L)
  have he_eq : e = vp p m_max + vp p L := vp_mul hp hm.ne' hL.ne'
  have hzmod_of_false : ∀ (S : SubPP), subPPBoundedBy L m_max S → ratState S = false →
      ∃ eS, pruferState p S = some eS ∧ eS ≤ vp p m_max ∧ zmodExp p e S = e - eS := by
    intro S hS hrS
    have hspec := pruferState_spec p S
    cases hs : pruferState p S with
    | none =>
      rw [hs] at hspec
      obtain ⟨c, hcS, hc1, hc2⟩ := (ratState_eq_false_iff S).1 hrS
      exact absurd (hspec c hcS hc1) hc2
    | some eS =>
      rw [hs] at hspec
      obtain ⟨hle_eS, c₀, hc₀S, hc₀1, hc₀2, hc₀v⟩ := hspec
      have heS_le : eS ≤ vp p m_max := by
        rw [← hc₀v]
        exact (pow_dvd_iff_le_vp hp hm.ne' _).1
          ((pow_vp_dvd hp c₀.2.natAbs).trans (hS.2 c₀ hc₀S hc₀1 hc₀2))
      refine ⟨eS, rfl, heS_le, le_antisymm ?_ ?_⟩
      · rw [zmodExp_le_iff]
        intro c hcS
        unfold zmodConstraintExp
        by_cases hc2 : c.2 = 0
        · simp [hc2]
        · have hc2b : (c.2 == (0 : ℤ)) = false := beq_false_of_ne hc2
          simp only [hc2b, Bool.false_eq_true, ↓reduceIte]
          by_cases hc1 : c.1 = 0
          · simp only [hc1, beq_self_eq_true, ↓reduceIte]
            have := hle_eS c hcS hc1 hc2; omega
          · have hc1b : (c.1 == (0 : ℕ)) = false := beq_false_of_ne hc1
            simp only [hc1b, Bool.false_eq_true, ↓reduceIte]
            have hvp_le : vp p c.1 ≤ vp p L :=
              (pow_dvd_iff_le_vp hp hL.ne' _).1 ((pow_vp_dvd hp c.1).trans (hS.1 c hcS hc1))
            omega
      · have hle_z := (zmodExp_le_iff p e S (zmodExp p e S)).1 le_rfl c₀ hc₀S
        unfold zmodConstraintExp at hle_z
        have hc₀2b : (c₀.2 == (0 : ℤ)) = false := beq_false_of_ne hc₀2
        simp only [hc₀2b, Bool.false_eq_true, ↓reduceIte, hc₀1, beq_self_eq_true, hc₀v] at hle_z
        exact hle_z
  obtain ⟨eH, hH_p, heH_le, hH_z⟩ := hzmod_of_false H hH hrH
  unfold idxPrufer idxZMod
  rw [hH_p, hH_z]
  cases hrK : ratState K with
  | false =>
    obtain ⟨eK, hK_p, heK_le, hK_z⟩ := hzmod_of_false K hK hrK
    rw [hK_p, hK_z]
    have hle1 : eH ≤ e := le_trans heH_le (he_eq ▸ Nat.le_add_right _ _)
    have hle2 : eK ≤ e := le_trans heK_le (he_eq ▸ Nat.le_add_right _ _)
    have hsub : ∀ (E a b : ℕ), a ≤ E → b ≤ E → a - b = (E - b) - (E - a) := fun E a b ha hb => by omega
    dsimp only
    rw [hsub e eH eK hle1 hle2]
  | true =>
    rw [pruferState_eq_none_of_ratState_true hrK]
    have hK_le : zmodExp p e K ≤ vp p L := by
      rw [zmodExp_le_iff]
      intro c hcK
      unfold zmodConstraintExp
      by_cases hc2 : c.2 = 0
      · simp [hc2]
      · have hc1 : c.1 ≠ 0 := ((ratState_eq_true_iff K).1 hrK c hcK).resolve_right hc2
        have hvp_le : vp p c.1 ≤ vp p L :=
          (pow_dvd_iff_le_vp hp hL.ne' _).1 ((pow_vp_dvd hp c.1).trans (hK.1 c hcK hc1))
        simp only [beq_false_of_ne hc2, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
        omega
    have hsub0 : zmodExp p e K - (e - eH) = 0 := by omega
    rw [hsub0, pow_zero]

/-! ### Main completeness theorem for arbitrary abelian groups -/

theorem exists_matching_profile (A : Type) [AddCommGroup A] (φ : AGF) :
    ∃ prof ∈ allProfiles φ,
      (∀ b ∈ prof.blocks, b.p.Prime) ∧
      (φ.eval (A := A) (fun _ => 0) ↔ prof.evalAGF φ = true) := by
  have hp_pos := agfParams_pos φ
  set M := (agfParams φ).1
  set L := (agfParams φ).2.1
  set m_max := (agfParams φ).2.2
  have hM_pos : 0 < M := hp_pos.1
  have hL_pos : 0 < L := hp_pos.2.1
  have hm_pos : 0 < m_max := hp_pos.2.2
  set N₀ := m_max * L
  set N₁ := M.factorial * N₀
  set cap := Nat.log2 M + 1
  have hN₀_pos : 0 < N₀ := Nat.mul_pos hm_pos hL_pos
  have hN₁_pos : 0 < N₁ := Nat.mul_pos (Nat.factorial_pos M) hN₀_pos
  have hcap_gt : M < 2 ^ cap := by
    dsimp only [cap]; rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hφ_bdd : agfBoundedBy M L m_max φ := agfBoundedBy_agfParams φ
  by_cases hbdd : ∀ a : A, N₁ • a = 0
  · -- **Subcase A**: `N₁ • A = 0` — decompose `A` via `BoundedGroups.decomp`!
    haveI : NeZero N₁ := ⟨hN₁_pos.ne'⟩
    obtain ⟨ι, τ, hτ, ⟨eA⟩⟩ := BoundedGroups.decomp N₁ N₁ dvd_rfl A hbdd
    let prof := boundedCappedProfile N₁ cap ι τ
    have hprof_mem : prof ∈ allProfiles φ :=
      List.mem_append_left _ (boundedCappedProfile_mem_subcaseA ι τ)
    have hprof_prime := allProfiles_prime hprof_mem
    refine ⟨prof, hprof_mem, hprof_prime, ?_⟩
    rw [Profile.evalAGF_iff prof hprof_prime φ]
    refine agf_eval_congr_capped φ hφ_bdd fun H K _ _ => ?_
    rw [addSubgroupIndex_congr eA H K, addSubgroupIndex_profileModel prof hprof_prime H K]
    exact addSubgroupIndex_K_capped hN₁_pos dvd_rfl hcap_gt ι τ hτ H K
  · -- **Subcase B**: `∃ a : A, N₁ • a ≠ 0` — decompose `A ⧸ N₀ A` and `tors A N₀`!
    push Not at hbdd
    haveI : NeZero N₀ := ⟨hN₀_pos.ne'⟩
    have hQ_exp : ∀ q : A ⧸ mulRange A N₀, N₀ • q = 0 := fun q => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨x, rfl⟩
    have hT_exp : ∀ x : BoundedGroups.tors A N₀, N₀ • x = 0 := fun x => Subtype.ext x.2
    obtain ⟨ιQ, τQ, hτQ, ⟨eQ⟩⟩ := BoundedGroups.decomp N₀ N₀ dvd_rfl (A ⧸ mulRange A N₀) hQ_exp
    obtain ⟨ιT, τT, hτT, ⟨eT⟩⟩ := BoundedGroups.decomp N₀ N₀ dvd_rfl (BoundedGroups.tors A N₀) hT_exp
    -- Build the Subcase B profile from `τQ` and `τT`!
    let mkBlockB : ℕ → PrimeBlock := fun p =>
      PrimeBlock.mk p
        (((List.range (vp p N₀ - 1)).map (· + 1)).map fun k =>
          (k, cappedCard {i : ιQ // τQ i = p ^ k} cap))
        (cappedCard {i : ιQ // τQ i = p ^ vp p N₀} cap)
        (cappedCard {i : ιT // τT i = p ^ vp p N₀} cap)
    let prof : Profile := { hasRat := true, blocks := (primeFactorsList N₀).map mkBlockB }
    have hprof_mem : prof ∈ allProfiles φ := by
      refine List.mem_append_right _ ?_
      unfold subcaseBProfiles
      refine List.mem_map.2 ⟨_, mem_listCartesian_iff.2 ?_, rfl⟩
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.2 fun p _ => ?_
      refine List.mem_flatMap.2 ⟨((List.range (vp p N₀ - 1)).map (· + 1)).map fun k =>
          (k, cappedCard {i : ιQ // τQ i = p ^ k} cap),
        mem_allAssignments_iff.2 ⟨by simp [List.map_map]; rfl, fun kc hkc => by
          obtain ⟨k, _, rfl⟩ := List.mem_map.1 hkc; exact cappedCard_le _ _⟩, ?_⟩
      refine List.mem_flatMap.2 ⟨cappedCard {i : ιQ // τQ i = p ^ vp p N₀} cap,
        List.mem_range.2 (Nat.lt_succ_of_le (cappedCard_le _ _)), ?_⟩
      exact List.mem_map.2 ⟨cappedCard {i : ιT // τT i = p ^ vp p N₀} cap,
        List.mem_range.2 (Nat.lt_succ_of_le (cappedCard_le _ _)), rfl⟩
    have hprof_prime := allProfiles_prime hprof_mem
    refine ⟨prof, hprof_mem, hprof_prime, ?_⟩
    rw [Profile.evalAGF_iff prof hprof_prime φ]
    refine agf_eval_congr_capped φ hφ_bdd fun H K hH hK => ?_
    rw [addSubgroupIndex_profileModel prof hprof_prime H K]
    -- Helper: Ulm agreement for every `p ∈ primeFactorsList N₀` and `1 ≤ k < vp p N₀`
    have hulm : ∀ p ∈ primeFactorsList N₀, ∀ k, 1 ≤ k → k < vp p N₀ →
        cappedCard {i : ιQ // τQ i = p ^ k} cap = cappedCard {i : ιT // τT i = p ^ k} cap := by
      intro p hp_mem k hk1 hk_lt
      have hp := ((mem_primeFactorsList_iff hN₀_pos p).1 hp_mem).1
      have hdvd : p ^ (k + 1) ∣ N₀ := (pow_dvd_iff_le_vp hp hN₀_pos.ne' (k + 1)).2 (by omega)
      have heq_ulm : addSubgroupIndex (SubPP.toAddSubgroup (BoundedGroups.K N₀ ιQ τQ) (ulmH p k))
          (SubPP.toAddSubgroup (BoundedGroups.K N₀ ιQ τQ) (ulmK p k)) =
        addSubgroupIndex (SubPP.toAddSubgroup (BoundedGroups.K N₀ ιT τT) (ulmH p k))
          (SubPP.toAddSubgroup (BoundedGroups.K N₀ ιT τT) (ulmK p k)) := by
        rw [← addSubgroupIndex_congr eQ, ← addSubgroupIndex_congr eT,
          ← addSubgroupIndex_ulm_quot A hk1 hdvd, ← addSubgroupIndex_ulm_tors A hp hk1 hdvd]
      exact ulm_eq_imp_cappedCard_eq hN₀_pos hp hk1 hk_lt.le hτQ hτT heq_ulm
    -- Split into the 3 cases on `(ratState H, ratState K)`!
    cases hrH : ratState H with
    | false =>
      -- **Case 2**: `ratState H = false` — matches `tors A N₀`!
      rw [addSubgroupIndex_tors_of_ratState_false A H K hH hK hrH,
        addSubgroupIndex_congr eT H K,
        addSubgroupIndex_K_capped hN₀_pos dvd_rfl hcap_gt ιT τT hτT H K]
      congr 2
      -- Show `prof.idx H K = (boundedCappedProfile N₀ cap ιT τT).idx H K`!
      have hrat1 : idxRat H K = some 1 := by simp [idxRat, hrH]
      have hblock_eq : ∀ p ∈ primeFactorsList N₀,
          (mkBlockB p).idx H K =
            (PrimeBlock.mk p (((List.range (vp p N₀)).map (· + 1)).map fun k =>
              (k, cappedCard {i : ιT // τT i = p ^ k} cap)) 0 0).idx H K := by
        intro p hp_mem
        have ⟨hp, hp_dvd⟩ := (mem_primeFactorsList_iff hN₀_pos p).1 hp_mem
        have he_pos : 1 ≤ vp p N₀ := (pow_dvd_iff_le_vp hp hN₀_pos.ne' 1).1 (by simpa using hp_dvd)
        have hzloc1 : idxZLoc p H K = some 1 := by
          unfold idxZLoc
          have hnone : zlocState p H = none :=
            (zlocState_eq_none_iff p H).2 ((ratState_eq_false_iff H).1 hrH)
          rw [hnone]
        have hpruf := idxPrufer_eq_idxZMod_of_ratState_false hp hL_pos hm_pos hH hK hrH
        have hoptPow_some : ∀ (a n : ℕ), optPow (some a) n = some (a ^ n) := fun a n => by
          cases n <;> simp [optPow]
        have hoptPow_zero : ∀ x, optPow x 0 = some 1 := fun _ => rfl
        unfold PrimeBlock.idx zmodListIdx
        simp only [mkBlockB, hzloc1, hpruf, hoptPow_some, hoptPow_zero, optMul, one_pow, one_mul, mul_one]
        congr 1
        have hrange_split : List.range (vp p N₀) = List.range (vp p N₀ - 1) ++ [vp p N₀ - 1] := by
          have : vp p N₀ = (vp p N₀ - 1) + 1 := by omega
          conv_lhs => rw [this, List.range_succ]
        rw [hrange_split, List.map_append, List.map_append, List.foldl_append]
        have hlast : vp p N₀ - 1 + 1 = vp p N₀ := by omega
        simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, hlast, pow_zero, mul_one]
        congr 1
        have hlist_eq : (((List.range (vp p N₀ - 1)).map (· + 1)).map fun k =>
            (k, cappedCard {i : ιQ // τQ i = p ^ k} cap)) =
          (((List.range (vp p N₀ - 1)).map (· + 1)).map fun k =>
            (k, cappedCard {i : ιT // τT i = p ^ k} cap)) := by
          refine List.map_congr_left fun k hk => ?_
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
          rw [List.mem_range] at hj
          rw [hulm p hp_mem (j + 1) (by omega) (by omega)]
        rw [hlist_eq]
      have hfold_eq : ∀ (acc : Option ℕ) (ps : List ℕ), (∀ p ∈ ps, p ∈ primeFactorsList N₀) →
          (ps.map mkBlockB).foldl (fun a b => optMul a (b.idx H K)) acc =
          (ps.map fun p => PrimeBlock.mk p (((List.range (vp p N₀)).map (· + 1)).map fun k =>
            (k, cappedCard {i : ιT // τT i = p ^ k} cap)) 0 0).foldl (fun a b => optMul a (b.idx H K)) acc := by
        intro acc ps hps
        induction ps generalizing acc with
        | nil => rfl
        | cons p rest ih =>
          simp only [List.map_cons, List.foldl_cons]
          rw [hblock_eq p (hps p (List.mem_cons_self ..))]
          exact ih _ fun q hq => hps q (List.mem_cons_of_mem _ hq)
      unfold Profile.idx boundedCappedProfile
      simp only [prof, ↓reduceIte, Bool.false_eq_true, hrat1]
      exact (hfold_eq (some 1) (primeFactorsList N₀) fun _ h => h).symm
    | true =>
      cases hrK : ratState K with
      | true =>
        -- **Case 1**: `ratState H = true, ratState K = true` — matches `A ⧸ N₀ A`!
        rw [addSubgroupIndex_quotient_of_ratState_true A H K hH hK hrH hrK,
          addSubgroupIndex_congr eQ H K,
          addSubgroupIndex_K_capped hN₀_pos dvd_rfl hcap_gt ιQ τQ hτQ H K]
        congr 2
        have hrat1 : idxRat H K = some 1 := by simp [idxRat, hrH, hrK]
        have hblock_eq : ∀ p ∈ primeFactorsList N₀,
            (mkBlockB p).idx H K =
              (PrimeBlock.mk p (((List.range (vp p N₀)).map (· + 1)).map fun k =>
                (k, cappedCard {i : ιQ // τQ i = p ^ k} cap)) 0 0).idx H K := by
          intro p hp_mem
          have ⟨hp, hp_dvd⟩ := (mem_primeFactorsList_iff hN₀_pos p).1 hp_mem
          have he_pos : 1 ≤ vp p N₀ := (pow_dvd_iff_le_vp hp hN₀_pos.ne' 1).1 (by simpa using hp_dvd)
          have hpruf1 : idxPrufer p H K = some 1 := by
            unfold idxPrufer
            rw [pruferState_eq_none_of_ratState_true hrH, pruferState_eq_none_of_ratState_true hrK]
          have hzloc := idxZLoc_eq_idxZMod_of_ratState_true hp hL_pos hm_pos hH hK hrH hrK
          have hoptPow_some : ∀ (a n : ℕ), optPow (some a) n = some (a ^ n) := fun a n => by
            cases n <;> simp [optPow]
          have hoptPow_zero : ∀ x, optPow x 0 = some 1 := fun _ => rfl
          unfold PrimeBlock.idx zmodListIdx
          simp only [mkBlockB, hpruf1, hzloc, hoptPow_some, hoptPow_zero, optMul, one_pow, mul_one]
          congr 1
          have hrange_split : List.range (vp p N₀) = List.range (vp p N₀ - 1) ++ [vp p N₀ - 1] := by
            have : vp p N₀ = (vp p N₀ - 1) + 1 := by omega
            conv_lhs => rw [this, List.range_succ]
          rw [hrange_split, List.map_append, List.map_append, List.foldl_append]
          have hlast : vp p N₀ - 1 + 1 = vp p N₀ := by omega
          simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, hlast, pow_zero, mul_one]
          rfl
        have hfold_eq : ∀ (acc : Option ℕ) (ps : List ℕ), (∀ p ∈ ps, p ∈ primeFactorsList N₀) →
            (ps.map mkBlockB).foldl (fun a b => optMul a (b.idx H K)) acc =
            (ps.map fun p => PrimeBlock.mk p (((List.range (vp p N₀)).map (· + 1)).map fun k =>
              (k, cappedCard {i : ιQ // τQ i = p ^ k} cap)) 0 0).foldl (fun a b => optMul a (b.idx H K)) acc := by
          intro acc ps hps
          induction ps generalizing acc with
          | nil => rfl
          | cons p rest ih =>
            simp only [List.map_cons, List.foldl_cons]
            rw [hblock_eq p (hps p (List.mem_cons_self ..))]
            exact ih _ fun q hq => hps q (List.mem_cons_of_mem _ hq)
        unfold Profile.idx boundedCappedProfile
        simp only [prof, ↓reduceIte, Bool.false_eq_true, hrat1]
        exact (hfold_eq (some 1) (primeFactorsList N₀) fun _ h => h).symm
      | false =>
        -- **Case 3**: `ratState H = true, ratState K = false` — both sides are `≥ M + 1`!
        have hLHS := addSubgroupIndex_ge_of_unbounded A H K hH hK hrH hrK hbdd
        have hprof_none : prof.idx H K = none := by
          unfold Profile.idx
          have hratN : idxRat H K = none := by simp [idxRat, hrH, hrK]
          simp only [prof, ↓reduceIte, hratN]
          have hfold_none : ∀ (bs : List PrimeBlock),
              bs.foldl (fun a b => optMul a (b.idx H K)) none = none := by
            intro bs; induction bs with | nil => rfl | cons _ _ ih => exact ih
          exact hfold_none _
        rw [hprof_none, min_eq_right hLHS]
        simp [optToENat]

theorem decideAGF_true_sound {φ : AGF} (ht : decideAGF φ = true)
    (A : Type) [AddCommGroup A] : φ.eval (A := A) (fun _ => 0) := by
  obtain ⟨prof, hprof, _, hiff⟩ := exists_matching_profile A φ
  rw [hiff]
  exact List.all_eq_true.1 ht prof hprof

/-! ### The computable, complete `SetDecisionProcedure` for abelian groups -/

/-- Computable decision procedure for the first-order theory of abelian groups. -/
def dp : SetDecisionProcedure
    {φ : addGroupLang.Sentence | ∀ (A : Type) [AddCommGroup A], A ⊨ φ} where
  run φ := some (decideAGF (toAGF φ))
  sound φ b h := by
    simp only [Option.some.injEq] at h
    subst h
    have henv : ∀ (A : Type) [AddCommGroup A], envOf (Fin.elim0 : Fin 0 → A) = fun _ => 0 := by
      intro A _; ext i; simp [envOf]
    cases hb : decideAGF (toAGF φ)
    · simp only [Bool.false_eq_true, iff_false]
      intro hall
      obtain ⟨A, instA, hnot⟩ := decideAGF_false_counterexample hb
      have hsat : A ⊨ φ := hall A
      have hreal : BoundedFormula.Realize (M := A) φ Empty.elim Fin.elim0 := by
        have h1 : BoundedFormula.Realize (M := A) φ (default : Empty → A) (default : Fin 0 → A) := hsat
        rwa [Subsingleton.elim (default : Empty → A) Empty.elim,
          Subsingleton.elim (default : Fin 0 → A) Fin.elim0] at h1
      have h0 : (toAGF φ).eval (A := A) (envOf Fin.elim0) := (toAGF_iff φ Fin.elim0).2 hreal
      rw [henv A] at h0
      exact hnot h0
    · simp only [iff_true]
      intro A _
      have h0 : (toAGF φ).eval (A := A) (envOf Fin.elim0) := by
        rw [henv A]
        exact decideAGF_true_sound hb A
      have hreal : BoundedFormula.Realize (M := A) φ Empty.elim Fin.elim0 := (toAGF_iff φ Fin.elim0).1 h0
      change BoundedFormula.Realize (M := A) φ (default : Empty → A) (default : Fin 0 → A)
      rwa [Subsingleton.elim (default : Empty → A) Empty.elim,
        Subsingleton.elim (default : Fin 0 → A) Fin.elim0]

theorem dp_isComplete : dp.IsComplete := fun _ => rfl

end Szmielew

end FODecide.AbelianGroups
