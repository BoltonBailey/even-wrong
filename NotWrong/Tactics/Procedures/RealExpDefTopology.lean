/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpCalculus

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Definable Topology and Definable Compactness in Models of `mwAxioms`

In any model `M` of `mwAxioms` (which includes the full Definable Completeness schema
`dedekindSentence`), this module develops the basic API for definable subsets `DefPred M n`
and proves:
1. Closure of `DefPred` under Boolean operations, quantifiers, and topological closure.
2. **`DefPred.nested_inter`**: Every definable decreasing family `{ K_t | t > 0 }` of nonempty
   closed bounded subsets of `M^n` has nonempty intersection.
3. **`DefPred.isClosed_proj`**: The coordinate projection of any definable closed bounded subset
   of `M^{n+k}` is closed in `M^n`.
4. **`DefPred.exists_min`**: Every definable continuous function attains its minimum on any
   nonempty definable closed bounded subset of `M^n`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language FODecide.Theories

section DefTopology

variable {M : Type*} [ringUnaryLang.Structure M]

/-- A predicate `P : (Fin n → M) → Prop` is **definable** in `M` if it is given by a
locally-closed `REForm` with parameters `zs : Fin m → M`. -/
def DefPred (M : Type*) [ringUnaryLang.Structure M] (n : ℕ) (P : (Fin n → M) → Prop) : Prop :=
  ∃ (m : ℕ) (φ : REForm) (_hlc : φ.lcAt (n + m) = true) (_hfv : φ.maxFVar = 0) (zs : Fin m → M),
    ∀ x : Fin n → M, P x ↔ φ.eval (fun _ => mZero) (List.ofFn x ++ List.ofFn zs)

/-- Helper: `List.ofFn (Fin.cons t x) = t :: List.ofFn x`. -/
private lemma list_ofFn_cons {α : Type*} {n : ℕ} (t : α) (x : Fin n → α) :
    List.ofFn (Fin.cons t x) = t :: List.ofFn x := by
  simp [List.ofFn_succ]

/-- Helper: `RETerm.eval` ignores elements appended past `k` when `t.lcAt k = true`. -/
private lemma reTerm_eval_append_of_lcAt (fenv : ℕ → M) (benv₁ benv₂ : List M) :
    ∀ (t : RETerm), t.lcAt benv₁.length = true →
      t.eval fenv (benv₁ ++ benv₂) = t.eval fenv benv₁
  | .bvar i, h => by
      simp only [RETerm.lcAt, decide_eq_true_eq] at h
      simp only [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | .fvar _, _ | .zero, _ | .one, _ => rfl
  | .add s t, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h
      simp only [RETerm.eval, reTerm_eval_append_of_lcAt fenv benv₁ benv₂ s h.1,
        reTerm_eval_append_of_lcAt fenv benv₁ benv₂ t h.2]
  | .mul s t, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h
      simp only [RETerm.eval, reTerm_eval_append_of_lcAt fenv benv₁ benv₂ s h.1,
        reTerm_eval_append_of_lcAt fenv benv₁ benv₂ t h.2]
  | .neg s, h => by simp only [RETerm.eval, reTerm_eval_append_of_lcAt fenv benv₁ benv₂ s h]
  | .exp s, h => by simp only [RETerm.eval, reTerm_eval_append_of_lcAt fenv benv₁ benv₂ s h]

/-- Helper: `REForm.eval` ignores elements appended past `k` when `φ.lcAt k = true`. -/
private lemma reForm_eval_append_of_lcAt (fenv : ℕ → M) :
    ∀ (φ : REForm) (benv₁ benv₂ : List M), φ.lcAt benv₁.length = true →
      (φ.eval fenv (benv₁ ++ benv₂) ↔ φ.eval fenv benv₁)
  | .bot, _, _, _ => Iff.rfl
  | .eq s t, benv₁, benv₂, h => by
      simp only [REForm.lcAt, Bool.and_eq_true] at h
      simp only [REForm.eval, reTerm_eval_append_of_lcAt fenv benv₁ benv₂ s h.1,
        reTerm_eval_append_of_lcAt fenv benv₁ benv₂ t h.2]
  | .imp φ₁ φ₂, benv₁, benv₂, h => by
      simp only [REForm.lcAt, Bool.and_eq_true] at h
      simp only [REForm.eval, reForm_eval_append_of_lcAt fenv φ₁ benv₁ benv₂ h.1,
        reForm_eval_append_of_lcAt fenv φ₂ benv₁ benv₂ h.2]
  | .all φ, benv₁, benv₂, h => by
      simp only [REForm.eval]
      refine forall_congr' fun a => ?_
      have hlen : (a :: benv₁).length = benv₁.length + 1 := rfl
      exact reForm_eval_append_of_lcAt fenv φ (a :: benv₁) benv₂ (hlen ▸ h)

private lemma reTerm_lcAt_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∀ (t : RETerm), t.lcAt k₁ = true → t.lcAt k₂ = true
  | .bvar i, h => by simp only [RETerm.lcAt, decide_eq_true_eq] at h ⊢; omega
  | .fvar _, _ | .zero, _ | .one, _ => rfl
  | .add s t, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨reTerm_lcAt_mono hk s h.1, reTerm_lcAt_mono hk t h.2⟩
  | .mul s t, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨reTerm_lcAt_mono hk s h.1, reTerm_lcAt_mono hk t h.2⟩
  | .neg s, h => reTerm_lcAt_mono hk s h
  | .exp s, h => reTerm_lcAt_mono hk s h

private lemma reForm_lcAt_mono :
    ∀ (φ : REForm) {k₁ k₂ : ℕ}, k₁ ≤ k₂ → φ.lcAt k₁ = true → φ.lcAt k₂ = true
  | .bot, _, _, _, _ => rfl
  | .eq s t, _, _, hk, h => by
      simp only [REForm.lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨reTerm_lcAt_mono hk s h.1, reTerm_lcAt_mono hk t h.2⟩
  | .imp φ₁ φ₂, _, _, hk, h => by
      simp only [REForm.lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨reForm_lcAt_mono φ₁ hk h.1, reForm_lcAt_mono φ₂ hk h.2⟩
  | .all φ, _, _, hk, h => reForm_lcAt_mono φ (Nat.add_le_add_right hk 1) h

lemma DefPred.iff {n : ℕ} {P Q : (Fin n → M) → Prop} (hPQ : ∀ x, P x ↔ Q x)
    (hP : DefPred M n P) : DefPred M n Q := by
  obtain ⟨m, φ, hlc, hfv, zs, h⟩ := hP
  exact ⟨m, φ, hlc, hfv, zs, fun x => (hPQ x).symm.trans (h x)⟩

lemma DefPred.not {n : ℕ} {P : (Fin n → M) → Prop} (hP : DefPred M n P) :
    DefPred M n (fun x => ¬ P x) := by
  obtain ⟨m, φ, hlc, hfv, zs, h⟩ := hP
  refine ⟨m, φ.not, REForm.lcAt_not hlc, ?_, zs, fun x => ?_⟩
  · simp [REForm.not, REForm.maxFVar, hfv]
  · rw [REForm.eval_not]; exact not_congr (h x)

/-- Helper: combine two parameter vectors `zs₁ : Fin m₁ → M`, `zs₂ : Fin m₂ → M` into `Fin (m₁ + m₂) → M`. -/
private def appendVec {α : Type*} {m₁ m₂ : ℕ} (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) : Fin (m₁ + m₂) → α :=
  Fin.append v₁ v₂

private lemma list_ofFn_appendVec {α : Type*} {m₁ m₂ : ℕ} (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) :
    List.ofFn (appendVec v₁ v₂) = List.ofFn v₁ ++ List.ofFn v₂ := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, appendVec]
    by_cases hi : i < m₁
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      have hidx : (⟨i, by simp at h₁; exact h₁⟩ : Fin (m₁ + m₂)) = Fin.castAdd m₂ ⟨i, hi⟩ := rfl
      rw [hidx, Fin.append_left]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp only [List.length_ofFn]
      have hi2 : i - m₁ < m₂ := by simp at h₁; omega
      have hidx : (⟨i, by simp at h₁; exact h₁⟩ : Fin (m₁ + m₂)) = Fin.natAdd m₁ ⟨i - m₁, hi2⟩ := by
        ext; simp; omega
      rw [hidx, Fin.append_right]

lemma DefPred.and {n : ℕ} {P Q : (Fin n → M) → Prop} (hP : DefPred M n P) (hQ : DefPred M n Q) :
    DefPred M n (fun x => P x ∧ Q x) := by
  obtain ⟨m₁, φ₁, hlc₁, hfv₁, zs₁, h₁⟩ := hP
  obtain ⟨m₂, φ₂, hlc₂, hfv₂, zs₂, h₂⟩ := hQ
  let φ₂' := φ₂.shift n m₁
  have hlc₁' : φ₁.lcAt (n + (m₁ + m₂)) = true :=
    reForm_lcAt_mono φ₁ (by omega) hlc₁
  have hlc₂' : φ₂'.lcAt (n + (m₁ + m₂)) = true := by
    have := REForm.lcAt_shift φ₂ n m₁ (n + m₂) hlc₂
    rwa [show n + m₂ + m₁ = n + (m₁ + m₂) by omega] at this
  have hfv₂' : φ₂'.maxFVar = 0 := by rw [REForm.maxFVar_shift]; exact hfv₂
  refine ⟨m₁ + m₂, φ₁.and φ₂', REForm.lcAt_and hlc₁' hlc₂', ?_, appendVec zs₁ zs₂, fun x => ?_⟩
  · simp [REForm.and, REForm.not, REForm.maxFVar, hfv₁, hfv₂']
  · rw [REForm.eval_and, list_ofFn_appendVec]
    have hp1 : φ₁.eval (fun _ => mZero) (List.ofFn x ++ (List.ofFn zs₁ ++ List.ofFn zs₂)) ↔ P x := by
      rw [h₁ x, ← List.append_assoc]
      have hlen : (List.ofFn x ++ List.ofFn zs₁).length = n + m₁ := by simp
      exact reForm_eval_append_of_lcAt (fun _ => mZero) φ₁ (List.ofFn x ++ List.ofFn zs₁) (List.ofFn zs₂)
        (hlen ▸ hlc₁)
    have hp2 : φ₂'.eval (fun _ => mZero) (List.ofFn x ++ (List.ofFn zs₁ ++ List.ofFn zs₂)) ↔ Q x := by
      have hsh := REForm.eval_shift (fun _ => mZero) φ₂ (List.ofFn x) (List.ofFn zs₁) (List.ofFn zs₂)
      simp only [List.length_ofFn, List.append_assoc] at hsh
      exact hsh.trans (h₂ x).symm
    exact ⟨fun ⟨a, b⟩ => ⟨hp1.mpr a, hp2.mpr b⟩, fun ⟨a, b⟩ => ⟨hp1.mp a, hp2.mp b⟩⟩

lemma DefPred.or {n : ℕ} {P Q : (Fin n → M) → Prop} (hP : DefPred M n P) (hQ : DefPred M n Q) :
    DefPred M n (fun x => P x ∨ Q x) := by
  have h := (hP.not.and hQ.not).not
  exact h.iff fun x => by tauto

lemma DefPred.exists_head {n : ℕ} {P : (Fin (n + 1) → M) → Prop} (hP : DefPred M (n + 1) P) :
    DefPred M n (fun x => ∃ t : M, P (Fin.cons t x)) := by
  obtain ⟨m, φ, hlc, hfv, zs, h⟩ := hP
  have hlc' : φ.lcAt (n + m + 1) = true := by rwa [show n + m + 1 = (n + 1) + m by omega]
  refine ⟨m, REForm.ex φ, REForm.lcAt_ex hlc', ?_, zs, fun x => ?_⟩
  · simp [REForm.ex, REForm.not, REForm.maxFVar, hfv]
  · rw [REForm.eval_ex]
    refine exists_congr fun t => ?_
    rw [h (Fin.cons t x), list_ofFn_cons, List.cons_append]

lemma DefPred.forall_head {n : ℕ} {P : (Fin (n + 1) → M) → Prop} (hP : DefPred M (n + 1) P) :
    DefPred M n (fun x => ∀ t : M, P (Fin.cons t x)) := by
  have h := (hP.not.exists_head).not
  exact h.iff fun x => by simp

lemma DefPred.top (n : ℕ) : DefPred M n (fun _ => True) := by
  refine ⟨0, REForm.top, by simp [REForm.top, REForm.lcAt], by simp [REForm.top, REForm.maxFVar],
    Fin.elim0, fun _ => by simp [REForm.top, REForm.eval]⟩

/-- Any `RETerm` relation `s ≤ t` on `Fin n → M` (with parameters `zs`) is definable. -/
lemma DefPred.le_terms (hM : ModelsMW M) {n m : ℕ} (s t : RETerm)
    (hs : s.lcAt (n + m) = true) (ht : t.lcAt (n + m) = true)
    (hfs : s.maxFVar = 0) (hft : t.maxFVar = 0) (zs : Fin m → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M n (fun x => s.eval (fun _ => mZero) (List.ofFn x ++ List.ofFn zs) ≤
      t.eval (fun _ => mZero) (List.ofFn x ++ List.ofFn zs)) := by
  letI := mwField hM; letI := mwLinearOrder hM
  refine ⟨m, REForm.leForm s t, REForm.lcAt_leForm hs ht, ?_, zs, fun x => ?_⟩
  · simp [REForm.leForm, REForm.ex, REForm.not, REForm.maxFVar, RETerm.maxFVar,
      RETerm.maxFVar_shift, hfs, hft]
  · exact (eval_leForm_mw hM (fun _ => mZero) (List.ofFn x ++ List.ofFn zs) s t).symm

/-- Coordinate inequality `x i ≤ x j` is definable. -/
lemma DefPred.coord_le (hM : ModelsMW M) {n : ℕ} (i j : Fin n) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M n (fun x => x i ≤ x j) := by
  letI := mwField hM; letI := mwLinearOrder hM
  have h := DefPred.le_terms hM (n := n) (m := 0) (.bvar i.1) (.bvar j.1)
    (by simp [RETerm.lcAt, i.2]) (by simp [RETerm.lcAt, j.2]) rfl rfl Fin.elim0
  refine h.iff fun x => ?_
  have hi : (RETerm.bvar i.1).eval (fun _ => mZero) (List.ofFn x ++ List.ofFn Fin.elim0) = x i := by
    simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2]
  have hj : (RETerm.bvar j.1).eval (fun _ => mZero) (List.ofFn x ++ List.ofFn Fin.elim0) = x j := by
    simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.2]
  rw [hi, hj]

/-- Coordinate bound `|x i - c| ≤ r` (or `|x i - x j| ≤ x k`) is definable. -/
lemma DefPred.abs_sub_le_coord (hM : ModelsMW M) {n : ℕ} (i j k : Fin n) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M n (fun x => |x i - x j| ≤ x k) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have h1 := DefPred.le_terms hM (n := n) (m := 0)
    (.add (.bvar i.1) (.neg (.bvar j.1))) (.bvar k.1)
    (by simp [RETerm.lcAt, i.2, j.2]) (by simp [RETerm.lcAt, k.2]) rfl rfl Fin.elim0
  have h2 := DefPred.le_terms hM (n := n) (m := 0)
    (.add (.bvar j.1) (.neg (.bvar i.1))) (.bvar k.1)
    (by simp [RETerm.lcAt, i.2, j.2]) (by simp [RETerm.lcAt, k.2]) rfl rfl Fin.elim0
  refine (h1.and h2).iff fun x => ?_
  have hget : ∀ l : Fin n,
      (RETerm.bvar l.1).eval (fun _ => mZero) (List.ofFn x ++ List.ofFn Fin.elim0) = x l := fun l => by
    simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn, l.2]
  have he1 : (RETerm.add (.bvar i.1) (.neg (.bvar j.1))).eval (fun _ => mZero)
      (List.ofFn x ++ List.ofFn Fin.elim0) = x i - x j := by
    change mAdd _ (mNeg _) = _
    rw [hget i, hget j]; change x i + (-x j) = x i - x j; ring
  have he2 : (RETerm.add (.bvar j.1) (.neg (.bvar i.1))).eval (fun _ => mZero)
      (List.ofFn x ++ List.ofFn Fin.elim0) = -(x i - x j) := by
    change mAdd _ (mNeg _) = _
    rw [hget i, hget j]; change x j + (-x i) = -(x i - x j); ring
  rw [he1, he2, hget k, abs_le]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by linarith, a⟩
  · rintro ⟨a, b⟩; exact ⟨b, by linarith⟩

/-- `0 < x 0` is definable on `Fin (n + 1) → M`. -/
lemma DefPred.head_pos (hM : ModelsMW M) {n : ℕ} :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M (n + 1) (fun x => (0 : M) < x 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  have hle := DefPred.le_terms hM (n := n + 1) (m := 0) (.bvar 0) .zero
    (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
  refine hle.not.iff fun x => ?_
  have h0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn x ++ List.ofFn Fin.elim0) = x 0 := by
    simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hz : RETerm.zero.eval (fun _ => mZero) (List.ofFn x ++ List.ofFn Fin.elim0) = (0 : M) := rfl
  rw [h0, hz, not_le]

/-- Helper: reindex bound variables `[d, d+m)` via `f : Fin m → Fin n` in an `RETerm`. -/
private def reindexTerm {n m : ℕ} (f : Fin m → Fin n) (d : ℕ) : RETerm → RETerm
  | .bvar l =>
      if hl : l < d then .bvar l
      else if hl2 : l - d < m then .bvar (d + (f ⟨l - d, hl2⟩).1)
      else .bvar (d + n + (l - d - m))
  | .fvar c => .fvar c
  | .zero => .zero
  | .one => .one
  | .add a b => .add (reindexTerm f d a) (reindexTerm f d b)
  | .mul a b => .mul (reindexTerm f d a) (reindexTerm f d b)
  | .neg a => .neg (reindexTerm f d a)
  | .exp a => .exp (reindexTerm f d a)

/-- Helper: reindex bound variables `[d, d+m)` via `f : Fin m → Fin n` in an `REForm`. -/
private def reindexForm {n m : ℕ} (f : Fin m → Fin n) (d : ℕ) : REForm → REForm
  | .bot => .bot
  | .eq s t => .eq (reindexTerm f d s) (reindexTerm f d t)
  | .imp ψ₁ ψ₂ => .imp (reindexForm f d ψ₁) (reindexForm f d ψ₂)
  | .all ψ => .all (reindexForm f (d + 1) ψ)

private lemma lcAt_reindexTerm {n m k : ℕ} (f : Fin m → Fin n) (d : ℕ) :
    ∀ (t : RETerm), t.lcAt (d + m + k) = true → (reindexTerm f d t).lcAt (d + n + k) = true
  | .bvar l, ht => by
      simp only [reindexTerm, RETerm.lcAt, decide_eq_true_eq] at ht ⊢
      split_ifs with h1 h2
      · simp [RETerm.lcAt]; omega
      · simp [RETerm.lcAt]; have := (f ⟨l - d, h2⟩).2; omega
      · simp [RETerm.lcAt]; omega
  | .fvar _, _ | .zero, _ | .one, _ => rfl
  | .add a b, ht => by
      simp only [reindexTerm, RETerm.lcAt, Bool.and_eq_true] at ht ⊢
      exact ⟨lcAt_reindexTerm f d a ht.1, lcAt_reindexTerm f d b ht.2⟩
  | .mul a b, ht => by
      simp only [reindexTerm, RETerm.lcAt, Bool.and_eq_true] at ht ⊢
      exact ⟨lcAt_reindexTerm f d a ht.1, lcAt_reindexTerm f d b ht.2⟩
  | .neg a, ht => lcAt_reindexTerm f d a ht
  | .exp a, ht => lcAt_reindexTerm f d a ht

private lemma maxFVar_reindexTerm {n m : ℕ} (f : Fin m → Fin n) (d : ℕ) :
    ∀ (t : RETerm), t.maxFVar = 0 → (reindexTerm f d t).maxFVar = 0
  | .bvar l, _ => by simp only [reindexTerm]; split_ifs <;> rfl
  | .fvar _, ht => by simp [RETerm.maxFVar] at ht
  | .zero, _ | .one, _ => rfl
  | .add a b, ht => by
      simp only [reindexTerm, RETerm.maxFVar, Nat.max_eq_zero_iff] at ht ⊢
      exact ⟨maxFVar_reindexTerm f d a ht.1, maxFVar_reindexTerm f d b ht.2⟩
  | .mul a b, ht => by
      simp only [reindexTerm, RETerm.maxFVar, Nat.max_eq_zero_iff] at ht ⊢
      exact ⟨maxFVar_reindexTerm f d a ht.1, maxFVar_reindexTerm f d b ht.2⟩
  | .neg a, ht => maxFVar_reindexTerm f d a ht
  | .exp a, ht => maxFVar_reindexTerm f d a ht

private lemma eval_reindexTerm {n m k : ℕ} (f : Fin m → Fin n) (zs : Fin k → M) (x : Fin n → M)
    (d : ℕ) (pre : List M) (hpre : pre.length = d) :
    ∀ (t : RETerm),
      (reindexTerm f d t).eval (fun _ => mZero) (pre ++ List.ofFn x ++ List.ofFn zs) =
        t.eval (fun _ => mZero) (pre ++ List.ofFn (fun i => x (f i)) ++ List.ofFn zs)
  | .bvar l => by
      simp only [reindexTerm]
      split_ifs with h1 h2
      · simp only [RETerm.eval, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      · simp only [RETerm.eval, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp [(f ⟨l - d, h2⟩).2]), List.getElem?_ofFn,
          dif_pos (f ⟨l - d, h2⟩).2]
        rw [List.getElem?_append_right (by omega), hpre,
          List.getElem?_append_left (by simp [h2]), List.getElem?_ofFn, dif_pos h2]
      · simp only [RETerm.eval, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_right (by omega), hpre,
          show d + n + (l - d - m) - d = n + (l - d - m) by omega,
          List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
        rw [List.getElem?_append_right (by omega), hpre,
          List.getElem?_append_right (by simp; omega), List.length_ofFn]
  | .fvar _ | .zero | .one => rfl
  | .add a b => by
      simp only [reindexTerm, RETerm.eval, eval_reindexTerm f zs x d pre hpre a,
        eval_reindexTerm f zs x d pre hpre b]
  | .mul a b => by
      simp only [reindexTerm, RETerm.eval, eval_reindexTerm f zs x d pre hpre a,
        eval_reindexTerm f zs x d pre hpre b]
  | .neg a => by simp only [reindexTerm, RETerm.eval, eval_reindexTerm f zs x d pre hpre a]
  | .exp a => by simp only [reindexTerm, RETerm.eval, eval_reindexTerm f zs x d pre hpre a]

private lemma lcAt_reindexForm {n m k : ℕ} (f : Fin m → Fin n) :
    ∀ (ψ : REForm) (d : ℕ), ψ.lcAt (d + m + k) = true → (reindexForm f d ψ).lcAt (d + n + k) = true
  | .bot, _, _ => rfl
  | .eq s t, d, hst => by
      simp only [reindexForm, REForm.lcAt, Bool.and_eq_true] at hst ⊢
      exact ⟨lcAt_reindexTerm f d s hst.1, lcAt_reindexTerm f d t hst.2⟩
  | .imp ψ₁ ψ₂, d, h12 => by
      simp only [reindexForm, REForm.lcAt, Bool.and_eq_true] at h12 ⊢
      exact ⟨lcAt_reindexForm f ψ₁ d h12.1, lcAt_reindexForm f ψ₂ d h12.2⟩
  | .all ψ, d, hψ => by
      simp only [reindexForm, REForm.lcAt] at hψ ⊢
      have := lcAt_reindexForm f ψ (d + 1) (by rwa [show d + 1 + m + k = d + m + k + 1 by omega])
      rwa [show d + 1 + n + k = d + n + k + 1 by omega] at this

private lemma maxFVar_reindexForm {n m : ℕ} (f : Fin m → Fin n) :
    ∀ (ψ : REForm) (d : ℕ), ψ.maxFVar = 0 → (reindexForm f d ψ).maxFVar = 0
  | .bot, _, _ => rfl
  | .eq s t, d, hst => by
      simp only [reindexForm, REForm.maxFVar, Nat.max_eq_zero_iff] at hst ⊢
      exact ⟨maxFVar_reindexTerm f d s hst.1, maxFVar_reindexTerm f d t hst.2⟩
  | .imp ψ₁ ψ₂, d, h12 => by
      simp only [reindexForm, REForm.maxFVar, Nat.max_eq_zero_iff] at h12 ⊢
      exact ⟨maxFVar_reindexForm f ψ₁ d h12.1, maxFVar_reindexForm f ψ₂ d h12.2⟩
  | .all ψ, d, hψ => maxFVar_reindexForm f ψ (d + 1) hψ

private lemma eval_reindexForm {n m k : ℕ} (f : Fin m → Fin n) (zs : Fin k → M) (x : Fin n → M) :
    ∀ (ψ : REForm) (d : ℕ) (pre : List M), pre.length = d →
      ((reindexForm f d ψ).eval (fun _ => mZero) (pre ++ List.ofFn x ++ List.ofFn zs) ↔
        ψ.eval (fun _ => mZero) (pre ++ List.ofFn (fun i => x (f i)) ++ List.ofFn zs))
  | .bot, _, _, _ => Iff.rfl
  | .eq s t, d, pre, hpre => by
      simp only [reindexForm, REForm.eval, eval_reindexTerm f zs x d pre hpre]
  | .imp ψ₁ ψ₂, d, pre, hpre => by
      simp only [reindexForm, REForm.eval, eval_reindexForm f zs x ψ₁ d pre hpre,
        eval_reindexForm f zs x ψ₂ d pre hpre]
  | .all ψ, d, pre, hpre => by
      simp only [reindexForm, REForm.eval]
      refine forall_congr' fun a => ?_
      have := eval_reindexForm f zs x ψ (d + 1) (a :: pre) (by simp [hpre])
      simpa only [List.cons_append] using this

/-- Preimage of a `DefPred M m` under any coordinate map `f : Fin m → Fin n` is `DefPred M n`. -/
lemma DefPred.comp_fin {n m : ℕ} (f : Fin m → Fin n) {P : (Fin m → M) → Prop}
    (hP : DefPred M m P) : DefPred M n (fun x => P (fun i => x (f i))) := by
  obtain ⟨k, φ, hlc, hfv, zs, h⟩ := hP
  refine ⟨k, reindexForm f 0 φ, ?_, maxFVar_reindexForm f φ 0 hfv, zs, fun x => ?_⟩
  · have := lcAt_reindexForm (k := k) f φ 0 (by simpa using hlc)
    simpa using this
  · have hev := eval_reindexForm f zs x φ 0 [] rfl
    simp only [List.nil_append] at hev
    exact (h (fun i => x (f i))).trans hev.symm

/-- Existential quantification over a vector `z : Fin k → M` preserves `DefPred`. -/
lemma DefPred.exists_vec : ∀ (k d : ℕ) {Q : (Fin (k + d) → M) → Prop}, DefPred M (k + d) Q →
    DefPred M d (fun v => ∃ z : Fin k → M, Q (Fin.append z v))
  | 0, d, Q, hQ => by
      refine (hQ.comp_fin (fun i : Fin (0 + d) => finCongr (Nat.zero_add d) i)).iff fun v => ?_
      have heq : ∀ z : Fin 0 → M, Fin.append z v = fun i : Fin (0 + d) => v (finCongr (Nat.zero_add d) i) := fun z => by
        ext i
        have hi : i = Fin.natAdd 0 (finCongr (Nat.zero_add d) i) := by ext; simp
        conv_lhs => rw [hi]
        exact Fin.append_right z v (finCongr (Nat.zero_add d) i)
      exact ⟨fun h => ⟨Fin.elim0, by rw [heq]; exact h⟩, fun ⟨z, hz⟩ => by rwa [heq] at hz⟩
  | k + 1, d, Q, hQ => by
      let re : Fin (k + 1 + d) → Fin (k + d + 1) := fun i =>
        if h0 : i.1 = 0 then 0 else Fin.succ ⟨i.1 - 1, by omega⟩
      have h1 : DefPred M (k + d) (fun w => ∃ a : M, Q (fun i => (Fin.cons a w : Fin (k + d + 1) → M) (re i))) :=
        (hQ.comp_fin re).exists_head
      have happ_cons : ∀ (a : M) (z : Fin k → M) (v : Fin d → M),
          Fin.append (Fin.cons a z) v = fun i => (Fin.cons a (Fin.append z v) : Fin (k + d + 1) → M) (re i) := by
        intro a z v; ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]
          refine Fin.cases ?_ (fun j' => ?_) j
          · have h0 : re (Fin.castAdd d (0 : Fin (k + 1))) = 0 := by dsimp only [re]; rfl
            rw [h0, Fin.cons_zero, Fin.cons_zero]
          · have hre : re (Fin.castAdd d j'.succ) = Fin.succ (Fin.castAdd d j') := by
              simp [re]; rfl
            rw [hre, Fin.cons_succ, Fin.cons_succ, Fin.append_left]
        · rw [Fin.append_right]
          have hne : (Fin.natAdd (k + 1) j).1 ≠ 0 := by simp
          have hre : re (Fin.natAdd (k + 1) j) = Fin.succ (Fin.natAdd k j) := by
            simp only [re, hne, ↓reduceDIte]
            congr 1; ext; simp
          rw [hre, Fin.cons_succ, Fin.append_right]
      refine (DefPred.exists_vec k d h1).iff fun v => ?_
      constructor
      · rintro ⟨z, a, ha⟩
        exact ⟨Fin.cons a z, by rw [happ_cons]; exact ha⟩
      · rintro ⟨z, hz⟩
        refine ⟨fun i => z i.succ, z 0, ?_⟩
        have hcons : Fin.cons (z 0) (fun i => z i.succ) = z := Fin.cons_self_tail z
        rw [← happ_cons, hcons]; exact hz

/-- Definable completeness: any nonempty bounded-above 1D `DefPred` has a least upper bound. -/
theorem DefPred.exists_lub (hM : ModelsMW M) {P : (Fin 1 → M) → Prop} (hP : DefPred M 1 P) :
    letI := mwField hM; letI := mwLinearOrder hM
    ({ x : M | P (fun _ => x) }).Nonempty → BddAbove { x : M | P (fun _ => x) } →
    ∃ s : M, IsLUB { x : M | P (fun _ => x) } s := by
  letI := mwField hM; letI := mwLinearOrder hM
  obtain ⟨m, φ, hlc, hfv, zs, h⟩ := hP
  intro hne hbdd
  have hlc' : φ.lcAt (m + 1) = true := by rwa [Nat.add_comm] at hlc
  have hset : { x : M | P (fun _ => x) } = { x : M | φ.eval (fun _ => 0) (x :: List.ofFn zs) } := by
    ext x
    change P (fun _ => x) ↔ φ.eval (fun _ => mZero) (x :: List.ofFn zs)
    simp only [h (fun _ => x), List.ofFn_succ, List.ofFn_zero, List.singleton_append]
  rw [hset] at hne hbdd ⊢
  exact mw_dedekind hM m φ hlc' hfv zs hne hbdd

/-- Definable completeness: any nonempty bounded-below 1D `DefPred` has a greatest lower bound. -/
theorem DefPred.exists_glb (hM : ModelsMW M) {P : (Fin 1 → M) → Prop} (hP : DefPred M 1 P) :
    letI := mwField hM; letI := mwLinearOrder hM
    ({ x : M | P (fun _ => x) }).Nonempty → BddBelow { x : M | P (fun _ => x) } →
    ∃ s : M, IsGLB { x : M | P (fun _ => x) } s := by
  letI := mwField hM; letI := mwLinearOrder hM
  obtain ⟨m, φ, hlc, hfv, zs, h⟩ := hP
  intro hne hbdd
  have hlc' : φ.lcAt (m + 1) = true := by rwa [Nat.add_comm] at hlc
  have hset : { x : M | P (fun _ => x) } = { x : M | φ.eval (fun _ => 0) (x :: List.ofFn zs) } := by
    ext x
    change P (fun _ => x) ↔ φ.eval (fun _ => mZero) (x :: List.ofFn zs)
    simp only [h (fun _ => x), List.ofFn_succ, List.ofFn_zero, List.singleton_append]
  rw [hset] at hne hbdd ⊢
  exact mw_dedekind_glb hM m φ hlc' hfv zs hne hbdd

/-- A subset `S ⊆ (Fin n → M)` is **closed** (in the box/order topology on `M^n`). -/
def IsDefClosed (hM : ModelsMW M) {n : ℕ} (S : (Fin n → M) → Prop) : Prop :=
  letI := mwField hM; letI := mwLinearOrder hM
  ∀ x : Fin n → M, (∀ ε : M, 0 < ε → ∃ y : Fin n → M, S y ∧ ∀ i : Fin n, |y i - x i| ≤ ε) → S x

/-- **Definable Nested Intersection Theorem (Definable Compactness)**:
In any model `M ⊨ mwAxioms`, for any definable decreasing family `K : M → (Fin n → M) → Prop`
such that for every `t > 0`, `K t` is nonempty, closed, and contained in `[-R, R]^n`,
the intersection `⋂_{t > 0} K t` is nonempty! -/
theorem DefPred.nested_inter (hM : ModelsMW M) :
    ∀ (n : ℕ) (K : M → (Fin n → M) → Prop),
      letI := mwField hM; letI := mwLinearOrder hM
      DefPred M (n + 1) (fun v => K (v 0) (fun i => v i.succ)) →
      (∀ t s : M, 0 < t → t ≤ s → ∀ x, K t x → K s x) →
      (∀ t : M, 0 < t → ∃ x, K t x) →
      (∀ t : M, 0 < t → IsDefClosed hM (K t)) →
      (∃ R : M, ∀ t : M, 0 < t → ∀ x, K t x → ∀ i : Fin n, |x i| ≤ R) →
      ∃ x : Fin n → M, ∀ t : M, 0 < t → K t x := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro n
  induction n with
  | zero =>
      intro K _ _ hne _ _
      refine ⟨Fin.elim0, fun t ht => ?_⟩
      obtain ⟨x, hx⟩ := hne t ht
      rwa [Subsingleton.elim x Fin.elim0] at hx
  | succ n ih =>
      intro K hK_def hK_dec hK_ne hK_cl ⟨R, hR⟩
      -- For each `t > 0`, `a t := glb { y₀ | ∃ y', K t (Fin.cons y₀ y') }`!
      -- Define `S_proj : M → M → Prop := fun t y₀ => ∃ y', K t (Fin.cons y₀ y')`!
      have hS_def : DefPred M 2 (fun v => ∃ y' : Fin n → M, K (v 0) (Fin.cons (v 1) y')) := by
        let reidx : Fin (n + 1 + 1) → Fin (n + 2) := fun i =>
          if h0 : i.1 = 0 then ⟨n, by omega⟩
          else if h1 : i.1 = 1 then ⟨n + 1, by omega⟩
          else ⟨i.1 - 2, by omega⟩
        have hK_re : DefPred M (n + 2) (fun w => K (w ⟨n, by omega⟩) (Fin.cons (w ⟨n + 1, by omega⟩) (fun j => w ⟨j.1, by omega⟩))) := by
          refine (hK_def.comp_fin reidx).iff fun w => ?_
          dsimp only
          have h0 : w (reidx 0) = w ⟨n, by omega⟩ := rfl
          rw [h0, iff_iff_eq]; congr 1; ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · rfl
          · simp [reidx]
        refine (DefPred.exists_vec n 2 hK_re).iff fun v => ?_
        refine exists_congr fun y' => ?_
        have h1 : Fin.append y' v ⟨n, by omega⟩ = v 0 := by
          have : (⟨n, by omega⟩ : Fin (n + 2)) = Fin.natAdd n 0 := by ext; simp
          rw [this]; exact Fin.append_right y' v 0
        have h2 : Fin.append y' v ⟨n + 1, by omega⟩ = v 1 := by
          have : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.natAdd n 1 := by ext; simp
          rw [this]; exact Fin.append_right y' v 1
        have h3 : (fun j : Fin n => Fin.append y' v ⟨j.1, by omega⟩) = y' := by
          ext j
          have : (⟨j.1, by omega⟩ : Fin (n + 2)) = Fin.castAdd 2 j := rfl
          rw [this]; exact Fin.append_left y' v j
        rw [h1, h2, h3]
      -- Define `A : (Fin 1 → M) → Prop` = `{ a | ∃ t > 0, ∀ y₀, (∃ y', K t (Fin.cons y₀ y')) → a ≤ y₀ }`!
      -- Notice `A` is the set of ALL lower bounds of `{ y₀ | ∃ y', K t (Fin.cons y₀ y') }` for some `t > 0`!
      -- Its supremum `x₀ := lub A` is the limit `sup_{t > 0} inf_x₀(K t)` — without even needing `a t` as a function!
      have hA_def : DefPred M 1 (fun v => ∃ t : M, 0 < t ∧
          ∀ y₀ : M, (∃ y' : Fin n → M, K t (Fin.cons y₀ y')) → v 0 ≤ y₀) := by
        have h1 : DefPred M 3 (fun w => (∃ y' : Fin n → M, K (w 1) (Fin.cons (w 0) y')) → w 2 ≤ w 0) := by
          have hS' : DefPred M 3 (fun w => ∃ y' : Fin n → M, K (w 1) (Fin.cons (w 0) y')) :=
            (hS_def.comp_fin ![1, 0]).iff fun w => by rfl
          have hle : DefPred M 3 (fun w => w 2 ≤ w 0) := DefPred.coord_le hM 2 0
          exact (hS'.not.or hle).iff fun w => imp_iff_not_or.symm
        have h2 : DefPred M 2 (fun w => ∀ y₀ : M, (∃ y' : Fin n → M, K (w 0) (Fin.cons y₀ y')) → w 1 ≤ y₀) :=
          h1.forall_head
        have hpos : DefPred M 2 (fun w => (0 : M) < w 0) := DefPred.head_pos hM
        exact (hpos.and h2).exists_head
      have hA_ne : ({ a : M | ∃ t : M, 0 < t ∧ ∀ y₀, (∃ y', K t (Fin.cons y₀ y')) → a ≤ y₀ }).Nonempty := by
        refine ⟨-R, 1, zero_lt_one, fun y₀ ⟨y', hy'⟩ => ?_⟩
        exact (abs_le.mp (hR 1 zero_lt_one (Fin.cons y₀ y') hy' 0)).1
      have hA_bdd : BddAbove { a : M | ∃ t : M, 0 < t ∧ ∀ y₀, (∃ y', K t (Fin.cons y₀ y')) → a ≤ y₀ } := by
        refine ⟨R, fun a ⟨t, ht, ha⟩ => ?_⟩
        obtain ⟨x, hx⟩ := hK_ne t ht
        have hx0 : a ≤ x 0 := ha (x 0) ⟨fun i => x i.succ, by
          have : Fin.cons (x 0) (fun i => x i.succ) = x := Fin.cons_self_tail x
          rwa [this]⟩
        exact le_trans hx0 (abs_le.mp (hR t ht x hx 0)).2
      obtain ⟨x₀, hx₀_lub⟩ := hA_def.exists_lub hM hA_ne hA_bdd
      -- Key property of `x₀`: for every `t > 0`, `∃ y₀ y', |y₀ - x₀| ≤ t ∧ K t (Fin.cons y₀ y')`!
      have hx₀_approx : ∀ t : M, 0 < t → ∃ (y₀ : M) (y' : Fin n → M), |y₀ - x₀| ≤ t ∧ K t (Fin.cons y₀ y') := by
        intro t ht
        -- Since `x₀` is the LUB of `A`, `x₀ - t` is NOT an upper bound of `A`, so `∃ s > 0, x₀ - t < a_s`!
        have hnot_ub : ¬ (∀ a ∈ { a : M | ∃ s : M, 0 < s ∧ ∀ y₀, (∃ y', K s (Fin.cons y₀ y')) → a ≤ y₀ }, a ≤ x₀ - t) := by
          intro hub
          have hle := hx₀_lub.2 hub
          linarith
        push Not at hnot_ub
        obtain ⟨a, ⟨s, hs, ha_lb⟩, ha_gt⟩ := hnot_ub
        let r : M := min s t
        have hr_pos : 0 < r := lt_min hs ht
        -- Since `x₀ + t ∉ A`, `x₀ + t` is NOT a lower bound of `{ y₀ | ∃ y', K r (Fin.cons y₀ y') }`!
        have hnot_lb : ¬ (∀ y₀, (∃ y', K r (Fin.cons y₀ y')) → x₀ + t ≤ y₀) := by
          intro hlb
          have hmem : x₀ + t ∈ { a : M | ∃ s : M, 0 < s ∧ ∀ y₀, (∃ y', K s (Fin.cons y₀ y')) → a ≤ y₀ } :=
            ⟨r, hr_pos, hlb⟩
          have hle := hx₀_lub.1 hmem
          linarith
        push Not at hnot_lb
        obtain ⟨y₀, ⟨y', hy'⟩, hy₀_lt⟩ := hnot_lb
        have hy'_s : K s (Fin.cons y₀ y') := hK_dec r s hr_pos (min_le_left s t) _ hy'
        have hy'_t : K t (Fin.cons y₀ y') := hK_dec r t hr_pos (min_le_right s t) _ hy'
        have hy₀_ge : a ≤ y₀ := ha_lb y₀ ⟨y', hy'_s⟩
        refine ⟨y₀, y', abs_le.mpr ⟨by linarith, by linarith⟩, hy'_t⟩
      -- Define the closed definable decreasing family `K' : M → (Fin n → M) → Prop`:
      -- `K' t y' := ∀ ε > 0, ∃ z₀ z', |z₀ - x₀| ≤ t ∧ (∀ i, |z' i - y' i| ≤ ε) ∧ K t (Fin.cons z₀ z')`!
      let K' : M → (Fin n → M) → Prop := fun t y' =>
        ∀ ε : M, 0 < ε → ∃ (z₀ : M) (z' : Fin n → M),
          |z₀ - x₀| ≤ t ∧ (∀ i : Fin n, |z' i - y' i| ≤ ε) ∧ K t (Fin.cons z₀ z')
      have hK'_def : DefPred M (n + 1) (fun v => K' (v 0) (fun i => v i.succ)) := by
        have hbody : DefPred M (n + (n + 3)) (fun w =>
            |w ⟨n, by omega⟩ - x₀| ≤ w ⟨n + 2, by omega⟩ ∧
            (∀ i : Fin n, |w ⟨i.1, by omega⟩ - w ⟨n + 3 + i.1, by omega⟩| ≤ w ⟨n + 1, by omega⟩) ∧
            K (w ⟨n + 2, by omega⟩) (Fin.cons (w ⟨n, by omega⟩) (fun i => w ⟨i.1, by omega⟩))) := by
          have h1 : DefPred M (n + (n + 3)) (fun w => |w ⟨n, by omega⟩ - x₀| ≤ w ⟨n + 2, by omega⟩) := by
            have ha := DefPred.le_terms hM (n := n + (n + 3)) (m := 1)
              (.add (.bvar n) (.neg (.bvar (n + (n + 3))))) (.bvar (n + 2))
              (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => x₀)
            have hb := DefPred.le_terms hM (n := n + (n + 3)) (m := 1)
              (.add (.bvar (n + (n + 3))) (.neg (.bvar n))) (.bvar (n + 2))
              (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => x₀)
            refine (ha.and hb).iff fun w => ?_
            have hget : ∀ (l : ℕ) (hl : l < n + (n + 3)),
                (RETerm.bvar l).eval (fun _ => mZero) (List.ofFn w ++ List.ofFn (fun _ : Fin 1 => x₀)) = w ⟨l, hl⟩ := fun l hl => by
              simp only [RETerm.eval, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hl), List.getElem?_ofFn, dif_pos hl]
              rfl
            have hgetx0 : (RETerm.bvar (n + (n + 3))).eval (fun _ => mZero)
                (List.ofFn w ++ List.ofFn (fun _ : Fin 1 => x₀)) = x₀ := by
              simp only [RETerm.eval, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self,
                List.getElem?_ofFn, dif_pos Nat.zero_lt_one]
              rfl
            have he1 : (RETerm.add (.bvar n) (.neg (.bvar (n + (n + 3))))).eval (fun _ => mZero)
                (List.ofFn w ++ List.ofFn (fun _ : Fin 1 => x₀)) = w ⟨n, by omega⟩ - x₀ := by
              change mAdd _ (mNeg _) = _; rw [hget n (by omega), hgetx0]
              change w ⟨n, by omega⟩ + (-x₀) = w ⟨n, by omega⟩ - x₀; ring
            have he2 : (RETerm.add (.bvar (n + (n + 3))) (.neg (.bvar n))).eval (fun _ => mZero)
                (List.ofFn w ++ List.ofFn (fun _ : Fin 1 => x₀)) = -(w ⟨n, by omega⟩ - x₀) := by
              change mAdd _ (mNeg _) = _; rw [hget n (by omega), hgetx0]
              change x₀ + (-w ⟨n, by omega⟩) = -(w ⟨n, by omega⟩ - x₀); ring
            rw [he1, he2, hget (n + 2) (by omega), abs_le]
            exact ⟨fun ⟨a, b⟩ => ⟨by linarith, a⟩, fun ⟨a, b⟩ => ⟨b, by linarith⟩⟩
          have h2 : DefPred M (n + (n + 3)) (fun w =>
              ∀ i : Fin n, |w ⟨i.1, by omega⟩ - w ⟨n + 3 + i.1, by omega⟩| ≤ w ⟨n + 1, by omega⟩) := by
            have hfin : ∀ (s : Finset (Fin n)), DefPred M (n + (n + 3)) (fun w =>
                ∀ i ∈ s, |w ⟨i.1, by omega⟩ - w ⟨n + 3 + i.1, by omega⟩| ≤ w ⟨n + 1, by omega⟩) := fun s => by
              induction s using Finset.induction_on with
              | empty => exact (DefPred.top _).iff fun _ => by simp
              | insert a s ha ihs =>
                  have ha_def := DefPred.abs_sub_le_coord hM (n := n + (n + 3))
                    ⟨a.1, by omega⟩ ⟨n + 3 + a.1, by omega⟩ ⟨n + 1, by omega⟩
                  exact (ha_def.and ihs).iff fun w => by simp [Finset.forall_mem_insert]
            exact (hfin Finset.univ).iff fun w => by simp
          have h3 : DefPred M (n + (n + 3)) (fun w =>
              K (w ⟨n + 2, by omega⟩) (Fin.cons (w ⟨n, by omega⟩) (fun i => w ⟨i.1, by omega⟩))) := by
            let f : Fin (n + 1 + 1) → Fin (n + (n + 3)) := fun i =>
              if h0 : i.1 = 0 then ⟨n + 2, by omega⟩
              else if h1 : i.1 = 1 then ⟨n, by omega⟩
              else ⟨i.1 - 2, by omega⟩
            refine (hK_def.comp_fin f).iff fun w => ?_
            dsimp only
            have hf0 : w (f 0) = w ⟨n + 2, by omega⟩ := rfl
            rw [hf0, iff_iff_eq]; congr 1; ext i
            refine Fin.cases rfl (fun j => by simp [f]) i
          exact h1.and (h2.and h3)
        have hstep1 := (DefPred.exists_vec n (n + 3) hbody).exists_head
        have hstep2 : DefPred M (n + 2) (fun v => (0 : M) < v 0 →
            ∃ (z₀ : M) (z' : Fin n → M),
              |z₀ - x₀| ≤ v 1 ∧ (∀ i : Fin n, |z' i - v (Fin.succ (Fin.succ i))| ≤ v 0) ∧
              K (v 1) (Fin.cons z₀ z')) := by
          have hpos : DefPred M (n + 2) (fun v => (0 : M) < v 0) := DefPred.head_pos hM
          refine (hpos.not.or hstep1).iff fun v => ?_
          rw [imp_iff_not_or]
          refine or_congr_right (exists_congr fun z₀ => exists_congr fun z' => ?_)
          have ha : Fin.append z' (Fin.cons z₀ v) ⟨n, by omega⟩ = z₀ := by
            have : (⟨n, by omega⟩ : Fin (n + (n + 3))) = Fin.natAdd n 0 := by ext; simp
            rw [this, Fin.append_right]; rfl
          have hb : Fin.append z' (Fin.cons z₀ v) ⟨n + 1, by omega⟩ = v 0 := by
            have : (⟨n + 1, by omega⟩ : Fin (n + (n + 3))) = Fin.natAdd n 1 := by ext; simp
            rw [this, Fin.append_right]; rfl
          have hc : Fin.append z' (Fin.cons z₀ v) ⟨n + 2, by omega⟩ = v 1 := by
            have : (⟨n + 2, by omega⟩ : Fin (n + (n + 3))) = Fin.natAdd n ⟨2, by omega⟩ := by ext; simp
            rw [this, Fin.append_right]
            have h2 : (⟨2, by omega⟩ : Fin (n + 3)) = Fin.succ (Fin.succ 0) :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_zero])
            rw [h2, Fin.cons_succ]
            have h1 : Fin.succ (0 : Fin (n + 1)) = (1 : Fin (n + 2)) :=
              Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < n + 2 by omega)])
            rw [h1]
          have hd : ∀ i : Fin n, Fin.append z' (Fin.cons z₀ v) ⟨i.1, by omega⟩ = z' i := fun i => by
            have : (⟨i.1, by omega⟩ : Fin (n + (n + 3))) = Fin.castAdd (n + 3) i := rfl
            rw [this, Fin.append_left]
          have he : ∀ i : Fin n, Fin.append z' (Fin.cons z₀ v) ⟨n + 3 + i.1, by omega⟩ =
              v (Fin.succ (Fin.succ i)) := fun i => by
            have : (⟨n + 3 + i.1, by omega⟩ : Fin (n + (n + 3))) = Fin.natAdd n ⟨3 + i.1, by omega⟩ := by
              ext; simp; omega
            rw [this, Fin.append_right]
            have hidx : (⟨3 + i.1, by omega⟩ : Fin (n + 3)) = Fin.succ (Fin.succ (Fin.succ i)) := by
              ext; simp; omega
            rw [hidx, Fin.cons_succ]
          simp_rw [ha, hb, hc, hd, he]
        exact hstep2.forall_head
      have hK'_dec : ∀ t s : M, 0 < t → t ≤ s → ∀ y', K' t y' → K' s y' := fun t s ht hts y' hy' ε hε => by
        obtain ⟨z₀, z', hz₀, hz', hK⟩ := hy' ε hε
        exact ⟨z₀, z', le_trans hz₀ hts, hz', hK_dec t s ht hts _ hK⟩
      have hK'_ne : ∀ t : M, 0 < t → ∃ y', K' t y' := fun t ht => by
        obtain ⟨y₀, y', hy₀, hy'⟩ := hx₀_approx t ht
        exact ⟨y', fun ε hε => ⟨y₀, y', hy₀, fun i => by rw [sub_self, abs_zero]; exact le_of_lt hε, hy'⟩⟩
      have hK'_cl : ∀ t : M, 0 < t → IsDefClosed hM (K' t) := fun t _ y' hy' ε hε => by
        obtain ⟨w', hw', hdist⟩ := hy' (ε / 2) (half_pos hε)
        obtain ⟨z₀, z', hz₀, hz', hK⟩ := hw' (ε / 2) (half_pos hε)
        refine ⟨z₀, z', hz₀, fun i => ?_, hK⟩
        have htri : |z' i - y' i| ≤ |z' i - w' i| + |w' i - y' i| := by
          have := abs_add_le (z' i - w' i) (w' i - y' i); rwa [sub_add_sub_cancel] at this
        linarith [hz' i, hdist i]
      have hK'_bdd : ∃ R' : M, ∀ t : M, 0 < t → ∀ y', K' t y' → ∀ i : Fin n, |y' i| ≤ R' := by
        refine ⟨R + 1, fun t ht y' hy' i => ?_⟩
        obtain ⟨z₀, z', _, hz', hK⟩ := hy' 1 zero_lt_one
        have hzR : |z' i| ≤ R := hR t ht (Fin.cons z₀ z') hK i.succ
        have htri : |y' i| ≤ |z' i - y' i| + |z' i| := by
          have := abs_add_le (y' i - z' i) (z' i); rw [sub_add_cancel, abs_sub_comm] at this; exact this
        linarith [hz' i]
      obtain ⟨x', hx'⟩ := ih K' hK'_def hK'_dec hK'_ne hK'_cl hK'_bdd
      refine ⟨Fin.cons x₀ x', fun t ht => ?_⟩
      apply hK_cl t ht
      intro ε hε
      let r : M := min t ε
      have hr_pos : 0 < r := lt_min ht hε
      obtain ⟨z₀, z', hz₀, hz', hKr⟩ := hx' r hr_pos ε hε
      refine ⟨Fin.cons z₀ z', hK_dec r t hr_pos (min_le_left t ε) _ hKr, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_trans hz₀ (min_le_right t ε)
      · exact hz' j

/-- **Closedness of Projections**: In any model `M ⊨ mwAxioms`, the coordinate projection of any
definable closed bounded subset `K ⊆ M^{n+k}` onto `M^n` is closed in `M^n`. -/
theorem DefPred.isClosed_proj (hM : ModelsMW M) {n k : ℕ} {K : (Fin (n + k) → M) → Prop}
    (hK_def : DefPred M (n + k) K)
    (hK_cl : IsDefClosed hM K)
    (hK_bdd : letI := mwField hM; letI := mwLinearOrder hM;
      ∃ R : M, ∀ z, K z → ∀ i : Fin (n + k), |z i| ≤ R) :
    IsDefClosed hM (fun x : Fin n → M => ∃ y : Fin k → M, K (Fin.append x y)) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  obtain ⟨R, hR⟩ := hK_bdd
  intro x hx
  -- Apply `DefPred.nested_inter` to `L t z := (∀ i : Fin n, |z (castAdd k i) - x i| ≤ t) ∧ K z`!
  let L : M → (Fin (n + k) → M) → Prop := fun t z =>
    (∀ i : Fin n, |z (Fin.castAdd k i) - x i| ≤ t) ∧ K z
  have hL_def : DefPred M (n + k + 1) (fun v => L (v 0) (fun i => v i.succ)) := by
    have hK' : DefPred M (n + k + 1) (fun v => K (fun i => v i.succ)) :=
      hK_def.comp_fin Fin.succ
    have hdist : DefPred M (n + k + 1) (fun v => ∀ i : Fin n, |v (Fin.succ (Fin.castAdd k i)) - x i| ≤ v 0) := by
      have hfin : ∀ s : Finset (Fin n), DefPred M (n + k + 1)
          (fun v => ∀ i ∈ s, |v (Fin.succ (Fin.castAdd k i)) - x i| ≤ v 0) := fun s => by
        induction s using Finset.induction_on with
        | empty => exact (DefPred.top _).iff fun _ => by simp
        | insert a s ha ihs =>
            have ha1 := DefPred.le_terms hM (n := n + k + 1) (m := 1)
              (.add (.bvar (Fin.succ (Fin.castAdd k a)).1) (.neg (.bvar (n + k + 1)))) (.bvar 0)
              (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt]) rfl rfl (fun _ => x a)
            have ha2 := DefPred.le_terms hM (n := n + k + 1) (m := 1)
              (.add (.bvar (n + k + 1)) (.neg (.bvar (Fin.succ (Fin.castAdd k a)).1))) (.bvar 0)
              (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt]) rfl rfl (fun _ => x a)
            have ha_def : DefPred M (n + k + 1) (fun v => |v (Fin.succ (Fin.castAdd k a)) - x a| ≤ v 0) := by
              refine (ha1.and ha2).iff fun v => ?_
              have hget : ∀ (l : ℕ) (hl : l < n + k + 1),
                  (RETerm.bvar l).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => x a)) = v ⟨l, hl⟩ := fun l hl => by
                simp only [RETerm.eval, List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hl), List.getElem?_ofFn, dif_pos hl]
                rfl
              have hgetx : (RETerm.bvar (n + k + 1)).eval (fun _ => mZero)
                  (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => x a)) = x a := by
                simp only [RETerm.eval, List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self,
                  List.getElem?_ofFn, dif_pos Nat.zero_lt_one]
                rfl
              have he1 : (RETerm.add (.bvar (Fin.succ (Fin.castAdd k a)).1) (.neg (.bvar (n + k + 1)))).eval
                  (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => x a)) =
                  v (Fin.succ (Fin.castAdd k a)) - x a := by
                change mAdd _ (mNeg _) = _; rw [hget _ (Fin.succ (Fin.castAdd k a)).2, hgetx]
                change v (Fin.succ (Fin.castAdd k a)) + (-x a) = _; ring
              have he2 : (RETerm.add (.bvar (n + k + 1)) (.neg (.bvar (Fin.succ (Fin.castAdd k a)).1))).eval
                  (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => x a)) =
                  -(v (Fin.succ (Fin.castAdd k a)) - x a) := by
                change mAdd _ (mNeg _) = _; rw [hget _ (Fin.succ (Fin.castAdd k a)).2, hgetx]
                change x a + (-v (Fin.succ (Fin.castAdd k a))) = _; ring
              have h0eq : v ⟨0, Nat.zero_lt_succ (n + k)⟩ = v 0 := rfl
              rw [he1, he2, hget 0 (Nat.zero_lt_succ (n + k)), h0eq, abs_le]
              exact ⟨fun ⟨p, q⟩ => ⟨by linarith, p⟩, fun ⟨p, q⟩ => ⟨q, by linarith⟩⟩
            exact (ha_def.and ihs).iff fun v => by simp [Finset.forall_mem_insert]
      exact (hfin Finset.univ).iff fun v => by simp
    exact hdist.and hK'
  have hL_dec : ∀ t s : M, 0 < t → t ≤ s → ∀ z, L t z → L s z := fun t s _ hts z ⟨hd, hKz⟩ =>
    ⟨fun i => le_trans (hd i) hts, hKz⟩
  have hL_ne : ∀ t : M, 0 < t → ∃ z, L t z := fun t ht => by
    obtain ⟨x', ⟨y', hKxy⟩, hdist⟩ := hx t ht
    refine ⟨Fin.append x' y', fun i => ?_, hKxy⟩
    rw [Fin.append_left]; exact hdist i
  have hL_cl : ∀ t : M, 0 < t → IsDefClosed hM (L t) := fun t _ z hz => by
    refine ⟨fun i => ?_, hK_cl z fun ε hε => by
      obtain ⟨w, ⟨_, hKw⟩, hw⟩ := hz ε hε; exact ⟨w, hKw, hw⟩⟩
    by_contra hgt; push Not at hgt
    let δ : M := (|z (Fin.castAdd k i) - x i| - t) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨w, ⟨hw_t, _⟩, hw_z⟩ := hz δ hδ
    have htri : |z (Fin.castAdd k i) - x i| ≤ |w (Fin.castAdd k i) - z (Fin.castAdd k i)| + |w (Fin.castAdd k i) - x i| := by
      have h1 := abs_add_le (z (Fin.castAdd k i) - w (Fin.castAdd k i)) (w (Fin.castAdd k i) - x i)
      rw [sub_add_sub_cancel, abs_sub_comm (z (Fin.castAdd k i)) (w (Fin.castAdd k i))] at h1
      exact h1
    have hδ_def : δ = (|z (Fin.castAdd k i) - x i| - t) / 2 := rfl
    linarith [hw_t i, hw_z (Fin.castAdd k i)]
  have hL_bdd : ∃ R' : M, ∀ t : M, 0 < t → ∀ z, L t z → ∀ i : Fin (n + k), |z i| ≤ R' :=
    ⟨R, fun _ _ z ⟨_, hKz⟩ i => hR z hKz i⟩
  obtain ⟨z, hz⟩ := DefPred.nested_inter hM (n + k) L hL_def hL_dec hL_ne hL_cl hL_bdd
  have hzx : ∀ i : Fin n, z (Fin.castAdd k i) = x i := fun i => by
    by_contra hne
    have hpos : 0 < |z (Fin.castAdd k i) - x i| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hle := (hz (|z (Fin.castAdd k i) - x i| / 2) (half_pos hpos)).1 i
    linarith
  refine ⟨fun j => z (Fin.natAdd n j), ?_⟩
  have hzeq : Fin.append x (fun j => z (Fin.natAdd n j)) = z := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [Fin.append_left, hzx a]
    · rw [Fin.append_right]
  rw [hzeq]
  exact (hz 1 zero_lt_one).2

end DefTopology

end FODecide.RealExp
