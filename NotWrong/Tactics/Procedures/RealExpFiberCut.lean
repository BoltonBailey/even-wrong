/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpDefConn
public import NotWrong.Tactics.Procedures.RealExpResLift

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Exponential Polynomial Definability, Continuity, and Lagrange Multipliers in `mwAxioms`

Combining `RealExpDefConn.lean` and `expPoly_taylor_bound_in_M` (`RealExpResLift.lean`), this
module establishes the core differential-topological machinery for Gabrielov/Wilkie fiber-cutting
in any definably complete model `M ⊨ mwAxioms`:
1. **`expPoly_taylor_bound_self`**: Uniform value, Lipschitz, and quadratic Taylor bounds for
   any `P : MvPolynomial (Fin (n + n)) M` on `[-R, R]^n` in `M`.
2. **`isDefContinuous_expPoly`**, **`isDefClosed_expPoly_zero`**, **`isDefClosed_box`**.
3. **`defPred_expPoly_le`**, **`defPred_expPoly_eq_zero`**, **`defPred_box`**.
4. **`expPoly_lagrange_multipliers`**: At any local minimum `x₀` of an `ExpPoly` `G` on the
   zero locus `{ x | P(x, e^x) = 0 }`, `∂_i G(x₀) * ∂_j P(x₀) = ∂_j G(x₀) * ∂_i P(x₀)` for all `i, j`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section FiberCut

variable {M : Type*} [ringUnaryLang.Structure M]

/-! ## Section 1: Self-Taylor Bound, Continuity, and Closedness for `ExpPoly` -/

/-- Specialize `expPoly_taylor_bound_in_M` to `N = M` and `ι = Embedding.refl`. -/
lemma expPoly_taylor_bound_self (hM : ModelsMW M) {n : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M) (R : M)
    (hR : letI := mwField hM; letI := mwLinearOrder hM; 0 ≤ R) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ B L C : M, 0 ≤ B ∧ 0 ≤ L ∧ 0 ≤ C ∧
      (∀ x : Fin n → M, (∀ j, |x j| ≤ R) →
        |aeval (expLiftRing (mExp (M := M)) n x) P| ≤ B) ∧
      (∀ x y : Fin n → M, (∀ j, |x j| ≤ R) → (∀ j, |y j| ≤ R) →
        (∀ j, |y j - x j| ≤ (2 : M)⁻¹) →
        |aeval (expLiftRing (mExp (M := M)) n y) P -
          aeval (expLiftRing (mExp (M := M)) n x) P| ≤ L * ∑ j : Fin n, |y j - x j|) ∧
      (∀ x y : Fin n → M, (∀ j, |x j| ≤ R) → (∀ j, |y j| ≤ R) →
        (∀ j, |y j - x j| ≤ (2 : M)⁻¹) →
        |aeval (expLiftRing (mExp (M := M)) n y) P -
          aeval (expLiftRing (mExp (M := M)) n x) P -
          ∑ j : Fin n, aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n j P) * (y j - x j)| ≤
          C * (∑ j : Fin n, |y j - x j|) ^ 2) := by
  letI := mwField hM; letI := mwLinearOrder hM
  have hid : embRingHom hM hM (Embedding.refl ringUnaryLang M) = RingHom.id M := by
    ext x; rfl
  have hmap : MvPolynomial.map (embRingHom hM hM (Embedding.refl ringUnaryLang M)) P = P := by
    rw [hid, MvPolynomial.map_id]
  have h := expPoly_taylor_bound_in_M hM hM (Embedding.refl ringUnaryLang M) P R hR
  simpa only [hmap, Embedding.refl_apply] using h

/-- Every exponential polynomial `x ↦ P(x, e^x)` is definable continuous on `M^n`. -/
lemma isDefContinuous_expPoly (hM : ModelsMW M) {n : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM
    IsDefContinuous hM (fun x : Fin n → M => aeval (expLiftRing (mExp (M := M)) n x) P) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro x ε hε
  let R : M := 1 + ∑ j : Fin n, |x j|
  have hR : (0 : M) ≤ R := by
    have hnn : (0 : M) ≤ ∑ j : Fin n, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  obtain ⟨_, L, _, _, hL_nn, _, _, hLip, _⟩ := expPoly_taylor_bound_self hM P R hR
  let denom : M := (L + 1) * ((n : M) + 1)
  have hden_pos : (0 : M) < denom := mul_pos (by linarith) (by positivity)
  let δ : M := min (2 : M)⁻¹ (ε / denom)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hden_pos)
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  have hxR : ∀ j : Fin n, |x j| ≤ R := fun j => by
    have h1 : |x j| ≤ ∑ k : Fin n, |x k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ j)
    linarith
  have hy_half : ∀ j : Fin n, |y j - x j| ≤ (2 : M)⁻¹ := fun j => le_trans (hy j) (min_le_left _ _)
  have hyR : ∀ j : Fin n, |y j| ≤ R := fun j => by
    have h1 : |y j| ≤ |y j - x j| + |x j| := by
      calc |y j| = |(y j - x j) + x j| := by congr 1; ring
        _ ≤ |y j - x j| + |x j| := abs_add_le _ _
    have h2 : |x j| ≤ ∑ k : Fin n, |x k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ j)
    have h3 : (2 : M)⁻¹ ≤ 1 := by norm_num
    linarith [hy_half j]
  have hdiff := hLip x y hxR hyR hy_half
  have hsum_le : ∑ j : Fin n, |y j - x j| ≤ (n : M) * δ := by
    have h1 : ∑ j : Fin n, |y j - x j| ≤ ∑ _j : Fin n, δ := Finset.sum_le_sum fun j _ => hy j
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have h2 : L * ∑ j : Fin n, |y j - x j| ≤ denom * δ := by
    have hstep1 : L * ∑ j : Fin n, |y j - x j| ≤ L * ((n : M) * δ) :=
      mul_le_mul_of_nonneg_left hsum_le hL_nn
    have hstep2 : L * ((n : M) * δ) ≤ ((L + 1) * ((n : M) + 1)) * δ := by
      have hLn : L * (n : M) ≤ (L + 1) * ((n : M) + 1) := by nlinarith [Nat.cast_nonneg (α := M) n]
      nlinarith
    exact le_trans hstep1 hstep2
  have h3 : denom * δ ≤ ε := by
    have h1 : denom * δ ≤ denom * (ε / denom) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hden_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at h1
  exact le_trans hdiff (le_trans h2 h3)

/-- The zero set `{ x | P(x, e^x) = 0 }` of any exponential polynomial is closed. -/
lemma isDefClosed_expPoly_zero (hM : ModelsMW M) {n : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM
    IsDefClosed hM (fun x : Fin n → M => aeval (expLiftRing (mExp (M := M)) n x) P = 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro x hx_cl
  by_contra hne
  have hpos : (0 : M) < |aeval (expLiftRing (mExp (M := M)) n x) P| := abs_pos.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := isDefContinuous_expPoly hM P x
    (|aeval (expLiftRing (mExp (M := M)) n x) P| / 2) (div_pos hpos (by norm_num))
  obtain ⟨y, hy0, hy_near⟩ := hx_cl δ hδ_pos
  have hclose := hδ y hy_near
  dsimp only at hclose
  rw [hy0, zero_sub, abs_neg] at hclose
  linarith

/-- Any closed box `{ x | ∀ i, |x i| ≤ B }` is closed. -/
lemma isDefClosed_box (hM : ModelsMW M) {n : ℕ} (B : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    IsDefClosed hM (fun x : Fin n → M => ∀ i : Fin n, |x i| ≤ B) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro x hx_cl i
  by_contra hgt; push Not at hgt
  let ε : M := (|x i| - B) / 2
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by norm_num)
  obtain ⟨y, hyB, hy_near⟩ := hx_cl ε hε_pos
  have htri : |x i| ≤ |y i - x i| + |y i| := by
    calc |x i| = |-(y i - x i) + y i| := by congr 1; ring
      _ ≤ |-(y i - x i)| + |y i| := abs_add_le _ _
      _ = |y i - x i| + |y i| := by rw [abs_neg]
  have hε_def : ε = (|x i| - B) / 2 := rfl
  linarith [hyB i, hy_near i]

/-! ## Section 2: `DefPred` for `ExpPoly` and Boxes -/

/-- Shift parameter bound-variable indices `k ≥ n` by `d`, leaving variable indices `k < n` fixed. -/
private def shiftParam (n d : ℕ) : RETerm → RETerm
  | .bvar k => if k < n then .bvar k else .bvar (k + d)
  | .fvar k => .fvar k
  | .zero => .zero
  | .one => .one
  | .add a b => .add (shiftParam n d a) (shiftParam n d b)
  | .mul a b => .mul (shiftParam n d a) (shiftParam n d b)
  | .neg a => .neg (shiftParam n d a)
  | .exp a => .exp (shiftParam n d a)

private lemma shiftParam_lcAt (n d m : ℕ) :
    ∀ t : RETerm, t.lcAt (n + m) = true → (shiftParam n d t).lcAt (n + (d + m)) = true
  | .bvar k, h => by
      simp only [RETerm.lcAt, decide_eq_true_eq] at h
      simp only [shiftParam]
      split_ifs with hkn
      · simp only [RETerm.lcAt, decide_eq_true_eq]; omega
      · simp only [RETerm.lcAt, decide_eq_true_eq]; omega
  | .fvar _, _ => rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add a b, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h
      simp only [shiftParam, RETerm.lcAt, Bool.and_eq_true]
      exact ⟨shiftParam_lcAt n d m a h.1, shiftParam_lcAt n d m b h.2⟩
  | .mul a b, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h
      simp only [shiftParam, RETerm.lcAt, Bool.and_eq_true]
      exact ⟨shiftParam_lcAt n d m a h.1, shiftParam_lcAt n d m b h.2⟩
  | .neg a, h => shiftParam_lcAt n d m a h
  | .exp a, h => shiftParam_lcAt n d m a h

private lemma shiftParam_maxFVar (n d : ℕ) :
    ∀ t : RETerm, t.maxFVar = 0 → (shiftParam n d t).maxFVar = 0
  | .bvar k, _ => by simp only [shiftParam]; split_ifs <;> rfl
  | .fvar k, h => h
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add a b, h => by
      simp only [RETerm.maxFVar, Nat.max_eq_zero_iff] at h
      simp only [shiftParam, RETerm.maxFVar, shiftParam_maxFVar n d a h.1,
        shiftParam_maxFVar n d b h.2, max_self]
  | .mul a b, h => by
      simp only [RETerm.maxFVar, Nat.max_eq_zero_iff] at h
      simp only [shiftParam, RETerm.maxFVar, shiftParam_maxFVar n d a h.1,
        shiftParam_maxFVar n d b h.2, max_self]
  | .neg a, h => shiftParam_maxFVar n d a h
  | .exp a, h => shiftParam_maxFVar n d a h

private lemma shiftParam_eval {n m₁ m₂ : ℕ} (x : Fin n → M) (p₁ : Fin m₁ → M) (p₂ : Fin m₂ → M) :
    ∀ t : RETerm, t.lcAt (n + m₂) = true →
      (shiftParam n m₁ t).eval (M := M) (fun _ => mZero)
        (List.ofFn x ++ List.ofFn (Fin.addCases p₁ p₂)) =
        t.eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn p₂)
  | .bvar k, h => by
      simp only [RETerm.lcAt, decide_eq_true_eq] at h
      simp only [shiftParam]
      split_ifs with hkn
      · simp only [RETerm.eval, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      · simp only [RETerm.eval, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem?_ofFn, dif_pos (by omega : k + m₁ - n < m₁ + m₂),
          dif_pos (by omega : k - n < m₂)]
        congr 1; congr 1
        have heq : (⟨k + m₁ - n, by omega⟩ : Fin (m₁ + m₂)) =
            Fin.natAdd m₁ ⟨k - n, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq, Fin.addCases_right]
  | .fvar _, _ => rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add a b, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h
      simp only [shiftParam, RETerm.eval, shiftParam_eval x p₁ p₂ a h.1, shiftParam_eval x p₁ p₂ b h.2]
  | .mul a b, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h
      simp only [shiftParam, RETerm.eval, shiftParam_eval x p₁ p₂ a h.1, shiftParam_eval x p₁ p₂ b h.2]
  | .neg a, h => by simp only [shiftParam, RETerm.eval, shiftParam_eval x p₁ p₂ a h]
  | .exp a, h => by simp only [shiftParam, RETerm.eval, shiftParam_eval x p₁ p₂ a h]

private lemma eval_append_params_left {n m₁ m₂ : ℕ} (x : Fin n → M) (p₁ : Fin m₁ → M) (p₂ : Fin m₂ → M) :
    ∀ t : RETerm, t.lcAt (n + m₁) = true →
      t.eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn (Fin.addCases p₁ p₂)) =
        t.eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn p₁)
  | .bvar k, h => by
      simp only [RETerm.lcAt, decide_eq_true_eq] at h
      simp only [RETerm.eval, List.getD_eq_getElem?_getD]
      by_cases hkn : k < n
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem?_ofFn, dif_pos (by omega : k - n < m₁ + m₂),
          dif_pos (by omega : k - n < m₁)]
        congr 1; congr 1
        have heq : (⟨k - n, by omega⟩ : Fin (m₁ + m₂)) =
            Fin.castAdd m₂ ⟨k - n, by omega⟩ := Fin.ext rfl
        rw [heq, Fin.addCases_left]
  | .fvar _, _ => rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add a b, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h
      simp only [RETerm.eval, eval_append_params_left x p₁ p₂ a h.1, eval_append_params_left x p₁ p₂ b h.2]
  | .mul a b, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h
      simp only [RETerm.eval, eval_append_params_left x p₁ p₂ a h.1, eval_append_params_left x p₁ p₂ b h.2]
  | .neg a, h => by simp only [RETerm.eval, eval_append_params_left x p₁ p₂ a h]
  | .exp a, h => by simp only [RETerm.eval, eval_append_params_left x p₁ p₂ a h]

private lemma reTerm_lcAt_mono : ∀ {a b : ℕ} (t : RETerm), a ≤ b → t.lcAt a = true → t.lcAt b = true
  | _, _, .bvar k, hab, h => by simp only [RETerm.lcAt, decide_eq_true_eq] at h ⊢; omega
  | _, _, .fvar _, _, _ => rfl
  | _, _, .zero, _, _ => rfl
  | _, _, .one, _, _ => rfl
  | _, _, .add t₁ t₂, hab, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨reTerm_lcAt_mono t₁ hab h.1, reTerm_lcAt_mono t₂ hab h.2⟩
  | _, _, .mul t₁ t₂, hab, h => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨reTerm_lcAt_mono t₁ hab h.1, reTerm_lcAt_mono t₂ hab h.2⟩
  | _, _, .neg t, hab, h => reTerm_lcAt_mono t hab h
  | _, _, .exp t, hab, h => reTerm_lcAt_mono t hab h

/-- Build an `RETerm` with parameters `params : Fin m → M` evaluating to `aeval (expLiftRing mExp n x) P`. -/
lemma exists_reTerm_of_expPoly (hM : ModelsMW M) {n : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM
    ∃ (m : ℕ) (t : RETerm) (params : Fin m → M),
      t.lcAt (n + m) = true ∧ t.maxFVar = 0 ∧
      ∀ x : Fin n → M,
        t.eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn params) =
          aeval (expLiftRing (mExp (M := M)) n x) P := by
  letI := mwField hM
  induction P using MvPolynomial.induction_on with
  | C c =>
      refine ⟨1, .bvar n, fun _ => c, by simp [RETerm.lcAt], rfl, fun x => ?_⟩
      simp only [RETerm.eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self,
        List.getElem?_ofFn, dif_pos Nat.zero_lt_one]
      simp [MvPolynomial.aeval_C]
  | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨m₁, t₁, p₁', hlc₁, hfv₁, hev₁⟩ := ih₁
      obtain ⟨m₂, t₂, p₂', hlc₂, hfv₂, hev₂⟩ := ih₂
      refine ⟨m₁ + m₂, .add t₁ (shiftParam n m₁ t₂), Fin.addCases p₁' p₂', ?_, ?_, fun x => ?_⟩
      · simp only [RETerm.lcAt, Bool.and_eq_true]
        exact ⟨reTerm_lcAt_mono t₁ (by omega) hlc₁, shiftParam_lcAt n m₁ m₂ t₂ hlc₂⟩
      · simp only [RETerm.maxFVar, hfv₁, shiftParam_maxFVar n m₁ t₂ hfv₂, max_self]
      · rw [map_add]
        change t₁.eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn (Fin.addCases p₁' p₂')) +
          (shiftParam n m₁ t₂).eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn (Fin.addCases p₁' p₂')) = _
        rw [eval_append_params_left x p₁' p₂' t₁ hlc₁, shiftParam_eval x p₁' p₂' t₂ hlc₂, hev₁ x, hev₂ x]
  | mul_X p₁ i ih =>
      obtain ⟨m₁, t₁, p₁', hlc₁, hfv₁, hev₁⟩ := ih
      let xiTerm : RETerm := if i.1 < n then .bvar i.1 else .exp (.bvar (i.1 - n))
      have hxi_lc : xiTerm.lcAt (n + m₁) = true := by
        dsimp only [xiTerm]; split_ifs with h
        · simp only [RETerm.lcAt, decide_eq_true_eq]; omega
        · simp only [RETerm.lcAt, decide_eq_true_eq]; have := i.2; omega
      have hxi_fv : xiTerm.maxFVar = 0 := by dsimp only [xiTerm]; split_ifs <;> rfl
      refine ⟨m₁, .mul t₁ xiTerm, p₁', by simp [RETerm.lcAt, hlc₁, hxi_lc],
        by simp [RETerm.maxFVar, hfv₁, hxi_fv], fun x => ?_⟩
      rw [map_mul, MvPolynomial.aeval_X]
      change t₁.eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn p₁') *
        xiTerm.eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn p₁') = _
      rw [hev₁ x]
      congr 1
      dsimp only [xiTerm, expLiftRing]
      split_ifs with h
      · simp only [RETerm.eval, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_ofFn, dif_pos h]
        rfl
      · simp only [RETerm.eval, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; have := i.2; omega), List.getElem?_ofFn,
          dif_pos (by have := i.2; omega)]
        rfl

/-- `fun x => aeval (expLiftRing mExp n x) P = 0` is a `DefPred M n`. -/
lemma defPred_expPoly_eq_zero (hM : ModelsMW M) {n : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM
    DefPred M n (fun x : Fin n → M => aeval (expLiftRing (mExp (M := M)) n x) P = 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  obtain ⟨m, t, params, hlc, hfv, hev⟩ := exists_reTerm_of_expPoly hM P
  have hle1 := DefPred.le_terms hM (n := n) (m := m) t .zero hlc rfl hfv rfl params
  have hle2 := DefPred.le_terms hM (n := n) (m := m) .zero t rfl hlc rfl hfv params
  refine (hle1.and hle2).iff fun x => ?_
  rw [hev x]; exact le_antisymm_iff.symm

/-- `fun x => ∀ i, |x i| ≤ B` is a `DefPred M n`. -/
lemma defPred_box (hM : ModelsMW M) {n : ℕ} (B : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M n (fun x : Fin n → M => ∀ i : Fin n, |x i| ≤ B) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have hrec : ∀ (k : ℕ) (hk : k ≤ n),
      DefPred M n (fun x : Fin n → M => ∀ i : Fin n, i.1 < k → |x i| ≤ B) := by
    intro k
    induction k with
    | zero => intro _; exact (DefPred.top (M := M) (n := n)).iff fun _ => by simp
    | succ k ih =>
        intro hk
        let ik : Fin n := ⟨k, hk⟩
        have hsingle : DefPred M n (fun x : Fin n → M => |x ik| ≤ B) := by
          have h1 := DefPred.le_terms hM (n := n) (m := 1) (.bvar k) (.bvar n)
            (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt]) rfl rfl (fun _ => B)
          have h2 := DefPred.le_terms hM (n := n) (m := 1) (.neg (.bvar k)) (.bvar n)
            (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt]) rfl rfl (fun _ => B)
          refine (h1.and h2).iff fun x => ?_
          have hxk : (RETerm.bvar k).eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn (fun _ : Fin 1 => B)) = x ik := by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_ofFn, dif_pos (by omega)]; rfl
          have hB : (RETerm.bvar n).eval (M := M) (fun _ => mZero) (List.ofFn x ++ List.ofFn (fun _ : Fin 1 => B)) = B := by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self,
              List.getElem?_ofFn, dif_pos Nat.zero_lt_one]; rfl
          have hneg : (RETerm.neg (.bvar k)).eval (M := M) (fun _ => mZero)
              (List.ofFn x ++ List.ofFn (fun _ : Fin 1 => B)) = -(x ik) := by
            change -((RETerm.bvar k).eval (M := M) _ _) = _; rw [hxk]
          rw [hxk, hB, hneg, abs_le]
          constructor
          · rintro ⟨h1', h2'⟩; exact ⟨by linarith, h1'⟩
          · rintro ⟨h1', h2'⟩; exact ⟨h2', by linarith⟩
        exact ((ih (Nat.le_of_succ_le hk)).and hsingle).iff fun x => by
          constructor
          · rintro ⟨hprev, hcur⟩ i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact hprev i hlt
            · rw [show i = ik from Fin.ext heq]; exact hcur
          · intro h; exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ik (Nat.lt_succ_self k)⟩
  exact (hrec n (le_refl n)).iff fun x => by simp

/-! ## Section 3: Lagrange Multipliers on `ExpPoly` Zero Loci -/

/-- **Lagrange Multipliers for Exponential Polynomials in `mwAxioms`**:
If `x₀ : Fin n → M` is a local minimum of `G(x, e^x)` on `{ x | P(x, e^x) = 0 }`, then
`∂_i G(x₀) * ∂_j P(x₀) = ∂_j G(x₀) * ∂_i P(x₀)` for all `i, j : Fin n`. -/
theorem expPoly_lagrange_multipliers (hM : ModelsMW M) {n : ℕ}
    (P G : letI := mwField hM; MvPolynomial (Fin (n + n)) M)
    (x₀ : Fin n → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    aeval (expLiftRing (mExp (M := M)) n x₀) P = 0 →
    (∃ δ₀ : M, 0 < δ₀ ∧ ∀ y : Fin n → M, (∀ k : Fin n, |y k - x₀ k| ≤ δ₀) →
      aeval (expLiftRing (mExp (M := M)) n y) P = 0 →
      aeval (expLiftRing (mExp (M := M)) n x₀) G ≤ aeval (expLiftRing (mExp (M := M)) n y) G) →
    ∀ i j : Fin n,
      aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n i G) *
        aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n j P) =
      aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n j G) *
        aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n i P) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hPx0 ⟨δ₀, hδ₀_pos, hmin⟩
  let evP : (Fin n → M) → M := fun x => aeval (expLiftRing (mExp (M := M)) n x) P
  let evG : (Fin n → M) → M := fun x => aeval (expLiftRing (mExp (M := M)) n x) G
  let dP : Fin n → M := fun k => aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n k P)
  let dG : Fin n → M := fun k => aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n k G)
  -- Core asymmetric lemma: if `i ≠ j` and `dP j ≠ 0`, then `dG i * dP j = dG j * dP i`!
  have hcore : ∀ i j : Fin n, i ≠ j → dP j ≠ 0 → dG i * dP j = dG j * dP i := by
    intro i j hij hdPj_ne
    let lam : M := -(dP i) / dP j
    have hlam : dP i + lam * dP j = 0 := by
      dsimp only [lam]; rw [div_mul_cancel₀ _ hdPj_ne]; ring
    -- Show `dG i + lam * dG j = 0` by proving `|dG i + lam * dG j| ≤ (|dG j| + 1) * ε` for all `0 < ε ≤ 1`!
    let R : M := 1 + ∑ k : Fin n, |x₀ k|
    have hR : (0 : M) ≤ R := by
      have hnn : (0 : M) ≤ ∑ k : Fin n, |x₀ k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      linarith
    obtain ⟨_, _, CP, _, _, hCP_nn, _, _, hTayP⟩ := expPoly_taylor_bound_self hM P R hR
    obtain ⟨_, _, CG, _, _, hCG_nn, _, _, hTayG⟩ := expPoly_taylor_bound_self hM G R hR
    have hx0R : ∀ k : Fin n, |x₀ k| ≤ R := fun k => by
      have h1 : |x₀ k| ≤ ∑ l : Fin n, |x₀ l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (x₀ l)) (Finset.mem_univ k)
      linarith
    have hbound : ∀ ε : M, 0 < ε → ε ≤ 1 → |dG i + lam * dG j| ≤ (|dG j| + 1) * ε := by
      intro ε hε_pos hε_le1
      let A : M := 1 + |lam| + 1
      have hA_pos : (0 : M) < A := by linarith [abs_nonneg lam]
      let h₁ : M := min δ₀ (2 : M)⁻¹
      have hh₁_pos : 0 < h₁ := lt_min hδ₀_pos (by norm_num)
      let h₂ : M := h₁ / A
      have hh₂_pos : 0 < h₂ := div_pos hh₁_pos hA_pos
      let h₃ : M := (|dP j| * ε) / (2 * (CP + 1) * A ^ 2)
      have hh₃_pos : 0 < h₃ := div_pos (mul_pos (abs_pos.mpr hdPj_ne) hε_pos) (by positivity)
      let h₄ : M := ε / ((CG + 1) * A ^ 2)
      have hh₄_pos : 0 < h₄ := div_pos hε_pos (by positivity)
      let h : M := min (min h₁ h₂) (min h₃ h₄)
      have hh_pos : 0 < h := lt_min (lt_min hh₁_pos hh₂_pos) (lt_min hh₃_pos hh₄_pos)
      have hh_le_h1 : h ≤ h₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hh_le_h2 : h ≤ h₂ := le_trans (min_le_left _ _) (min_le_right _ _)
      have hh_le_h3 : h ≤ h₃ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hh_le_h4 : h ≤ h₄ := le_trans (min_le_right _ _) (min_le_right _ _)
      -- Perturbed point `pt s u` differing from `x₀` only at `i` (by `s`) and `j` (by `u`)
      let pt : M → M → (Fin n → M) := fun s u =>
        Function.update (Function.update x₀ i (x₀ i + s)) j (x₀ j + u)
      have hpt_diff : ∀ (s u : M) (k : Fin n),
          pt s u k - x₀ k = if k = j then u else if k = i then s else 0 := fun s u k => by
        dsimp only [pt]
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]
          by_cases hki : k = i
          · subst hki; simp [hij]
          · rw [Function.update_of_ne hki]; simp [hkj, hki]
      have hpt_sum_abs : ∀ (s u : M), ∑ k : Fin n, |pt s u k - x₀ k| = |s| + |u| := fun s u => by
        have h1 : ∀ k : Fin n, |pt s u k - x₀ k| = (if k = j then |u| else 0) + (if k = i then |s| else 0) := fun k => by
          rw [hpt_diff s u k]
          by_cases hkj : k = j
          · subst hkj; simp [hij.symm]
          · by_cases hki : k = i
            · subst hki; simp [hkj]
            · simp [hkj, hki]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
        ring
      have hpt_lin : ∀ (s u : M) (f : Fin n → M),
          ∑ k : Fin n, f k * (pt s u k - x₀ k) = f i * s + f j * u := fun s u f => by
        have h1 : ∀ k : Fin n, f k * (pt s u k - x₀ k) =
            (if k = j then f j * u else 0) + (if k = i then f i * s else 0) := fun k => by
          rw [hpt_diff s u k]
          by_cases hkj : k = j
          · subst hkj; simp [hij.symm]
          · by_cases hki : k = i
            · subst hki; simp [hkj]
            · simp [hkj, hki]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
        ring
      -- For any `s` with `|s| = h`, find `u ∈ [lam * s - ε * h, lam * s + ε * h]` with `evP (pt s u) = 0`!
      have hex_u : ∀ s : M, |s| = h →
          ∃ u : M, |u - lam * s| ≤ ε * h ∧ evP (pt s u) = 0 := by
        intro s hs_abs
        let u_lo : M := lam * s - ε * h
        let u_hi : M := lam * s + ε * h
        have hu_le : u_lo ≤ u_hi := by dsimp only [u_lo, u_hi]; nlinarith
        -- Helper: for any `u ∈ [u_lo, u_hi]`, `|s| + |u| ≤ A * h` and `pt s u` is in `[-R, R]^n` and within `δ₀, 2⁻¹`!
        have hu_bounds : ∀ u : M, u_lo ≤ u → u ≤ u_hi →
            |s| + |u| ≤ A * h ∧
            (∀ k : Fin n, |pt s u k - x₀ k| ≤ h₁) ∧
            (∀ k : Fin n, |pt s u k| ≤ R) := by
          intro u hlo hhi
          have hu_abs : |u| ≤ (|lam| + ε) * h := by
            have h1 : |u - lam * s| ≤ ε * h := abs_le.mpr ⟨by dsimp only [u_lo] at hlo; linarith,
              by dsimp only [u_hi] at hhi; linarith⟩
            have h2 : |u| ≤ |u - lam * s| + |lam * s| := by
              calc |u| = |(u - lam * s) + lam * s| := by congr 1; ring
                _ ≤ |u - lam * s| + |lam * s| := abs_add_le _ _
            rw [abs_mul, hs_abs] at h2
            linarith
          have hsu : |s| + |u| ≤ A * h := by
            have h1 : |s| + |u| ≤ (1 + |lam| + ε) * h := by linarith
            have h2 : (1 + |lam| + ε) * h ≤ A * h :=
              mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (le_of_lt hh_pos)
            exact le_trans h1 h2
          have hnear : ∀ k : Fin n, |pt s u k - x₀ k| ≤ h₁ := fun k => by
            have h1 : |pt s u k - x₀ k| ≤ |s| + |u| := by
              rw [hpt_diff s u k]
              split_ifs
              · linarith [abs_nonneg s]
              · linarith [abs_nonneg u]
              · simp; linarith [abs_nonneg s, abs_nonneg u]
            have h2 : A * h ≤ h₁ := by
              have := mul_le_mul_of_nonneg_left hh_le_h2 (le_of_lt hA_pos)
              rwa [mul_div_cancel₀ _ (ne_of_gt hA_pos)] at this
            exact le_trans h1 (le_trans hsu h2)
          have hinR : ∀ k : Fin n, |pt s u k| ≤ R := fun k => by
            have h1 : |pt s u k| ≤ |pt s u k - x₀ k| + |x₀ k| := by
              calc |pt s u k| = |(pt s u k - x₀ k) + x₀ k| := by congr 1; ring
                _ ≤ |pt s u k - x₀ k| + |x₀ k| := abs_add_le _ _
            have h2 : |pt s u k - x₀ k| ≤ (2 : M)⁻¹ := le_trans (hnear k) (min_le_right _ _)
            have h3 : |x₀ k| ≤ ∑ l : Fin n, |x₀ l| :=
              Finset.single_le_sum (fun l _ => abs_nonneg (x₀ l)) (Finset.mem_univ k)
            have h4 : (2 : M)⁻¹ ≤ 1 := by norm_num
            linarith
          exact ⟨hsu, hnear, hinR⟩
        -- Quadratic error bound at `u_lo` and `u_hi`: `< |dP j| * ε * h`!
        have herr_lt : CP * (A * h) ^ 2 < |dP j| * ε * h := by
          have h1 : CP * (A * h) ^ 2 ≤ (CP + 1) * A ^ 2 * h * h := by
            have : (A * h) ^ 2 = A ^ 2 * h * h := by ring
            rw [this]
            nlinarith [sq_nonneg A, sq_nonneg h]
          have h2 : (CP + 1) * A ^ 2 * h ≤ |dP j| * ε / 2 := by
            have h3 := mul_le_mul_of_nonneg_left hh_le_h3 (by positivity : (0 : M) ≤ (CP + 1) * A ^ 2)
            have h4 : (CP + 1) * A ^ 2 * h₃ = |dP j| * ε / 2 := by
              dsimp only [h₃]
              have hne1 : (CP + 1 : M) ≠ 0 := ne_of_gt (by linarith)
              have hne2 : A ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hA_pos)
              field_simp [hne1, hne2]
            linarith
          have h3 : (|dP j| * ε / 2) * h < |dP j| * ε * h := by
            have hpos : 0 < |dP j| * ε := mul_pos (abs_pos.mpr hdPj_ne) hε_pos
            nlinarith
          exact lt_of_le_of_lt (le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hh_pos))) h3
        -- Evaluate Taylor at `u_lo` and `u_hi`!
        have htay_at : ∀ u : M, u_lo ≤ u → u ≤ u_hi →
            |evP (pt s u) - (dP i * s + dP j * u)| < |dP j| * ε * h := by
          intro u hlo hhi
          obtain ⟨hsu, hnear, hinR⟩ := hu_bounds u hlo hhi
          have hT := hTayP x₀ (pt s u) hx0R hinR (fun k => le_trans (hnear k) (min_le_right _ _))
          rw [hPx0, sub_zero, hpt_lin s u dP, hpt_sum_abs s u] at hT
          have hsq : (|s| + |u|) ^ 2 ≤ (A * h) ^ 2 := by
            have hnn : 0 ≤ |s| + |u| := add_nonneg (abs_nonneg s) (abs_nonneg u)
            nlinarith
          exact lt_of_le_of_lt (le_trans hT (mul_le_mul_of_nonneg_left hsq hCP_nn)) herr_lt
        have hlin_lo : dP i * s + dP j * u_lo = -(dP j * ε * h) := by
          dsimp only [u_lo]
          calc dP i * s + dP j * (lam * s - ε * h)
              = (dP i + lam * dP j) * s - dP j * ε * h := by ring
            _ = -(dP j * ε * h) := by rw [hlam, zero_mul, zero_sub]
        have hlin_hi : dP i * s + dP j * u_hi = dP j * ε * h := by
          dsimp only [u_hi]
          calc dP i * s + dP j * (lam * s + ε * h)
              = (dP i + lam * dP j) * s + dP j * ε * h := by ring
            _ = dP j * ε * h := by rw [hlam, zero_mul, zero_add]
        have hlo_err := htay_at u_lo (le_refl _) hu_le
        have hhi_err := htay_at u_hi hu_le (le_refl _)
        rw [hlin_lo] at hlo_err
        rw [hlin_hi] at hhi_err
        -- Build `DefPred` and continuity for `u ↦ aeval (pt s u) Q` for any `ExpPoly` `Q`:
        have hf_cont_poly : ∀ Q : MvPolynomial (Fin (n + n)) M,
            ∀ u ε' : M, 0 < ε' → ∃ δ' : M, 0 < δ' ∧
              ∀ v : M, |v - u| ≤ δ' →
                |aeval (expLiftRing (mExp (M := M)) n (pt s v)) Q -
                  aeval (expLiftRing (mExp (M := M)) n (pt s u)) Q| ≤ ε' := by
          intro Q u ε' hε'
          obtain ⟨δ', hδ'_pos, hδ'⟩ := isDefContinuous_expPoly hM Q (pt s u) ε' hε'
          refine ⟨δ', hδ'_pos, fun v hv => hδ' (pt s v) fun k => ?_⟩
          have hd : pt s v k - pt s u k = if k = j then v - u else 0 := by
            have h1 := hpt_diff s v k
            have h2 := hpt_diff s u k
            by_cases hkj : k = j
            · subst hkj; simp only [if_pos] at h1 h2 ⊢; linarith
            · simp only [if_neg hkj] at h1 h2 ⊢; linarith
          rw [hd]; split_ifs
          · exact hv
          · rw [abs_zero]; exact le_of_lt hδ'_pos
        have hf_def_poly : ∀ Q : MvPolynomial (Fin (n + n)) M,
            DefPred M 1 (fun w => aeval (expLiftRing (mExp (M := M)) n (pt s (w 0))) Q ≤ 0) := by
          intro Q_poly
          let evQ : (Fin n → M) → M := fun x => aeval (expLiftRing (mExp (M := M)) n x) Q_poly
          obtain ⟨mP, tP, paramsP, hlcP, hfvP, hevP⟩ := exists_reTerm_of_expPoly hM Q_poly
          have hevP_le0 : DefPred M n (fun x => evQ x ≤ 0) := by
            have hle := DefPred.le_terms hM (n := n) (m := mP) tP .zero hlcP rfl hfvP rfl paramsP
            refine hle.iff fun x => ?_
            rw [hevP x]; rfl
          let Q : (Fin (n + 1) → M) → Prop := fun v =>
            (∀ k : Fin n, v (finSumFinEquiv (Sum.inl k)) =
              pt s (v (finSumFinEquiv (Sum.inr 0))) k) ∧
            evQ (fun k => v (finSumFinEquiv (Sum.inl k))) ≤ 0
          have hQ_def : DefPred M (n + 1) Q := by
            have hle_part : DefPred M (n + 1)
                (fun v => evQ (fun k => v (finSumFinEquiv (Sum.inl k))) ≤ 0) :=
              hevP_le0.comp_fin (fun k => finSumFinEquiv (Sum.inl k))
            have heq_part : ∀ (r : ℕ) (hr : r ≤ n),
                DefPred M (n + 1) (fun v => ∀ k : Fin n, k.1 < r →
                  v (finSumFinEquiv (Sum.inl k)) = pt s (v (finSumFinEquiv (Sum.inr 0))) k) := by
              intro r
              induction r with
              | zero => intro _; exact (DefPred.top (M := M) (n := n + 1)).iff fun _ => by simp
              | succ r ihr =>
                  intro hr
                  let kr : Fin n := ⟨r, hr⟩
                  have hsingle : DefPred M (n + 1) (fun v =>
                      v (finSumFinEquiv (Sum.inl kr)) = pt s (v (finSumFinEquiv (Sum.inr 0))) kr) := by
                    by_cases hkj : kr = j
                    · let tL : RETerm := .bvar r
                      let tR : RETerm := .add (.bvar (n + 1)) (.bvar n)
                      have htR_lc : tR.lcAt (n + 1 + 1) = true := by
                        simp only [tR, RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨by omega, by omega⟩
                      have h1 := DefPred.le_terms hM (n := n + 1) (m := 1) tL tR
                        (by simp [tL, RETerm.lcAt]; omega) htR_lc rfl rfl (fun _ => x₀ j)
                      have h2 := DefPred.le_terms hM (n := n + 1) (m := 1) tR tL
                        htR_lc (by simp [tL, RETerm.lcAt]; omega) rfl rfl (fun _ => x₀ j)
                      refine (h1.and h2).iff fun v => ?_
                      have hvL : tL.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => x₀ j)) =
                          v (finSumFinEquiv (Sum.inl kr)) := by
                        simp only [tL, RETerm.eval, List.getD_eq_getElem?_getD]
                        rw [List.getElem?_append_left (by simp; omega), List.getElem?_ofFn, dif_pos (by omega)]; rfl
                      have hvR : tR.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => x₀ j)) =
                          x₀ j + v (finSumFinEquiv (Sum.inr 0)) := by
                        have ha : (RETerm.bvar (n + 1)).eval (M := M) (fun _ => mZero)
                            (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => x₀ j)) = x₀ j := by
                          simp only [RETerm.eval, List.getD_eq_getElem?_getD]
                          rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self,
                            List.getElem?_ofFn, dif_pos Nat.zero_lt_one]; rfl
                        have hb : (RETerm.bvar n).eval (M := M) (fun _ => mZero)
                            (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => x₀ j)) = v (finSumFinEquiv (Sum.inr 0)) := by
                          simp only [RETerm.eval, List.getD_eq_getElem?_getD]
                          rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos (by omega)]; rfl
                        change (RETerm.bvar (n + 1)).eval (M := M) (fun _ => mZero) _ +
                          (RETerm.bvar n).eval (M := M) (fun _ => mZero) _ = _
                        rw [ha, hb]
                      rw [hvL, hvR, hkj]; simp only [pt, Function.update_self]; exact le_antisymm_iff.symm
                    · let c_kr : M := Function.update x₀ i (x₀ i + s) kr
                      let tL : RETerm := .bvar r
                      let tR : RETerm := .bvar (n + 1)
                      have h1 := DefPred.le_terms hM (n := n + 1) (m := 1) tL tR
                        (by simp [tL, RETerm.lcAt]; omega) (by simp [tR, RETerm.lcAt]) rfl rfl (fun _ => c_kr)
                      have h2 := DefPred.le_terms hM (n := n + 1) (m := 1) tR tL
                        (by simp [tR, RETerm.lcAt]) (by simp [tL, RETerm.lcAt]; omega) rfl rfl (fun _ => c_kr)
                      refine (h1.and h2).iff fun v => ?_
                      have hvL : tL.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => c_kr)) =
                          v (finSumFinEquiv (Sum.inl kr)) := by
                        simp only [tL, RETerm.eval, List.getD_eq_getElem?_getD]
                        rw [List.getElem?_append_left (by simp; omega), List.getElem?_ofFn, dif_pos (by omega)]; rfl
                      have hvR : tR.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => c_kr)) = c_kr := by
                        simp only [tR, RETerm.eval, List.getD_eq_getElem?_getD]
                        rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self,
                          List.getElem?_ofFn, dif_pos Nat.zero_lt_one]; rfl
                      rw [hvL, hvR]; simp only [pt, Function.update_of_ne hkj, c_kr]; exact le_antisymm_iff.symm
                  exact ((ihr (Nat.le_of_succ_le hr)).and hsingle).iff fun v => by
                    constructor
                    · rintro ⟨hprev, hcur⟩ k hk
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
                      · exact hprev k hlt
                      · rw [show k = kr from Fin.ext heq]; exact hcur
                    · intro h; exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h kr (Nat.lt_succ_self r)⟩
            exact ((heq_part n (le_refl n)).iff fun v => by simp).and hle_part
          refine hQ_def.exists_vec.iff fun w => ?_
          constructor
          · rintro ⟨x, hx_eq, hx_le⟩
            have hxeq : x = pt s (w 0) := funext fun k => by
              have hk := hx_eq k
              simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                Fin.append_left, Fin.append_right] at hk
              exact hk
            have hxle' : evQ x ≤ 0 := by
              simpa [finSumFinEquiv_apply_left] using hx_le
            rwa [← hxeq]
          · intro hfw
            refine ⟨pt s (w 0), fun k => ?_, ?_⟩
            · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
            · simpa [finSumFinEquiv_apply_left, evQ] using hfw
        -- Apply `DefPred.ivt` to `P` (if `dP j > 0`) or `-P` (if `dP j < 0`)!
        rcases lt_or_gt_of_ne hdPj_ne with hneg | hpos
        · have hlo_neg : aeval (expLiftRing (mExp (M := M)) n (pt s u_lo)) (-P) ≤ 0 := by
            rw [map_neg]
            have h1 := (abs_lt.mp hlo_err).1
            rw [abs_of_neg hneg] at h1; dsimp only [evP] at h1; linarith
          have hhi_pos : 0 ≤ aeval (expLiftRing (mExp (M := M)) n (pt s u_hi)) (-P) := by
            rw [map_neg]
            have h1 := (abs_lt.mp hhi_err).2
            rw [abs_of_neg hneg] at h1; dsimp only [evP] at h1; linarith
          obtain ⟨u, hlo, hhi, hfu0⟩ :=
            DefPred.ivt hM hu_le (hf_def_poly (-P)) (hf_cont_poly (-P)) hlo_neg hhi_pos
          rw [map_neg, neg_eq_zero] at hfu0
          exact ⟨u, abs_le.mpr ⟨by dsimp only [u_lo] at hlo; linarith,
            by dsimp only [u_hi] at hhi; linarith⟩, hfu0⟩
        · have hlo_neg : aeval (expLiftRing (mExp (M := M)) n (pt s u_lo)) P ≤ 0 := by
            have h1 := (abs_lt.mp hlo_err).2
            rw [abs_of_pos hpos] at h1; dsimp only [evP] at h1; linarith
          have hhi_pos : 0 ≤ aeval (expLiftRing (mExp (M := M)) n (pt s u_hi)) P := by
            have h1 := (abs_lt.mp hhi_err).1
            rw [abs_of_pos hpos] at h1; dsimp only [evP] at h1; linarith
          obtain ⟨u, hlo, hhi, hfu0⟩ :=
            DefPred.ivt hM hu_le (hf_def_poly P) (hf_cont_poly P) hlo_neg hhi_pos
          exact ⟨u, abs_le.mpr ⟨by dsimp only [u_lo] at hlo; linarith,
            by dsimp only [u_hi] at hhi; linarith⟩, hfu0⟩
      -- Now use `hex_u` at `s = h` and `s = -h` with local minimality of `G`!
      have hsign : ∀ s : M, |s| = h → 0 ≤ (dG i + lam * dG j) * s + (|dG j| + 1) * ε * h := by
        intro s hs_abs
        obtain ⟨u, hu_close, hP0⟩ := hex_u s hs_abs
        have hu_abs : |u| ≤ (|lam| + ε) * h := by
          have h1 : |u| ≤ |u - lam * s| + |lam * s| := by
            calc |u| = |(u - lam * s) + lam * s| := by congr 1; ring
              _ ≤ |u - lam * s| + |lam * s| := abs_add_le _ _
          rw [abs_mul, hs_abs] at h1; linarith
        have hsu : |s| + |u| ≤ A * h := by
          have h1 : |s| + |u| ≤ (1 + |lam| + ε) * h := by linarith
          exact le_trans h1 (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (le_of_lt hh_pos))
        have hnear : ∀ k : Fin n, |pt s u k - x₀ k| ≤ h₁ := fun k => by
          have h1 : |pt s u k - x₀ k| ≤ |s| + |u| := by
            rw [hpt_diff s u k]; split_ifs <;> simp <;> linarith [abs_nonneg s, abs_nonneg u]
          have h2 : A * h ≤ h₁ := by
            have := mul_le_mul_of_nonneg_left hh_le_h2 (le_of_lt hA_pos)
            rwa [mul_div_cancel₀ _ (ne_of_gt hA_pos)] at this
          exact le_trans h1 (le_trans hsu h2)
        have hinR : ∀ k : Fin n, |pt s u k| ≤ R := fun k => by
          have h1 : |pt s u k| ≤ |pt s u k - x₀ k| + |x₀ k| := by
            calc |pt s u k| = |(pt s u k - x₀ k) + x₀ k| := by congr 1; ring
              _ ≤ |pt s u k - x₀ k| + |x₀ k| := abs_add_le _ _
          have h2 : |pt s u k - x₀ k| ≤ (2 : M)⁻¹ := le_trans (hnear k) (min_le_right _ _)
          have h3 : |x₀ k| ≤ ∑ l : Fin n, |x₀ l| :=
            Finset.single_le_sum (fun l _ => abs_nonneg (x₀ l)) (Finset.mem_univ k)
          have h4 : (2 : M)⁻¹ ≤ 1 := by norm_num
          linarith
        have hG_ge : evG x₀ ≤ evG (pt s u) :=
          hmin (pt s u) (fun k => le_trans (hnear k) (min_le_left _ _)) hP0
        have hTG := hTayG x₀ (pt s u) hx0R hinR (fun k => le_trans (hnear k) (min_le_right _ _))
        rw [hpt_lin s u dG, hpt_sum_abs s u] at hTG
        have hsq : (|s| + |u|) ^ 2 ≤ (A * h) ^ 2 := by
          have hnn : 0 ≤ |s| + |u| := add_nonneg (abs_nonneg s) (abs_nonneg u)
          nlinarith
        have hG_err : CG * (A * h) ^ 2 ≤ ε * h := by
          have h1 : CG * (A * h) ^ 2 ≤ (CG + 1) * A ^ 2 * h * h := by
            have : (A * h) ^ 2 = A ^ 2 * h * h := by ring
            rw [this]; nlinarith [sq_nonneg A, sq_nonneg h]
          have h2 : (CG + 1) * A ^ 2 * h ≤ ε := by
            have h3 := mul_le_mul_of_nonneg_left hh_le_h4 (by positivity : (0 : M) ≤ (CG + 1) * A ^ 2)
            have h4 : (CG + 1) * A ^ 2 * h₄ = ε := by
              dsimp only [h₄]
              have hne1 : (CG + 1 : M) ≠ 0 := ne_of_gt (by linarith)
              have hne2 : A ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hA_pos)
              field_simp [hne1, hne2]
            linarith
          exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hh_pos))
        have hdiff_le : evG (pt s u) - evG x₀ ≤ dG i * s + dG j * u + ε * h := by
          have h1 := (abs_le.mp hTG).2
          have h2 : CG * (|s| + |u|) ^ 2 ≤ CG * (A * h) ^ 2 := mul_le_mul_of_nonneg_left hsq hCG_nn
          linarith
        have hdGj_u : dG j * u ≤ dG j * (lam * s) + |dG j| * ε * h := by
          have h1 : dG j * (u - lam * s) ≤ |dG j| * (ε * h) :=
            le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu_close (abs_nonneg _))
          linarith
        linarith
      have hpos_s := hsign h (abs_of_pos hh_pos)
      have hneg_s := hsign (-h) (by rw [abs_neg, abs_of_pos hh_pos])
      rw [abs_le]
      constructor
      · have h1 : -((|dG j| + 1) * ε) * h ≤ (dG i + lam * dG j) * h := by linarith
        exact le_of_mul_le_mul_right h1 hh_pos
      · have h1 : (dG i + lam * dG j) * h ≤ ((|dG j| + 1) * ε) * h := by linarith
        exact le_of_mul_le_mul_right h1 hh_pos
    -- Since `|dG i + lam * dG j| ≤ (|dG j| + 1) * ε` for all `0 < ε ≤ 1`, `dG i + lam * dG j = 0`!
    have hzero : dG i + lam * dG j = 0 := by
      by_contra hne
      have hpos : 0 < |dG i + lam * dG j| := abs_pos.mpr hne
      let ε : M := min 1 (|dG i + lam * dG j| / (2 * (|dG j| + 1)))
      have hden_pos : (0 : M) < 2 * (|dG j| + 1) := by linarith [abs_nonneg (dG j)]
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hpos hden_pos)
      have hle := hbound ε hε_pos (min_le_left _ _)
      have hε_le : (|dG j| + 1) * ε ≤ |dG i + lam * dG j| / 2 := by
        have h1 : (|dG j| + 1) * ε ≤ (|dG j| + 1) * (|dG i + lam * dG j| / (2 * (|dG j| + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [abs_nonneg (dG j)])
        have hne1 : (|dG j| + 1 : M) ≠ 0 := ne_of_gt (by linarith [abs_nonneg (dG j)])
        have h2 : (|dG j| + 1) * (|dG i + lam * dG j| / (2 * (|dG j| + 1))) = |dG i + lam * dG j| / 2 := by
          field_simp [hne1]
        linarith
      linarith
    -- Multiply `dG i + lam * dG j = 0` by `dP j`:
    have hmul : (dG i + lam * dG j) * dP j = 0 := by rw [hzero, zero_mul]
    have hlhs : (dG i + lam * dG j) * dP j = dG i * dP j - dG j * dP i := by
      dsimp only [lam]
      field_simp [hdPj_ne]
      ring
    linarith
  intro i j
  by_cases hij : i = j
  · subst hij; ring
  · by_cases hj : dP j = 0
    · by_cases hi : dP i = 0
      · change dG i * dP j = dG j * dP i; rw [hi, hj, mul_zero, mul_zero]
      · exact (hcore j i (Ne.symm hij) hi).symm
    · exact hcore i j hij hj

end FiberCut

end FODecide.RealExp
