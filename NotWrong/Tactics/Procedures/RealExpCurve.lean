module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Topology.Order.IntermediateValue
public import NotWrong.Tactics.Procedures.RealExpAlgJac

@[expose] public section

/-!
# Implicit Function Curve, Gronwall Uniqueness & Transcendence-Degree Drop

This module proves the analytic half of Macintyre–Wilkie's existential completeness theorem:
1. `gronwall_zero_of_linear_ode`: elementary 15-line Gronwall uniqueness for linear ODEs
   `|y'_m(t)| ≤ M ∑_l |y_l(t)|` with `y(0) = 0`.
2. `exists_max_invertible_submatrix`: extracts a maximal invertible `s × s` submatrix of any
   `k × r` real matrix.
3. `exists_curve_trdeg_drop`: given `b : Fin r → ℝ`, a maximal `ℚ`-algebraically independent
   subset `T` of `z := Sum.elim b (Real.exp ∘ b)`, and the polynomial generators `H` from
   `algJacCriterion`, if `rank J_exp(H)(b) < r`, produces a new point `b' : Fin r → ℝ`
   satisfying the same `eqs` and `ineqs` with strictly smaller transcendence degree (`< T.card`).
-/

namespace FODecide.RealExp

open MvPolynomial

/-! ## Section 1: Elementary Gronwall Uniqueness Lemma -/

/-- If `y : ℝ → Fin k → ℝ` is differentiable on `[0, ε]` with `y 0 = 0` and
    `|y'_m(t)| ≤ M * ∑ l, |y_l(t)|`, then `y t = 0` for all `t ∈ [0, ε]`. -/
lemma gronwall_zero_of_linear_ode {k : ℕ} {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (y y' : ℝ → Fin k → ℝ)
    (hy0 : y 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ m : Fin k, HasDerivAt (fun s => y s m) (y' t m) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ m : Fin k, |y' t m| ≤ M * ∑ l : Fin k, |y t l|) :
    ∀ t ∈ Set.Icc (0 : ℝ) ε, y t = 0 := by
  set c : ℝ := 2 * M * (k : ℝ) + 1
  let E : ℝ → ℝ := fun t => Real.exp (-c * t) * ∑ m : Fin k, (y t m) ^ 2
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      HasDerivAt E
        (Real.exp (-c * t) *
          (-c * (∑ m : Fin k, (y t m) ^ 2) + ∑ m : Fin k, 2 * y t m * y' t m)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
      have hlin : HasDerivAt (fun s => -c * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact hlin.exp
    have h2 : HasDerivAt (fun s => ∑ m : Fin k, (y s m) ^ 2)
        (∑ m : Fin k, 2 * y t m * y' t m) t := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have hm := hderiv t ht m
      have heq1 : (fun s => (y s m) ^ 2) = (fun s => y s m * y s m) := funext fun s => pow_two _
      have heq2 : 2 * y t m * y' t m = y' t m * y t m + y t m * y' t m := by ring
      rw [heq1, heq2]
      exact hm.mul hm
    convert h1.mul h2 using 1
    ring
  have hE_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) ε, deriv E t ≤ 0 := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) ?_
    have hsum_le : ∑ m : Fin k, 2 * y t m * y' t m ≤
        2 * M * (k : ℝ) * ∑ m : Fin k, (y t m) ^ 2 := by
      have h1 : ∑ m : Fin k, 2 * y t m * y' t m ≤
          ∑ m : Fin k, 2 * |y t m| * |y' t m| := by
        refine Finset.sum_le_sum fun m _ => ?_
        have := le_abs_self (2 * y t m * y' t m)
        simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc] using this
      have h2 : ∑ m : Fin k, 2 * |y t m| * |y' t m| ≤
          ∑ m : Fin k, 2 * M * |y t m| * ∑ l : Fin k, |y t l| := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hb := hbound t ht m
        have hnn : 0 ≤ 2 * |y t m| := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hb hnn]
      have h3 : (∑ m : Fin k, 2 * M * |y t m| * ∑ l : Fin k, |y t l|) =
          M * ∑ m : Fin k, ∑ l : Fin k, 2 * |y t m| * |y t l| := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro l _; ring
      have h4 : ∑ m : Fin k, ∑ l : Fin k, 2 * |y t m| * |y t l| ≤
          ∑ m : Fin k, ∑ l : Fin k, ((y t m) ^ 2 + (y t l) ^ 2) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l _ => ?_
        have hsq : 0 ≤ (|y t m| - |y t l|) ^ 2 := sq_nonneg _
        have habs_m : |y t m| ^ 2 = (y t m) ^ 2 := sq_abs _
        have habs_l : |y t l| ^ 2 = (y t l) ^ 2 := sq_abs _
        nlinarith
      have h5 : (∑ m : Fin k, ∑ l : Fin k, ((y t m) ^ 2 + (y t l) ^ 2)) =
          2 * (k : ℝ) * ∑ m : Fin k, (y t m) ^ 2 := by
        have hinner : ∀ m : Fin k, (∑ l : Fin k, ((y t m) ^ 2 + (y t l) ^ 2)) =
            (k : ℝ) * (y t m) ^ 2 + ∑ l : Fin k, (y t l) ^ 2 := by
          intro m
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have h6 : M * ∑ m : Fin k, ∑ l : Fin k, 2 * |y t m| * |y t l| ≤
          M * (2 * (k : ℝ) * ∑ m : Fin k, (y t m) ^ 2) :=
        mul_le_mul_of_nonneg_left (h4.trans_eq h5) hM
      linarith
    have hnn : 0 ≤ ∑ m : Fin k, (y t m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc : c = 2 * M * (k : ℝ) + 1 := rfl
    nlinarith
  have hE_cont : ContinuousOn E (Set.Icc 0 ε) :=
    fun t ht => (hE_deriv t ht).continuousAt.continuousWithinAt
  have hE_diff : DifferentiableOn ℝ E (interior (Set.Icc 0 ε)) :=
    fun t ht => (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hAnti : AntitoneOn E (Set.Icc 0 ε) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 ε) hE_cont hE_diff
      (fun t ht => hE_nonpos t (interior_subset ht))
  intro t ht
  have hEt_le : E t ≤ E 0 := hAnti (Set.left_mem_Icc.mpr hε) ht ht.1
  have hE0 : E 0 = 0 := by simp [E, hy0]
  rw [hE0] at hEt_le
  have hsum_le0 : ∑ m : Fin k, (y t m) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hEt_le (Real.exp_pos _)
  funext m
  have hm_le0 : (y t m) ^ 2 ≤ 0 := by
    have hle := Finset.single_le_sum (f := fun l : Fin k => (y t l) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
    linarith
  exact sq_eq_zero_iff.mp (le_antisymm hm_le0 (sq_nonneg _))

/-! ## Section 2: Maximal Invertible Submatrix Extraction -/

/-- Any `k × r` real matrix admits a maximal invertible `s × s` submatrix (`s ≤ min k r`):
    `det (J.submatrix R₀ C₀) ≠ 0`, `R₀` and `C₀` are injective, and every `(s + 1) × (s + 1)`
    submatrix of `J` has determinant `0`. -/
lemma exists_max_invertible_submatrix {k r : ℕ} (J : Matrix (Fin k) (Fin r) ℝ) :
    ∃ (s : ℕ) (R₀ : Fin s → Fin k) (C₀ : Fin s → Fin r),
      s ≤ k ∧ s ≤ r ∧
      Function.Injective R₀ ∧ Function.Injective C₀ ∧
      (J.submatrix R₀ C₀).det ≠ 0 ∧
      ∀ (R₁ : Fin (s + 1) → Fin k) (C₁ : Fin (s + 1) → Fin r),
        (J.submatrix R₁ C₁).det = 0 := by
  let P (s : ℕ) : Prop :=
    ∃ (R₀ : Fin s → Fin k) (C₀ : Fin s → Fin r), (J.submatrix R₀ C₀).det ≠ 0
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  have hP_le : ∀ s, P s → s ≤ k ∧ s ≤ r := by
    rintro s ⟨R₀, C₀, hdet⟩
    constructor
    · by_contra hgt
      have hnot_inj : ¬ Function.Injective R₀ := by
        intro hinj
        have := Fintype.card_le_of_injective R₀ hinj
        simp only [Fintype.card_fin] at this; omega
      rw [Function.Injective] at hnot_inj; push_neg at hnot_inj
      obtain ⟨i, j, hij, hne⟩ := hnot_inj
      exact hdet (Matrix.det_zero_of_row_eq hne (by ext l; simp [Matrix.submatrix, hij]))
    · by_contra hgt
      have hnot_inj : ¬ Function.Injective C₀ := by
        intro hinj
        have := Fintype.card_le_of_injective C₀ hinj
        simp only [Fintype.card_fin] at this; omega
      rw [Function.Injective] at hnot_inj; push_neg at hnot_inj
      obtain ⟨i, j, hij, hne⟩ := hnot_inj
      exact hdet (Matrix.det_zero_of_column_eq hne (fun l => by simp [Matrix.submatrix, hij]))
  -- Take maximal s ∈ Finset.range (k + 1) satisfying P s
  let S : Finset ℕ := (Finset.range (k + 1)).filter P
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hP0⟩⟩
  let s := S.max' hS_ne
  have hs_mem : s ∈ S := Finset.max'_mem S hS_ne
  have hPs : P s := (Finset.mem_filter.mp hs_mem).2
  obtain ⟨R₀, C₀, hdet⟩ := hPs
  have hle := hP_le s ⟨R₀, C₀, hdet⟩
  have hR₀_inj : Function.Injective R₀ := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by ext l; simp [Matrix.submatrix, hij]))
  have hC₀_inj : Function.Injective C₀ := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne (fun l => by simp [Matrix.submatrix, hij]))
  refine ⟨s, R₀, C₀, hle.1, hle.2, hR₀_inj, hC₀_inj, hdet, ?_⟩
  intro R₁ C₁
  by_contra hne1
  have hP1 : P (s + 1) := ⟨R₁, C₁, hne1⟩
  have hle1 := (hP_le (s + 1) hP1).1
  have hmem1 : s + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP1⟩
  have hmax : s + 1 ≤ s := Finset.le_max' S (s + 1) hmem1
  omega

/-! ## Section 3: Smoothness & Derivatives of Exponential Polynomial Maps -/

/-- Real evaluation of `P : MvPolynomial (Fin r ⊕ Fin r) ℤ` at `(x, exp x)`. -/
noncomputable def evalExpMv {r : ℕ} (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) (x : Fin r → ℝ) : ℝ :=
  aeval (Sum.elim x (Real.exp ∘ x)) P

/-- Exponential partial derivative `D_j P = ∂P/∂X_j + Y_j · ∂P/∂Y_j` as an integer polynomial. -/
noncomputable def dExpMv {r : ℕ} (j : Fin r) (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) :
    MvPolynomial (Fin r ⊕ Fin r) ℤ :=
  pderiv (Sum.inl j) P + X (Sum.inr j) * pderiv (Sum.inr j) P

lemma contDiff_evalExpMv {r : ℕ} (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) :
    ContDiff ℝ 1 (evalExpMv P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have : evalExpMv (C a : MvPolynomial (Fin r ⊕ Fin r) ℤ) = fun _ => (a : ℝ) := by
        funext x; simp [evalExpMv]
      rw [this]; exact contDiff_const
  | add p q ihp ihq =>
      have : evalExpMv (p + q) = fun x => evalExpMv p x + evalExpMv q x := by
        funext x; simp [evalExpMv]
      rw [this]; exact ihp.add ihq
  | mul_X p w ihp =>
      have : evalExpMv (p * X w) = fun x => evalExpMv p x * Sum.elim x (Real.exp ∘ x) w := by
        funext x; simp [evalExpMv]
      rw [this]
      refine ihp.mul ?_
      cases w with
      | inl i => exact contDiff_apply ℝ (fun _ : Fin r => ℝ) i
      | inr i => exact (Real.contDiff_exp (n := 1)).comp (contDiff_apply ℝ (fun _ : Fin r => ℝ) i)

lemma hasFDerivAt_evalExpMv {r : ℕ} (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) (x : Fin r → ℝ) :
    HasFDerivAt (evalExpMv P)
      (∑ j : Fin r, evalExpMv (dExpMv j P) x •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have h0 : (∑ j : Fin r, evalExpMv (dExpMv j (C a)) x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp [dExpMv, evalExpMv]
      rw [h0]
      have hf : evalExpMv (C a : MvPolynomial (Fin r ⊕ Fin r) ℤ) = fun _ => (a : ℝ) := by
        funext y; simp [evalExpMv]
      rw [hf]; exact hasFDerivAt_const _ x
  | add p q ihp ihq =>
      have hf : evalExpMv (p + q) = fun y => evalExpMv p y + evalExpMv q y := by
        funext y; simp [evalExpMv]
      rw [hf]
      have hderiv_eq : (∑ j : Fin r, evalExpMv (dExpMv j (p + q)) x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) =
          (∑ j : Fin r, evalExpMv (dExpMv j p) x •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) +
          (∑ j : Fin r, evalExpMv (dExpMv j q) x •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) := by
        ext v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [dExpMv, evalExpMv, map_add, map_mul]; ring
      rw [hderiv_eq]
      exact ihp.fun_add ihq
  | mul_X p w ihp =>
      have hf : evalExpMv (p * X w) = fun y => evalExpMv p y * Sum.elim y (Real.exp ∘ y) w := by
        funext y; simp [evalExpMv]
      rw [hf]
      have hw : HasFDerivAt (fun y : Fin r → ℝ => Sum.elim y (Real.exp ∘ y) w)
          (match w with
           | Sum.inl i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i
           | Sum.inr i => Real.exp (x i) •
               ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) x := by
        cases w with
        | inl i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).hasFDerivAt
        | inr i =>
            have hproj : HasFDerivAt (fun y : Fin r → ℝ => y i)
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) x :=
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).hasFDerivAt
            convert (Real.hasDerivAt_exp (x i)).comp_hasFDerivAt x hproj using 1
            ext v; simp [mul_comm]
      have hmul := ihp.fun_mul hw
      have hderiv_eq : (∑ j : Fin r, evalExpMv (dExpMv j (p * X w)) x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) =
          evalExpMv p x • (match w with
           | Sum.inl i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i
           | Sum.inr i => Real.exp (x i) •
               ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) +
          Sum.elim x (Real.exp ∘ x) w •
            (∑ j : Fin r, evalExpMv (dExpMv j p) x •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) := by
        ext v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        cases w with
        | inl i =>
            dsimp only
            simp only [Sum.elim_inl, ContinuousLinearMap.proj_apply, Finset.mul_sum]
            have hi : evalExpMv p x * v i =
                ∑ j : Fin r, (if j = i then evalExpMv p x else 0) * v j := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hi, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            simp only [dExpMv, pderiv_mul, pderiv_X, evalExpMv, map_add, map_mul, aeval_X,
              Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.single_apply]
            by_cases hji : j = i
            · subst hji; simp; ring
            · simp [hji, Ne.symm hji]; ring
        | inr i =>
            dsimp only
            simp only [Sum.elim_inr, Function.comp_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
            have hi : evalExpMv p x * (Real.exp (x i) * v i) =
                ∑ j : Fin r, (if j = i then evalExpMv p x * Real.exp (x i) else 0) * v j := by
              rw [Finset.sum_eq_single i]
              · simp [mul_assoc]
              · intro j _ hji; simp [hji]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hi, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            simp only [dExpMv, pderiv_mul, pderiv_X, evalExpMv, map_add, map_mul, aeval_X,
              Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.single_apply]
            by_cases hji : j = i
            · subst hji; simp; ring
            · simp [hji, Ne.symm hji]; ring
      rw [hderiv_eq]
      exact hmul.congr_fderiv (by cases w <;> ext v <;> simp [add_comm])

/-- Smoothness of `aeval` on `ℝ^{2r}` for any `P : MvPolynomial (Fin r ⊕ Fin r) ℤ`. -/
lemma hasStrictFDerivAt_aeval {r : ℕ} (P : MvPolynomial (Fin r ⊕ Fin r) ℤ)
    (w : Fin r ⊕ Fin r → ℝ) :
    HasStrictFDerivAt (fun z : Fin r ⊕ Fin r → ℝ => aeval z P)
      (∑ i : Fin r ⊕ Fin r, aeval w (pderiv i P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) i) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have h0 : (∑ i : Fin r ⊕ Fin r, aeval w (pderiv i (C a)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) i) = 0 := by
        apply Finset.sum_eq_zero; intro i _; simp
      rw [h0]
      have hf : (fun z : Fin r ⊕ Fin r → ℝ => aeval z (C a)) = fun _ => (a : ℝ) := by
        funext z; simp
      rw [hf]; exact hasStrictFDerivAt_const _ w
  | add p q ihp ihq =>
      have hf : (fun z : Fin r ⊕ Fin r → ℝ => aeval z (p + q)) =
          fun z => aeval z p + aeval z q := by funext z; simp
      rw [hf]
      convert ihp.add ihq using 1
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum',
        Finset.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, ← Finset.sum_add_distrib, map_add]
      apply Finset.sum_congr rfl; intro i _; ring
  | mul_X p j ihp =>
      have hf : (fun z : Fin r ⊕ Fin r → ℝ => aeval z (p * X j)) =
          fun z => aeval z p * z j := by funext z; simp
      rw [hf]
      have hj : HasStrictFDerivAt (fun z : Fin r ⊕ Fin r → ℝ => z j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) j) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) j).hasStrictFDerivAt
      convert ihp.mul hj using 1
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Finset.mul_sum]
      have hsumj : aeval w p * v j = ∑ i : Fin r ⊕ Fin r, (if i = j then aeval w p else 0) * v i := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsumj, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij, Ne.symm hij]; ring

/-! ## Section 4: Transcendence-Degree Upper Bound Helper -/

/-- If `z : σ → ℝ` has every coordinate algebraic over `IntermediateField.adjoin ℚ (z '' S)`,
    then every `ℚ`-algebraically independent subset `T' : Finset σ` has `T'.card ≤ S.card`. -/
lemma card_le_of_all_algebraic_over {σ : Type} [DecidableEq σ] [Fintype σ]
    (z : σ → ℝ) (S : Finset σ)
    (halg : ∀ w : σ, IsAlgebraic (IntermediateField.adjoin ℚ (z '' (S : Set σ))) (z w))
    (T' : Finset σ) (hT' : AlgebraicIndependent ℚ (fun i : T' => z i.1)) :
    T'.card ≤ S.card := by
  classical
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range z)
  let Cands : Finset (Finset σ) :=
    S.powerset.filter fun B => AlgebraicIndependent ℚ (fun i : B => z i.1)
  have hC_ne : Cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S,
    algebraicIndependent_empty_type⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := Cands.exists_max_image Finset.card hC_ne
  have hB_sub : B ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1
  have hB_indep : AlgebraicIndependent ℚ (fun i : B => z i.1) := (Finset.mem_filter.mp hB_mem).2
  -- Map B into K
  let fB : B → K := fun i => ⟨z i.1, IntermediateField.subset_adjoin _ _ ⟨i.1, rfl⟩⟩
  have hfB_indep : AlgebraicIndependent ℚ fB := by
    have hcomp : K.val ∘ fB = fun i : B => z i.1 := rfl
    rw [← hcomp] at hB_indep
    exact AlgebraicIndependent.of_comp K.val hB_indep
  -- Every z w (w ∈ S) is algebraic over Algebra.adjoin ℚ (Set.range fB_R)
  let fB_R : B → ℝ := fun i => z i.1
  have hfB_R_indep : AlgebraicIndependent ℚ fB_R := hB_indep
  have hB_alg_S : ∀ w ∈ S, IsAlgebraic (Algebra.adjoin ℚ (Set.range fB_R)) (z w) := by
    intro w hwS
    by_cases hwB : w ∈ B
    · exact isAlgebraic_algebraMap
        (⟨z w, Algebra.subset_adjoin ⟨⟨w, hwB⟩, rfl⟩⟩ :
          Algebra.adjoin ℚ (Set.range fB_R))
    · by_contra htr
      have hopt : AlgebraicIndependent ℚ (fun o : Option B => o.elim (z w) fB_R) :=
        (hfB_R_indep.option_iff_transcendental (z w)).mpr htr
      -- Reindex (insert w B : Finset σ) ≃ Option B
      let IT : Finset σ := insert w B
      let e : IT ≃ Option B :=
        { toFun := fun i => if h : i.1 = w then none else
            some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          invFun := fun o => o.elim ⟨w, Finset.mem_insert_self _ _⟩
            (fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          left_inv := fun i => by
            by_cases h : i.1 = w
            · simp only [dif_pos h]; exact Subtype.ext h.symm
            · simp only [dif_neg h, Option.elim_some]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some i =>
                have hne : i.1 ≠ w := fun h => hwB (h ▸ i.2)
                simp [hne] }
      have hind_ins : AlgebraicIndependent ℚ (fun i : IT => z i.1) := by
        have hcomp : (fun o : Option B => o.elim (z w) fB_R) ∘ e =
            fun i : IT => z i.1 := by
          funext i
          simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
          by_cases h : i.1 = w
          · simp [h]
          · simp [h, fB_R]
        rw [← hcomp]
        exact hopt.comp e e.injective
      have hmem : insert w B ∈ Cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hwS, hB_sub⟩), hind_ins⟩
      have hle := hB_max (insert w B) hmem
      rw [Finset.card_insert_of_notMem hwB] at hle
      omega
  -- Hence every element of K is algebraic over Algebra.adjoin ℚ (Set.range fB)
  have hK_alg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range fB)) K := by
    let FB_sub : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range fB_R)
    let FB : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range fB_R)
    let FS : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (z '' (S : Set σ))
    have hFB_le_FS : FB ≤ FS := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin _ _ ⟨i.1, hB_sub i.2, rfl⟩)
    have hFS_le_K : FS ≤ K := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨w, _, rfl⟩; exact IntermediateField.subset_adjoin _ _ ⟨w, rfl⟩)
    letI : Algebra FB FS := (IntermediateField.inclusion hFB_le_FS).toAlgebra
    letI : Algebra FS K := (IntermediateField.inclusion hFS_le_K).toAlgebra
    letI : Algebra FB K := (IntermediateField.inclusion (le_trans hFB_le_FS hFS_le_K)).toAlgebra
    haveI : IsScalarTower FB FS K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hFS_alg_FB : Algebra.IsAlgebraic FB FS := by
      have hgen : ∀ x ∈ (z '' (S : Set σ)), IsAlgebraic FB x := by
        rintro _ ⟨w, hwS, rfl⟩
        obtain ⟨p, hp0, hp_ev⟩ := hB_alg_S w hwS
        have hsub : FB_sub ≤ FB.toSubalgebra := by
          rw [Algebra.adjoin_le_iff]
          intro y hy; exact IntermediateField.subset_adjoin _ _ hy
        have hinj : Function.Injective (Subalgebra.inclusion hsub) :=
          fun a b hab => Subtype.ext (congr_arg (fun y : FB.toSubalgebra => y.1) hab)
        have hmap_ne : p.map (Subalgebra.inclusion hsub) ≠ 0 := fun h =>
          hp0 (Polynomial.map_injective (Subalgebra.inclusion hsub).toRingHom hinj
            (h.trans (Polynomial.map_zero (Subalgebra.inclusion hsub).toRingHom).symm))
        refine ⟨p.map (Subalgebra.inclusion hsub), hmap_ne, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hp_ev
      let AlgOverFB : IntermediateField ℚ ℝ :=
        { toSubalgebra := (integralClosure FB ℝ).restrictScalars ℚ
          inv_mem' := fun x hx => by
            have hx' : IsIntegral FB x := hx
            rw [← isAlgebraic_iff_isIntegral] at hx'
            exact (isAlgebraic_iff_isIntegral (K := FB)).mp hx'.inv }
      have hle : FS ≤ AlgOverFB := IntermediateField.adjoin_le_iff.mpr fun x hx =>
        (isAlgebraic_iff_isIntegral (K := FB)).mp (hgen x hx)
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      have h1 : IsAlgebraic FB x :=
        (isAlgebraic_iff_isIntegral (K := FB)).mpr (hle hx)
      obtain ⟨p, hp0, hp_ev⟩ := h1
      refine ⟨p, hp0, ?_⟩
      apply Subtype.ext
      have hhom : ((Polynomial.aeval (⟨x, hx⟩ : FS) p : FS) : ℝ) = Polynomial.aeval x p := by
        simp only [Polynomial.aeval_def]
        exact Polynomial.hom_eval₂ p (algebraMap FB FS) FS.val.toRingHom ⟨x, hx⟩
      rw [hhom, hp_ev]; rfl
    have hK_alg_FS : Algebra.IsAlgebraic FS K := by
      let AlgOverFS : IntermediateField ℚ ℝ :=
        { toSubalgebra := (integralClosure FS ℝ).restrictScalars ℚ
          inv_mem' := fun x hx => by
            have hx' : IsIntegral FS x := hx
            rw [← isAlgebraic_iff_isIntegral] at hx'
            exact (isAlgebraic_iff_isIntegral (K := FS)).mp hx'.inv }
      have hle : K ≤ AlgOverFS := IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨w, rfl⟩
        exact (isAlgebraic_iff_isIntegral (K := FS)).mp (halg w))
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      have h1 : IsAlgebraic FS x :=
        (isAlgebraic_iff_isIntegral (K := FS)).mpr (hle hx)
      obtain ⟨p, hp0, hp_ev⟩ := h1
      refine ⟨p, hp0, ?_⟩
      apply Subtype.ext
      have hhom : ((Polynomial.aeval (⟨x, hx⟩ : K) p : K) : ℝ) = Polynomial.aeval x p := by
        simp only [Polynomial.aeval_def]
        exact Polynomial.hom_eval₂ p (algebraMap FS K) K.val.toRingHom ⟨x, hx⟩
      rw [hhom, hp_ev]; rfl
    have hK_alg_FB : Algebra.IsAlgebraic FB K := Algebra.IsAlgebraic.trans FB FS K
    have hK_alg_int : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fB)) K := by
      refine ⟨fun x => ?_⟩
      obtain ⟨p, hp0, hp_ev⟩ := hK_alg_FB.isAlgebraic x
      have hFB_in : ∀ y : FB, y.1 ∈ (IntermediateField.adjoin ℚ (Set.range fB)).map K.val := by
        intro ⟨y, hy⟩
        have hle2 : FB ≤ (IntermediateField.adjoin ℚ (Set.range fB)).map K.val := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨i, rfl⟩
          exact ⟨fB i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩
        exact hle2 hy
      let emb : FB →+* IntermediateField.adjoin ℚ (Set.range fB) :=
        { toFun := fun y =>
            ⟨⟨y.1, le_trans hFB_le_FS hFS_le_K y.2⟩, by
              obtain ⟨k, hk, hkeq⟩ := hFB_in y
              have : k = ⟨y.1, le_trans hFB_le_FS hFS_le_K y.2⟩ := Subtype.ext hkeq
              exact this ▸ hk⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      refine ⟨p.map emb, Polynomial.map_ne_zero hp0, ?_⟩
      apply Subtype.ext
      have h1 : ((Polynomial.aeval x (p.map emb) : K) : ℝ) = ((Polynomial.aeval x p : K) : ℝ) := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
        have heq1 : ((Polynomial.eval₂ ((algebraMap (IntermediateField.adjoin ℚ (Set.range fB)) K).comp emb) x p : K) : ℝ) =
            Polynomial.eval₂ (algebraMap FB ℝ) x.1 p :=
          Polynomial.hom_eval₂ p _ K.val.toRingHom x
        have heq2 : ((Polynomial.eval₂ (algebraMap FB K) x p : K) : ℝ) =
            Polynomial.eval₂ (algebraMap FB ℝ) x.1 p :=
          Polynomial.hom_eval₂ p _ K.val.toRingHom x
        rw [heq1, heq2]
      rw [h1, hp_ev]
    -- Clear denominators from IntermediateField.adjoin ℚ (Set.range fB) to Algebra.adjoin ℚ (Set.range fB)
    let A : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range fB)
    let FracA : IntermediateField ℚ K :=
      { carrier := {y : K | ∃ a b : A, b.1 ≠ 0 ∧ y * b.1 = a.1}
        mul_mem' := by
          rintro x y ⟨ax, bx, hbx, hx⟩ ⟨ay, by_, hby, hy⟩
          exact ⟨ax * ay, bx * by_, mul_ne_zero hbx hby, by
            show x * y * (bx.1 * by_.1) = ax.1 * ay.1
            calc x * y * (bx.1 * by_.1) = (x * bx.1) * (y * by_.1) := by ring
            _ = ax.1 * ay.1 := by rw [hx, hy]⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨ax, bx, hbx, hx⟩ ⟨ay, by_, hby, hy⟩
          exact ⟨ax * by_ + ay * bx, bx * by_, mul_ne_zero hbx hby, by
            show (x + y) * (bx.1 * by_.1) = ax.1 * by_.1 + ay.1 * bx.1
            calc (x + y) * (bx.1 * by_.1) = (x * bx.1) * by_.1 + (y * by_.1) * bx.1 := by ring
            _ = ax.1 * by_.1 + ay.1 * bx.1 := by rw [hx, hy]⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        algebraMap_mem' := fun q => ⟨⟨algebraMap ℚ K q, A.algebraMap_mem q⟩, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro x ⟨ax, bx, hbx, hx⟩
          by_cases hax : ax.1 = 0
          · have hx0 : x = 0 := by
              rw [hax] at hx; exact (mul_eq_zero.mp hx).resolve_right hbx
            rw [hx0, inv_zero]
            exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact ⟨bx, ax, hax, by
              have hx_ne : x ≠ 0 := fun h0 => hax (by rw [h0, zero_mul] at hx; exact hx.symm)
              calc x⁻¹ * ax.1 = x⁻¹ * (x * bx.1) := by rw [hx]
              _ = bx.1 := by rw [← mul_assoc, inv_mul_cancel₀ hx_ne, one_mul]⟩ }
    have hF_le_FracA : IntermediateField.adjoin ℚ (Set.range fB) ≤ FracA :=
      IntermediateField.adjoin_le_iff.mpr fun y hy =>
        ⟨⟨y, Algebra.subset_adjoin hy⟩, 1, one_ne_zero, by simp⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp0, hp_ev⟩ := hK_alg_int.isAlgebraic x
    have hcoeff_frac : ∀ i : ℕ, ∃ a b : A, b.1 ≠ 0 ∧ (p.coeff i).1 * b.1 = a.1 :=
      fun i => hF_le_FracA (p.coeff i).2
    choose a_c b_c hb_ne hab_eq using hcoeff_frac
    let D : A := ∏ i ∈ p.support, b_c i
    have hD_ne : D.1 ≠ 0 := by
      have hD_val : D.1 = ∏ i ∈ p.support, (b_c i).1 := map_prod A.val b_c p.support
      rw [hD_val]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hb_ne i
    let qA : Polynomial A :=
      ∑ i ∈ p.support, Polynomial.C (a_c i * ∏ j ∈ p.support.erase i, b_c j) * Polynomial.X ^ i
    have hqA_map : ∀ i, ((qA.coeff i : A) : K) = D.1 * (p.coeff i).1 := by
      intro i
      have hsum_c : (qA.coeff i) = ∑ j ∈ p.support,
          (Polynomial.C (a_c j * ∏ l ∈ p.support.erase j, b_c l) * Polynomial.X ^ j).coeff i := by
        dsimp only [qA]
        rw [← Polynomial.lcoeff_apply, map_sum]; rfl
      rw [hsum_c]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i ∈ p.support
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Subalgebra.coe_mul]
          have hP_val : (∏ l ∈ p.support.erase i, b_c l : A).1 =
              ∏ l ∈ p.support.erase i, (b_c l).1 := map_prod A.val b_c (p.support.erase i)
          have hD_split : D.1 = (b_c i).1 * ∏ j ∈ p.support.erase i, (b_c j).1 := by
            have hD_val : D.1 = ∏ j ∈ p.support, (b_c j).1 := map_prod A.val b_c p.support
            rw [hD_val, ← Finset.mul_prod_erase p.support (fun j => (b_c j).1) hi]
          rw [hP_val, hD_split, ← hab_eq i]; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero]
        · have hp_i : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
          rw [hp_i]; simp
        · intro j hj; simp [show i ≠ j from fun h => hi (h ▸ hj)]
    have hqA_ne : qA ≠ 0 := by
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hp0
      intro hq0
      have h0 : ((qA.coeff i : A) : K) = 0 := by rw [hq0, Polynomial.coeff_zero]; rfl
      rw [hqA_map i] at h0
      have hpi_ne : (p.coeff i).1 ≠ 0 := fun h =>
        (Polynomial.mem_support_iff.mp hi) (Subtype.ext h)
      exact mul_ne_zero hD_ne hpi_ne h0
    refine ⟨qA, hqA_ne, ?_⟩
    have hmap_eq : Polynomial.map (algebraMap A K) qA =
        Polynomial.C D.1 * Polynomial.map (algebraMap (IntermediateField.adjoin ℚ (Set.range fB)) K) p := by
      apply Polynomial.ext; intro i
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      exact hqA_map i
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap_eq, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_map, ← Polynomial.aeval_def, hp_ev, mul_zero]
  -- From hK_alg, fB is a transcendence basis of K / ℚ!
  have hbasis : IsTranscendenceBasis ℚ fB :=
    hfB_indep.isTranscendenceBasis_iff_isAlgebraic.mpr hK_alg
  have htrdeg_eq : Algebra.trdeg ℚ K = Cardinal.mk B := hbasis.cardinalMk_eq_trdeg.symm
  -- Map T' into K and apply cardinalMk_le_trdeg!
  let fT' : T' → K := fun i => ⟨z i.1, IntermediateField.subset_adjoin _ _ ⟨i.1, rfl⟩⟩
  have hfT'_indep : AlgebraicIndependent ℚ fT' := by
    have hcomp : K.val ∘ fT' = fun i : T' => z i.1 := rfl
    rw [← hcomp] at hT'
    exact AlgebraicIndependent.of_comp K.val hT'
  have hcard_le : Cardinal.mk T' ≤ Cardinal.mk B := by
    rw [← htrdeg_eq]
    exact hfT'_indep.cardinalMk_le_trdeg
  have hnat_le : T'.card ≤ B.card := by
    simpa [Cardinal.mk_fintype, Fintype.card_coe] using hcard_le
  exact le_trans hnat_le (Finset.card_le_card hB_sub)

/-! ## Section 5: Implicit Function Curve + Gronwall Vanishing + Transcendence-Degree Drop -/

/-- Helper: If `Φ : E → E` has `ContDiff ℝ 1 Φ` and an invertible derivative `f' : E ≃L[ℝ] E` at `a`,
    then `Φ` is locally injective at `a`. -/
lemma locally_injective_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : E → E} {f' : E ≃L[ℝ] E} {a : E}
    (hΦ : HasStrictFDerivAt Φ (f' : E →L[ℝ] E) a) :
    ∀ᶠ x in nhds a, Φ x = Φ a → x = a := by
  filter_upwards [hΦ.eventually_left_inverse] with x hx hΦeq
  have h1 := hx
  rw [hΦeq] at h1
  have h2 : hΦ.localInverse Φ f' a (Φ a) = a := hΦ.localInverse_apply_image
  rw [h2] at h1
  exact h1.symm

/-- Given `r > 0`, `b : Fin r → ℝ`, a maximal `ℚ`-algebraically independent subset
    `T : Finset (Fin r ⊕ Fin r)` of `z := Sum.elim b (Real.exp ∘ b)`, the polynomials
    `H : Fin k → MvPolynomial (Fin r ⊕ Fin r) ℤ` and enumeration `u` from `algJacCriterion`,
    and finite lists `eqs ineqs : List ExpPoly` satisfied at `b`:
    if the exponential Jacobian `J_exp(H)(b)` has rank `< r` (equivalently, every `r × r`
    submatrix is singular, which holds whenever `k < r` or `det J_exp(H)(b) = 0`),
    then there exists `b' : Fin r → ℝ` satisfying `eqs` and `ineqs` whose transcendence degree
    over `ℚ` is strictly less than `T.card`. -/
theorem exists_curve_trdeg_drop {r : ℕ} (hr : 0 < r) (b : Fin r → ℝ)
    (T : Finset (Fin r ⊕ Fin r))
    (u : Fin (2 * r - T.card) ≃ {w : Fin r ⊕ Fin r // w ∉ T})
    (H : Fin (2 * r - T.card) → MvPolynomial (Fin r ⊕ Fin r) ℤ)
    (hH_zero : ∀ m, evalExpMv (H m) b = 0)
    (hH_tri : ∀ m l, m < l → pderiv (u l).1 (H m) = 0)
    (hH_diag : ∀ m, aeval (Sum.elim b (Real.exp ∘ b)) (pderiv (u m).1 (H m)) ≠ 0)
    (hH_gen : ∀ P : MvPolynomial (Fin r ⊕ Fin r) ℤ, evalExpMv P b = 0 →
      ∃ (g : MvPolynomial (Fin r ⊕ Fin r) ℤ)
        (A : Fin (2 * r - T.card) → MvPolynomial (Fin r ⊕ Fin r) ℤ),
        evalExpMv g b ≠ 0 ∧ g * P = ∑ m, A m * H m)
    (eqs ineqs : List ExpPoly)
    (heqs : ∀ p ∈ eqs, p.evalR (ExpPoly.extVec b) = 0)
    (hineqs : ∀ g ∈ ineqs, 0 < g.evalR (ExpPoly.extVec b))
    (hrank_lt : ∀ (R₁ : Fin r → Fin (2 * r - T.card)) (C₁ : Fin r → Fin r),
      ((Matrix.of fun m j => evalExpMv (dExpMv j (H m)) b).submatrix R₁ C₁).det = 0) :
    ∃ b' : Fin r → ℝ,
      (∀ p ∈ eqs, p.evalR (ExpPoly.extVec b') = 0) ∧
      (∀ g ∈ ineqs, 0 < g.evalR (ExpPoly.extVec b')) ∧
      (∀ T' : Finset (Fin r ⊕ Fin r),
        AlgebraicIndependent ℚ (fun i : T' => Sum.elim b' (Real.exp ∘ b') i.1) →
        T'.card < T.card) := by
  let k := 2 * r - T.card
  let z : Fin r ⊕ Fin r → ℝ := Sum.elim b (Real.exp ∘ b)
  let J : Matrix (Fin k) (Fin r) ℝ := Matrix.of fun m j => evalExpMv (dExpMv j (H m)) b
  -- Step 1: Extract maximal invertible s × s submatrix of J; since hrank_lt, s < r!
  obtain ⟨s, R₀, C₀, hs_le_k, hs_le_r, hR₀_inj, hC₀_inj, hdet_s, hdet_s1⟩ :=
    exists_max_invertible_submatrix J
  have hs_lt_r : s < r := by
    by_contra hge
    have hsr : s = r := le_antisymm hs_le_r (Nat.le_of_not_lt hge)
    subst hsr
    exact hdet_s (hrank_lt R₀ C₀)
  -- Step 2: Partition Fin r into C₀ (size s) and its complement (size r - s ≥ 1)
  let C₀_set : Finset (Fin r) := Finset.univ.image C₀
  have hC₀_card : C₀_set.card = s := by
    rw [Finset.card_image_of_injective _ hC₀_inj, Finset.card_univ, Fintype.card_fin]
  have hC₀_compl_ne : (C₀_setᶜ : Finset (Fin r)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := Finset.card_compl C₀_set
    rw [hemp, Finset.card_empty, Fintype.card_fin, hC₀_card] at hcard
    omega
  -- Pick a free coordinate jstar ∉ C₀_set
  obtain ⟨jstar, hjstar_mem⟩ := hC₀_compl_ne
  have hjstar : ∀ i : Fin s, C₀ i ≠ jstar := by
    intro i hi
    have : jstar ∈ C₀_set := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    exact (Finset.mem_compl.mp hjstar_mem) this
  -- Build Φ : (Fin r → ℝ) → (Fin r → ℝ) directly:
  -- For j ∈ C₀_set (say j = C₀ i), set Φ(x) j = evalExpMv (H (R₀ i)) x;
  -- for j ∉ C₀_set, set Φ(x) j = x j!
  have hC₀_inv : ∀ j : Fin r, j ∈ C₀_set → ∃! i : Fin s, C₀ i = j := by
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    exact ⟨i, hi, fun i' hi' => hC₀_inj (hi'.trans hi.symm)⟩
  let Φ : (Fin r → ℝ) → (Fin r → ℝ) := fun x j =>
    if h : j ∈ C₀_set then evalExpMv (H (R₀ (hC₀_inv j h).choose)) x else x j
  have hΦ_contDiff : ContDiff ℝ 1 Φ := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j ∈ C₀_set
    · simp only [Φ, dif_pos hj]; exact contDiff_evalExpMv _
    · simp only [Φ, dif_neg hj]; exact contDiff_apply ℝ (fun _ : Fin r => ℝ) j
  -- Derivative matrix of Φ at b
  let MΦ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j l =>
    if h : j ∈ C₀_set then evalExpMv (dExpMv l (H (R₀ (hC₀_inv j h).choose))) b
    else if j = l then 1 else 0
  have hΦ_deriv : HasFDerivAt Φ (Matrix.toLin' MΦ).toContinuousLinearMap b := by
    have hpi : HasFDerivAt Φ (ContinuousLinearMap.pi fun j =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).comp
          (Matrix.toLin' MΦ).toContinuousLinearMap) b := by
      rw [hasFDerivAt_pi]
      intro j
      by_cases hj : j ∈ C₀_set
      · simp only [Φ, dif_pos hj]
        have heq_fderiv : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).comp
            (Matrix.toLin' MΦ).toContinuousLinearMap =
            ∑ l : Fin r, evalExpMv (dExpMv l (H (R₀ (hC₀_inv j hj).choose))) b •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) l := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            MΦ, Matrix.of_apply, dif_pos hj, ContinuousLinearMap.coe_sum', Finset.sum_apply,
            ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
        rw [heq_fderiv]
        exact hasFDerivAt_evalExpMv (H (R₀ (hC₀_inv j hj).choose)) b
      · simp only [Φ, dif_neg hj]
        have heq_fderiv : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).comp
            (Matrix.toLin' MΦ).toContinuousLinearMap =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            MΦ, Matrix.of_apply, dif_neg hj]
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [Ne.symm hlj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [heq_fderiv]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).hasFDerivAt
    convert hpi using 1
    ext v j; simp
  -- MΦ is invertible (injective mulVec) because if MΦ * v = 0 then v_l = 0 for l ∉ C₀_set,
  -- and then (J.submatrix R₀ C₀) * (v ∘ C₀) = 0, so v ∘ C₀ = 0!
  have hMΦ_inj : Function.Injective MΦ.mulVec := by
    change Function.Injective (Matrix.mulVecLin MΦ)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_zero : ∀ j : Fin r, (MΦ.mulVec v) j = 0 := fun j => congr_fun hv j
    have hv_out : ∀ l : Fin r, l ∉ C₀_set → v l = 0 := by
      intro l hl
      have h := hv_zero l
      simp only [Matrix.mulVec, dotProduct, MΦ, Matrix.of_apply, dif_neg hl] at h
      rw [Finset.sum_eq_single l] at h
      · simpa using h
      · intro j _ hjl; simp [Ne.symm hjl]
      · intro hm; exact absurd (Finset.mem_univ l) hm
    have hv_in : (J.submatrix R₀ C₀).mulVec (fun i : Fin s => v (C₀ i)) = 0 := by
      funext i
      have hmem : C₀ i ∈ C₀_set := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have h := hv_zero (C₀ i)
      have hch : (hC₀_inv (C₀ i) hmem).choose = i :=
        hC₀_inj (hC₀_inv (C₀ i) hmem).choose_spec.1
      simp only [Matrix.mulVec, dotProduct, MΦ, Matrix.of_apply, dif_pos hmem, hch] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, J, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ C₀_set) (fun l _ hl => by rw [hv_out l hl, mul_zero])]
      rw [Finset.sum_image (fun a _ b _ hab => hC₀_inj hab)]
    have hunit : IsUnit (J.submatrix R₀ C₀) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_s)
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have hv_in0 : (fun i : Fin s => v (C₀ i)) = 0 := hinj (by rw [hv_in, Matrix.mulVec_zero])
    funext l
    by_cases hl : l ∈ C₀_set
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      exact congr_fun hv_in0 i
    · exact hv_out l hl
  have hMΦ_unit : IsUnit MΦ := Matrix.mulVec_injective_iff_isUnit.mp hMΦ_inj
  have hMΦ_det : MΦ.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det MΦ).mp hMΦ_unit)
  let eΦ : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toLinearMap := Matrix.toLin' MΦ
        invFun := Matrix.toLin' MΦ⁻¹
        left_inv := fun v => by
          simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul MΦ (isUnit_iff_ne_zero.mpr hMΦ_det)]
        right_inv := fun v => by
          simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv MΦ (isUnit_iff_ne_zero.mpr hMΦ_det)] }
  have hΦ_deriv_e : HasFDerivAt Φ (eΦ : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) b := hΦ_deriv
  -- Step 3: Local inverse of Φ gives C¹ curve γ(t) = Φ⁻¹ (Φ b + t • e_{jstar})
  have hΦ_at : ContDiffAt ℝ 1 Φ b := hΦ_contDiff.contDiffAt
  let Φinv := hΦ_at.localInverse hΦ_deriv_e one_ne_zero
  have hΦinv_cd : ContDiffAt ℝ 1 Φinv (Φ b) := hΦ_at.to_localInverse hΦ_deriv_e one_ne_zero
  let dir : Fin r → ℝ := fun j => if j = jstar then 1 else 0
  let γ : ℝ → (Fin r → ℝ) := fun t => Φinv (Φ b + t • dir)
  have hγ0 : γ 0 = b := by
    simp only [γ, zero_smul, add_zero, Φinv]
    exact hΦ_at.localInverse_apply_image hΦ_deriv_e one_ne_zero
  have hγ_cd : ContDiffAt ℝ 1 γ 0 := by
    have hlin : ContDiffAt ℝ 1 (fun t : ℝ => Φ b + t • dir) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have h0 : Φ b + (0 : ℝ) • dir = Φ b := by simp
    have hΦinv_cd' : ContDiffAt ℝ 1 Φinv (Φ b + (0 : ℝ) • dir) := by rwa [h0]
    exact hΦinv_cd'.comp 0 hlin
  -- Step 4: Collect all nonvanishing conditions near b and choose ε > 0
  -- 4a. Polynomial (s+1)×(s+1) minors detP m j vanish at b, so g_mj * detP m j = ∑ l, A_mj l * H l
  let detP (m : Fin k) (j : Fin r) : MvPolynomial (Fin r ⊕ Fin r) ℤ :=
    (Matrix.of fun (a b_idx : Fin (s + 1)) =>
      dExpMv (Fin.snoc (α := fun _ => Fin r) C₀ j b_idx)
        (H (Fin.snoc (α := fun _ => Fin k) R₀ m a))).det
  have hdetP_zero : ∀ m j, evalExpMv (detP m j) b = 0 := by
    intro m j
    simp only [detP, evalExpMv]
    rw [AlgHom.map_det]
    convert hdet_s1 (Fin.snoc (α := fun _ => Fin k) R₀ m)
      (Fin.snoc (α := fun _ => Fin r) C₀ j) using 2
    ext a b_idx; simp [J, evalExpMv]
  have hdetP_gen : ∀ m j, ∃ (g : MvPolynomial (Fin r ⊕ Fin r) ℤ)
      (A : Fin k → MvPolynomial (Fin r ⊕ Fin r) ℤ),
      evalExpMv g b ≠ 0 ∧ g * detP m j = ∑ l, A l * H l :=
    fun m j => hH_gen (detP m j) (hdetP_zero m j)
  choose gM AM hgM_ne hgM_eq using hdetP_gen
  -- 4b. For each p ∈ eqs, g_p * expPolyToMvPoly r p = ∑ l, A_p l * H l
  have heqs_gen : ∀ p ∈ eqs, ∃ (g : MvPolynomial (Fin r ⊕ Fin r) ℤ)
      (A : Fin k → MvPolynomial (Fin r ⊕ Fin r) ℤ),
      evalExpMv g b ≠ 0 ∧ g * expPolyToMvPoly r p = ∑ l, A l * H l := by
    intro p hp
    apply hH_gen
    rw [evalExpMv, aeval_expPolyToMvPoly]
    exact heqs p hp
  -- 4c. Delta(x) = det ((J_exp H x).submatrix R₀ C₀) is nonzero at b
  let Δ (x : Fin r → ℝ) : ℝ :=
    (Matrix.of fun (a b_idx : Fin s) => evalExpMv (dExpMv (C₀ b_idx) (H (R₀ a))) x).det
  have hΔb_ne : Δ b ≠ 0 := hdet_s
  have hΔ_cont : Continuous Δ := by
    unfold Δ
    simp only [Matrix.det_apply]
    have hsum : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → (Fin r → ℝ) → ℝ),
        (∀ a ∈ s, Continuous (f a)) → Continuous (fun x => ∑ a ∈ s, f a x) := by
      intro α _ s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self _ _)).add
            (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hprod : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → (Fin r → ℝ) → ℝ),
        (∀ a ∈ s, Continuous (f a)) → Continuous (fun x => ∏ a ∈ s, f a x) := by
      intro α _ s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (hf a (Finset.mem_insert_self _ _)).mul
            (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine hsum (Finset.univ : Finset (Equiv.Perm (Fin s))) _ fun τ _ => continuous_const.smul ?_
    exact hprod (Finset.univ : Finset (Fin s)) _ fun i _ => (contDiff_evalExpMv _).continuous
  -- 4d. Local injectivity of Ψ : (Fin r ⊕ Fin r → ℝ) → (Fin r ⊕ Fin r → ℝ)
  let Ψ : (Fin r ⊕ Fin r → ℝ) → (Fin r ⊕ Fin r → ℝ) := fun w i =>
    if h : i ∈ T then w i else aeval w (H (u.symm ⟨i, h⟩))
  let MΨ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.of fun i l =>
    if h : i ∈ T then (if i = l then 1 else 0)
    else aeval z (pderiv l (H (u.symm ⟨i, h⟩)))
  have hΨ_deriv : HasStrictFDerivAt Ψ (Matrix.toLin' MΨ).toContinuousLinearMap z := by
    have hpi : HasStrictFDerivAt Ψ (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) i).comp
          (Matrix.toLin' MΨ).toContinuousLinearMap) z := by
      rw [hasStrictFDerivAt_pi]
      intro i
      by_cases hi : i ∈ T
      · simp only [Ψ, dif_pos hi]
        have heq_fderiv : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) i).comp
            (Matrix.toLin' MΨ).toContinuousLinearMap =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) i := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            MΨ, Matrix.of_apply, dif_pos hi]
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hli; simp [Ne.symm hli]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [heq_fderiv]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) i).hasStrictFDerivAt
      · simp only [Ψ, dif_neg hi]
        have heq_fderiv : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) i).comp
            (Matrix.toLin' MΨ).toContinuousLinearMap =
            ∑ l : Fin r ⊕ Fin r, aeval z (pderiv l (H (u.symm ⟨i, hi⟩))) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ⊕ Fin r => ℝ) l := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            MΨ, Matrix.of_apply, dif_neg hi, ContinuousLinearMap.coe_sum', Finset.sum_apply,
            ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
        rw [heq_fderiv]
        exact hasStrictFDerivAt_aeval (H (u.symm ⟨i, hi⟩)) z
    convert hpi using 1
    ext v i; simp
  have hMΨ_inj : Function.Injective MΨ.mulVec := by
    change Function.Injective (Matrix.mulVecLin MΨ)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv0 : ∀ i, (MΨ.mulVec v) i = 0 := fun i => congr_fun hv i
    have hv_T : ∀ i ∈ T, v i = 0 := by
      intro i hi
      have h := hv0 i
      simp only [Matrix.mulVec, dotProduct, MΨ, Matrix.of_apply, dif_pos hi] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro l _ hli; simp [Ne.symm hli]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    -- Strong induction on m : Fin k using lower-triangularity hH_tri and hH_diag
    have hv_U : ∀ (n : ℕ) (hn : n < k), v (u ⟨n, hn⟩).1 = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro hn
          let m : Fin k := ⟨n, hn⟩
          have hm_notT : (u m).1 ∉ T := (u m).2
          have h := hv0 (u m).1
          simp only [Matrix.mulVec, dotProduct, MΨ, Matrix.of_apply, dif_neg hm_notT] at h
          have hsym : u.symm ⟨(u m).1, hm_notT⟩ = m := u.symm_apply_apply m
          rw [hsym] at h
          have hsum_single : (∑ l : Fin r ⊕ Fin r, aeval z (pderiv l (H m)) * v l) =
              aeval z (pderiv (u m).1 (H m)) * v (u m).1 := by
            rw [Finset.sum_eq_single (u m).1]
            · intro l _ hlm
              by_cases hlT : l ∈ T
              · rw [hv_T l hlT, mul_zero]
              · let l' : Fin k := u.symm ⟨l, hlT⟩
                have hl_eq : (u l').1 = l := congr_arg Subtype.val (u.apply_symm_apply ⟨l, hlT⟩)
                have hne : l'.val ≠ m.val := fun heq => hlm (by rw [← hl_eq]; exact congr_arg (fun x => (u x).1) (Fin.ext heq))
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · rw [← hl_eq, ih l'.val hlt l'.isLt, mul_zero]
                · rw [← hl_eq, hH_tri m l' hgt, map_zero, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hsum_single] at h
          exact (mul_eq_zero.mp h).resolve_left (hH_diag m)
    funext i
    by_cases hi : i ∈ T
    · exact hv_T i hi
    · have := hv_U (u.symm ⟨i, hi⟩).val (u.symm ⟨i, hi⟩).isLt
      have heq : (u ⟨(u.symm ⟨i, hi⟩).val, (u.symm ⟨i, hi⟩).isLt⟩).1 = i := by
        simpa using congr_arg Subtype.val (u.apply_symm_apply ⟨i, hi⟩)
      rwa [heq] at this
  have hMΨ_det : MΨ.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det MΨ).mp (Matrix.mulVec_injective_iff_isUnit.mp hMΨ_inj))
  let eΨ : (Fin r ⊕ Fin r → ℝ) ≃L[ℝ] (Fin r ⊕ Fin r → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toLinearMap := Matrix.toLin' MΨ
        invFun := Matrix.toLin' MΨ⁻¹
        left_inv := fun v => by
          simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul MΨ (isUnit_iff_ne_zero.mpr hMΨ_det)]
        right_inv := fun v => by
          simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv MΨ (isUnit_iff_ne_zero.mpr hMΨ_det)] }
  have hΨ_inj : ∀ᶠ w in nhds z, Ψ w = Ψ z → w = z :=
    locally_injective_of_hasStrictFDerivAt (f' := eΨ) hΨ_deriv
  -- 4e. Gather all `Eventually` conditions in `nhds (0 : ℝ)` to pick a single ε > 0!
  have hγ_cont : ContinuousAt γ 0 := hγ_cd.continuousAt
  have hγ_right_inv : ∀ᶠ t in nhds (0 : ℝ), Φ (γ t) = Φ b + t • dir := by
    have hlin_cont : ContinuousAt (fun t : ℝ => Φ b + t • dir) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : Φ b + (0 : ℝ) • dir = Φ b := by simp
    have hstrict : HasStrictFDerivAt Φ (eΦ : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) b :=
      hΦ_at.hasStrictFDerivAt hΦ_deriv_e one_ne_zero
    have hri : ∀ᶠ y in nhds (Φ b), Φ (Φinv y) = y := hstrict.eventually_right_inverse
    rw [← h0] at hri
    exact hlin_cont.eventually hri
  have hγ_diff_ev : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ γ t ∧ ContinuousAt (deriv γ) t := by
    obtain ⟨u_set, hu_nhds, hu_cd⟩ := hγ_cd.contDiffOn (m := 1) le_rfl (by simp)
    obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.mp hu_nhds
    filter_upwards [hU_open.mem_nhds h0U] with t ht
    have hcd_t : ContDiffAt ℝ 1 γ t := (hu_cd.mono hU_sub).contDiffAt (hU_open.mem_nhds ht)
    refine ⟨hcd_t.differentiableAt one_ne_zero, ?_⟩
    have hfderiv_ct : ContinuousAt (fderiv ℝ γ) t :=
      hcd_t.continuousAt_fderiv one_ne_zero
    exact (ContinuousLinearMap.apply ℝ (Fin r → ℝ) (1 : ℝ)).continuous.continuousAt.comp hfderiv_ct
  have hΔ_ev : ∀ᶠ t in nhds (0 : ℝ), Δ (γ t) ≠ 0 := by
    have hcont : ContinuousAt (fun t => Δ (γ t)) 0 := (hΔ_cont.continuousAt.comp hγ_cont)
    exact hcont.eventually_ne (by rw [hγ0]; exact hΔb_ne)
  have hgM_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ m j, evalExpMv (gM m j) (γ t) ≠ 0 := by
    rw [Filter.eventually_all]
    intro m
    rw [Filter.eventually_all]
    intro j
    have hcont : ContinuousAt (fun t => evalExpMv (gM m j) (γ t)) 0 :=
      ((contDiff_evalExpMv _).continuous.continuousAt).comp hγ_cont
    exact hcont.eventually_ne (by rw [hγ0]; exact hgM_ne m j)
  have hdiag_ev : ∀ᶠ t in nhds (0 : ℝ),
      ∀ m : Fin k, aeval (Sum.elim (γ t) (Real.exp ∘ γ t)) (pderiv (u m).1 (H m)) ≠ 0 := by
    rw [Filter.eventually_all]
    intro m
    have hcont : ContinuousAt (fun t => evalExpMv (pderiv (u m).1 (H m)) (γ t)) 0 :=
      ((contDiff_evalExpMv _).continuous.continuousAt).comp hγ_cont
    exact hcont.eventually_ne (by rw [hγ0]; exact hH_diag m)
  have hΨ_ev : ∀ᶠ t in nhds (0 : ℝ),
      Ψ (Sum.elim (γ t) (Real.exp ∘ γ t)) = Ψ z → Sum.elim (γ t) (Real.exp ∘ γ t) = z := by
    have hcont_z : ContinuousAt (fun t => Sum.elim (γ t) (Real.exp ∘ γ t)) 0 := by
      rw [continuousAt_pi]
      intro w
      cases w with
      | inl i => exact (continuous_apply i).continuousAt.comp hγ_cont
      | inr i => exact Real.continuous_exp.continuousAt.comp ((continuous_apply i).continuousAt.comp hγ_cont)
    have h0z : Sum.elim (γ 0) (Real.exp ∘ γ 0) = z := by rw [hγ0]
    have hΨ_inj' : ∀ᶠ w in nhds (Sum.elim (γ 0) (Real.exp ∘ γ 0)), Ψ w = Ψ z → w = z := by
      rwa [h0z]
    exact hcont_z.eventually hΨ_inj'
  have heqs_ev : ∀ᶠ t in nhds (0 : ℝ),
      ∀ p ∈ eqs, (∀ m, evalExpMv (H m) (γ t) = 0) → p.evalR (ExpPoly.extVec (γ t)) = 0 := by
    have hlist : ∀ l : List ExpPoly, (∀ p ∈ l, p.evalR (ExpPoly.extVec b) = 0) →
        ∀ᶠ t in nhds (0 : ℝ), ∀ p ∈ l, (∀ m, evalExpMv (H m) (γ t) = 0) → p.evalR (ExpPoly.extVec (γ t)) = 0 := by
      intro l
      induction l with
      | nil => intro _; exact Filter.Eventually.of_forall fun _ _ hp => nomatch hp
      | cons p ps ih =>
          intro hps
          obtain ⟨gp, Ap, hgp_ne, hgp_eq⟩ := hH_gen (expPolyToMvPoly r p)
            (by rw [evalExpMv, aeval_expPolyToMvPoly]; exact hps p List.mem_cons_self)
          have hgp_ev : ∀ᶠ t in nhds (0 : ℝ), evalExpMv gp (γ t) ≠ 0 := by
            have hcont : ContinuousAt (fun t => evalExpMv gp (γ t)) 0 :=
              ((contDiff_evalExpMv _).continuous.continuousAt).comp hγ_cont
            exact hcont.eventually_ne (by rw [hγ0]; exact hgp_ne)
          have hps_ev := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
          filter_upwards [hgp_ev, hps_ev] with t htgp htps q hq hHt
          rcases List.mem_cons.mp hq with rfl | hq'
          · rw [← aeval_expPolyToMvPoly]
            have hmul : evalExpMv gp (γ t) * evalExpMv (expPolyToMvPoly r q) (γ t) = 0 := by
              have := congr_arg (fun P => evalExpMv P (γ t)) hgp_eq
              simp only [evalExpMv, map_mul, map_sum] at this ⊢
              rw [this]
              apply Finset.sum_eq_zero; intro m _
              have hm0 : aeval (Sum.elim (γ t) (Real.exp ∘ γ t)) (H m) = 0 := hHt m
              rw [hm0, mul_zero]
            exact (mul_eq_zero.mp hmul).resolve_left htgp
          · exact htps q hq' hHt
    exact hlist eqs heqs
  have hineqs_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ g ∈ ineqs, 0 < g.evalR (ExpPoly.extVec (γ t)) := by
    have hlist : ∀ l : List ExpPoly, (∀ g ∈ l, 0 < g.evalR (ExpPoly.extVec b)) →
        ∀ᶠ t in nhds (0 : ℝ), ∀ g ∈ l, 0 < g.evalR (ExpPoly.extVec (γ t)) := by
      intro l
      induction l with
      | nil => intro _; exact Filter.Eventually.of_forall fun _ _ hg => nomatch hg
      | cons g gs ih =>
          intro hgs
          have hg_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < g.evalR (ExpPoly.extVec (γ t)) := by
            have hcont : ContinuousAt (fun t => evalExpMv (expPolyToMvPoly r g) (γ t)) 0 :=
              ((contDiff_evalExpMv _).continuous.continuousAt).comp hγ_cont
            have hpos : 0 < evalExpMv (expPolyToMvPoly r g) (γ 0) := by
              rw [hγ0, evalExpMv, aeval_expPolyToMvPoly]; exact hgs g List.mem_cons_self
            filter_upwards [hcont.eventually (Ioi_mem_nhds hpos)] with t ht
            rwa [evalExpMv, aeval_expPolyToMvPoly] at ht
          have hgs_ev := ih (fun h hh => hgs h (List.mem_cons_of_mem _ hh))
          filter_upwards [hg_ev, hgs_ev] with t htg htgs h hh
          rcases List.mem_cons.mp hh with rfl | hh'
          · exact htg
          · exact htgs h hh'
    exact hlist ineqs hineqs
  -- Combine all 8 `Eventually` properties into a single ball (-2ε, 2ε) containing [0, ε]!
  have hall_ev := hγ_right_inv.and (hγ_diff_ev.and (hΔ_ev.and (hgM_ev.and
    (hdiag_ev.and (hΨ_ev.and (heqs_ev.and hineqs_ev))))))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hall_ev
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hIcc_in : ∀ t ∈ Set.Icc (0 : ℝ) ε, dist t 0 < δ := by
    intro t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have hε_eq : ε = δ / 2 := rfl
    linarith [ht.2, hδ_pos]
  -- Step 5: Prove y(t) m := evalExpMv (H m) (γ t) = 0 on [0, ε] via Gronwall!
  let y : ℝ → Fin k → ℝ := fun t m => evalExpMv (H m) (γ t)
  let y' : ℝ → Fin k → ℝ := fun t m =>
    ∑ j : Fin r, evalExpMv (dExpMv j (H m)) (γ t) * deriv γ t j
  have hy0 : y 0 = 0 := funext fun m => by simp [y, hγ0, hH_zero m]
  have hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ m : Fin k, HasDerivAt (fun s => y s m) (y' t m) t := by
    intro t ht m
    have hdiff := (hδ_prop (hIcc_in t ht)).2.1.1
    have hcomp := (hasFDerivAt_evalExpMv (H m) (γ t)).comp_hasDerivAt t hdiff.hasDerivAt
    exact hcomp.congr_deriv (by
      simp only [y', ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul])
  -- For i : Fin s, y t (R₀ i) = 0 on a neighborhood of every t ∈ [0, ε], so y' t (R₀ i) = 0!
  have hyR0_zero : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ i : Fin s, y t (R₀ i) = 0 := by
    intro t ht i
    have hΦeq := (hδ_prop (hIcc_in t ht)).1
    have hmem : C₀ i ∈ C₀_set := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hch : (hC₀_inv (C₀ i) hmem).choose = i := hC₀_inj (hC₀_inv (C₀ i) hmem).choose_spec.1
    have hcoord := congr_fun hΦeq (C₀ i)
    simp only [Φ, dif_pos hmem, hch, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir,
      if_neg (hjstar i), mul_zero, add_zero, hH_zero] at hcoord
    exact hcoord
  have hy'R0_zero : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ i : Fin s, y' t (R₀ i) = 0 := by
    intro t ht i
    -- y s (R₀ i) = 0 on the open ball Metric.ball 0 δ containing t!
    have hev0 : (fun s => y s (R₀ i)) =ᶠ[nhds t] fun _ => 0 := by
      have hopen : IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
      filter_upwards [hopen.mem_nhds (hIcc_in t ht)] with s hs
      have hΦeq := (hδ_prop hs).1
      have hmem : C₀ i ∈ C₀_set := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hch : (hC₀_inv (C₀ i) hmem).choose = i := hC₀_inj (hC₀_inv (C₀ i) hmem).choose_spec.1
      have hcoord := congr_fun hΦeq (C₀ i)
      simp only [Φ, dif_pos hmem, hch, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir,
        if_neg (hjstar i), mul_zero, add_zero, hH_zero] at hcoord
      exact hcoord
    have h1 := hy_deriv t ht (R₀ i)
    have h2 : HasDerivAt (fun s => y s (R₀ i)) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev0
    exact h1.unique h2
  -- Key algebraic identity: Δ (γ t) * y' t m = ∑ j, deriv γ t j * evalExpMv (detP m j) (γ t)
  have hode_id : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ m : Fin k,
      Δ (γ t) * y' t m = ∑ j : Fin r, deriv γ t j * evalExpMv (detP m j) (γ t) := by
    intro t ht m
    -- Build (s+1)×(s+1) matrix N whose first s cols are C₀ and last col is (0, ..., 0, y' t m)
    let Jt : Matrix (Fin k) (Fin r) ℝ := Matrix.of fun row col => evalExpMv (dExpMv col (H row)) (γ t)
    let lastCol : Fin (s + 1) → ℝ := fun a =>
      ∑ j : Fin r, deriv γ t j * Jt (Fin.snoc (α := fun _ => Fin k) R₀ m a) j
    let N : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
      Matrix.of fun a b_idx =>
        Fin.lastCases (lastCol a) (fun i => Jt (Fin.snoc (α := fun _ => Fin k) R₀ m a) (C₀ i)) b_idx
    -- LHS: det N = Δ (γ t) * y' t m (by det_succ_column at Fin.last s!)
    have hN_lhs : N.det = Δ (γ t) * y' t m := by
      rw [Matrix.det_succ_column N (Fin.last s)]
      rw [Finset.sum_eq_single (Fin.last s)]
      · have hsign : (-1 : ℝ) ^ ((Fin.last s : Fin (s + 1)).val + (Fin.last s : Fin (s + 1)).val) = 1 := by
          simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hlast_entry : N (Fin.last s) (Fin.last s) = y' t m := by
          simp only [N, Matrix.of_apply, Fin.lastCases_last, lastCol, Fin.snoc_last, Jt, y']
          apply Finset.sum_congr rfl; intro j _; ring
        have hsub : (N.submatrix (Fin.last s).succAbove (Fin.last s).succAbove).det = Δ (γ t) := by
          congr 1; ext a b_idx
          simp [N, Fin.succAbove_last, Fin.lastCases_castSucc, Fin.snoc_castSucc, Jt, Δ]
        rw [hsign, one_mul, hlast_entry, hsub, mul_comm]
      · intro a _ ha
        -- a ≠ Fin.last s, so a = i.castSucc for some i : Fin s, hence lastCol a = y' t (R₀ i) = 0!
        have ha_lt : a.val < s := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt)
          (fun heq => ha (Fin.ext heq))
        have hlast0 : N a (Fin.last s) = 0 := by
          simp only [N, Matrix.of_apply, Fin.lastCases_last, lastCol]
          have ha_eq : a = (⟨a.val, ha_lt⟩ : Fin s).castSucc := rfl
          rw [ha_eq, Fin.snoc_castSucc]
          have hsum_eq : (∑ j : Fin r, deriv γ t j * Jt (R₀ ⟨a.val, ha_lt⟩) j) =
              y' t (R₀ ⟨a.val, ha_lt⟩) := by
            simp only [Jt, Matrix.of_apply, y']
            apply Finset.sum_congr rfl; intro j _; ring
          rw [hsum_eq, hy'R0_zero t ht ⟨a.val, ha_lt⟩]
        simp [hlast0]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- RHS: det N = ∑ j, deriv γ t j * evalExpMv (detP m j) (γ t) (by multilinearity in last col!)
    have hN_rhs : N.det = ∑ j : Fin r, deriv γ t j * evalExpMv (detP m j) (γ t) := by
      have hN_upd : N = N.updateCol (Fin.last s)
          (fun a => ∑ j : Fin r, deriv γ t j • Jt (Fin.snoc (α := fun _ => Fin k) R₀ m a) j) := by
        ext a b_idx
        by_cases hb : b_idx = Fin.last s
        · subst hb
          simp [N, Matrix.updateCol_self, lastCol, smul_eq_mul]
        · simp [Matrix.updateCol_ne hb]
      have hdet_sum : ∀ (S : Finset (Fin r)) (f : Fin r → Fin (s + 1) → ℝ),
          (N.updateCol (Fin.last s) (fun a => ∑ j ∈ S, f j a)).det =
          ∑ j ∈ S, (N.updateCol (Fin.last s) (f j)).det := by
        intro S f
        induction S using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            exact Matrix.det_eq_zero_of_column_eq_zero (Fin.last s)
              (fun a => by simp [Matrix.updateCol_self])
        | insert j S hj ih =>
            simp only [Finset.sum_insert hj]
            have hadd : (fun a => f j a + ∑ i ∈ S, f i a) = f j + fun a => ∑ i ∈ S, f i a := rfl
            rw [hadd, Matrix.det_updateCol_add, ih]
      rw [hN_upd, hdet_sum Finset.univ]
      apply Finset.sum_congr rfl; intro j _
      have hsmul : (fun a => deriv γ t j • Jt (Fin.snoc (α := fun _ => Fin k) R₀ m a) j) =
          deriv γ t j • (fun a => Jt (Fin.snoc (α := fun _ => Fin k) R₀ m a) j) := rfl
      rw [hsmul, Matrix.det_updateCol_smul]
      congr 1
      simp only [detP, evalExpMv]
      rw [AlgHom.map_det]
      congr 1; ext a b_idx
      by_cases hb : b_idx = Fin.last s
      · subst hb
        simp [Matrix.updateCol_self, Fin.snoc_last, Jt, evalExpMv]
      · obtain ⟨k_idx, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        simp [Matrix.updateCol_ne hb, N, Fin.lastCases_castSucc, Fin.snoc_castSucc, Jt, evalExpMv]
    rw [← hN_lhs, hN_rhs]
  -- Bound the continuous coefficient functions on the compact interval [0, ε]
  let coeff_fn (m l : Fin k) (t : ℝ) : ℝ :=
    (Δ (γ t))⁻¹ * ∑ j : Fin r, deriv γ t j * (evalExpMv (gM m j) (γ t))⁻¹ * evalExpMv (AM m j l) (γ t)
  have hcoeff_cont : ∀ m l : Fin k, ContinuousOn (coeff_fn m l) (Set.Icc 0 ε) := by
    intro m l t ht
    have hdt := hδ_prop (hIcc_in t ht)
    have hγ_ct : ContinuousAt γ t := hdt.2.1.1.continuousAt
    have hΔ_ct : ContinuousAt (fun s => (Δ (γ s))⁻¹) t :=
      (hΔ_cont.continuousAt.comp hγ_ct).inv₀ hdt.2.2.1
    have hsum_ct : ContinuousAt (fun s =>
        ∑ j : Fin r, deriv γ s j * (evalExpMv (gM m j) (γ s))⁻¹ * evalExpMv (AM m j l) (γ s)) t := by
      have hsum_at : ∀ (s : Finset (Fin r)) (f : Fin r → ℝ → ℝ),
          (∀ j ∈ s, ContinuousAt (f j) t) → ContinuousAt (fun x => ∑ j ∈ s, f j x) t := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hf a (Finset.mem_insert_self _ _)).add
              (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
      refine hsum_at Finset.univ _ fun j _ => ?_
      have hd_ct : ContinuousAt (fun s => deriv γ s j) t :=
        (continuous_apply j).continuousAt.comp hdt.2.1.2
      have hg_ct : ContinuousAt (fun s => (evalExpMv (gM m j) (γ s))⁻¹) t :=
        ((contDiff_evalExpMv _).continuous.continuousAt.comp hγ_ct).inv₀ (hdt.2.2.2.1 m j)
      have hA_ct : ContinuousAt (fun s => evalExpMv (AM m j l) (γ s)) t :=
        (contDiff_evalExpMv _).continuous.continuousAt.comp hγ_ct
      exact (hd_ct.mul hg_ct).mul hA_ct
    exact (hΔ_ct.mul hsum_ct).continuousWithinAt
  have hM_each : ∀ m l : Fin k, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, |coeff_fn m l t| ≤ M := by
    intro m l
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcoeff_cont m l)
    exact ⟨max C 0, le_max_right _ _, fun t ht => le_trans (by simpa using hC t ht) (le_max_left _ _)⟩
  choose Mml hMml_nn hMml_le using hM_each
  set M_all : ℝ := ∑ m : Fin k, ∑ l : Fin k, Mml m l
  have hM_all_nn : 0 ≤ M_all :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun l _ => hMml_nn m l
  have hy'_bound : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ m : Fin k, |y' t m| ≤ M_all * ∑ l : Fin k, |y t l| := by
    intro t ht m
    have hdt := hδ_prop (hIcc_in t ht)
    have hy'_eq : y' t m = ∑ l : Fin k, coeff_fn m l t * y t l := by
      have hid := hode_id t ht m
      have hΔ_ne : Δ (γ t) ≠ 0 := hdt.2.2.1
      have hmul : y' t m = (Δ (γ t))⁻¹ * ∑ j : Fin r, deriv γ t j * evalExpMv (detP m j) (γ t) := by
        rw [← hid, inv_mul_cancel_left₀ hΔ_ne]
      rw [hmul]
      have hdet_sub : ∀ j : Fin r,
          deriv γ t j * evalExpMv (detP m j) (γ t) =
            ∑ l : Fin k, deriv γ t j * (evalExpMv (gM m j) (γ t))⁻¹ * evalExpMv (AM m j l) (γ t) * y t l := by
        intro j
        have hg_ne : evalExpMv (gM m j) (γ t) ≠ 0 := hdt.2.2.2.1 m j
        have heq_j := congr_arg (fun P => evalExpMv P (γ t)) (hgM_eq m j)
        simp only [evalExpMv, map_mul, map_sum] at heq_j
        have hdet_eq : evalExpMv (detP m j) (γ t) =
            (evalExpMv (gM m j) (γ t))⁻¹ * ∑ l : Fin k, evalExpMv (AM m j l) (γ t) * y t l := by
          have heq_j' : evalExpMv (gM m j) (γ t) * evalExpMv (detP m j) (γ t) =
              ∑ l : Fin k, evalExpMv (AM m j l) (γ t) * y t l := heq_j
          rw [← heq_j', inv_mul_cancel_left₀ hg_ne]
        rw [hdet_eq, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; ring
      simp_rw [hdet_sub]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      simp only [coeff_fn, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hy'_eq]
    calc |∑ l : Fin k, coeff_fn m l t * y t l|
        ≤ ∑ l : Fin k, |coeff_fn m l t * y t l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin k, |coeff_fn m l t| * |y t l| := by simp_rw [abs_mul]
      _ ≤ ∑ l : Fin k, M_all * |y t l| := by
          apply Finset.sum_le_sum; intro l _
          have hle1 : Mml m l ≤ ∑ l' : Fin k, Mml m l' :=
            Finset.single_le_sum (fun l' _ => hMml_nn m l') (Finset.mem_univ l)
          have hle2 : ∑ l' : Fin k, Mml m l' ≤ M_all :=
            Finset.single_le_sum (f := fun m' => ∑ l' : Fin k, Mml m' l')
              (fun m' _ => Finset.sum_nonneg fun l' _ => hMml_nn m' l') (Finset.mem_univ m)
          exact mul_le_mul_of_nonneg_right (le_trans (hMml_le m l t ht) (le_trans hle1 hle2)) (abs_nonneg _)
      _ = M_all * ∑ l : Fin k, |y t l| := by rw [← Finset.mul_sum]
  have hy_all_zero : ∀ t ∈ Set.Icc (0 : ℝ) ε, y t = 0 :=
    gronwall_zero_of_linear_ode (le_of_lt hε_pos) hM_all_nn y y' hy0 hy_deriv hy'_bound
  -- Step 6: At t = ε > 0, γ ε ≠ b, so some T-coordinate differs from z!
  have hγε_ne_b : γ ε ≠ b := by
    intro heq
    have hΦeq := (hδ_prop (hIcc_in ε (Set.right_mem_Icc.mpr (le_of_lt hε_pos)))).1
    have hcoord := congr_fun hΦeq jstar
    have hj_not : jstar ∉ C₀_set := Finset.mem_compl.mp hjstar_mem
    simp [Φ, hj_not, dir, heq] at hcoord
    linarith
  have hΨε_ne : Ψ (Sum.elim (γ ε) (Real.exp ∘ γ ε)) ≠ Ψ z := by
    intro hΨeq
    have hinj := (hδ_prop (hIcc_in ε (Set.right_mem_Icc.mpr (le_of_lt hε_pos)))).2.2.2.2.2.1 hΨeq
    apply hγε_ne_b
    funext j
    exact congr_fun hinj (Sum.inl j)
  have hex_i : ∃ i ∈ T, Sum.elim (γ ε) (Real.exp ∘ γ ε) i ≠ z i := by
    by_contra hall
    push_neg at hall
    apply hΨε_ne
    funext i
    by_cases hi : i ∈ T
    · simp only [Ψ, dif_pos hi]; exact hall i hi
    · simp only [Ψ, dif_neg hi]
      have h0_eps : evalExpMv (H (u.symm ⟨i, hi⟩)) (γ ε) = 0 :=
        congr_fun (hy_all_zero ε (Set.right_mem_Icc.mpr (le_of_lt hε_pos))) _
      have h0_b : evalExpMv (H (u.symm ⟨i, hi⟩)) b = 0 := hH_zero _
      exact h0_eps.trans h0_b.symm
  obtain ⟨istar, histar_T, histar_ne⟩ := hex_i
  -- Step 7: By IVT + density of ℚ, pick t₀ ∈ [0, ε] where coordinate istar is rational!
  let f_istar : ℝ → ℝ := fun t => Sum.elim (γ t) (Real.exp ∘ γ t) istar
  have hf_cont : ContinuousOn f_istar (Set.Icc 0 ε) := by
    intro t ht
    have hγ_ct : ContinuousAt γ t := (hδ_prop (hIcc_in t ht)).2.1.1.continuousAt
    cases istar with
    | inl i => exact ((continuous_apply i).continuousAt.comp hγ_ct).continuousWithinAt
    | inr i => exact (Real.continuous_exp.continuousAt.comp ((continuous_apply i).continuousAt.comp hγ_ct)).continuousWithinAt
  have hf0 : f_istar 0 = z istar := by simp [f_istar, hγ0, z]
  have hex_rat : ∃ t₀ ∈ Set.Icc (0 : ℝ) ε, ∃ q : ℚ, f_istar t₀ = (q : ℝ) := by
    rcases lt_or_gt_of_ne histar_ne with hlt | hgt
    · rw [← hf0] at hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hmem : (q : ℝ) ∈ Set.Icc (f_istar ε) (f_istar 0) := ⟨le_of_lt hq1, le_of_lt hq2⟩
      obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc' (le_of_lt hε_pos) hf_cont hmem
      exact ⟨t₀, ht₀, q, hft₀⟩
    · rw [← hf0] at hgt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have hmem : (q : ℝ) ∈ Set.Icc (f_istar 0) (f_istar ε) := ⟨le_of_lt hq1, le_of_lt hq2⟩
      obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc (le_of_lt hε_pos) hf_cont hmem
      exact ⟨t₀, ht₀, q, hft₀⟩
  obtain ⟨t₀, ht₀, q, hfq⟩ := hex_rat
  -- Step 8: Package b' := γ t₀ and verify eqs, ineqs, and strict trdeg drop!
  let b' : Fin r → ℝ := γ t₀
  let z' : Fin r ⊕ Fin r → ℝ := Sum.elim b' (Real.exp ∘ b')
  have hdt₀ := hδ_prop (hIcc_in t₀ ht₀)
  have hHb' : ∀ m : Fin k, evalExpMv (H m) b' = 0 := fun m => congr_fun (hy_all_zero t₀ ht₀) m
  refine ⟨b', ?_, ?_, ?_⟩
  · intro p hp
    exact hdt₀.2.2.2.2.2.2.1 p hp hHb'
  · intro g hg
    exact hdt₀.2.2.2.2.2.2.2 g hg
  · intro T' hT'
    -- Every coordinate of z' is algebraic over L' := IntermediateField.adjoin ℚ (z' '' (T.erase istar))
    let S' : Finset (Fin r ⊕ Fin r) := T.erase istar
    let L' : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (z' '' (S' : Set (Fin r ⊕ Fin r)))
    have halg_T : ∀ w ∈ T, IsAlgebraic L' (z' w) := by
      intro w hw
      by_cases hwi : w = istar
      · subst hwi
        have hzq : z' w = (q : ℝ) := hfq
        rw [hzq]
        exact isAlgebraic_algebraMap (algebraMap ℚ L' q)
      · exact isAlgebraic_algebraMap
          (⟨z' w, IntermediateField.subset_adjoin _ _ ⟨w, Finset.mem_erase.mpr ⟨hwi, hw⟩, rfl⟩⟩ : L')
    -- By strong induction on m : Fin k, every z' (u m).1 is algebraic over L'!
    have halg_U : ∀ (n : ℕ) (hn : n < k), IsAlgebraic L' (z' (u ⟨n, hn⟩).1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro hn
          let m : Fin k := ⟨n, hn⟩
          -- All variables of H m other than (u m).1 are in T ∪ {u j | j < m} (by hH_tri)!
          -- View splitVar (u m).1 (H m) evaluated at z' as a polynomial over K_m = adjoin L' {z' (u j) | j < m}
          let AlgOverL' : IntermediateField ℚ ℝ :=
            { toSubalgebra := (integralClosure L' ℝ).restrictScalars ℚ
              inv_mem' := fun x hx => by
                have hx' : IsIntegral L' x := hx
                rw [← isAlgebraic_iff_isIntegral] at hx'
                exact (isAlgebraic_iff_isIntegral (K := L')).mp hx'.inv }
          have hmem_Alg : ∀ w : Fin r ⊕ Fin r, w ≠ (u m).1 →
              (∀ l : Fin k, m < l → w ≠ (u l).1) → z' w ∈ AlgOverL' := by
            intro w hne_m hnot_gt
            change IsIntegral L' (z' w)
            rw [← isAlgebraic_iff_isIntegral]
            by_cases hwT : w ∈ T
            · exact halg_T w hwT
            · let j : Fin k := u.symm ⟨w, hwT⟩
              have hj_eq : (u j).1 = w := congr_arg Subtype.val (u.apply_symm_apply ⟨w, hwT⟩)
              have hj_ne : j.val ≠ m.val := fun heq => hne_m (by rw [← hj_eq]; exact congr_arg (fun x => (u x).1) (Fin.ext heq))
              have hj_lt : j.val < n := by
                rcases lt_or_gt_of_ne hj_ne with hlt | hgt
                · exact hlt
                · exact absurd hj_eq.symm (hnot_gt j hgt)
              rw [← hj_eq]
              exact ih j.val hj_lt j.isLt
          -- Every coeff of splitVar (u m).1 (H m) only uses vars w ≠ (u m).1 and w ≠ (u l) (m < l)
          have hcoeff_mem : ∀ j : ℕ, aeval z' ((splitVar (u m).1 (H m)).coeff j) ∈ AlgOverL' := by
            intro j
            have hvars_ok : ∀ w ∈ ((splitVar (u m).1 (H m)).coeff j).vars,
                w ≠ (u m).1 ∧ ∀ l : Fin k, m < l → w ≠ (u l).1 := by
              intro w hw
              -- From splitVar, w ≠ (u m).1; and from hH_tri, pderiv (u l) (H m) = 0 (char 0 ⇒ (u l) ∉ (H m).vars)!
              have hnot_m : w ≠ (u m).1 := by
                have haux : ∀ R : MvPolynomial (Fin r ⊕ Fin r) ℤ, ∀ i,
                    (u m).1 ∉ ((splitVar (u m).1 R).coeff i).vars := by
                  intro R
                  induction R using MvPolynomial.induction_on with
                  | C a =>
                      intro i
                      simp only [splitVar, eval₂Hom_C, RingHom.comp_apply, Polynomial.coeff_C]
                      by_cases hi : i = 0
                      · simp only [hi, ↓reduceIte, vars_C, Finset.notMem_empty, not_false_eq_true]
                      · simp [hi]
                  | add p q ihp ihq =>
                      intro i hv; rw [map_add, Polynomial.coeff_add] at hv
                      rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
                      · exact ihp i h1
                      · exact ihq i h2
                  | mul_X p x ihp =>
                      intro i hv; rw [map_mul] at hv; unfold splitVar at hv; rw [eval₂Hom_X'] at hv
                      by_cases hx : x = (u m).1
                      · rw [if_pos hx] at hv
                        cases i with
                        | zero => simp at hv
                        | succ i => rw [Polynomial.coeff_mul_X] at hv; exact ihp i hv
                      · rw [if_neg hx, Polynomial.coeff_mul_C] at hv
                        rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h2
                        · exact ihp i h1
                        · simp only [vars_X, Finset.mem_singleton] at h2; exact hx h2.symm
                exact fun heq => haux (H m) j (heq ▸ hw)
              refine ⟨hnot_m, fun l hml hwl => ?_⟩
              -- Since w = (u l).1 and pderiv (u l).1 (H m) = 0, we have (u l).1 ∉ (H m).vars
              -- (over ℤ, if v ∈ P.vars then P has a term with d v ≥ 1, so pderiv v P ≠ 0!)
              have hnot_in_Hm : (u l).1 ∉ (H m).vars := by
                intro hmem
                rw [mem_vars_iff_mem_support] at hmem
                obtain ⟨d, hd, hdl⟩ := hmem
                have hd_pos : 0 < d (u l).1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdl)
                have hcoeff_ne : (pderiv (u l).1 (H m)).coeff (d - Finsupp.single (u l).1 1) ≠ 0 := by
                  rw [coeff_pderiv]
                  have hsub : d - Finsupp.single (u l).1 1 + Finsupp.single (u l).1 1 = d := by
                    ext v; by_cases hv : v = (u l).1
                    · subst hv; simp; omega
                    · simp [hv]
                  rw [hsub]
                  have h1 : (H m).coeff d ≠ 0 := mem_support_iff.mp hd
                  have h2 : ((d (u l).1 : ℤ)) ≠ 0 := by omega
                  have hadd : ((d - Finsupp.single (u l).1 1 : (Fin r ⊕ Fin r) →₀ ℕ) (u l).1) + 1 = d (u l).1 := by
                    simp; omega
                  have haddZ : (((d - Finsupp.single (u l).1 1 : (Fin r ⊕ Fin r) →₀ ℕ) (u l).1 : ℤ) + 1) =
                      (d (u l).1 : ℤ) := by exact_mod_cast hadd
                  rw [haddZ]
                  exact mul_ne_zero h1 h2
                rw [hH_tri m l hml, MvPolynomial.coeff_zero] at hcoeff_ne
                exact hcoeff_ne rfl
              -- And every variable of ((splitVar v R).coeff j) is a variable of R!
              have hsub_vars : ∀ R : MvPolynomial (Fin r ⊕ Fin r) ℤ, ∀ i,
                  ((splitVar (u m).1 R).coeff i).vars ⊆ R.vars := by
                intro R
                have hR : ∀ w' ∈ R.vars, w' ∈ insert (u m).1 (R.vars.erase (u m).1) := by
                  intro w' hw'
                  by_cases heq : w' = (u m).1
                  · exact heq ▸ Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hw'⟩)
                intro i w' hw'
                exact Finset.mem_of_mem_erase
                  (vars_coeff_splitVar (Finset.notMem_erase _ _) hR i w' hw')
              exact hnot_in_Hm (hwl ▸ hsub_vars (H m) j hw)
            rw [((splitVar (u m).1 (H m)).coeff j).as_sum, map_sum]
            refine Subalgebra.sum_mem AlgOverL'.toSubalgebra fun d hd => ?_
            rw [monomial_eq, map_mul, aeval_C]
            refine Subalgebra.mul_mem _ (IntermediateField.intCast_mem _ _) ?_
            rw [Finsupp.prod, map_prod]
            refine Subalgebra.prod_mem _ fun x hx => ?_
            rw [map_pow, aeval_X]
            refine Subalgebra.pow_mem _ ?_ _
            have hxw := hvars_ok x ((mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩)
            exact hmem_Alg x hxw.1 hxw.2
          -- Build polynomial pA : Polynomial AlgOverL' with root z' (u m).1 and nonzero derivative!
          let pA : Polynomial AlgOverL' :=
            ∑ j ∈ Finset.range ((splitVar (u m).1 (H m)).natDegree + 1),
              Polynomial.C ⟨aeval z' ((splitVar (u m).1 (H m)).coeff j), hcoeff_mem j⟩ *
                Polynomial.X ^ j
          have hpA_map : Polynomial.map (algebraMap AlgOverL' ℝ) pA =
              Polynomial.map (aeval z' : MvPolynomial (Fin r ⊕ Fin r) ℤ →ₐ[ℤ] ℝ).toRingHom
                (splitVar (u m).1 (H m)) := by
            ext j
            simp only [pA, Polynomial.coeff_map]
            have hsum_c : ∀ (s : Finset ℕ) (f : ℕ → Polynomial AlgOverL'),
                (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := fun s f => by
              rw [← Polynomial.lcoeff_apply, map_sum]; rfl
            rw [hsum_c, map_sum]
            simp only [Polynomial.coeff_C_mul_X_pow]
            by_cases hj : j < (splitVar (u m).1 (H m)).natDegree + 1
            · rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Ne.symm hij]
              · intro h; exact absurd (Finset.mem_range.mpr hj) h
            · rw [Finset.sum_eq_zero]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
              · intro i hi; simp [show j ≠ i from fun h => hj (h ▸ Finset.mem_range.mp hi)]
          have hpA_root : Polynomial.aeval (z' (u m).1) pA = 0 := by
            rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpA_map, ← aeval_eval_X,
              eval_splitVar]
            exact hHb' m
          have hpA_ne : pA ≠ 0 := by
            intro hp0
            have hder0 : aeval z' (pderiv (u m).1 (H m)) = 0 := by
              rw [← eval_derivative_splitVar (u m).1 (H m), aeval_eval_X,
                ← Polynomial.derivative_map, ← hpA_map, hp0, Polynomial.map_zero,
                Polynomial.derivative_zero, Polynomial.eval_zero]
            exact hdt₀.2.2.2.2.1 m hder0
          have halg_over_A : IsAlgebraic AlgOverL' (z' (u m).1) := ⟨pA, hpA_ne, hpA_root⟩
          -- Since AlgOverL' is algebraic over L' and z' (u m).1 is algebraic over AlgOverL',
          -- z' (u m).1 is algebraic over L'!
          have hL'_le_A : L' ≤ AlgOverL' := fun x hx =>
            (isAlgebraic_iff_isIntegral (K := L')).mp (isAlgebraic_algebraMap (⟨x, hx⟩ : L'))
          let : Algebra L' AlgOverL' := (IntermediateField.inclusion hL'_le_A).toAlgebra
          have : IsScalarTower L' AlgOverL' ℝ := IsScalarTower.of_algebraMap_eq fun _ => rfl
          have : Algebra.IsIntegral L' AlgOverL' := ⟨fun ⟨x, hx⟩ => by
            have hx' : IsIntegral L' x := hx
            obtain ⟨p, hp_monic, hp_ev⟩ := hx'
            refine ⟨p, hp_monic, ?_⟩
            apply Subtype.ext
            have hhom : ((Polynomial.eval₂ (algebraMap L' AlgOverL') ⟨x, hx⟩ p : AlgOverL') : ℝ) =
                Polynomial.eval₂ (algebraMap L' ℝ) x p :=
              Polynomial.hom_eval₂ p (algebraMap L' AlgOverL') AlgOverL'.val.toRingHom ⟨x, hx⟩
            rw [hhom, hp_ev]; rfl⟩
          exact (isIntegral_trans (R := L') (A := AlgOverL') _ halg_over_A.isIntegral).isAlgebraic
    have halg_all : ∀ w : Fin r ⊕ Fin r, IsAlgebraic L' (z' w) := by
      intro w
      by_cases hw : w ∈ T
      · exact halg_T w hw
      · have := halg_U (u.symm ⟨w, hw⟩).val (u.symm ⟨w, hw⟩).isLt
        have heq : (u ⟨(u.symm ⟨w, hw⟩).val, (u.symm ⟨w, hw⟩).isLt⟩).1 = w := by
          simpa using congr_arg Subtype.val (u.apply_symm_apply ⟨w, hw⟩)
        rwa [heq] at this
    have hcard_le := card_le_of_all_algebraic_over z' S' halg_all T' hT'
    have hS'_card : S'.card = T.card - 1 := Finset.card_erase_of_mem histar_T
    have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨istar, histar_T⟩
    omega

end FODecide.RealExp

