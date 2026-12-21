module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import NotWrong.Tactics.Procedures.RealExpInterval

@[expose] public section

/-!
# Algebraic Jacobian Criterion & Transcendence-Degree Drop for Macintyre–Wilkie

This module proves the two key algebraic/analytic engines of Macintyre–Wilkie (1996):
1. **Algebraic Jacobian Criterion (`algJacCriterion`)**:
   For any `b : Fin r → ℝ` and a maximal `ℚ`-algebraically independent subset
   `T : Finset (Fin r ⊕ Fin r)` of `z := Sum.elim b (Real.exp ∘ b)` of size `d`,
   there exist `k = 2 * r - d` integer polynomials `H : Fin k → MvPolynomial (Fin r ⊕ Fin r) ℤ`
   and an enumeration `u : Fin k ↪ (Fin r ⊕ Fin r)` of `Tᶜ` such that:
   - `aeval z (H m) = 0`,
   - `pderiv (u l) (H m) = 0` for `m < l` (lower triangular),
   - `aeval z (pderiv (u m) (H m)) ≠ 0` (nonzero diagonal),
   - For every `P : MvPolynomial (Fin r ⊕ Fin r) ℤ` with `aeval z P = 0`, there exist
     `g : MvPolynomial (Fin r ⊕ Fin r) ℤ` with `aeval z g ≠ 0` and `A : Fin k → MvPolynomial ...`
     such that `g * P = ∑ m, A m * H m`.
2. **Transcendence-Degree Drop (`exists_curve_trdeg_drop`)**:
   If `rank (J_exp H b) < r`, the Implicit Function Theorem + Gronwall's inequality produce a
   nonconstant `C¹` curve `γ(t)` along which all `H m` (and hence all `eqs`) vanish and all
   `ineqs` remain positive, and a rational specialization `b' = γ(t₀)` with strictly smaller
   transcendence degree `< d`.
-/

namespace FODecide.RealExp

open MvPolynomial

/-! ## Section 1: Conversions between `ExpPoly` and `MvPolynomial (Fin r ⊕ Fin r) ℤ` -/

/-- Convert `ExpPoly` to `MvPolynomial (Fin r ⊕ Fin r) ℤ` (clamping variables `≥ r` to `0`/`1`). -/
noncomputable def expPolyToMvPoly (r : ℕ) : ExpPoly → MvPolynomial (Fin r ⊕ Fin r) ℤ
  | .const c => C c
  | .varX i => if h : i < r then X (Sum.inl ⟨i, h⟩) else 0
  | .varY i => if h : i < r then X (Sum.inr ⟨i, h⟩) else 1
  | .add p q => expPolyToMvPoly r p + expPolyToMvPoly r q
  | .mul p q => expPolyToMvPoly r p * expPolyToMvPoly r q

lemma aeval_expPolyToMvPoly {r : ℕ} (x : Fin r → ℝ) :
    ∀ p : ExpPoly,
      aeval (Sum.elim x (Real.exp ∘ x)) (expPolyToMvPoly r p) = p.evalR (ExpPoly.extVec x)
  | .const c => by simp [expPolyToMvPoly, ExpPoly.evalR]
  | .varX i => by
      simp only [expPolyToMvPoly, ExpPoly.evalR, ExpPoly.extVec]
      split_ifs with h <;> simp
  | .varY i => by
      simp only [expPolyToMvPoly, ExpPoly.evalR, ExpPoly.extVec]
      split_ifs with h <;> simp [Real.exp_zero]
  | .add p q => by
      simp only [expPolyToMvPoly, map_add, ExpPoly.evalR, aeval_expPolyToMvPoly x p,
        aeval_expPolyToMvPoly x q]
  | .mul p q => by
      simp only [expPolyToMvPoly, map_mul, ExpPoly.evalR, aeval_expPolyToMvPoly x p,
        aeval_expPolyToMvPoly x q]

/-- Convert a monomial `c * ∏ i, X_i^{e_i}` to an `ExpPoly`. -/
noncomputable def expPolyPow (p : ExpPoly) : ℕ → ExpPoly
  | 0 => .const 1
  | n + 1 => .mul p (expPolyPow p n)

lemma evalR_expPolyPow (x : ℕ → ℝ) (p : ExpPoly) :
    ∀ n : ℕ, (expPolyPow p n).evalR x = (p.evalR x) ^ n
  | 0 => by simp [expPolyPow, ExpPoly.evalR]
  | n + 1 => by simp [expPolyPow, ExpPoly.evalR, evalR_expPolyPow x p n, pow_succ']

/-- Convert `MvPolynomial (Fin r ⊕ Fin r) ℤ` into an `ExpPoly`. -/
noncomputable def mvPolyToExpPoly {r : ℕ} (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) : ExpPoly :=
  P.support.toList.foldr (fun d acc =>
    let mon := (d.support.toList.foldr (fun v m =>
      let varP : ExpPoly := match v with
        | Sum.inl i => .varX i.val
        | Sum.inr i => .varY i.val
      .mul (expPolyPow varP (d v)) m) (.const (P.coeff d)))
    .add mon acc) (.const 0)

lemma evalR_mvPolyToExpPoly {r : ℕ} (x : Fin r → ℝ) (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) :
    (mvPolyToExpPoly P).evalR (ExpPoly.extVec x) =
      aeval (Sum.elim x (Real.exp ∘ x)) P := by
  have hfold_add : ∀ (l : List (Fin r ⊕ Fin r →₀ ℕ)) (f : (Fin r ⊕ Fin r →₀ ℕ) → ExpPoly),
      (l.foldr (fun d acc => ExpPoly.add (f d) acc) (ExpPoly.const 0)).evalR (ExpPoly.extVec x) =
        (l.map fun d => (f d).evalR (ExpPoly.extVec x)).sum := by
    intro l f
    induction l with
    | nil => simp [ExpPoly.evalR]
    | cons a l ih => simp [ExpPoly.evalR, ih]
  have hfold_mul : ∀ (l : List (Fin r ⊕ Fin r)) (d : Fin r ⊕ Fin r →₀ ℕ) (c : ℤ),
      (l.foldr (fun (v : Fin r ⊕ Fin r) (m : ExpPoly) =>
        let varP : ExpPoly := match v with
          | Sum.inl i => ExpPoly.varX i.val
          | Sum.inr i => ExpPoly.varY i.val
        ExpPoly.mul (expPolyPow varP (d v)) m) (ExpPoly.const c)).evalR (ExpPoly.extVec x) =
      (c : ℝ) * (l.map fun v => (Sum.elim x (Real.exp ∘ x) v) ^ (d v)).prod := by
    intro l d c
    induction l with
    | nil => simp [ExpPoly.evalR]
    | cons v l ih =>
        simp only [List.foldr_cons, ExpPoly.evalR, ih, List.map_cons, List.prod_cons, evalR_expPolyPow]
        cases v with
        | inl i => simp [ExpPoly.evalR, ExpPoly.extVec, i.isLt]; ring
        | inr i => simp [ExpPoly.evalR, ExpPoly.extVec, i.isLt]; ring
  unfold mvPolyToExpPoly
  rw [hfold_add]
  have hsum_toList : ∀ (s : Finset (Fin r ⊕ Fin r →₀ ℕ)) (f : (Fin r ⊕ Fin r →₀ ℕ) → ℝ),
      (s.toList.map f).sum = ∑ a ∈ s, f a := fun s f => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hprod_toList : ∀ (s : Finset (Fin r ⊕ Fin r)) (f : (Fin r ⊕ Fin r) → ℝ),
      (s.toList.map f).prod = ∏ a ∈ s, f a := fun s f => by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hsum_eq : (P.support.toList.map fun d =>
      (d.support.toList.foldr (fun (v : Fin r ⊕ Fin r) (m : ExpPoly) =>
        let varP : ExpPoly := match v with
          | Sum.inl i => ExpPoly.varX i.val
          | Sum.inr i => ExpPoly.varY i.val
        ExpPoly.mul (expPolyPow varP (d v)) m) (ExpPoly.const (P.coeff d))).evalR (ExpPoly.extVec x)).sum =
      ∑ d ∈ P.support, (P.coeff d : ℝ) * d.prod (fun v e => (Sum.elim x (Real.exp ∘ x) v) ^ e) := by
    rw [hsum_toList]
    apply Finset.sum_congr rfl
    intro d _
    rw [hfold_mul]
    congr 1
    unfold Finsupp.prod
    rw [hprod_toList]
  rw [hsum_eq, aeval_def, eval₂_eq']
  apply Finset.sum_congr rfl
  intro d _
  simp only [eq_intCast]
  congr 1
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

lemma evalR_dExp_mvPolyToExpPoly {r : ℕ} (x : Fin r → ℝ) (P : MvPolynomial (Fin r ⊕ Fin r) ℤ)
    (j : Fin r) :
    ((mvPolyToExpPoly P).dExp j.val).evalR (ExpPoly.extVec x) =
      aeval (Sum.elim x (Real.exp ∘ x)) (pderiv (Sum.inl j) P) +
      Real.exp (x j) * aeval (Sum.elim x (Real.exp ∘ x)) (pderiv (Sum.inr j) P) := by
  -- Both sides equal the directional derivative of `t ↦ P(x + t e_j, e^{x + t e_j})` at `t = 0`!
  let v : Fin r → ℝ := fun k => if k = j then 1 else 0
  have h1 := ExpPoly.hasDerivAt_evalR_line x v 0 (mvPolyToExpPoly P)
  have h1_sum : (∑ k : Fin r, ((mvPolyToExpPoly P).dExp k.val).evalR
      (ExpPoly.extVec fun l => x l + 0 * v l) * v k) =
      ((mvPolyToExpPoly P).dExp j.val).evalR (ExpPoly.extVec x) := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro k _ hkj; simp [v, hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1_sum] at h1
  -- Compute derivative of `t ↦ aeval (Sum.elim (x + t v) (exp ∘ (x + t v))) P` directly
  have hfun_eq : (fun s : ℝ => (mvPolyToExpPoly P).evalR (ExpPoly.extVec fun k => x k + s * v k)) =
      (fun s : ℝ => aeval (Sum.elim (fun k => x k + s * v k) (Real.exp ∘ fun k => x k + s * v k)) P) :=
    funext fun s => evalR_mvPolyToExpPoly _ P
  rw [hfun_eq] at h1
  have h2 : HasDerivAt
      (fun s : ℝ => aeval (Sum.elim (fun k => x k + s * v k) (Real.exp ∘ fun k => x k + s * v k)) P)
      (aeval (Sum.elim x (Real.exp ∘ x)) (pderiv (Sum.inl j) P) +
       Real.exp (x j) * aeval (Sum.elim x (Real.exp ∘ x)) (pderiv (Sum.inr j) P)) 0 := by
    clear h1 h1_sum hfun_eq
    induction P using MvPolynomial.induction_on with
    | C a =>
        simp only [map_intCast, aeval_C, pderiv_C, map_zero, mul_zero, add_zero]
        exact hasDerivAt_const 0 _
    | add p q ihp ihq =>
        simp only [map_add]
        convert ihp.add ihq using 1
        ring
    | mul_X p w ihp =>
        simp only [map_mul, aeval_X, pderiv_mul, pderiv_X]
        have hw : HasDerivAt
            (fun s : ℝ => Sum.elim (fun k => x k + s * v k) (Real.exp ∘ fun k => x k + s * v k) w)
            ((if w = Sum.inl j then 1 else 0) + Real.exp (x j) * (if w = Sum.inr j then 1 else 0)) 0 := by
          cases w with
          | inl k =>
              by_cases hkj : k = j
              · subst hkj; simp [v]
                simpa using (hasDerivAt_const 0 (x k)).fun_add (hasDerivAt_id 0)
              · simp [v, hkj]; exact hasDerivAt_const 0 (x k)
          | inr k =>
              by_cases hkj : k = j
              · subst hkj; simp [v]
                have hlin : HasDerivAt (fun s : ℝ => x k + s) 1 0 := by
                  simpa using (hasDerivAt_const 0 (x k)).fun_add (hasDerivAt_id 0)
                simpa using hlin.exp
              · simp [v, hkj]; exact hasDerivAt_const 0 (Real.exp (x k))
        have hmul := ihp.mul hw
        convert hmul using 1
        simp only [zero_mul, add_zero, Function.comp_def, Pi.single_apply, map_add, map_mul,
          aeval_X]
        by_cases h1w : w = Sum.inl j
        · subst h1w; simp; ring
        · by_cases h2w : w = Sum.inr j
          · subst h2w; simp; ring
          · simp [h1w, h2w, Ne.symm h1w, Ne.symm h2w]; ring
  exact h1.unique h2

/-! ## Section 2: Algebraic Jacobian Criterion via Minimal-Polynomial Tower -/

section AlgJac

variable {σ : Type*} [DecidableEq σ] [Fintype σ]

/-- View `P : MvPolynomial σ ℤ` as a univariate polynomial in `X v` with coefficients in
    `MvPolynomial σ ℤ` that do not mention `v`. -/
noncomputable def splitVar (v : σ) :
    MvPolynomial σ ℤ →+* Polynomial (MvPolynomial σ ℤ) :=
  eval₂Hom (Polynomial.C.comp C) (fun w => if w = v then Polynomial.X else Polynomial.C (X w))

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

private lemma vars_sub_sub {R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).vars ⊆ p.vars ∪ q.vars := by
  intro w hw
  rw [sub_eq_add_neg] at hw
  rcases Finset.mem_union.mp (vars_add_subset p (-q) hw) with h1 | h2
  · exact Finset.mem_union_left _ h1
  · refine Finset.mem_union_right _ ?_
    rw [mem_vars_iff_mem_support] at h2 ⊢
    obtain ⟨d, hd, hwd⟩ := h2
    exact ⟨d, by simpa [mem_support_iff] using hd, hwd⟩

lemma eval_splitVar (v : σ) (P : MvPolynomial σ ℤ) :
    Polynomial.eval (X v) (splitVar v P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [splitVar, eval₂Hom_C]
  | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p w ihp =>
      rw [map_mul, Polynomial.eval_mul, ihp]
      unfold splitVar
      rw [eval₂Hom_X']
      by_cases hw : w = v
      · subst hw; simp only [↓reduceIte, Polynomial.eval_X]
      · simp only [hw, ↓reduceIte, Polynomial.eval_C]

lemma eval_derivative_splitVar (v : σ) (P : MvPolynomial σ ℤ) :
    Polynomial.eval (X v) (Polynomial.derivative (splitVar v P)) = pderiv v P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [splitVar, eval₂Hom_C]
  | add p q ihp ihq => simp [map_add, Polynomial.derivative_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p w ihp =>
      rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, ihp, eval_splitVar, pderiv_mul, pderiv_X]
      unfold splitVar
      rw [eval₂Hom_X']
      by_cases hw : w = v
      · subst hw; simp [Pi.single_apply]; exact eval_splitVar w p
      · simp [hw, Pi.single_apply, Ne.symm hw]

lemma vars_coeff_splitVar {v : σ} {S : Finset σ} (_hv : v ∉ S) {P : MvPolynomial σ ℤ}
    (hP : ∀ w ∈ P.vars, w ∈ insert v S) :
    ∀ j : ℕ, ∀ w ∈ ((splitVar v P).coeff j).vars, w ∈ S := by
  have hmono : ∀ (d : σ →₀ ℕ) (c : ℤ), (∀ w ∈ d.support, w ∈ insert v S) →
      ∀ j : ℕ, ∀ w ∈ ((splitVar v (monomial d c)).coeff j).vars, w ∈ S := by
    intro d c hd j w hw
    have hsplit : splitVar v (monomial d c) =
        Polynomial.C (monomial (d.erase v) c) * Polynomial.X ^ (d v) := by
      rw [monomial_eq, map_mul, splitVar, eval₂Hom_C, Finsupp.prod, map_prod]
      have hprod : (∏ x ∈ d.support, eval₂Hom (Polynomial.C.comp C)
          (fun w => if w = v then Polynomial.X else Polynomial.C (X w)) ((X x : MvPolynomial σ ℤ) ^ d x)) =
          Polynomial.C (∏ x ∈ (d.erase v).support, (X x : MvPolynomial σ ℤ) ^ (d.erase v) x) * Polynomial.X ^ (d v) := by
        simp only [map_pow, eval₂Hom_X']
        by_cases hdv : v ∈ d.support
        · rw [← Finset.mul_prod_erase d.support _ hdv, if_pos rfl, mul_comm]
          congr 1
          rw [Finsupp.support_erase, map_prod]
          apply Finset.prod_congr rfl
          intro x hx
          have hne : x ≠ v := (Finset.mem_erase.mp hx).1
          rw [if_neg hne, Finsupp.erase_ne hne, map_pow]
        · have hdv0 : d v = 0 := Finsupp.notMem_support_iff.mp hdv
          rw [hdv0, pow_zero, mul_one]
          have herase : d.erase v = d := Finsupp.erase_of_notMem_support hdv
          rw [herase, map_prod]
          apply Finset.prod_congr rfl
          intro x hx
          have hne : x ≠ v := fun h => hdv (h ▸ hx)
          rw [if_neg hne, map_pow]
      rw [hprod, ← mul_assoc, RingHom.comp_apply, ← Polynomial.C_mul]
      congr 2
      rw [monomial_eq]
      rfl
    rw [hsplit, Polynomial.coeff_C_mul_X_pow] at hw
    split_ifs at hw with hj
    · have hmem := (mem_vars_iff_mem_support w).mp hw
      obtain ⟨d', hd', hwd'⟩ := hmem
      have hdeq : d' = d.erase v := by
        by_contra hne
        rw [mem_support_iff, coeff_monomial, if_neg (Ne.symm hne)] at hd'
        exact hd' rfl
      subst hdeq
      have hw_ne : w ≠ v := fun h => (Finsupp.mem_support_iff.mp hwd') (by simp [h])
      have hw_supp : w ∈ d.support := by
        rw [Finsupp.mem_support_iff] at hwd' ⊢
        simpa [Finsupp.erase_ne hw_ne] using hwd'
      exact (Finset.mem_insert.mp (hd w hw_supp)).resolve_left hw_ne
    · simp at hw
  rw [P.as_sum, map_sum]
  intro j w hw
  rw [coeff_finset_sum] at hw
  have hw' := Finset.mem_biUnion.mp (vars_sum_subset _ _ hw)
  obtain ⟨d, hd, hwd⟩ := hw'
  refine hmono d (P.coeff d) (fun x hx => hP x ?_) j w hwd
  exact (mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩

/-- Rational functions over `ℚ` in variables `S` evaluated at `z : σ → ℝ`, as an
    `IntermediateField ℚ ℝ`. -/
noncomputable def ratFieldAt (z : σ → ℝ) (S : Finset σ) : IntermediateField ℚ ℝ where
  carrier := {α : ℝ | ∃ P Q : MvPolynomial σ ℤ,
    (∀ w ∈ P.vars, w ∈ S) ∧ (∀ w ∈ Q.vars, w ∈ S) ∧ aeval z Q ≠ 0 ∧ α = aeval z P / aeval z Q}
  zero_mem' := ⟨0, 1, by simp, by simp, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P₁, Q₁, hP₁, hQ₁, hne₁, rfl⟩ ⟨P₂, Q₂, hP₂, hQ₂, hne₂, rfl⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hp | hq
        · exact hP₁ w hp
        · exact hQ₂ w hq
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hp | hq
        · exact hP₂ w hp
        · exact hQ₁ w hq
    · intro w hw
      rcases Finset.mem_union.mp (vars_mul _ _ hw) with h1 | h2
      · exact hQ₁ w h1
      · exact hQ₂ w h2
    · simp [map_mul, hne₁, hne₂]
    · simp only [map_add, map_mul]; field_simp
  mul_mem' := by
    rintro _ _ ⟨P₁, Q₁, hP₁, hQ₁, hne₁, rfl⟩ ⟨P₂, Q₂, hP₂, hQ₂, hne₂, rfl⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_union.mp (vars_mul _ _ hw) with h1 | h2
      · exact hP₁ w h1
      · exact hP₂ w h2
    · intro w hw
      rcases Finset.mem_union.mp (vars_mul _ _ hw) with h1 | h2
      · exact hQ₁ w h1
      · exact hQ₂ w h2
    · simp [map_mul, hne₁, hne₂]
    · simp only [map_mul]; ring
  inv_mem' := by
    rintro α ⟨P, Q, hP, hQ, hne, rfl⟩
    by_cases hP0 : aeval z P = 0
    · refine ⟨0, 1, by simp, by simp, by simp, ?_⟩
      simp [hP0]
    · refine ⟨Q, P, hQ, hP, hP0, ?_⟩
      simp [inv_div]
  algebraMap_mem' := fun q => by
    refine ⟨C q.num, C (q.den : ℤ),
      fun w hw => by rw [vars_C] at hw; exact absurd hw (Finset.notMem_empty _),
      fun w hw => by rw [vars_C] at hw; exact absurd hw (Finset.notMem_empty _), ?_, ?_⟩
    · rw [aeval_C, eq_intCast, Int.cast_natCast]; exact Nat.cast_ne_zero.mpr q.den_nz
    · change (q : ℝ) = aeval z (C q.num) / aeval z (C (q.den : ℤ))
      rw [aeval_C, aeval_C]; exact Rat.cast_def q

lemma adjoin_le_ratFieldAt (z : σ → ℝ) (S : Finset σ) :
    IntermediateField.adjoin ℚ (z '' (S : Set σ)) ≤ ratFieldAt z S := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨X w, 1, fun v hv => by simp only [vars_X, Finset.mem_singleton] at hv; subst hv; exact hw,
    by simp, by simp, by simp⟩

lemma splitVar_eq_C_of_notMem_vars {v : σ} {R : MvPolynomial σ ℤ} (hR : v ∉ R.vars) :
    splitVar v R = Polynomial.C R := by
  rw [R.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdv : d v = 0 := by
    by_contra hne
    exact hR ((mem_vars_iff_mem_support v).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩)
  rw [monomial_eq, map_mul, map_mul, splitVar, eval₂Hom_C, Finsupp.prod, map_prod, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  have hne : x ≠ v := fun h => (Finsupp.mem_support_iff.mp hx) (h ▸ hdv)
  simp [map_pow, eval₂Hom_X', hne]

/-- Clearing denominators of a univariate polynomial `p : Polynomial (IntermediateField.adjoin ℚ (z '' S))`
    at a variable `v ∉ S`: produces `H : MvPolynomial σ ℤ` and `D : MvPolynomial σ ℤ` with
    `D.vars ⊆ S`, `H.vars ⊆ insert v S`, `aeval z D ≠ 0`, such that:
    `(splitVar v H).map (aeval z) = Polynomial.C (aeval z D) * p.map (algebraMap _ ℝ)`. -/
lemma clearDenoms_poly (z : σ → ℝ) (S : Finset σ) {v : σ} (hv : v ∉ S)
    (p : Polynomial (IntermediateField.adjoin ℚ (z '' (S : Set σ)))) :
    ∃ (D H : MvPolynomial σ ℤ),
      (∀ w ∈ D.vars, w ∈ S) ∧
      (∀ w ∈ H.vars, w ∈ insert v S) ∧
      aeval z D ≠ 0 ∧
      Polynomial.map (aeval z : MvPolynomial σ ℤ →ₐ[ℤ] ℝ).toRingHom (splitVar v H) =
        Polynomial.C (aeval z D) * Polynomial.map (algebraMap _ ℝ) p := by
  have hcoeff : ∀ j : ℕ, ∃ P Q : MvPolynomial σ ℤ,
      (∀ w ∈ P.vars, w ∈ S) ∧ (∀ w ∈ Q.vars, w ∈ S) ∧
      aeval z Q ≠ 0 ∧ ((p.coeff j : ℝ)) = aeval z P / aeval z Q := by
    intro j
    exact adjoin_le_ratFieldAt z S (p.coeff j).2
  choose P Q hP hQ hQne hPQ using hcoeff
  let idx := Finset.range (p.natDegree + 1)
  let D : MvPolynomial σ ℤ := ∏ j ∈ idx, Q j
  have hD_vars : ∀ w ∈ D.vars, w ∈ S := by
    intro w hw
    have hw' := Finset.mem_biUnion.mp (vars_prod _ hw)
    obtain ⟨j, _, hj⟩ := hw'
    exact hQ j w hj
  have hD_ne : aeval z D ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro j _; exact hQne j
  let C_term (j : ℕ) : MvPolynomial σ ℤ := P j * ∏ i ∈ idx.erase j, Q i
  have hC_vars : ∀ j, ∀ w ∈ (C_term j).vars, w ∈ S := by
    intro j w hw
    rcases Finset.mem_union.mp (vars_mul _ _ hw) with hp | hq
    · exact hP j w hp
    · have hq' := Finset.mem_biUnion.mp (vars_prod _ hq)
      obtain ⟨i, _, hi⟩ := hq'
      exact hQ i w hi
  let H : MvPolynomial σ ℤ := ∑ j ∈ idx, C_term j * (X v) ^ j
  have hH_vars : ∀ w ∈ H.vars, w ∈ insert v S := by
    intro w hw
    have hw' := Finset.mem_biUnion.mp (vars_sum_subset _ _ hw)
    obtain ⟨j, _, hj⟩ := hw'
    rcases Finset.mem_union.mp (vars_mul _ _ hj) with h1 | h2
    · exact Finset.mem_insert_of_mem (hC_vars j w h1)
    · have hv' := vars_pow (X v : MvPolynomial σ ℤ) j h2
      simp only [vars_X, Finset.mem_singleton] at hv'
      subst hv'; exact Finset.mem_insert_self _ _
  refine ⟨D, H, hD_vars, hH_vars, hD_ne, ?_⟩
  have hsplit_H : splitVar v H = ∑ j ∈ idx, Polynomial.C (C_term j) * Polynomial.X ^ j := by
    simp only [H, map_sum, map_mul, map_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [splitVar_eq_C_of_notMem_vars (fun hmem => hv (hC_vars j v hmem))]
    simp [splitVar]
  ext j
  simp only [hsplit_H, Polynomial.coeff_map, coeff_finset_sum,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul]
  by_cases hj : j ∈ idx
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Polynomial.coeff_X_pow_self, map_one, mul_one,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, C_term, map_mul, map_prod]
      have hD_split : aeval z D = aeval z (Q j) * ∏ i ∈ idx.erase j, aeval z (Q i) := by
        simp only [D, map_prod]
        exact (Finset.mul_prod_erase idx (fun i => aeval z (Q i)) hj).symm
      rw [hD_split]
      change aeval z (P j) * ∏ i ∈ idx.erase j, aeval z (Q i) =
        aeval z (Q j) * (∏ i ∈ idx.erase j, aeval z (Q i)) * (p.coeff j : ℝ)
      rw [hPQ j]
      have hne := hQne j
      field_simp
    · intro i _ hij; simp [Ne.symm hij]
    · intro h; exact absurd hj h
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      have hgt : p.natDegree < j := by simp [idx] at hj; omega
      have hc0 : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      simp [hc0]
    · intro i hi; simp [show j ≠ i from fun h => hj (h ▸ hi)]

/-- Evaluating a `Polynomial (MvPolynomial σ ℤ)` at `X v` and then `aeval z` equals
    evaluating the mapped polynomial `(p.map (aeval z))` at `z v`. -/
lemma aeval_eval_X (z : σ → ℝ) (v : σ) (q : Polynomial (MvPolynomial σ ℤ)) :
    aeval z (Polynomial.eval (X v) q) =
      Polynomial.eval (z v) (Polynomial.map (aeval z : MvPolynomial σ ℤ →ₐ[ℤ] ℝ).toRingHom q) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.eval_add, map_add, ih₁, ih₂]
  | monomial n a => simp [Polynomial.eval_monomial, map_mul, map_pow]

/-- Algebraic Jacobian Criterion:
    Given `z : σ → ℝ` and a maximal `ℚ`-algebraically independent subset `T : Finset σ`,
    there exist `k = Fintype.card σ - T.card`, a bijection `u : Fin k ≃ {w : σ // w ∉ T}`,
    and `H : Fin k → MvPolynomial σ ℤ` such that:
    1. `∀ m, aeval z (H m) = 0`,
    2. `∀ m l, m < l → pderiv (u l).1 (H m) = 0` (lower triangular),
    3. `∀ m, aeval z (pderiv (u m).1 (H m)) ≠ 0` (nonzero diagonal),
    4. For every `P : MvPolynomial σ ℤ` with `aeval z P = 0`, there exist `g : MvPolynomial σ ℤ`
       with `aeval z g ≠ 0` and `A : Fin k → MvPolynomial σ ℤ` with `g * P = ∑ m, A m * H m`. -/
theorem algJacCriterion (z : σ → ℝ) (T : Finset σ)
    (hT_indep : AlgebraicIndependent ℚ (fun i : T => z i.1))
    (hT_max : ∀ w : σ, w ∉ T → ¬ AlgebraicIndependent ℚ (fun i : (insert w T : Finset σ) => z i.1)) :
    ∃ (u : Fin (Fintype.card σ - T.card) ≃ {w : σ // w ∉ T})
      (H : Fin (Fintype.card σ - T.card) → MvPolynomial σ ℤ),
      (∀ m, aeval z (H m) = 0) ∧
      (∀ m l, m < l → pderiv (u l).1 (H m) = 0) ∧
      (∀ m, aeval z (pderiv (u m).1 (H m)) ≠ 0) ∧
      (∀ P : MvPolynomial σ ℤ, aeval z P = 0 →
        ∃ (g : MvPolynomial σ ℤ) (A : Fin (Fintype.card σ - T.card) → MvPolynomial σ ℤ),
          aeval z g ≠ 0 ∧ g * P = ∑ m, A m * H m) := by
  set k := Fintype.card σ - T.card
  have hcard : Fintype.card {w : σ // w ∉ T} = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let u : Fin k ≃ {w : σ // w ∉ T} := (Fintype.equivFinOfCardEq hcard).symm
  -- Tower of variable sets S_m = T ∪ {u 0, ..., u (m-1)}
  let S (m : ℕ) : Finset σ :=
    T ∪ (Finset.univ.filter fun j : Fin k => j.val < m).image (fun j => (u j).1)
  have hS0 : S 0 = T := by
    ext w; simp [S]
  have hS_step : ∀ m : Fin k, S (m.val + 1) = insert (u m).1 (S m.val) := by
    intro m; ext w
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert]
    constructor
    · rintro (hT | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl hT)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr (Or.inr ⟨j, hlt, rfl⟩)
        · left; exact congrArg (fun x => (u x).1) (Fin.ext heq)
    · rintro (rfl | hT | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨m, Nat.lt_succ_self _, rfl⟩
      · exact Or.inl hT
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  have hSk : S k = Finset.univ := by
    ext w
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases hw : w ∈ T
    · exact Or.inl hw
    · right
      exact ⟨u.symm ⟨w, hw⟩, (u.symm ⟨w, hw⟩).isLt, by simp⟩
  have hu_notMem_S : ∀ m : Fin k, (u m).1 ∉ S m.val := by
    intro m hmem
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with hT | ⟨j, hj, heq⟩
    · exact (u m).2 hT
    · have : j = m := u.injective (Subtype.ext heq)
      omega
  have hu_notMem_S_of_lt : ∀ {m l : Fin k}, m < l → (u l).1 ∉ S (m.val + 1) := by
    intro m l hml hmem
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with hT | ⟨j, hj, heq⟩
    · exact (u l).2 hT
    · have : j = l := u.injective (Subtype.ext heq)
      omega
  -- Each z (u m) is algebraic over L_0 = adjoin ℚ (z '' T), hence over L_m = adjoin ℚ (z '' S m)
  let L (m : ℕ) : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (z '' (S m : Set σ))
  have hAlg : ∀ m : Fin k, IsIntegral (L m.val) (z (u m).1) := by
    intro m
    -- First show z (u m) is algebraic over L 0 (from hT_max), hence over L m
    have hnot_indep := hT_max (u m).1 (u m).2
    -- Use `algebraicIndependent_insert` or direct MvPolynomial witness!
    have hnot_trans : ¬ Transcendental (L 0) (z (u m).1) := by
      intro htr
      apply hnot_indep
      rw [algebraicIndependent_iff_injective_aeval]
      -- If z (u m) is transcendental over adjoin ℚ (z '' T), then insert (u m) T is alg indep over ℚ
      intro P₁ P₂ hPeq
      let IT : Finset σ := insert (u m).1 T
      have hdiff : aeval (fun i : IT => z i.1) (P₁ - P₂) = 0 := by
        rw [map_sub, hPeq, sub_self]
      suffices h0 : P₁ - P₂ = 0 from sub_eq_zero.mp h0
      set Q := P₁ - P₂
      let v0 : IT := ⟨(u m).1, Finset.mem_insert_self _ _⟩
      let splitQ_fn : MvPolynomial IT ℚ →+* Polynomial (MvPolynomial IT ℚ) :=
        eval₂Hom (Polynomial.C.comp C) (fun w => if w = v0 then Polynomial.X else Polynomial.C (X w))
      let splitQ : Polynomial (MvPolynomial IT ℚ) := splitQ_fn Q
      have hsplit_eval_all : ∀ R : MvPolynomial IT ℚ, Polynomial.eval (X v0) (splitQ_fn R) = R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C a => simp [splitQ_fn, eval₂Hom_C]
        | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq]
        | mul_X p w ihp =>
            simp only [map_mul, Polynomial.eval_mul, ihp, splitQ_fn, eval₂Hom_X']
            by_cases hw : w = v0
            · subst hw; simp
            · simp [hw]
      have hsplit_eval : Polynomial.eval (X v0) splitQ = Q := hsplit_eval_all Q
      have hnotv_all : ∀ R : MvPolynomial IT ℚ, ∀ i,
          v0 ∉ ((splitQ_fn R).coeff i).vars := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C a => intro i; simp [splitQ_fn, eval₂Hom_C, Polynomial.coeff_C]; split_ifs <;> simp
        | add p q ihp ihq =>
            intro i hv
            rw [map_add, Polynomial.coeff_add] at hv
            rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
            · exact ihp i h1
            · exact ihq i h2
        | mul_X p x ihp =>
            intro i hv
            simp only [map_mul, splitQ_fn, eval₂Hom_X'] at hv
            by_cases hx : x = v0
            · rw [if_pos hx] at hv
              cases i with
              | zero => simp at hv
              | succ i => rw [Polynomial.coeff_mul_X] at hv; exact ihp i hv
            · rw [if_neg hx, Polynomial.coeff_mul_C] at hv
              rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h2
              · exact ihp i h1
              · simp only [vars_X, Finset.mem_singleton] at h2; exact hx h2.symm
      have hcoeff_mem : ∀ j : ℕ, aeval (fun i : IT => z i.1) (splitQ.coeff j) ∈ L 0 := by
        intro j
        have hvars_T : ∀ w : IT, w ∈ (splitQ.coeff j).vars → w.1 ∈ T := by
          intro w hw
          have hw_ne : w ≠ v0 := fun hweq => hnotv_all Q j (hweq ▸ hw)
          exact (Finset.mem_insert.mp w.2).resolve_left (fun h => hw_ne (Subtype.ext h))
        have haeval_mem : ∀ R : MvPolynomial IT ℚ,
            (∀ w ∈ R.vars, w.1 ∈ T) → aeval (fun i : IT => z i.1) R ∈ L 0 := by
          intro R hR
          rw [R.as_sum, map_sum]
          refine Subalgebra.sum_mem (L 0).toSubalgebra fun d hd => ?_
          rw [monomial_eq, map_mul, aeval_C]
          refine Subalgebra.mul_mem _ (IntermediateField.algebraMap_mem _ _) ?_
          rw [Finsupp.prod, map_prod]
          refine Subalgebra.prod_mem _ fun x hx => ?_
          rw [map_pow, aeval_X]
          refine Subalgebra.pow_mem _ ?_ _
          apply IntermediateField.subset_adjoin
          rw [hS0]
          exact ⟨x.1, hR x ((mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩), rfl⟩
        exact haeval_mem (splitQ.coeff j) hvars_T
      let pL : Polynomial (L 0) :=
        ∑ j ∈ Finset.range (splitQ.natDegree + 1),
          Polynomial.C ⟨aeval (fun i : IT => z i.1) (splitQ.coeff j), hcoeff_mem j⟩ *
            Polynomial.X ^ j
      have hpL_eval : Polynomial.aeval (z (u m).1) pL = 0 := by
        have heq : Polynomial.aeval (z (u m).1) pL = aeval (fun i : IT => z i.1) Q := by
          rw [← hsplit_eval]
          have h1 : aeval (fun i : IT => z i.1) (Polynomial.eval (X v0) splitQ) =
              Polynomial.eval (z (u m).1)
                (Polynomial.map (aeval (fun i : IT => z i.1) : MvPolynomial IT ℚ →ₐ[ℚ] ℝ).toRingHom splitQ) := by
            induction splitQ using Polynomial.induction_on' with
            | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.eval_add, map_add, ih₁, ih₂]
            | monomial n a => simp [Polynomial.eval_monomial, map_mul, map_pow, v0]
          rw [h1, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
          simp only [pL, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          apply Finset.sum_congr rfl
          intro j _
          rw [Polynomial.coeff_map]; rfl
        rw [heq, hdiff]
      have hpL_zero : pL = 0 := by
        by_contra hne
        exact htr ⟨pL, hne, hpL_eval⟩
      have hsplit_zero : splitQ = 0 := by
        ext j
        have hc0 : aeval (fun i : IT => z i.1) (splitQ.coeff j) = 0 := by
          by_cases hj : j < splitQ.natDegree + 1
          · have hcj := congr_arg (fun r => (r.coeff j : ℝ)) hpL_zero
            simp only [pL, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_zero, ZeroMemClass.coe_zero] at hcj
            rw [Finset.sum_eq_single j] at hcj
            · simpa using hcj
            · intro i _ hij; simp [Ne.symm hij]
            · intro h; exact absurd (Finset.mem_range.mpr hj) h
          · have : splitQ.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [this]
        have hnotv : v0 ∉ (splitQ.coeff j).vars := hnotv_all Q j
        let proj : MvPolynomial IT ℚ →+* MvPolynomial T ℚ :=
          eval₂Hom C (fun w => if h : w.1 ∈ T then X ⟨w.1, h⟩ else 0)
        have hproj_aeval : aeval (fun i : T => z i.1) (proj (splitQ.coeff j)) =
            aeval (fun i : IT => z i.1) (splitQ.coeff j) := by
          have hgen : ∀ R : MvPolynomial IT ℚ, v0 ∉ R.vars →
              aeval (fun i : T => z i.1) (proj R) = aeval (fun i : IT => z i.1) R := by
            intro R hR
            rw [R.as_sum, map_sum, map_sum, map_sum]
            apply Finset.sum_congr rfl; intro d hd
            rw [monomial_eq, map_mul, map_mul, map_mul]
            simp only [proj, eval₂Hom_C, aeval_C]
            congr 1; rw [Finsupp.prod, map_prod, map_prod, map_prod]
            apply Finset.prod_congr rfl; intro x hx
            have hx_ne : x ≠ v0 := fun h => hR ((mem_vars_iff_mem_support v0).mpr ⟨d, hd, h ▸ hx⟩)
            have hxT : x.1 ∈ T := (Finset.mem_insert.mp x.2).resolve_left (fun h => hx_ne (Subtype.ext h))
            simp [map_pow, eval₂Hom_X', hxT]
          exact hgen (splitQ.coeff j) hnotv
        have hproj_zero : proj (splitQ.coeff j) = 0 := by
          rw [algebraicIndependent_iff_injective_aeval] at hT_indep
          exact hT_indep (by rw [hproj_aeval, hc0, map_zero])
        let lift := rename (R := ℚ) (fun i : T => (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : IT))
        have hlift_proj : lift (proj (splitQ.coeff j)) = splitQ.coeff j := by
          have hgen : ∀ R : MvPolynomial IT ℚ, v0 ∉ R.vars →
              lift (proj R) = R := by
            intro R hR
            rw [R.as_sum, map_sum, map_sum]
            apply Finset.sum_congr rfl; intro d hd
            rw [monomial_eq, map_mul, map_mul]
            simp only [proj, eval₂Hom_C, lift, rename_C]
            congr 1; rw [Finsupp.prod, map_prod, map_prod]
            apply Finset.prod_congr rfl; intro x hx
            have hx_ne : x ≠ v0 := fun h => hR ((mem_vars_iff_mem_support v0).mpr ⟨d, hd, h ▸ hx⟩)
            have hxT : x.1 ∈ T := (Finset.mem_insert.mp x.2).resolve_left (fun h => hx_ne (Subtype.ext h))
            simp [map_pow, eval₂Hom_X', hxT]
          exact hgen (splitQ.coeff j) hnotv
        rw [← hlift_proj, hproj_zero, map_zero, Polynomial.coeff_zero]
      rw [← hsplit_eval, hsplit_zero, Polynomial.eval_zero]
    have halg0 : IsAlgebraic (L 0) (z (u m).1) := not_not.mp hnot_trans
    have hle : L 0 ≤ L m.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [hS0] at hx
      exact ⟨x, Finset.mem_union_left _ hx, rfl⟩
    have halgm : IsAlgebraic (L m.val) (z (u m).1) := by
      obtain ⟨p, hp0, hp_ev⟩ := halg0
      refine ⟨p.map (IntermediateField.inclusion hle), Polynomial.map_ne_zero hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp_ev
    exact halgm.isIntegral
  have hH_exists : ∀ m : Fin k, ∃ (D H : MvPolynomial σ ℤ),
      (∀ w ∈ D.vars, w ∈ S m.val) ∧
      (∀ w ∈ H.vars, w ∈ S (m.val + 1)) ∧
      aeval z D ≠ 0 ∧
      Polynomial.map (aeval z : MvPolynomial σ ℤ →ₐ[ℤ] ℝ).toRingHom (splitVar (u m).1 H) =
        Polynomial.C (aeval z D) *
          Polynomial.map (algebraMap (L m.val) ℝ) (minpoly (L m.val) (z (u m).1)) := by
    intro m
    obtain ⟨D, H, hD, hH, hDne, hEq⟩ :=
      clearDenoms_poly z (S m.val) (hu_notMem_S m) (minpoly (L m.val) (z (u m).1))
    rw [← hS_step m] at hH
    exact ⟨D, H, hD, hH, hDne, hEq⟩
  choose D H hD_vars hH_vars hD_ne hH_eq using hH_exists
  refine ⟨u, H, ?_, ?_, ?_, ?_⟩
  · -- 1. aeval z (H m) = 0
    intro m
    rw [← eval_splitVar (u m).1 (H m), aeval_eval_X, hH_eq m, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_map]
    have hroot : Polynomial.eval₂ (algebraMap (L m.val) ℝ) (z (u m).1)
        (minpoly (L m.val) (z (u m).1)) = 0 := minpoly.aeval (L m.val) (z (u m).1)
    rw [hroot, mul_zero]
  · -- 2. Lower triangular: m < l → pderiv (u l).1 (H m) = 0
    intro m l hml
    exact pderiv_eq_zero_of_notMem_vars (fun hmem => hu_notMem_S_of_lt hml (hH_vars m _ hmem))
  · -- 3. Nonzero diagonal: aeval z (pderiv (u m).1 (H m)) ≠ 0
    intro m
    rw [← eval_derivative_splitVar (u m).1 (H m), aeval_eval_X, ← Polynomial.derivative_map,
      hH_eq m, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.derivative_map, Polynomial.eval_map]
    refine mul_ne_zero (hD_ne m) ?_
    have hirr : Irreducible (minpoly (L m.val) (z (u m).1)) := minpoly.irreducible (hAlg m)
    have hsep : (minpoly (L m.val) (z (u m).1)).Separable := hirr.separable
    -- Since minpoly is separable and aeval (z (u m)) (minpoly) = 0, its derivative cannot vanish at z (u m)!
    intro hder0
    have hdiv : minpoly (L m.val) (z (u m).1) ∣ (minpoly (L m.val) (z (u m).1)).derivative :=
      minpoly.dvd (L m.val) (z (u m).1) hder0
    have hdeg_pos : 0 < (minpoly (L m.val) (z (u m).1)).natDegree := by
      have hne1 : minpoly (L m.val) (z (u m).1) ≠ 0 := minpoly.ne_zero (hAlg m)
      have hdeg := minpoly.degree_pos (hAlg m)
      exact Polynomial.natDegree_pos_iff_degree_pos.mpr hdeg
    have hder_zero : (minpoly (L m.val) (z (u m).1)).derivative = 0 := by
      by_contra hder_ne
      have hle := Polynomial.natDegree_le_of_dvd hdiv hder_ne
      have hlt := Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hdeg_pos)
      omega
    have hnot_sep : ¬ (minpoly (L m.val) (z (u m).1)).Separable := by
      rw [Polynomial.separable_def]
      intro hcop
      rw [hder_zero, isCoprime_zero_right] at hcop
      exact hirr.not_isUnit hcop
    exact hnot_sep hsep
  · -- 4. Ideal generation: ∀ P, aeval z P = 0 → ∃ g A, aeval z g ≠ 0 ∧ g * P = ∑ m, A m * H m
    -- Prove by induction on m ≤ k for all P with P.vars ⊆ S m!
    have hind : ∀ m : ℕ, m ≤ k → ∀ P : MvPolynomial σ ℤ,
        (∀ w ∈ P.vars, w ∈ S m) → aeval z P = 0 →
        ∃ (g : MvPolynomial σ ℤ) (A : Fin k → MvPolynomial σ ℤ),
          aeval z g ≠ 0 ∧ g * P = ∑ j : Fin k, if j.val < m then A j * H j else 0 := by
      intro m
      induction m with
      | zero =>
          intro _ P hP hPz
          rw [hS0] at hP
          -- P only uses vars in T and aeval z P = 0; since T is alg indep over ℚ, P = 0!
          have hP0 : P = 0 := by
            let Pq : MvPolynomial T ℚ :=
              eval₂Hom (C.comp (Int.castRingHom ℚ)) (fun w => if h : w ∈ T then X ⟨w, h⟩ else 0) P
            have hPq_ev : aeval (fun i : T => z i.1) Pq = aeval z P := by
              change aeval (fun i : T => z i.1) (eval₂Hom _ _ P) = aeval z P
              rw [P.as_sum, map_sum, map_sum, map_sum]
              apply Finset.sum_congr rfl; intro d hd
              rw [monomial_eq, map_mul, map_mul, map_mul, eval₂Hom_C]
              simp only [RingHom.comp_apply, aeval_C, eq_intCast, Finsupp.prod, map_prod]
              congr 1
              · simp [map_intCast]
              · apply Finset.prod_congr rfl; intro x hx
                have hxT : x ∈ T := hP x ((mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩)
                simp [map_pow, eval₂Hom_X', hxT]
            have hPq0 : Pq = 0 := by
              rw [algebraicIndependent_iff_injective_aeval] at hT_indep
              exact hT_indep (by rw [hPq_ev, hPz, map_zero])
            let lift := rename (R := ℚ) (Subtype.val : T → σ)
            have hlift : lift Pq = MvPolynomial.map (Int.castRingHom ℚ) P := by
              change lift (eval₂Hom _ _ P) = MvPolynomial.map (Int.castRingHom ℚ) P
              rw [P.as_sum, map_sum, map_sum, map_sum]
              apply Finset.sum_congr rfl; intro d hd
              rw [monomial_eq, map_mul, map_mul, map_mul, eval₂Hom_C, map_C]
              simp only [RingHom.comp_apply, lift, rename_C, eq_intCast, Finsupp.prod, map_prod]
              congr 1
              · simp [map_intCast]
              · apply Finset.prod_congr rfl; intro x hx
                have hxT : x ∈ T := hP x ((mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩)
                simp [map_pow, eval₂Hom_X', hxT]
            have hmap0 : MvPolynomial.map (Int.castRingHom ℚ) P = 0 := by
              rw [← hlift, hPq0, map_zero]
            ext d
            have hc := congr_arg (fun p => p.coeff d) hmap0
            rw [coeff_map] at hc
            change (P.coeff d : ℚ) = 0 at hc
            simpa using Int.cast_eq_zero.mp hc
          refine ⟨1, fun _ => 0, by simp, by simp [hP0]⟩
      | succ m ih =>
          intro hmk P hP hPz
          let mf : Fin k := ⟨m, Nat.lt_of_succ_le hmk⟩
          have hP_ins : ∀ w ∈ P.vars, w ∈ insert (u mf).1 (S m) := by
            rwa [← hS_step mf]
          -- Each coeff of splitVar (u mf).1 P has vars in S m, hence evaluates into L m!
          have hcoeff_mem : ∀ j : ℕ, aeval z ((splitVar (u mf).1 P).coeff j) ∈ L m := by
            intro j
            have hvars := vars_coeff_splitVar (hu_notMem_S mf) hP_ins j
            have hmem : ∀ R : MvPolynomial σ ℤ, (∀ w ∈ R.vars, w ∈ S m) → aeval z R ∈ L m := by
              intro R hR
              rw [R.as_sum, map_sum]
              refine Subalgebra.sum_mem (L m).toSubalgebra fun d hd => ?_
              rw [monomial_eq, map_mul, aeval_C]
              refine Subalgebra.mul_mem _ (IntermediateField.intCast_mem _ _) ?_
              rw [Finsupp.prod, map_prod]
              refine Subalgebra.prod_mem _ fun x hx => ?_
              rw [map_pow, aeval_X]
              refine Subalgebra.pow_mem _ ?_ _
              exact IntermediateField.subset_adjoin _ _ ⟨x, hR x ((mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩), rfl⟩
            exact hmem _ hvars
          let PL : Polynomial (L m) :=
            ∑ j ∈ Finset.range ((splitVar (u mf).1 P).natDegree + 1),
              Polynomial.C ⟨aeval z ((splitVar (u mf).1 P).coeff j), hcoeff_mem j⟩ * Polynomial.X ^ j
          have hPL_map : Polynomial.map (algebraMap (L m) ℝ) PL =
              Polynomial.map (aeval z : MvPolynomial σ ℤ →ₐ[ℤ] ℝ).toRingHom (splitVar (u mf).1 P) := by
            ext j
            simp only [PL, Polynomial.coeff_map, coeff_finset_sum,
              Polynomial.coeff_C_mul_X_pow]
            by_cases hj : j < (splitVar (u mf).1 P).natDegree + 1
            · rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Ne.symm hij]
              · intro h; exact absurd (Finset.mem_range.mpr hj) h
            · rw [Finset.sum_eq_zero]
              · simp only [map_zero]
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
              · intro i hi; simp [show j ≠ i from fun h => hj (h ▸ Finset.mem_range.mp hi)]
          have hPL_root : Polynomial.aeval (z (u mf).1) PL = 0 := by
            rw [Polynomial.aeval_def, ← Polynomial.eval_map, hPL_map, ← aeval_eval_X,
              eval_splitVar, hPz]
          obtain ⟨qL, hqL⟩ := minpoly.dvd (L m) (z (u mf).1) hPL_root
          -- Divide qL by (D mf) in L m!
          have hDm_mem : aeval z (D mf) ∈ L m := by
            have hmem : ∀ R : MvPolynomial σ ℤ, (∀ w ∈ R.vars, w ∈ S m) → aeval z R ∈ L m := by
              intro R hR
              rw [R.as_sum, map_sum]
              refine Subalgebra.sum_mem (L m).toSubalgebra fun d hd => ?_
              rw [monomial_eq, map_mul, aeval_C]
              refine Subalgebra.mul_mem _ (IntermediateField.intCast_mem _ _) ?_
              rw [Finsupp.prod, map_prod]
              refine Subalgebra.prod_mem _ fun x hx => ?_
              rw [map_pow, aeval_X]
              refine Subalgebra.pow_mem _ ?_ _
              exact IntermediateField.subset_adjoin _ _ ⟨x, hR x ((mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩), rfl⟩
            exact hmem (D mf) (hD_vars mf)
          let DmL : L m := ⟨aeval z (D mf), hDm_mem⟩
          have hDmL_ne : DmL ≠ 0 := fun h => hD_ne mf (congr_arg Subtype.val h)
          let qL' : Polynomial (L m) := Polynomial.C DmL⁻¹ * qL
          obtain ⟨dQ, Q, hdQ_vars, hQ_vars, hdQ_ne, hQ_eq⟩ :=
            clearDenoms_poly z (S m) (hu_notMem_S mf) qL'
          -- Now R := dQ * P - Q * H mf maps to 0 under Polynomial.map (aeval z) ∘ splitVar (u mf).1!
          let R : MvPolynomial σ ℤ := dQ * P - Q * H mf
          have hR_map0 : Polynomial.map (aeval z : MvPolynomial σ ℤ →ₐ[ℤ] ℝ).toRingHom (splitVar (u mf).1 R) = 0 := by
            simp only [R, map_sub, map_mul,
              splitVar_eq_C_of_notMem_vars (fun hmem => hu_notMem_S mf (hdQ_vars _ hmem)),
              Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
            rw [← hPL_map, hQ_eq, hH_eq mf, hqL, Polynomial.map_mul]
            simp only [qL', Polynomial.map_mul, Polynomial.map_C]
            have hDm_inv : (algebraMap (L m) ℝ DmL⁻¹) * aeval z (D mf) = 1 := by
              change (aeval z (D mf))⁻¹ * aeval z (D mf) = 1
              exact inv_mul_cancel₀ (hD_ne mf)
            have hcancel : Polynomial.C (aeval z dQ) *
                (Polynomial.C (algebraMap (L m) ℝ DmL⁻¹) * Polynomial.map (algebraMap (L m) ℝ) qL) *
                (Polynomial.C (aeval z (D mf)) *
                  Polynomial.map (algebraMap (L m) ℝ) (minpoly (L m) (z (u mf).1))) =
                Polynomial.C (aeval z dQ) *
                  (Polynomial.map (algebraMap (L m) ℝ) (minpoly (L m) (z (u mf).1)) *
                    Polynomial.map (algebraMap (L m) ℝ) qL) := by
              have h1 : Polynomial.C (algebraMap (L m) ℝ DmL⁻¹) * Polynomial.C (aeval z (D mf)) = 1 := by
                rw [← Polynomial.C_mul, hDm_inv, Polynomial.C_1]
              calc _ = Polynomial.C (aeval z dQ) *
                    (Polynomial.C (algebraMap (L m) ℝ DmL⁻¹) * Polynomial.C (aeval z (D mf))) *
                    (Polynomial.map (algebraMap (L m) ℝ) (minpoly (L m) (z (u mf).1)) *
                      Polynomial.map (algebraMap (L m) ℝ) qL) := by ring
                _ = _ := by rw [h1, mul_one]
            change Polynomial.C (aeval z dQ) *
                (Polynomial.map (algebraMap (L m) ℝ) (minpoly (L m) (z (u mf).1)) *
                  Polynomial.map (algebraMap (L m) ℝ) qL) -
              Polynomial.C (aeval z dQ) *
                (Polynomial.C (algebraMap (L m) ℝ DmL⁻¹) * Polynomial.map (algebraMap (L m) ℝ) qL) *
                (Polynomial.C (aeval z (D mf)) *
                  Polynomial.map (algebraMap (L m) ℝ) (minpoly (L m) (z (u mf).1))) = 0
            rw [hcancel, sub_self]
          -- Every coeff of splitVar (u mf).1 R has vars in S m and evaluates to 0!
          have hR_vars : ∀ w ∈ R.vars, w ∈ insert (u mf).1 (S m) := by
            intro w hw
            rcases Finset.mem_union.mp (vars_sub_sub _ _ hw) with h1 | h2
            · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hd | hp
              · exact Finset.mem_insert_of_mem (hdQ_vars w hd)
              · exact hP_ins w hp
            · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hq | hh
              · exact hQ_vars w hq
              · rw [← hS_step mf]; exact hH_vars mf w hh
          have hR_coeff : ∀ j : ℕ, ∃ (gj : MvPolynomial σ ℤ) (Aj : Fin k → MvPolynomial σ ℤ),
              aeval z gj ≠ 0 ∧
              gj * (splitVar (u mf).1 R).coeff j =
                ∑ i : Fin k, if i.val < m then Aj i * H i else 0 := by
            intro j
            have hvars := vars_coeff_splitVar (hu_notMem_S mf) hR_vars j
            have hev0 : aeval z ((splitVar (u mf).1 R).coeff j) = 0 := by
              have hc := congr_arg (fun r => r.coeff j) hR_map0
              simpa [Polynomial.coeff_map] using hc
            exact ih (Nat.le_of_succ_le hmk) _ hvars hev0
          choose gj Aj hgj_ne hgj_eq using hR_coeff
          let idxR := Finset.range ((splitVar (u mf).1 R).natDegree + 1)
          let G : MvPolynomial σ ℤ := ∏ j ∈ idxR, gj j
          have hG_ne : aeval z G ≠ 0 := by
            rw [map_prod, Finset.prod_ne_zero_iff]
            intro j _; exact hgj_ne j
          let B (i : Fin k) : MvPolynomial σ ℤ :=
            if i.val < m then
              ∑ j ∈ idxR, (∏ l ∈ idxR.erase j, gj l) * Aj j i * (X (u mf).1) ^ j
            else if i = mf then G * Q
            else 0
          refine ⟨G * dQ, B, by rw [map_mul]; exact mul_ne_zero hG_ne hdQ_ne, ?_⟩
          -- Show G * R = ∑ i < m, B i * H i
          have hGR : G * R = ∑ i : Fin k, if i.val < m then B i * H i else 0 := by
            have hR_sum : R = ∑ j ∈ idxR, (splitVar (u mf).1 R).coeff j * (X (u mf).1) ^ j := by
              conv_lhs => rw [← eval_splitVar (u mf).1 R]
              exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _) (X (u mf).1)
            conv_lhs => rw [hR_sum, Finset.mul_sum]
            have hterm : ∀ j ∈ idxR,
                G * ((splitVar (u mf).1 R).coeff j * (X (u mf).1) ^ j) =
                  ∑ i : Fin k, if i.val < m then
                    ((∏ l ∈ idxR.erase j, gj l) * Aj j i * (X (u mf).1) ^ j) * H i else 0 := by
              intro j hj
              have hG_split : G = (∏ l ∈ idxR.erase j, gj l) * gj j := by
                rw [mul_comm]; exact (Finset.mul_prod_erase idxR gj hj).symm
              calc G * ((splitVar (u mf).1 R).coeff j * (X (u mf).1) ^ j)
                  = (∏ l ∈ idxR.erase j, gj l) * (gj j * (splitVar (u mf).1 R).coeff j) *
                      (X (u mf).1) ^ j := by rw [hG_split]; ring
                _ = (∏ l ∈ idxR.erase j, gj l) *
                      (∑ i : Fin k, if i.val < m then Aj j i * H i else 0) * (X (u mf).1) ^ j := by
                    rw [hgj_eq j]
                _ = _ := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    apply Finset.sum_congr rfl; intro i _
                    split_ifs <;> ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            by_cases hi : i.val < m
            · simp only [hi, ↓reduceIte, B, Finset.sum_mul]
            · simp only [hi, ↓reduceIte, Finset.sum_const_zero]
          -- Now G * (dQ * P) = G * R + G * Q * H mf = ∑ i < m + 1, B i * H i
          have hfinal : (G * dQ) * P = G * R + (G * Q) * H mf := by simp only [R]; ring
          rw [hfinal, hGR]
          have hsplit_sum : (∑ i : Fin k, if i.val < m + 1 then B i * H i else 0) =
              (∑ i : Fin k, if i.val < m then B i * H i else 0) + B mf * H mf := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mf)]
            have h1 : (if mf.val < m + 1 then B mf * H mf else 0) = B mf * H mf := by
              simp [mf]
            rw [h1, add_comm]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mf)]
            have h2 : (if mf.val < m then B mf * H mf else 0) = 0 := by simp [mf]
            rw [h2, zero_add]
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i.val ≠ m := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : i.val < m + 1 ↔ i.val < m := by omega
            simp [hiff]
          rw [hsplit_sum]
          have hBmf : B mf = G * Q := by simp [B, mf]
          rw [hBmf]
    intro P hPz
    obtain ⟨g, A, hg, heq⟩ := hind k le_rfl P (fun w _ => by rw [hSk]; exact Finset.mem_univ w) hPz
    refine ⟨g, A, hg, ?_⟩
    rw [heq]
    apply Finset.sum_congr rfl; intro j _; simp [j.isLt]

end AlgJac

end FODecide.RealExp
