/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Stepanov's Elementary Upper Bound for Plane Curves over `𝔽_q`

For a finite field `k` of cardinality `q` and a geometrically irreducible polynomial
`f(X, Y) ∈ k[X][Y]`, monic in `Y` of degree `n ≥ 1`, `X`-degree `≤ d`, and separable in `Y`,
we prove an explicit elementary upper bound on the number of smooth `k`-rational points:
`#{(a, b) ∈ k × k | f(a, b) = 0 ∧ (∂f/∂Y)(a, b) ≠ 0} ≤ (1 + 1 / (2 n)) * q`
whenever `q` exceeds an explicit computable polynomial bound in `(n, d)`.

The proof uses only polynomials, matrices over `k[X]`, formal power series `PowerSeries`,
and finite-dimensional linear algebra — no Riemann–Roch, schemes, or cohomology.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial PowerSeries Matrix

noncomputable section

/-! ### Section 1: Matrix degree bounds over `k[X]` -/

section MatrixDeg

variable {k : Type*} [CommRing k]

lemma natDegree_sum_le {ι : Type*} (s : Finset ι) (g : ι → k[X]) (D : ℕ)
    (h : ∀ i ∈ s, (g i).natDegree ≤ D) :
    (∑ i ∈ s, g i).natDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (natDegree_add_le _ _) (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma natDegree_prod_le {ι : Type*} (s : Finset ι) (g : ι → k[X]) (D : ℕ)
    (h : ∀ i ∈ s, (g i).natDegree ≤ D) :
    (∏ i ∈ s, g i).natDegree ≤ s.card * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul]
    exact le_trans (natDegree_mul_le)
      (by have := h a (Finset.mem_insert_self _ _); have := ih fun i hi => h i (Finset.mem_insert_of_mem hi); omega)

lemma matrix_mul_natDegree_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) k[X]) (DA DB : ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ DA) (hB : ∀ i j, (B i j).natDegree ≤ DB) :
    ∀ i j, ((A * B) i j).natDegree ≤ DA + DB := by
  intro i j
  simp only [Matrix.mul_apply]
  refine natDegree_sum_le Finset.univ _ (DA + DB) fun r _ => ?_
  exact le_trans natDegree_mul_le (Nat.add_le_add (hA i r) (hB r j))

lemma matrix_pow_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) k[X]) (D : ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ D) :
    ∀ m i j, ((A ^ m) i j).natDegree ≤ m * D := by
  intro m
  induction m with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply, zero_mul]
    split_ifs <;> simp
  | succ m ih =>
    intro i j
    rw [pow_succ, Nat.succ_mul]
    exact matrix_mul_natDegree_le (A ^ m) A (m * D) D ih hA i j

lemma matrix_det_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) k[X]) (D : ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ D) :
    A.det.natDegree ≤ n * D := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le Finset.univ _ (n * D) fun σ _ => ?_
  have h1 : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i).natDegree ≤
      (∏ i : Fin n, A (σ i) i).natDegree := by
    rw [zsmul_eq_mul]
    exact le_trans natDegree_mul_le (by simp)
  refine le_trans h1 ?_
  have h2 := natDegree_prod_le Finset.univ (fun i : Fin n => A (σ i) i) D (fun i _ => hA (σ i) i)
  simpa using h2

end MatrixDeg

/-! ### Section 2: Weighted degree and reduction modulo monic `f ∈ k[X][Y]` -/

section WeightedDeg

variable {k : Type*} [CommRing k]

/-- A polynomial `P ∈ k[X][Y]` has `X`-degree bound `d` on all coefficients. -/
def hasXDegLe (P : k[X][X]) (d : ℕ) : Prop :=
  ∀ j, (P.coeff j).natDegree ≤ d

/-- A polynomial `P ∈ k[X][Y]` has weighted degree `≤ W` where `wt(X) = 1` and `wt(Y) = d`. -/
def hasWtLe (d : ℕ) (P : k[X][X]) (W : ℕ) : Prop :=
  ∀ j, P.coeff j ≠ 0 → (P.coeff j).natDegree + j * d ≤ W

lemma hasWtLe_zero (d W : ℕ) : hasWtLe d (0 : k[X][X]) W := by
  intro j hj; exact absurd rfl hj

lemma hasWtLe_mono {d W₁ W₂ : ℕ} {P : k[X][X]} (h : hasWtLe d P W₁) (hle : W₁ ≤ W₂) :
    hasWtLe d P W₂ := fun j hj => le_trans (h j hj) hle

lemma hasWtLe_add {d W : ℕ} {P Q : k[X][X]} (hP : hasWtLe d P W) (hQ : hasWtLe d Q W) :
    hasWtLe d (P + Q) W := by
  intro j hj
  rw [Polynomial.coeff_add] at hj ⊢
  by_cases h1 : P.coeff j = 0
  · rw [h1, zero_add] at hj ⊢; exact hQ j hj
  · by_cases h2 : Q.coeff j = 0
    · rw [h2, add_zero] at hj ⊢; exact hP j hj
    · have := natDegree_add_le (P.coeff j) (Q.coeff j)
      have := hP j h1; have := hQ j h2; omega

lemma hasWtLe_neg {d W : ℕ} {P : k[X][X]} (hP : hasWtLe d P W) :
    hasWtLe d (-P) W := by
  intro j hj
  rw [Polynomial.coeff_neg] at hj ⊢
  rw [natDegree_neg]
  exact hP j (neg_ne_zero.mp hj)

lemma hasWtLe_sum {ι : Type*} (s : Finset ι) (d W : ℕ) (g : ι → k[X][X])
    (h : ∀ i ∈ s, hasWtLe d (g i) W) :
    hasWtLe d (∑ i ∈ s, g i) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasWtLe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasWtLe_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasWtLe_mul {d W₁ W₂ : ℕ} {P Q : k[X][X]} (hP : hasWtLe d P W₁) (hQ : hasWtLe d Q W₂) :
    hasWtLe d (P * Q) (W₁ + W₂) := by
  intro j hj
  rw [Polynomial.coeff_mul] at hj ⊢
  have hterm : ∀ x ∈ Finset.antidiagonal j,
      (P.coeff x.1 * Q.coeff x.2).natDegree + j * d ≤ W₁ + W₂ ∨
        P.coeff x.1 * Q.coeff x.2 = 0 := by
    intro x hx
    by_cases h1 : P.coeff x.1 = 0
    · right; simp [h1]
    · by_cases h2 : Q.coeff x.2 = 0
      · right; simp [h2]
      · left
        have hxsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
        have hdeg := natDegree_mul_le (p := P.coeff x.1) (q := Q.coeff x.2)
        have := hP x.1 h1; have := hQ x.2 h2
        rw [← hxsum, Nat.add_mul]
        omega
  have hdeg_le : (∑ x ∈ Finset.antidiagonal j, P.coeff x.1 * Q.coeff x.2).natDegree ≤
      W₁ + W₂ - j * d := by
    refine natDegree_sum_le _ _ _ fun x hx => ?_
    rcases hterm x hx with h1 | h0
    · omega
    · simp [h0]
  -- Also `j * d ≤ W₁ + W₂` because at least one term is nonzero!
  have hne : ∃ x ∈ Finset.antidiagonal j, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hj (Finset.sum_eq_zero hall)
  rcases hne with ⟨x, hx, hx0⟩
  rcases hterm x hx with h1 | h0
  · omega
  · exact absurd h0 hx0

lemma hasWtLe_C {d : ℕ} (p : k[X]) : hasWtLe d (Polynomial.C p) p.natDegree := by
  intro j hj
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rw [Polynomial.coeff_C_ne_zero hj0] at hj; exact absurd rfl hj

lemma hasWtLe_X (d : ℕ) : hasWtLe d (Polynomial.X : k[X][X]) d := by
  intro j hj
  rcases eq_or_ne j 1 with rfl | hj1
  · simp
  · rw [Polynomial.coeff_X, if_neg hj1.symm] at hj; exact absurd rfl hj

lemma hasWtLe_pow {d W : ℕ} {P : k[X][X]} (hP : hasWtLe d P W) (m : ℕ) :
    hasWtLe d (P ^ m) (m * W) := by
  induction m with
  | zero =>
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rw [pow_zero] at hj; simp [Polynomial.coeff_one, hj0] at hj
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasWtLe_mul ih hP

/-- A monic polynomial `f ∈ k[X][Y]` of `Y`-degree `n` and `X`-degree `≤ d` has `hasWtLe d f (n * d)`. -/
lemma hasWtLe_of_monic_hasXDegLe {f : k[X][X]} {n d : ℕ}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) (hf_x : hasXDegLe f d) :
    hasWtLe d f (n * d) := by
  intro j hj
  rcases lt_or_eq_of_le (hf_deg ▸ Polynomial.le_natDegree_of_ne_zero hj) with hlt | hjeq
  · have := hf_x j
    have : (j + 1) * d ≤ n * d := Nat.mul_le_mul_right d hlt
    nlinarith
  · subst hjeq
    have h1 : f.coeff j = 1 := hf_deg ▸ hf_mon.leadingCoeff
    rw [h1]; simp

/-- Reduction `P %ₘ f` by a monic polynomial `f` of `Y`-degree `n` and `X`-degree `≤ d`
never increases the weighted degree `hasWtLe d`! -/
lemma hasWtLe_modByMonic {f P : k[X][X]} {n d W : ℕ}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) (hf_x : hasXDegLe f d)
    (hP : hasWtLe d P W) :
    hasWtLe d (P %ₘ f) W := by
  rcases subsingleton_or_nontrivial k with hsub | _
  · intro j hj; exact absurd (Subsingleton.elim _ _) hj
  -- Strong induction on `P.natDegree`
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases hP0 : P = 0
    · subst hP0; simp [hasWtLe_zero]
    · by_cases hlt : P.natDegree < n
      · have hdeg_lt : P.degree < f.degree := by
          rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_eq_natDegree hf_mon.ne_zero]
          exact WithBot.coe_lt_coe.mpr (hf_deg.symm ▸ hlt)
        rw [(Polynomial.modByMonic_eq_self_iff hf_mon).mpr hdeg_lt]
        exact hP
      · have hge : n ≤ P.natDegree := Nat.le_of_not_lt hlt
        let k0 := P.natDegree - n
        let Q := P - Polynomial.C (P.leadingCoeff) * Polynomial.X ^ k0 * f
        have hQ_mod : P %ₘ f = Q %ₘ f := by
          have h1 : P = Q + Polynomial.C P.leadingCoeff * Polynomial.X ^ k0 * f := by ring
          have hmul0 : (Polynomial.C P.leadingCoeff * Polynomial.X ^ k0 * f) %ₘ f = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mpr (dvd_mul_left f _)
          conv_lhs => rw [h1]
          rw [Polynomial.add_modByMonic, hmul0, add_zero]
        have hQ_deg : Q.natDegree < P.natDegree ∨ Q = 0 := by
          by_cases hQ0 : Q = 0
          · exact Or.inr hQ0
          · left
            refine (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr ?_
            refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
            simp only [Q, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow_mul']
            rcases lt_or_eq_of_le hj with hgt | rfl
            · have h1 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
              have h2 : f.coeff (j - k0) = 0 := by
                apply Polynomial.coeff_eq_zero_of_natDegree_lt
                omega
              rw [h1]; split_ifs <;> simp [h2]
            · have hk : k0 ≤ P.natDegree := Nat.sub_le _ _
              rw [if_pos hk]
              have hsub : P.natDegree - k0 = n := by omega
              rw [hsub, ← hf_deg]
              change P.coeff P.natDegree - P.leadingCoeff * f.leadingCoeff = 0
              rw [hf_mon.leadingCoeff, mul_one, Polynomial.leadingCoeff, sub_self]
        have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
        have hlead_wt : P.leadingCoeff.natDegree + P.natDegree * d ≤ W :=
          hP P.natDegree hlead_ne
        have hterm_wt : hasWtLe d (Polynomial.C P.leadingCoeff * Polynomial.X ^ k0 * f) W := by
          have h1 := hasWtLe_C (d := d) P.leadingCoeff
          have h2 := hasWtLe_pow (hasWtLe_X (k := k) d) k0
          have h3 := hasWtLe_of_monic_hasXDegLe hf_mon hf_deg hf_x
          have h12 := hasWtLe_mul h1 h2
          have h123 := hasWtLe_mul h12 h3
          refine hasWtLe_mono h123 ?_
          have : k0 * d + n * d = P.natDegree * d := by
            rw [← Nat.add_mul, show k0 + n = P.natDegree by omega]
          omega
        have hQ_wt : hasWtLe d Q W := by
          change hasWtLe d (P - _) W
          rw [sub_eq_add_neg]
          exact hasWtLe_add hP (hasWtLe_neg hterm_wt)
        rw [hQ_mod]
        rcases hQ_deg with hQlt | hQ0
        · exact ih Q.natDegree (hn ▸ hQlt) hQ_wt rfl
        · rw [hQ0, Polynomial.zero_modByMonic]; exact hasWtLe_zero d W

/-- The multiplication matrix of `h ∈ k[X][Y]` modulo monic `f` of `Y`-degree `n`
in the power basis `1, Y, …, Y^{n-1}`. -/
def multMatrix (f : k[X][X]) (n : ℕ) (h : k[X][X]) : Matrix (Fin n) (Fin n) k[X] :=
  Matrix.of fun i j => ((h * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (i : ℕ)

lemma multMatrix_natDegree_le {f h : k[X][X]} {n d W : ℕ}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) (hf_x : hasXDegLe f d)
    (hh : hasWtLe d h W) :
    ∀ i j : Fin n, (multMatrix f n h i j).natDegree ≤ W + (n - 1) * d := by
  intro i j
  have hj_wt : hasWtLe d (Polynomial.X ^ (j : ℕ) : k[X][X]) ((j : ℕ) * d) :=
    hasWtLe_pow (hasWtLe_X d) j
  have hj_le : (j : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt j.2
  have hprod_wt : hasWtLe d (h * Polynomial.X ^ (j : ℕ)) (W + (n - 1) * d) :=
    hasWtLe_mono (hasWtLe_mul hh hj_wt) (by nlinarith)
  have hmod_wt := hasWtLe_modByMonic hf_mon hf_deg hf_x hprod_wt
  by_cases h0 : ((h * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (i : ℕ) = 0
  · simp [multMatrix, h0]
  · have := hmod_wt i h0
    simp only [multMatrix, Matrix.of_apply]
    omega

/-- `multMatrix` is a ring homomorphism `k[X][Y] → Matrix (Fin n) (Fin n) k[X]` (mod `f`). -/
lemma multMatrix_add (f : k[X][X]) (n : ℕ) (h₁ h₂ : k[X][X]) :
    multMatrix f n (h₁ + h₂) = multMatrix f n h₁ + multMatrix f n h₂ := by
  ext i j
  simp [multMatrix, add_mul, Polynomial.add_modByMonic]

lemma multMatrix_mul {f : k[X][X]} {n : ℕ} (hf_mon : f.Monic) (hf_deg : f.natDegree = n)
    (h₁ h₂ : k[X][X]) :
    multMatrix f n (h₁ * h₂) = multMatrix f n h₁ * multMatrix f n h₂ := by
  nontriviality k
  have hcoeff_sum : ∀ (s : Finset (Fin n)) (g : Fin n → k[X][X]) (m : ℕ),
      (∑ r ∈ s, g r).coeff m = ∑ r ∈ s, (g r).coeff m := by
    intro s g m
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  apply Matrix.ext
  intro i j
  simp only [multMatrix, Matrix.of_apply, Matrix.mul_apply]
  -- `h₂ * X^j ≡ ∑_r ((h₂ * X^j) %ₘ f).coeff r * X^r (mod f)`
  have hrem_deg : ((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).degree < (n : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt (h₂ * Polynomial.X ^ (j : ℕ)) hf_mon
    rwa [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg] at hlt
  have hsum_eq : (h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f =
      ∑ r : Fin n, Polynomial.C (((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (r : ℕ)) *
        Polynomial.X ^ (r : ℕ) := by
    apply Polynomial.ext
    intro m
    rw [hcoeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m < n
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro r _ hr; rw [if_neg]; intro h; exact hr (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun r _ => if_neg (by omega))]
      exact (Polynomial.degree_lt_iff_coeff_zero _ n).mp hrem_deg m (by omega)
  have hmod1 : (h₁ * h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f =
      (h₁ * ((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f)) %ₘ f := by
    rw [mul_assoc]
    have hdiv := (Polynomial.modByMonic_add_div (h₂ * Polynomial.X ^ (j : ℕ)) f).symm
    have hmul0 : (h₁ * (f * ((h₂ * Polynomial.X ^ (j : ℕ)) /ₘ f))) %ₘ f = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mpr ⟨h₁ * ((h₂ * Polynomial.X ^ (j : ℕ)) /ₘ f), by ring⟩
    conv_lhs => rw [hdiv, mul_add, Polynomial.add_modByMonic, hmul0, add_zero]
  conv_lhs => rw [hmod1, hsum_eq, Finset.mul_sum]
  -- Move `%ₘ f` and `coeff i` inside the finite sum
  have hmod_sum : ∀ (s : Finset (Fin n)) (g : Fin n → k[X][X]),
      (∑ r ∈ s, g r) %ₘ f = ∑ r ∈ s, (g r %ₘ f) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.zero_modByMonic]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
  rw [hmod_sum, hcoeff_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hC_mul : (h₁ * (Polynomial.C (((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (r : ℕ)) *
      Polynomial.X ^ (r : ℕ))) %ₘ f =
      Polynomial.C (((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (r : ℕ)) *
        ((h₁ * Polynomial.X ^ (r : ℕ)) %ₘ f) := by
    have hassoc : h₁ * (Polynomial.C (((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (r : ℕ)) *
        Polynomial.X ^ (r : ℕ)) =
        Polynomial.C (((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (r : ℕ)) *
          (h₁ * Polynomial.X ^ (r : ℕ)) := by ring
    rw [hassoc]
    have hdiv := (Polynomial.modByMonic_add_div (h₁ * Polynomial.X ^ (r : ℕ)) f).symm
    have hmul0 : (Polynomial.C (((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (r : ℕ)) *
        (f * ((h₁ * Polynomial.X ^ (r : ℕ)) /ₘ f))) %ₘ f = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mpr
        ⟨Polynomial.C (((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (r : ℕ)) *
          ((h₁ * Polynomial.X ^ (r : ℕ)) /ₘ f), by ring⟩
    conv_lhs => rw [hdiv, mul_add, Polynomial.add_modByMonic, hmul0, add_zero]
    apply (Polynomial.modByMonic_eq_self_iff hf_mon).mpr
    refine lt_of_le_of_lt (le_trans (Polynomial.degree_mul_le _ _) ?_)
      (Polynomial.degree_modByMonic_lt (h₁ * Polynomial.X ^ (r : ℕ)) hf_mon)
    calc Polynomial.degree (Polynomial.C (((h₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (r : ℕ))) +
            Polynomial.degree ((h₁ * Polynomial.X ^ (r : ℕ)) %ₘ f)
        ≤ 0 + Polynomial.degree ((h₁ * Polynomial.X ^ (r : ℕ)) %ₘ f) :=
          add_le_add_left Polynomial.degree_C_le _
      _ = Polynomial.degree ((h₁ * Polynomial.X ^ (r : ℕ)) %ₘ f) := zero_add _
  rw [hC_mul, Polynomial.coeff_C_mul, mul_comm]

lemma multMatrix_pow {f : k[X][X]} {n : ℕ} (hf_mon : f.Monic) (hf_deg : f.natDegree = n)
    (h : k[X][X]) (m : ℕ) (hm : 1 ≤ m) :
    multMatrix f n (h ^ m) = (multMatrix f n h) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [pow_succ, pow_succ, multMatrix_mul hf_mon hf_deg, ih]

/-- For `Φ = ∑_r f_r^q * g_r` with `hasWtLe d f_r W₂` and `hasWtLe d g_r W₁`,
`(multMatrix f n Φ).det` has `X`-degree `≤ n * (q * (W₂ + (n - 1) * d) + (W₁ + (n - 1) * d))`! -/
lemma det_multMatrix_sum_pow_mul_natDegree_le {ι : Type*} (s : Finset ι)
    {f : k[X][X]} {n d W₁ W₂ q : ℕ} (hq : 1 ≤ q)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) (hf_x : hasXDegLe f d)
    (f_s g_s : ι → k[X][X])
    (hf_s : ∀ r ∈ s, hasWtLe d (f_s r) W₂)
    (hg_s : ∀ r ∈ s, hasWtLe d (g_s r) W₁) :
    (multMatrix f n (∑ r ∈ s, (f_s r) ^ q * g_s r)).det.natDegree ≤
      n * (q * (W₂ + (n - 1) * d) + (W₁ + (n - 1) * d)) := by
  apply matrix_det_natDegree_le
  -- `multMatrix` distributes over sums and products
  have hM_eq : multMatrix f n (∑ r ∈ s, (f_s r) ^ q * g_s r) =
      ∑ r ∈ s, (multMatrix f n (f_s r)) ^ q * multMatrix f n (g_s r) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      ext i j; simp [multMatrix, Polynomial.zero_modByMonic]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, multMatrix_add,
        multMatrix_mul hf_mon hf_deg, multMatrix_pow hf_mon hf_deg _ q hq,
        ih (fun r hr => hf_s r (Finset.mem_insert_of_mem hr))
           (fun r hr => hg_s r (Finset.mem_insert_of_mem hr))]
  rw [hM_eq]
  intro i j
  rw [Matrix.sum_apply]
  refine natDegree_sum_le s _ _ fun r hr => ?_
  have h1 := matrix_pow_natDegree_le (multMatrix f n (f_s r)) (W₂ + (n - 1) * d)
    (multMatrix_natDegree_le hf_mon hf_deg hf_x (hf_s r hr)) q
  have h2 := multMatrix_natDegree_le hf_mon hf_deg hf_x (hg_s r hr)
  exact matrix_mul_natDegree_le _ _ _ _ h1 h2 i j

end WeightedDeg

/-! ### Section 3: Generic Hensel Power Series Lifter in `R⟦t⟧` -/

section HenselLift

/-- Evaluate `P(X, Y) ∈ R[X][Y]` at `(x, y)` in an `R`-algebra `S`. -/
def evalXY {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (x y : S) : S :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap R S) x) y P

lemma evalXY_add {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P Q : R[X][X]) (x y : S) :
    evalXY (P + Q) x y = evalXY P x y + evalXY Q x y :=
  Polynomial.eval₂_add _ _

lemma evalXY_mul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P Q : R[X][X]) (x y : S) :
    evalXY (P * Q) x y = evalXY P x y * evalXY Q x y :=
  Polynomial.eval₂_mul _ _

lemma evalXY_C {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : R[X]) (x y : S) :
    evalXY (Polynomial.C p) x y = Polynomial.aeval x p := by
  simp [evalXY, Polynomial.aeval_def]

lemma evalXY_X {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x y : S) :
    evalXY (Polynomial.X : R[X][X]) x y = y := by
  simp [evalXY]

lemma evalXY_map_ringHom {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T) (P : R[X][X]) (x y : S) :
    φ (evalXY P x y) = evalXY P (φ x) (φ y) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [evalXY_add, map_add, ihp, ihq]
  | monomial n a =>
    simp only [evalXY, Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.coe_eval₂RingHom]
    congr 1
    induction a using Polynomial.induction_on' with
    | add u v ihu ihv => simp [Polynomial.eval₂_add, map_add, ihu, ihv]
    | monomial m c => simp [Polynomial.eval₂_monomial, map_mul, map_pow, φ.commutes]

/-- Truncation of a sequence `c : ℕ → S` to a power series `∑_{i < m} c i * t^i`. -/
def truncPS {S : Type*} [CommRing S] (c : ℕ → S) (m : ℕ) : PowerSeries S :=
  PowerSeries.mk fun i => if i < m then c i else 0

/-- Given `P ∈ R[X][Y]`, `a b inv_fy : S` in an `R`-algebra `S` with `P(a, b) = 0` and
`P_Y(a, b) * inv_fy = 1`, construct the coefficients of the unique Hensel lift
`β(t) = ∑ β_m t^m ∈ S⟦t⟧` satisfying `β_0 = b` and `P(a + t, β(t)) = 0`! -/
def henselCoeff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (a b inv_fy : S) : ℕ → S
  | 0 => b
  | m' + 1 =>
    let β_prev : PowerSeries S := PowerSeries.mk fun i =>
      if _ : i < m' + 1 then henselCoeff P a b inv_fy i else 0
    (-inv_fy) * PowerSeries.coeff (m' + 1) (evalXY P (PowerSeries.C a + PowerSeries.X) β_prev)
termination_by m => m

def henselSeries {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (a b inv_fy : S) : PowerSeries S :=
  PowerSeries.mk (henselCoeff P a b inv_fy)

lemma henselCoeff_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (a b inv_fy : S) :
    henselCoeff P a b inv_fy 0 = b := by
  rw [henselCoeff]

lemma henselCoeff_succ {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (a b inv_fy : S) (m : ℕ) :
    henselCoeff P a b inv_fy (m + 1) =
      -(inv_fy * PowerSeries.coeff (m + 1)
        (evalXY P (PowerSeries.C a + PowerSeries.X)
          (truncPS (henselCoeff P a b inv_fy) (m + 1)))) := by
  conv_lhs => rw [henselCoeff]
  exact neg_mul _ _

/-- Agreement of two power series up to degree `m` implies agreement of `evalXY P x β` up to `m`. -/
lemma coeff_evalXY_eq_of_coeff_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (x β₁ β₂ : PowerSeries S) (m : ℕ)
    (h : ∀ i ≤ m, PowerSeries.coeff i β₁ = PowerSeries.coeff i β₂) :
    PowerSeries.coeff m (evalXY P x β₁) = PowerSeries.coeff m (evalXY P x β₂) := by
  -- Use `β₁ - β₂` having all coeffs `≤ m` equal to `0`, i.e., `evalXY P x β` depends only on `coeff ≤ m`.
  have hmul : ∀ (u₁ u₂ v₁ v₂ : PowerSeries S),
      (∀ i ≤ m, PowerSeries.coeff i u₁ = PowerSeries.coeff i u₂) →
      (∀ i ≤ m, PowerSeries.coeff i v₁ = PowerSeries.coeff i v₂) →
      ∀ i ≤ m, PowerSeries.coeff i (u₁ * v₁) = PowerSeries.coeff i (u₂ * v₂) := by
    intro u₁ u₂ v₁ v₂ hu hv i hi
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rw [hu p.1 (by omega), hv p.2 (by omega)]
  have hpow : ∀ (k : ℕ), ∀ i ≤ m,
      PowerSeries.coeff i (β₁ ^ k) = PowerSeries.coeff i (β₂ ^ k) := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hi
      rw [pow_succ, pow_succ]
      exact hmul _ _ _ _ ih h i hi
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [evalXY_add, map_add, ihp, ihq]
  | monomial n c =>
    simp only [evalXY, Polynomial.eval₂_monomial]
    exact hmul _ _ _ _ (fun _ _ => rfl) (hpow n) m (le_refl m)

/-- First-order Taylor expansion in `PowerSeries S`: adding `c * X^m` (`m ≥ 1`) to `β`
shifts the `m`-th coefficient of `evalXY P x β` by `evalXY (derivative P) (coeff 0 x) (coeff 0 β) * c`! -/
lemma coeff_evalXY_add_monomial {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (x β : PowerSeries S) (c : S) (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m (evalXY P x (β + PowerSeries.monomial m c)) =
      PowerSeries.coeff m (evalXY P x β) +
        evalXY (Polynomial.derivative P) (PowerSeries.constantCoeff x)
          (PowerSeries.constantCoeff β) * c := by
  -- Prove by induction on `P` using `Polynomial.induction_on'`!
  have hterm_pow : ∀ (k : ℕ),
      PowerSeries.coeff m ((β + PowerSeries.monomial m c) ^ k) =
        PowerSeries.coeff m (β ^ k) +
          (k : S) * (PowerSeries.constantCoeff β) ^ (k - 1) * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      -- Expand `(β + mon)^k * β + (β + mon)^k * mon`
      rw [mul_add, map_add]
      -- First term: `coeff m ((β + mon)^k * β)`
      have hagree : ∀ i < m,
          PowerSeries.coeff i ((β + PowerSeries.monomial m c) ^ k) =
            PowerSeries.coeff i (β ^ k) := by
        intro i hi
        have h1 : ∀ j ≤ i, PowerSeries.coeff j (β + PowerSeries.monomial m c) =
            PowerSeries.coeff j β := fun j hj => by
          rw [map_add, PowerSeries.coeff_monomial, if_neg (by omega), add_zero]
        have := coeff_evalXY_eq_of_coeff_eq (R := R) (Polynomial.X ^ k) x
          (β + PowerSeries.monomial m c) β i h1
        simpa [evalXY, Polynomial.eval₂_pow, Polynomial.eval₂_X] using this
      have h1 : PowerSeries.coeff m ((β + PowerSeries.monomial m c) ^ k * β) =
          PowerSeries.coeff m (β ^ k * β) +
            ((k : S) * (PowerSeries.constantCoeff β) ^ (k - 1) * c) *
              PowerSeries.constantCoeff β := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        -- Split off `(m, 0)` from `antidiagonal m`
        have hmem : (m, 0) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (add_zero m)
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        have hrest : ∑ p ∈ (Finset.antidiagonal m).erase (m, 0),
              PowerSeries.coeff p.1 ((β + PowerSeries.monomial m c) ^ k) *
                PowerSeries.coeff p.2 β =
            ∑ p ∈ (Finset.antidiagonal m).erase (m, 0),
              PowerSeries.coeff p.1 (β ^ k) * PowerSeries.coeff p.2 β := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hne : p ≠ (m, 0) := (Finset.mem_erase.mp hp).1
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
          have hlt : p.1 < m := by
            rcases lt_or_eq_of_le (show p.1 ≤ m by omega) with hlt | heq
            · exact hlt
            · exact absurd (Prod.ext heq (by omega)) hne
          rw [hagree p.1 hlt]
        rw [hrest, ih, PowerSeries.coeff_zero_eq_constantCoeff]
        ring
      -- Second term: `coeff m ((β + mon)^k * mon m c) = coeff 0 ((β + mon)^k) * c = (const β)^k * c`
      have h2 : PowerSeries.coeff m ((β + PowerSeries.monomial m c) ^ k *
            PowerSeries.monomial m c) =
          (PowerSeries.constantCoeff β) ^ k * c := by
        rw [PowerSeries.coeff_mul]
        rw [Finset.sum_eq_single (0, m)]
        · have hcm : PowerSeries.constantCoeff (PowerSeries.monomial m c) = 0 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial,
              if_neg (by omega)]
          rw [PowerSeries.coeff_monomial, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff,
            map_pow, map_add, hcm, add_zero]
        · intro p hp hne
          have hsum := Finset.mem_antidiagonal.mp hp
          have hp2 : p.2 ≠ m := fun h => hne (Prod.ext (by omega) h)
          rw [PowerSeries.coeff_monomial, if_neg hp2, mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add m)) h
      rw [h1, h2]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
        ring
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [evalXY_add, Polynomial.derivative_add, map_add, add_mul, ihp, ihq]
    ring
  | monomial n a =>
    simp only [evalXY, Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
    -- `coeff m (eval a x * (β + mon)^n)`
    set A := Polynomial.eval₂RingHom (algebraMap R (PowerSeries S)) x a
    have hconstA : PowerSeries.constantCoeff A =
        Polynomial.eval₂RingHom (algebraMap R S) (PowerSeries.constantCoeff x) a := by
      change PowerSeries.constantCoeff
        (Polynomial.eval₂RingHom (algebraMap R (PowerSeries S)) x a) = _
      induction a using Polynomial.induction_on' with
      | add u v ihu ihv => simp only [map_add, ihu, ihv]
      | monomial k r =>
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
          PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
    have hagree : ∀ i < m,
        PowerSeries.coeff i ((β + PowerSeries.monomial m c) ^ n) =
          PowerSeries.coeff i (β ^ n) := by
      intro i hi
      have h1 : ∀ j ≤ i, PowerSeries.coeff j (β + PowerSeries.monomial m c) =
          PowerSeries.coeff j β := fun j hj => by
        rw [map_add, PowerSeries.coeff_monomial, if_neg (by omega), add_zero]
      have := coeff_evalXY_eq_of_coeff_eq (R := R) (Polynomial.X ^ n) x
        (β + PowerSeries.monomial m c) β i h1
      simpa [evalXY, Polynomial.eval₂_pow, Polynomial.eval₂_X] using this
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have hmem : (0, m) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (zero_add m)
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ p ∈ (Finset.antidiagonal m).erase (0, m),
          PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 ((β + PowerSeries.monomial m c) ^ n) =
        ∑ p ∈ (Finset.antidiagonal m).erase (0, m),
          PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (β ^ n) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ (0, m) := (Finset.mem_erase.mp hp).1
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hlt : p.2 < m := by
        rcases lt_or_eq_of_le (show p.2 ≤ m by omega) with hlt | heq
        · exact hlt
        · exact absurd (Prod.ext (by omega) heq) hne
      rw [hagree p.2 hlt]
    rw [hrest, hterm_pow n, PowerSeries.coeff_zero_eq_constantCoeff, hconstA]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_natCast, Polynomial.coe_eval₂RingHom]
    ring

/-- The Hensel lift `β(t) = henselSeries P a b inv_fy` satisfies `P(a + t, β(t)) = 0`! -/
theorem henselSeries_eval_eq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (a b inv_fy : S)
    (h0 : evalXY P a b = 0)
    (hinv : evalXY (Polynomial.derivative P) a b * inv_fy = 1) :
    evalXY P (PowerSeries.C a + PowerSeries.X) (henselSeries P a b inv_fy) = 0 := by
  ext m
  rw [map_zero]
  cases m with
  | zero =>
    have h1 : ∀ i ≤ 0, PowerSeries.coeff i (henselSeries P a b inv_fy) =
        PowerSeries.coeff i (PowerSeries.C b) := by
      intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      simp [henselSeries, henselCoeff_zero]
    rw [coeff_evalXY_eq_of_coeff_eq P _ _ (PowerSeries.C b) 0 h1]
    -- `coeff 0 (evalXY P (C a + X) (C b)) = evalXY P a b = 0`
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    have hconst : ∀ Q : R[X][X],
        PowerSeries.constantCoeff (evalXY Q (PowerSeries.C a + PowerSeries.X) (PowerSeries.C b)) =
          evalXY Q a b := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq => simp [evalXY_add, map_add, ihp, ihq]
      | monomial k p =>
        simp only [evalXY, Polynomial.eval₂_monomial, map_mul, map_pow,
          PowerSeries.constantCoeff_C, Polynomial.coe_eval₂RingHom]
        congr 1
        induction p using Polynomial.induction_on' with
        | add u v ihu ihv => simp [Polynomial.eval₂_add, map_add, ihu, ihv]
        | monomial j c =>
          simp only [Polynomial.eval₂_monomial, map_mul, map_pow, map_add,
            PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
          rfl
    rw [hconst, h0]
  | succ m =>
    -- Compare `henselSeries` up to `m + 1` with `truncPS (m + 1) + monomial (m + 1) (henselCoeff (m + 1))`
    let c := henselCoeff P a b inv_fy (m + 1)
    let β_tr := truncPS (henselCoeff P a b inv_fy) (m + 1)
    have hagree : ∀ i ≤ m + 1,
        PowerSeries.coeff i (henselSeries P a b inv_fy) =
          PowerSeries.coeff i (β_tr + PowerSeries.monomial (m + 1) c) := by
      intro i hi
      simp only [henselSeries, β_tr, truncPS, map_add, PowerSeries.coeff_mk,
        PowerSeries.coeff_monomial]
      rcases lt_or_eq_of_le hi with hlt | rfl
      · rw [if_pos hlt, if_neg (by omega), add_zero]
      · rw [if_neg (lt_irrefl _), if_pos rfl, zero_add]
    rw [coeff_evalXY_eq_of_coeff_eq P _ _ _ (m + 1) hagree]
    rw [coeff_evalXY_add_monomial P _ _ c (m + 1) (Nat.succ_pos m)]
    have hc0x : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
    have hc0β : PowerSeries.constantCoeff β_tr = b := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [β_tr, truncPS, henselCoeff_zero]
    rw [hc0x, hc0β]
    dsimp only [c]
    rw [henselCoeff_succ]
    -- `v + fy * (-(inv_fy * v)) = v * (1 - fy * inv_fy) = 0`!
    calc PowerSeries.coeff (m + 1) (evalXY P (PowerSeries.C a + PowerSeries.X) β_tr) +
            evalXY (Polynomial.derivative P) a b *
              -(inv_fy * PowerSeries.coeff (m + 1)
                (evalXY P (PowerSeries.C a + PowerSeries.X) β_tr))
        = (1 - evalXY (Polynomial.derivative P) a b * inv_fy) *
            PowerSeries.coeff (m + 1) (evalXY P (PowerSeries.C a + PowerSeries.X) β_tr) := by ring
      _ = 0 := by rw [hinv, sub_self, zero_mul]

/-- Functoriality of `henselSeries` under an `R`-algebra hom `φ : S →ₐ[R] T`! -/
lemma map_henselCoeff {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T)
    (P : R[X][X]) (a b inv_fy : S) :
    ∀ m, φ (henselCoeff P a b inv_fy m) = henselCoeff P (φ a) (φ b) (φ inv_fy) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [henselCoeff_zero]
    | succ m =>
      rw [henselCoeff_succ, henselCoeff_succ, map_neg, map_mul]
      congr 2
      let φPS : PowerSeries S →ₐ[R] PowerSeries T :=
        { PowerSeries.map φ.toRingHom with
          commutes' := fun r => by
            ext i; simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
              MonoidHom.toOneHom_coe, MonoidHom.coe_coe, PowerSeries.coeff_map,
              PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
            split_ifs <;> simp [φ.commutes] }
      have hmap_coeff : ∀ F : PowerSeries S,
          φ (PowerSeries.coeff (m + 1) F) = PowerSeries.coeff (m + 1) (φPS F) := fun F => by
        simp [φPS]
      rw [hmap_coeff, evalXY_map_ringHom φPS]
      have hx_eq : φPS (PowerSeries.C a + PowerSeries.X) = PowerSeries.C (φ a) + PowerSeries.X := by
        simp [φPS, PowerSeries.map_C, PowerSeries.map_X]
      have htr_eq : φPS (truncPS (henselCoeff P a b inv_fy) (m + 1)) =
          truncPS (henselCoeff P (φ a) (φ b) (φ inv_fy)) (m + 1) := by
        ext i
        simp only [φPS, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          PowerSeries.coeff_map, truncPS, PowerSeries.coeff_mk]
        split_ifs with h
        · exact ih i h
        · exact map_zero φ
      rw [hx_eq, htr_eq]

/-- Uniqueness of Hensel lift: if `γ(t) ∈ S⟦t⟧` has `γ(0) = b` and `P(a + t, γ(t)) = 0`,
then `γ = henselSeries P a b inv_fy`. -/
lemma henselSeries_unique {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X][X]) (a b inv_fy : S)
    (hinv : evalXY (Polynomial.derivative P) a b * inv_fy = 1)
    (γ : PowerSeries S) (hγ0 : PowerSeries.constantCoeff γ = b)
    (hγ : evalXY P (PowerSeries.C a + PowerSeries.X) γ = 0) :
    γ = henselSeries P a b inv_fy := by
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hγ0, henselSeries, henselCoeff_zero]
    | succ m =>
      let c := PowerSeries.coeff (m + 1) γ
      let β_tr := truncPS (henselCoeff P a b inv_fy) (m + 1)
      have hagree : ∀ i ≤ m + 1,
          PowerSeries.coeff i γ = PowerSeries.coeff i (β_tr + PowerSeries.monomial (m + 1) c) := by
        intro i hi
        simp only [β_tr, truncPS, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
        rcases lt_or_eq_of_le hi with hlt | rfl
        · rw [if_pos hlt, if_neg (by omega), add_zero]
          have := ih i hlt
          simpa [henselSeries] using this
        · rw [if_neg (lt_irrefl _), if_pos rfl, zero_add]
      have h0 : PowerSeries.coeff (m + 1) (evalXY P (PowerSeries.C a + PowerSeries.X) γ) = 0 := by
        rw [hγ, map_zero]
      rw [coeff_evalXY_eq_of_coeff_eq P _ _ _ (m + 1) hagree,
          coeff_evalXY_add_monomial P _ _ c (m + 1) (Nat.succ_pos m)] at h0
      have hc0x : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
      have hc0β : PowerSeries.constantCoeff β_tr = b := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [β_tr, truncPS, henselCoeff_zero]
      rw [hc0x, hc0β] at h0
      rw [henselSeries, PowerSeries.coeff_mk, henselCoeff_succ]
      -- From `v + fy * c = 0` and `fy * inv_fy = 1`, we get `c = -(inv_fy * v)`!
      have hmul := congr_arg (inv_fy * ·) h0
      simp only [mul_add, mul_zero] at hmul
      have h1 : inv_fy * (evalXY (Polynomial.derivative P) a b * c) = c := by
        rw [← mul_assoc, mul_comm inv_fy, hinv, one_mul]
      rw [h1] at hmul
      exact eq_neg_of_add_eq_zero_right hmul

end HenselLift

/-! ### Section 4: Universal Hasse–Schmidt Denominator & Weighted-Degree Bound -/

section UniversalHasse

variable {k : Type*} [Field k]

/-- Polynomial numerator `y_num f m ∈ k[X][Y]` such that in `Localization.Away f_y`,
`henselCoeff f X Y (1/f_y) m = y_num f m / f_y^(2m - 1)` (for `m ≥ 1`), with `hasWtLe d`! -/
theorem henselCoeff_poly_rep (f : k[X][X]) {n d : ℕ} (hd : 1 ≤ d)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) (hf_x : hasXDegLe f d) :
    let fy : k[X][X] := Polynomial.derivative f
    let S := Localization.Away fy
    let ι : k[X][X] →ₐ[k] S := Algebra.ofId k[X][X] S |>.restrictScalars k
    let inv_fy : S := IsLocalization.Away.invSelf (S := S) fy
    let β := henselSeries f (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X) inv_fy
    ∀ m : ℕ, ∃ num : k[X][X],
      hasWtLe d num (2 * m * n * d + d) ∧
      (ι fy) ^ (2 * m) * PowerSeries.coeff m β = ι num := by
  intro fy S ι inv_fy β m
  -- Prove stronger bound for `m ≥ 1`: exponent `2*m - 1` and weight `(2*m - 1) * n * d + d`!
  have hstrong : ∀ m : ℕ, ∃ num : k[X][X],
      (m = 0 → num = Polynomial.X) ∧
      hasWtLe d num ((if m = 0 then 0 else 2 * m - 1) * (n * d) + d) ∧
      (ι fy) ^ (if m = 0 then 0 else 2 * m - 1) * PowerSeries.coeff m β = ι num := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        refine ⟨Polynomial.X, fun _ => rfl, ?_, ?_⟩
        · simpa using hasWtLe_X (k := k) d
        · simp [β, henselSeries, henselCoeff_zero]
      | succ m' =>
        have hfy_wt : hasWtLe d fy (n * d) := by
          intro j hj
          rw [Polynomial.coeff_derivative] at hj ⊢
          have hj1 : f.coeff (j + 1) ≠ 0 := fun h => by simp [h] at hj
          have h1 := hasWtLe_of_monic_hasXDegLe hf_mon hf_deg hf_x (j + 1) hj1
          have h2 : (f.coeff (j + 1) * ((j + 1 : ℕ) : k[X])).natDegree ≤
              (f.coeff (j + 1)).natDegree := by
            refine le_trans natDegree_mul_le ?_; simp
          nlinarith
        -- Choose representatives `num_i` for `i < m' + 1`
        let c := henselCoeff f (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X) inv_fy
        let β_tr := truncPS c (m' + 1)
        -- `PowerSeries.coeff (m' + 1) β = -(inv_fy * coeff (m' + 1) (evalXY f (C x + t) β_tr))`
        -- Multiply by `(ι fy) ^ (2*(m'+1) - 1) = (ι fy) ^ (2*m') * (ι fy)`!
        -- Since `(ι fy) * inv_fy = 1`, this equals `-((ι fy) ^ (2*m') * coeff (m'+1) (evalXY f (C x + t) β_tr))`!
        have hfy_inv : ι fy * inv_fy = 1 := by
          change algebraMap k[X][X] S fy * IsLocalization.Away.invSelf (S := S) fy = 1
          exact IsLocalization.Away.mul_invSelf fy
        -- Unified exponent bound `expOf s` for `coeff s (β_tr ^ j)` (`0 ≤ s ≤ m' + 1`)!
        let expOf : ℕ → ℕ := fun s => if s = 0 then 0 else if s ≤ m' then 2 * s - 1 else 2 * m'
        have hexp_le : ∀ s ≤ m' + 1, expOf s ≤ 2 * m' := fun s hs => by
          dsimp only [expOf]; split_ifs <;> omega
        have hexp_add : ∀ s₁ s₂, s₁ < m' + 1 → s₁ + s₂ ≤ m' + 1 →
            expOf s₁ + expOf s₂ ≤ expOf (s₁ + s₂) := fun s₁ s₂ h1 h12 => by
          dsimp only [expOf]; split_ifs <;> omega
        -- Prove by induction on `j`: for all `s ≤ m' + 1`, `(ι fy) ^ (expOf s) * coeff s (β_tr ^ j)`
        -- is `ι num` with `hasWtLe d num (expOf s * (n * d) + j * d)`!
        have hpow_tr : ∀ j : ℕ, ∀ s ≤ m' + 1, ∃ num : k[X][X],
            hasWtLe d num (expOf s * (n * d) + j * d) ∧
            (ι fy) ^ (expOf s) * PowerSeries.coeff s (β_tr ^ j) = ι num := by
          intro j
          induction j with
          | zero =>
            intro s hs
            rw [pow_zero]
            cases s with
            | zero =>
              refine ⟨1, ?_, by simp [expOf]⟩
              intro i hi
              rcases eq_or_ne i 0 with rfl | hi0
              · simp
              · simp [Polynomial.coeff_one, hi0] at hi
            | succ s' =>
              refine ⟨0, hasWtLe_zero d _, by simp [PowerSeries.coeff_one]⟩
          | succ j ihj =>
            intro s hs
            rw [pow_succ, PowerSeries.coeff_mul, Finset.mul_sum]
            -- Each antidiagonal term `(s₂, s₁)` (`s₂ + s₁ = s`):
            have hterm_ad : ∀ p ∈ Finset.antidiagonal s, ∃ num : k[X][X],
                hasWtLe d num (expOf s * (n * d) + (j + 1) * d) ∧
                (ι fy) ^ (expOf s) * (PowerSeries.coeff p.1 (β_tr ^ j) * PowerSeries.coeff p.2 β_tr) =
                  ι num := by
              intro p hp
              have hsum : p.1 + p.2 = s := Finset.mem_antidiagonal.mp hp
              by_cases hp2 : p.2 < m' + 1
              · rcases ihj p.1 (by omega) with ⟨num1, hwt1, heq1⟩
                rcases ih p.2 hp2 with ⟨num2, h0_2, hwt2, heq2⟩
                have h2eq : (ι fy) ^ (expOf p.2) * PowerSeries.coeff p.2 β_tr = ι num2 := by
                  have hc : PowerSeries.coeff p.2 β_tr = PowerSeries.coeff p.2 β := by
                    simp only [β_tr, truncPS, β, henselSeries, c, PowerSeries.coeff_mk, if_pos hp2]
                  rw [hc]
                  have hexp2 : expOf p.2 = (if p.2 = 0 then 0 else 2 * p.2 - 1) := by
                    dsimp only [expOf]; split_ifs <;> omega
                  rw [hexp2]
                  exact heq2
                have hwt2' : hasWtLe d num2 (expOf p.2 * (n * d) + d) := by
                  have hexp2 : expOf p.2 = (if p.2 = 0 then 0 else 2 * p.2 - 1) := by
                    dsimp only [expOf]; split_ifs <;> omega
                  rw [hexp2]; exact hwt2
                have hle_exp : expOf p.1 + expOf p.2 ≤ expOf s := by
                  rw [← hsum, add_comm p.1 p.2]
                  have := hexp_add p.2 p.1 hp2 (by omega)
                  omega
                let rem := expOf s - (expOf p.1 + expOf p.2)
                refine ⟨fy ^ rem * num1 * num2, ?_, ?_⟩
                · have h1 := hasWtLe_mul (hasWtLe_mul (hasWtLe_pow hfy_wt rem) hwt1) hwt2'
                  refine hasWtLe_mono h1 ?_
                  have hrem : rem + expOf p.1 + expOf p.2 = expOf s := by omega
                  have hcalc : rem * (n * d) + (expOf p.1 * (n * d) + j * d) +
                      (expOf p.2 * (n * d) + d) =
                      (rem + expOf p.1 + expOf p.2) * (n * d) + (j + 1) * d := by ring
                  rw [hcalc, hrem]
                · have hexp_split : (ι fy) ^ (expOf s) =
                      (ι fy) ^ rem * (ι fy) ^ (expOf p.1) * (ι fy) ^ (expOf p.2) := by
                    rw [← pow_add, ← pow_add]
                    congr 1; omega
                  rw [hexp_split]
                  calc (ι fy) ^ rem * (ι fy) ^ (expOf p.1) * (ι fy) ^ (expOf p.2) *
                          (PowerSeries.coeff p.1 (β_tr ^ j) * PowerSeries.coeff p.2 β_tr)
                      = (ι fy) ^ rem * ((ι fy) ^ (expOf p.1) * PowerSeries.coeff p.1 (β_tr ^ j)) *
                          ((ι fy) ^ (expOf p.2) * PowerSeries.coeff p.2 β_tr) := by ring
                    _ = (ι fy) ^ rem * ι num1 * ι num2 := by rw [heq1, h2eq]
                    _ = ι (fy ^ rem * num1 * num2) := by simp [map_mul, map_pow]
              · refine ⟨0, hasWtLe_zero d _, ?_⟩
                have hc0 : PowerSeries.coeff p.2 β_tr = 0 := by
                  simp only [β_tr, truncPS, PowerSeries.coeff_mk, if_neg hp2]
                simp [hc0]
            choose num_ad hwt_ad heq_ad using hterm_ad
            refine ⟨∑ p ∈ Finset.antidiagonal s, if h : p ∈ Finset.antidiagonal s then num_ad p h else 0,
              hasWtLe_sum _ _ _ _ (fun p hp => by simp only [hp, ↓reduceDIte]; exact hwt_ad p hp), ?_⟩
            rw [map_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            simp only [hp, ↓reduceDIte]
            exact heq_ad p hp
        -- Now handle each `j ≤ n` in `evalXY f (C x + t) β_tr`:
        have hA_poly : ∀ (p : k[X]) (r : ℕ), ∃ a_r : k[X],
            a_r.natDegree ≤ p.natDegree ∧ (p.natDegree < r → a_r = 0) ∧
            PowerSeries.coeff r (Polynomial.eval₂RingHom (algebraMap k (PowerSeries S))
              (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) p) =
              ι (Polynomial.C a_r) := by
          intro p r
          let a_r : k[X] := ∑ k0 ∈ Finset.range (p.natDegree + 1),
            Polynomial.C (p.coeff k0 * (k0.choose r : k)) * Polynomial.X ^ (k0 - r)
          -- Wait: if `k0 < r`, `k0.choose r = 0`, so `a_r` is exact!
          refine ⟨a_r, ?_, ?_, ?_⟩
          · refine natDegree_sum_le _ _ p.natDegree fun k0 hk0 => ?_
            have hk_le : k0 ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0)
            refine le_trans (natDegree_C_mul_le _ _) ?_
            rw [Polynomial.natDegree_X_pow]; omega
          · intro hlt
            refine Finset.sum_eq_zero fun k0 hk0 => ?_
            have hk_le : k0 < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0)) hlt
            simp [Nat.choose_eq_zero_of_lt hk_le]
          · -- Expand `p = ∑ k0 ∈ range (p.natDegree + 1), C (p.coeff k0) * X^k0`
            have hp_eq : p = ∑ k0 ∈ Finset.range (p.natDegree + 1),
                Polynomial.C (p.coeff k0) * Polynomial.X ^ k0 := by
              conv_lhs => rw [Polynomial.as_sum_range p]
              refine Finset.sum_congr rfl fun k0 _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
            conv_lhs => rw [hp_eq]
            dsimp only [a_r]
            simp only [map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_C, Polynomial.eval₂_X]
            refine Finset.sum_congr rfl fun k0 _ => ?_
            -- `coeff r (algebraMap k S⟦t⟧ (p.coeff k0) * (C x + t)^k0)`
            have hbin : (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) ^ k0 =
                ∑ i ∈ Finset.range (k0 + 1),
                  PowerSeries.C (ι (Polynomial.C (Polynomial.X ^ (k0 - i))) * (k0.choose i : S)) *
                    PowerSeries.X ^ i := by
              rw [add_comm, add_pow]
              refine Finset.sum_congr rfl fun i _ => ?_
              have h1 : PowerSeries.C (ι (Polynomial.C Polynomial.X)) ^ (k0 - i) =
                  PowerSeries.C (ι (Polynomial.C (Polynomial.X ^ (k0 - i)))) := by
                simp only [← map_pow]
              have hcast : ((k0.choose i : ℕ) : PowerSeries S) =
                  PowerSeries.C ((k0.choose i : ℕ) : S) := by simp
              rw [h1, hcast, mul_comm (PowerSeries.X ^ i), mul_assoc, mul_comm (PowerSeries.X ^ i),
                ← mul_assoc, ← map_mul]
            rw [hbin, Finset.mul_sum, map_sum]
            -- Only `i = r` survives in `coeff r`!
            have halg : (algebraMap k (PowerSeries S)) (p.coeff k0) =
                PowerSeries.C (ι (Polynomial.C (Polynomial.C (p.coeff k0)))) := by
              rw [PowerSeries.algebraMap_apply]
              exact congr_arg PowerSeries.C (ι.commutes (p.coeff k0)).symm
            by_cases hr : r ≤ k0
            · rw [Finset.sum_eq_single r]
              · rw [halg, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
                simp [map_natCast, mul_comm, mul_left_comm, mul_assoc]
              · intro i _ hne
                rw [halg, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow, if_neg hne.symm]
              · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hmem
            · have hlt : k0 < r := Nat.lt_of_not_ge hr
              rw [Nat.choose_eq_zero_of_lt hlt]
              simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul]
              refine Finset.sum_eq_zero fun i hi => ?_
              have hi_le : i ≤ k0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [halg, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]
        -- Combine `hA_poly` and `hpow_tr` for each `j ∈ range (n + 1)`:
        have hterm : ∀ j ∈ Finset.range (n + 1), ∃ num : k[X][X],
            hasWtLe d num ((2 * m' + 1) * (n * d)) ∧
            (ι fy) ^ (2 * m') * PowerSeries.coeff (m' + 1)
              (Polynomial.eval₂RingHom (algebraMap k (PowerSeries S))
                (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) (f.coeff j) *
                β_tr ^ j) = ι num := by
          intro j hj
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [PowerSeries.coeff_mul, Finset.mul_sum]
          have hpair : ∀ p ∈ Finset.antidiagonal (m' + 1), ∃ num : k[X][X],
              hasWtLe d num ((2 * m' + 1) * (n * d)) ∧
              (ι fy) ^ (2 * m') *
                (PowerSeries.coeff p.1 (Polynomial.eval₂RingHom (algebraMap k (PowerSeries S))
                  (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) (f.coeff j)) *
                 PowerSeries.coeff p.2 (β_tr ^ j)) = ι num := by
            intro p hp
            have hsum := Finset.mem_antidiagonal.mp hp
            rcases hA_poly (f.coeff j) p.1 with ⟨a_r, hdeg_a, ha0, heq_a⟩
            rcases hpow_tr j p.2 (by omega) with ⟨num_s, hwt_s, heq_s⟩
            have hle_e := hexp_le p.2 (by omega)
            let rem := 2 * m' - expOf p.2
            refine ⟨fy ^ rem * Polynomial.C a_r * num_s, ?_, ?_⟩
            · -- Check weighted degree!
              rcases lt_or_eq_of_le hj_le with hj_lt | hjeq
              · have ha_deg : a_r.natDegree ≤ d := le_trans hdeg_a (hf_x j)
                have h1 := hasWtLe_mul (hasWtLe_mul (hasWtLe_pow hfy_wt rem) (hasWtLe_C (d := d) a_r)) hwt_s
                refine hasWtLe_mono h1 ?_
                have hrem : rem + expOf p.2 = 2 * m' := by omega
                have hcalc : rem * (n * d) + a_r.natDegree + (expOf p.2 * (n * d) + j * d) =
                    (rem + expOf p.2) * (n * d) + a_r.natDegree + j * d := by ring
                rw [hcalc, hrem]
                have : (j + 1) * d ≤ n * d := Nat.mul_le_mul_right d hj_lt
                nlinarith
              · -- `j = n`: `f.coeff n = 1`, so `natDegree = 0`!
                subst hjeq
                have hf_n : f.coeff j = 1 := hf_deg ▸ hf_mon.leadingCoeff
                rw [hf_n, Polynomial.natDegree_one] at hdeg_a
                have h1 := hasWtLe_mul (hasWtLe_mul (hasWtLe_pow hfy_wt rem) (hasWtLe_C (d := d) a_r)) hwt_s
                refine hasWtLe_mono h1 ?_
                have hrem : rem + expOf p.2 = 2 * m' := by omega
                have hcalc : rem * (j * d) + a_r.natDegree + (expOf p.2 * (j * d) + j * d) =
                    (rem + expOf p.2 + 1) * (j * d) + a_r.natDegree := by ring
                rw [hcalc, hrem]
                omega
            · have hexp_split : (ι fy) ^ (2 * m') = (ι fy) ^ rem * (ι fy) ^ (expOf p.2) := by
                rw [← pow_add]; congr 1; omega
              rw [hexp_split, heq_a]
              calc (ι fy) ^ rem * (ι fy) ^ (expOf p.2) * (ι (Polynomial.C a_r) * PowerSeries.coeff p.2 (β_tr ^ j))
                  = (ι fy) ^ rem * ι (Polynomial.C a_r) * ((ι fy) ^ (expOf p.2) * PowerSeries.coeff p.2 (β_tr ^ j)) := by ring
                _ = (ι fy) ^ rem * ι (Polynomial.C a_r) * ι num_s := by rw [heq_s]
                _ = ι (fy ^ rem * Polynomial.C a_r * num_s) := by simp [map_mul, map_pow]
          choose num_p hwt_p heq_p using hpair
          refine ⟨∑ p ∈ Finset.antidiagonal (m' + 1),
              if h : p ∈ Finset.antidiagonal (m' + 1) then num_p p h else 0,
            hasWtLe_sum _ _ _ _ (fun p hp => by simp only [hp, ↓reduceDIte]; exact hwt_p p hp), ?_⟩
          rw [map_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [hp, ↓reduceDIte]; exact heq_p p hp
        choose num_j hwt_j heq_j using hterm
        let total : k[X][X] := -(∑ j ∈ Finset.range (n + 1),
          if h : j ∈ Finset.range (n + 1) then num_j j h else 0)
        refine ⟨total, fun h => absurd h (Nat.succ_ne_zero m'), ?_, ?_⟩
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hsub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
          rw [hsub]
          refine hasWtLe_mono (hasWtLe_neg (hasWtLe_sum _ _ _ _ fun j hj => by
            simp only [hj, ↓reduceDIte]; exact hwt_j j hj)) (by omega)
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hsub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
          rw [hsub, pow_succ]
          have hbeta_succ : PowerSeries.coeff (m' + 1) β =
              -(inv_fy * PowerSeries.coeff (m' + 1)
                (evalXY f (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β_tr)) := by
            simp [β, henselSeries, henselCoeff_succ, β_tr, c]
          rw [hbeta_succ]
          let V := PowerSeries.coeff (m' + 1)
            (evalXY f (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β_tr)
          have hcancel : (ι fy) ^ (2 * m') * ι fy * -(inv_fy * V) = -((ι fy) ^ (2 * m') * V) := by
            calc (ι fy) ^ (2 * m') * ι fy * -(inv_fy * V)
                = -((ι fy) ^ (2 * m') * (ι fy * inv_fy) * V) := by ring
              _ = -((ι fy) ^ (2 * m') * V) := by rw [hfy_inv, mul_one]
          rw [hcancel]
          -- Expand `evalXY f ...` as `∑ j ∈ range (n + 1), eval (f.coeff j) ... * β_tr^j`
          have heval_sum : evalXY f (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β_tr =
              ∑ j ∈ Finset.range (n + 1),
                Polynomial.eval₂RingHom (algebraMap k (PowerSeries S))
                  (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) (f.coeff j) *
                  β_tr ^ j := by
            rw [evalXY, Polynomial.eval₂_eq_sum_range' _ (lt_of_eq_of_lt hf_deg (Nat.lt_succ_self n))]
          change -((ι fy) ^ (2 * m') * PowerSeries.coeff (m' + 1)
            (evalXY f (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β_tr)) = ι total
          rw [heval_sum, map_sum, Finset.mul_sum]
          simp only [total, map_neg, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [hj, ↓reduceDIte]
          exact heq_j j hj
  rcases hstrong m with ⟨num, _, hwt, heq⟩
  cases m with
  | zero =>
    simp only [↓reduceIte, zero_mul, zero_add] at hwt heq
    exact ⟨num, hasWtLe_mono hwt (by omega), by simpa using heq⟩
  | succ m' =>
    refine ⟨fy * num, ?_, ?_⟩
    · have hfy_wt : hasWtLe d fy (n * d) := by
        intro j hj
        rw [Polynomial.coeff_derivative] at hj ⊢
        have hj1 : f.coeff (j + 1) ≠ 0 := fun h => by simp [h] at hj
        have h1 := hasWtLe_of_monic_hasXDegLe hf_mon hf_deg hf_x (j + 1) hj1
        have h2 : (f.coeff (j + 1) * ((j + 1 : ℕ) : k[X])).natDegree ≤
            (f.coeff (j + 1)).natDegree := le_trans natDegree_mul_le (by simp)
        nlinarith
      refine hasWtLe_mono (hasWtLe_mul hfy_wt hwt) ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      rw [this]
      nlinarith
    · simp only [Nat.succ_ne_zero, ↓reduceIte] at heq
      have hexp : 2 * (m' + 1) = (2 * (m' + 1) - 1) + 1 := by omega
      rw [hexp, pow_succ, mul_comm _ (ι fy), mul_assoc, heq, map_mul]

end UniversalHasse

end

end FODecide.FinFields
