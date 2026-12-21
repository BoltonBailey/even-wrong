/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsStepanov
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Function Field Chebotarev for Curves over `𝔽_q` (via Galois Twists)

Using `stepanov_curve_upper_bound` (`FinFieldsStepanov.lean`) and the Galois twist trick, we prove
an effective Function Field Chebotarev theorem for curves over finite fields:

Given a finite field `k` of cardinality `q`, a geometrically irreducible, `Y`-monic, `Y`-separable
polynomial `f(X, Y) ∈ k[X][Y]` of `Y`-degree `n ≥ 1` and `X`-degree `≤ d`, a finite group `G`
of order `n` acting on the roots of `f` via explicit rational maps `P_g(X, Y) / c(X)` (with
`c ∈ k[X]` nonzero, `hasWtLe d (P_g) W_G`), a bad locus polynomial `D_bad ∈ k[X]`, and any target
element `τ₀ ∈ G`:

Whenever `q > chebotarevCurveThreshold n d W_G (D_bad.natDegree + c.natDegree)`, there exist
`a ∈ k` with `D_bad.eval a ≠ 0` and `c.eval a ≠ 0`, and a root `b ∈ AlgebraicClosure k` of
`f(a, Y) = 0`, such that `b ^ q = evalXY (P_{τ₀}) a b / c.eval a`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial Matrix

/-- Explicit computable threshold for Function Field Chebotarev on a degree-`n` Galois curve cover
with `X`-degree `≤ d`, Galois action weight bound `W_G`, and bad locus degree `≤ d_bad`
(where `d_bad ≥ D_bad.natDegree + c.natDegree`). -/
def chebotarevCurveThreshold (n d W_G d_bad : ℕ) : ℕ :=
  let d_tw := n * (W_G + (n - 1) * d) + 1
  max (stepanovThreshold n d_tw)
    (max (n ^ 2 + d_tw + d_bad + 1) (2 * n * (d_bad + 2 * n ^ 3 * d_tw) + 1))

noncomputable section

/-- Characteristic polynomial of `multMatrixR f n h` (as a monic polynomial of degree `n` in `K[Z]`):
for a field `K` and a polynomial `h ∈ K[Y]` whose values on the `n` roots `r_1, …, r_n` of `f` are
`h(r_1), …, h(r_n)`, `charpoly (multMatrixR f n h)` equals `∏ i, (Z - C (h(r_i)))`. -/
lemma charpoly_multMatrixR_eq_prod {K : Type*} [Field K] [DecidableEq K]
    {f h : K[X]} {n : ℕ} (hf_mon : f.Monic) (hf_deg : f.natDegree = n)
    (roots : Fin n → K)
    (hf_eq : f = ∏ i : Fin n, (Polynomial.X - Polynomial.C (roots i))) :
    (multMatrixR f n h).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (h.eval (roots i))) := by
  have hchar_eq : (multMatrixR f n h).charpoly =
      (multMatrixR (f.map Polynomial.C) n (Polynomial.C Polynomial.X - h.map Polynomial.C)).det := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    congr 1
    apply Matrix.ext; intro i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      multMatrixR, Matrix.of_apply]
    have hsub : ((Polynomial.C Polynomial.X - h.map Polynomial.C) * Polynomial.X ^ (j : ℕ)) %ₘ
        (f.map Polynomial.C) =
        Polynomial.C Polynomial.X * Polynomial.X ^ (j : ℕ) -
          ((h * Polynomial.X ^ (j : ℕ)) %ₘ f).map Polynomial.C := by
      rw [sub_mul, Polynomial.sub_modByMonic]
      congr 1
      · apply (Polynomial.modByMonic_eq_self_iff (hf_mon.map Polynomial.C)).mpr
        have hlt : (Polynomial.C Polynomial.X * Polynomial.X ^ (j : ℕ) : K[X][X]).degree <
            (n : WithBot ℕ) := by
          refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have h1 : (Polynomial.C (Polynomial.X : K[X]) : K[X][X]).degree ≤ 0 := Polynomial.degree_C_le
          have h2 : (Polynomial.X ^ (j : ℕ) : K[X][X]).degree = (j : ℕ) := Polynomial.degree_X_pow j
          rw [h2]
          calc (Polynomial.C (Polynomial.X : K[X]) : K[X][X]).degree + (j : ℕ)
              ≤ 0 + (j : ℕ) := add_le_add_left h1 _
            _ = (j : ℕ) := zero_add _
            _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.2
        rwa [Polynomial.degree_eq_natDegree (hf_mon.map Polynomial.C).ne_zero,
          hf_mon.natDegree_map, hf_deg]
      · rw [← Polynomial.map_X (f := Polynomial.C), ← Polynomial.map_pow, ← Polynomial.map_mul,
          ← Polynomial.map_modByMonic Polynomial.C hf_mon]
    rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_map]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hij, hij']
  rw [hchar_eq]
  have hprod_det : ∀ (m : ℕ) (rs : Fin m → K),
      (multMatrixR (∏ i : Fin m, (Polynomial.X - Polynomial.C (Polynomial.C (rs i)))) m
        (Polynomial.C Polynomial.X - h.map Polynomial.C)).det =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (h.eval (rs i))) := by
    intro m
    induction m with
    | zero => intro rs; simp [Matrix.det_isEmpty]
    | succ m ih =>
      intro rs
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      let Q : K[X][X] := ∏ i : Fin m, (Polynomial.X - Polynomial.C (Polynomial.C (rs i.succ)))
      have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ =>
        Polynomial.monic_X_sub_C _
      have hQ_deg : Q.natDegree = m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
        simp
      rw [det_multMatrixR_X_sub_C_mul Q _ (Polynomial.C (rs 0)) m hQ_mon hQ_deg, ih (fun i => rs i.succ)]
      congr 1
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_map]
      have hev : Polynomial.eval₂ Polynomial.C (Polynomial.C (rs 0)) h = Polynomial.C (h.eval (rs 0)) := by
        exact (Polynomial.hom_eval₂ h (RingHom.id K) Polynomial.C (rs 0)).symm
      rw [hev]
  have hf_map : f.map Polynomial.C =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (Polynomial.C (roots i))) := by
    rw [hf_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [hf_map]
  exact hprod_det n roots

/-- **Linear independence of Frobenius powers on a finite field `k_m / k`**:
If `k` is a finite field of cardinality `q`, `k_m` is an extension of `k` of degree `m ≥ 1`,
and `w : Fin m → L` is a nonzero vector over an extension field `L` of `k_m`, then the kernel
`{u ∈ k_m | ∑ r, u^(q^r) * w r = 0}` has cardinality `≤ q ^ (m - 1)`. -/
lemma card_frobenius_kernel_le {k k_m L : Type*} [Field k] [Fintype k]
    [Field k_m] [Fintype k_m] [Algebra k k_m]
    [Field L] [Algebra k_m L] [DecidableEq L]
    (m : ℕ) (hm : 1 ≤ m)
    (w : Fin m → L) (hw : w ≠ 0) :
    (Finset.univ.filter fun u : k_m =>
      ∑ r : Fin m, (algebraMap k_m L u) ^ ((Fintype.card k) ^ r.1) * w r = 0).card ≤
      (Fintype.card k) ^ (m - 1) := by
  classical
  let q := Fintype.card k
  let P : L[X] := ∑ r : Fin m, Polynomial.C (w r) * Polynomial.X ^ (q ^ r.1)
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hpow_inj : Function.Injective fun r : Fin m => q ^ r.1 := fun r₁ r₂ h =>
    Fin.ext (Nat.pow_right_injective hq_gt h)
  have hP_coeff : ∀ r : Fin m, P.coeff (q ^ r.1) = w r := by
    intro r
    have hcsum : ∀ (s : Finset (Fin m)) (g : Fin m → L[X]) (d : ℕ),
        (∑ i ∈ s, g i).coeff d = ∑ i ∈ s, (g i).coeff d := by
      intro s g d; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    dsimp only [P]; rw [hcsum]
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg (fun h => hi (hpow_inj h.symm)), mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hP_ne : P ≠ 0 := by
    intro hP0; apply hw; funext r
    rw [← hP_coeff r, hP0, Polynomial.coeff_zero, Pi.zero_apply]
  have hP_deg : P.natDegree ≤ q ^ (m - 1) := by
    refine natDegree_sum_le Finset.univ _ (q ^ (m - 1)) fun r _ => ?_
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt r.2)
  let S := Finset.univ.filter fun u : k_m =>
    ∑ r : Fin m, (algebraMap k_m L u) ^ (q ^ r.1) * w r = 0
  have hcard_le : S.card ≤ (P.roots.toFinset).card := by
    refine Finset.card_le_card_of_injOn (algebraMap k_m L) ?_ ?_
    · intro u hu
      have hu0 := (Finset.mem_filter.mp hu).2
      change algebraMap k_m L u ∈ P.roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      dsimp only [P]
      change (Polynomial.evalRingHom (algebraMap k_m L u))
        (∑ r : Fin m, Polynomial.C (w r) * Polynomial.X ^ (q ^ r.1)) = 0
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      simpa [mul_comm] using hu0
    · intro u₁ _ u₂ _ h; exact (algebraMap k_m L).injective h
  exact le_trans hcard_le (le_trans (Multiset.toFinset_card_le _)
    (le_trans (Polynomial.card_roots' P) hP_deg))

/-- Evaluating the derivative of `∏ j ∈ s, (X - C (rs j))` at `rs i` (for `i ∈ s`) gives
`∏ j ∈ s.erase i, (rs i - rs j)`. -/
lemma eval_derivative_prod_X_sub_C {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (rs : ι → K) (i : ι) (hi : i ∈ s) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (rs j))).derivative.eval (rs i) =
      ∏ j ∈ s.erase i, (rs i - rs j) := by
  have hprod : ∏ j ∈ s, (Polynomial.X - Polynomial.C (rs j)) =
      (Polynomial.X - Polynomial.C (rs i)) * ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (rs j)) :=
    (Finset.mul_prod_erase s (fun j => Polynomial.X - Polynomial.C (rs j)) hi).symm
  rw [hprod, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => by simp

/-- Determinant of `multMatrixR` for a completely split polynomial `∏ i, (X - C (rs i))` equals
`∏ i, g.eval (rs i)`. -/
lemma det_multMatrixR_prod_X_sub_C {K : Type*} [Field K]
    (m : ℕ) (rs : Fin m → K) (g : K[X]) :
    (multMatrixR (∏ j : Fin m, (Polynomial.X - Polynomial.C (rs j))) m g).det =
      ∏ j : Fin m, g.eval (rs j) := by
  induction m with
  | zero => simp [Matrix.det_isEmpty]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    let Q : K[X] := ∏ j : Fin m, (Polynomial.X - Polynomial.C (rs j.succ))
    have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQ_deg : Q.natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]; simp
    rw [det_multMatrixR_X_sub_C_mul Q g (rs 0) m hQ_mon hQ_deg, ih (fun j => rs j.succ)]

/-- `multMatrixR` over a field `F` is an `F`-algebra homomorphism `F[Y] →ₐ[F] Matrix (Fin n) (Fin n) F`
that sends `f` to `0`. -/
private def multMatrixAlgHom {F : Type*} [Field F] (f : F[X]) (n : ℕ)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) :
    F[X] →ₐ[F] Matrix (Fin n) (Fin n) F where
  toFun := multMatrixR f n
  map_one' := by
    apply Matrix.ext; intro i j
    simp only [multMatrixR, Matrix.of_apply, one_mul, Matrix.one_apply]
    have hlt : (Polynomial.X ^ (j : ℕ) : F[X]).degree < f.degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]
      exact WithBot.coe_lt_coe.mpr j.2
    rw [(Polynomial.modByMonic_eq_self_iff hf_mon).mpr hlt, Polynomial.coeff_X_pow]
    by_cases h1 : i = j
    · subst h1; simp
    · have h2 : (i : ℕ) ≠ (j : ℕ) := fun h => h1 (Fin.ext h)
      simp [h1, h2]
  map_mul' g₁ g₂ := by
    apply Matrix.ext; intro i j
    simp only [multMatrixR, Matrix.mul_apply, Matrix.of_apply]
    have hcsum : ∀ (s : Finset (Fin n)) (h : Fin n → F[X]) (d : ℕ),
        (∑ k ∈ s, h k).coeff d = ∑ k ∈ s, (h k).coeff d := by
      intro s h d; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    have hrem : (g₂ * Polynomial.X ^ (j : ℕ)) %ₘ f =
        ∑ k : Fin n, Polynomial.C (((g₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff k.1) *
          Polynomial.X ^ (k : ℕ) := by
      apply Polynomial.ext; intro d
      rw [hcsum]
      by_cases hd : d < n
      · rw [Finset.sum_eq_single ⟨d, hd⟩]
        · simp
        · intro k _ hk
          have hkd : d ≠ k.1 := fun h => hk (Fin.ext h.symm)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hkd), mul_zero]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [Finset.sum_eq_zero]
        · have hdeg_lt : ((g₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).degree < (n : WithBot ℕ) := by
            have := Polynomial.degree_modByMonic_lt (g₂ * Polynomial.X ^ (j : ℕ)) hf_mon
            rwa [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg] at this
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hdeg_lt (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hd)))
        · intro k _
          have hkd : d ≠ k.1 := fun h => hd (h ▸ k.2)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hkd), mul_zero]
    have hmod_dvd : ∀ p q : F[X], p %ₘ f = q %ₘ f ↔ f ∣ p - q := by
      intro p q
      have hp := Polynomial.modByMonic_add_div p f
      have hq := Polynomial.modByMonic_add_div q f
      constructor
      · intro h
        refine ⟨p /ₘ f - q /ₘ f, ?_⟩
        linear_combination -hp + hq + h
      · rintro ⟨u, hu⟩
        have hdiff : p %ₘ f - q %ₘ f = f * (u - (p /ₘ f - q /ₘ f)) := by
          linear_combination hu + hp - hq
        have hlt : (p %ₘ f - q %ₘ f).degree < f.degree :=
          lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
            (max_lt (Polynomial.degree_modByMonic_lt p hf_mon) (Polynomial.degree_modByMonic_lt q hf_mon))
        by_contra hne
        have hsub_ne : p %ₘ f - q %ₘ f ≠ 0 := sub_ne_zero.mpr hne
        have hge : f.degree ≤ (p %ₘ f - q %ₘ f).degree := by
          rw [hdiff]
          have hu_ne : u - (p /ₘ f - q /ₘ f) ≠ 0 := fun h0 => hsub_ne (by rw [hdiff, h0, mul_zero])
          rw [Polynomial.degree_mul]
          exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hu_ne)
        exact not_lt_of_ge hge hlt
    have hmod_mul : ((g₁ * g₂) * Polynomial.X ^ (j : ℕ)) %ₘ f =
        (g₁ * ((g₂ * Polynomial.X ^ (j : ℕ)) %ₘ f)) %ₘ f := by
      rw [mul_assoc, hmod_dvd]
      have hdvd : f ∣ g₂ * Polynomial.X ^ (j : ℕ) - (g₂ * Polynomial.X ^ (j : ℕ)) %ₘ f := by
        refine ⟨(g₂ * Polynomial.X ^ (j : ℕ)) /ₘ f, ?_⟩
        linear_combination -(Polynomial.modByMonic_add_div (g₂ * Polynomial.X ^ (j : ℕ)) f)
      rw [← mul_sub]; exact dvd_mul_of_dvd_right hdvd g₁
    have hmod_sum : ∀ (s : Finset (Fin n)) (h : Fin n → F[X]),
        (∑ k ∈ s, h k) %ₘ f = ∑ k ∈ s, (h k %ₘ f) := by
      intro s h; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
    conv_lhs => rw [hmod_mul, hrem, Finset.mul_sum, hmod_sum, hcsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hC : (g₁ * (Polynomial.C (((g₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff k.1) * Polynomial.X ^ (k : ℕ))) %ₘ f =
        Polynomial.C (((g₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff k.1) * ((g₁ * Polynomial.X ^ (k : ℕ)) %ₘ f) := by
      let c_k := ((g₂ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff k.1
      rw [show g₁ * (Polynomial.C c_k * Polynomial.X ^ (k : ℕ)) =
        Polynomial.C c_k * (g₁ * Polynomial.X ^ (k : ℕ)) by ring]
      have hlt : (Polynomial.C c_k * ((g₁ * Polynomial.X ^ (k : ℕ)) %ₘ f)).degree < f.degree := by
        refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        calc (Polynomial.C c_k : F[X]).degree + ((g₁ * Polynomial.X ^ (k : ℕ)) %ₘ f).degree
            ≤ 0 + ((g₁ * Polynomial.X ^ (k : ℕ)) %ₘ f).degree := add_le_add_left Polynomial.degree_C_le _
          _ = ((g₁ * Polynomial.X ^ (k : ℕ)) %ₘ f).degree := zero_add _
          _ < f.degree := Polynomial.degree_modByMonic_lt _ hf_mon
      rw [← (Polynomial.modByMonic_eq_self_iff hf_mon).mpr hlt, hmod_dvd, ← mul_sub]
      refine dvd_mul_of_dvd_right ⟨(g₁ * Polynomial.X ^ (k : ℕ)) /ₘ f, ?_⟩ _
      linear_combination -(Polynomial.modByMonic_add_div (g₁ * Polynomial.X ^ (k : ℕ)) f)
    rw [hC, Polynomial.coeff_C_mul, mul_comm]
  map_zero' := by
    apply Matrix.ext; intro i j; simp [multMatrixR]
  map_add' g₁ g₂ := by
    apply Matrix.ext; intro i j
    simp [multMatrixR, add_mul, Polynomial.add_modByMonic]
  commutes' c := by
    apply Matrix.ext; intro i j
    simp only [multMatrixR, Matrix.of_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [Polynomial.smul_eq_C_mul, mul_one]
    have hlt : (Polynomial.C c * Polynomial.X ^ (j : ℕ) : F[X]).degree < f.degree := by
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]
      calc (Polynomial.C c : F[X]).degree + (j : ℕ)
          ≤ 0 + (j : ℕ) := add_le_add_left Polynomial.degree_C_le _
        _ = (j : ℕ) := zero_add _
        _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.2
    rw [(Polynomial.modByMonic_eq_self_iff hf_mon).mpr hlt, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases h1 : i = j
    · subst h1; simp
    · have h2 : (i : ℕ) ≠ (j : ℕ) := fun h => h1 (Fin.ext h)
      simp [h1, h2]

/-- **Geometric irreducibility of a separable characteristic polynomial**:
If `K` is a field, `fK ∈ K[X][Y]` is monic of `Y`-degree `n ≥ 1` and irreducible in `K[X][Y]`,
`Z_u ∈ K[X][Y]`, and `f_τ := (multMatrixR fK n Z_u).charpoly ∈ K[X][Z]` has `n` distinct roots
after specialization `X ↦ a₀` for some `a₀ ∈ K`, then `f_τ` is **irreducible** in `K[X][Z]`. -/
lemma irreducible_charpoly_of_separable_eval {K : Type*} [Field K] [DecidableEq K]
    (fK Z_u : K[X][X]) (n : ℕ) (hn : 1 ≤ n)
    (hf_mon : fK.Monic) (hf_deg : fK.natDegree = n) (hf_irred : Irreducible fK)
    (a₀ : K) (roots_z : Fin n → K) (hroots_inj : Function.Injective roots_z)
    (heval_eq : ((multMatrixR fK n Z_u).charpoly).map (Polynomial.evalRingHom a₀) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (roots_z i))) :
    Irreducible (multMatrixR fK n Z_u).charpoly := by
  classical
  let f_τ : K[X][X] := (multMatrixR fK n Z_u).charpoly
  have hfτ_mon : f_τ.Monic := Matrix.charpoly_monic _
  have hfτ_deg : f_τ.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  -- Pass to `F := FractionRing K[X]` via Gauss's lemma!
  let F := FractionRing K[X]
  let iF : K[X] →+* F := algebraMap K[X] F
  rw [hfτ_mon.irreducible_iff_irreducible_map_fraction_map (K := F)]
  have hfF_mon : (fK.map iF).Monic := hf_mon.map iF
  have hfF_deg : (fK.map iF).natDegree = n := by rw [hf_mon.natDegree_map, hf_deg]
  have hfF_irred : Irreducible (fK.map iF) :=
    (hf_mon.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hf_irred
  -- `f_τ.map iF = M.charpoly` where `M = multMatrixR (fK.map iF) n (Z_u.map iF)`:
  let fF : F[X] := fK.map iF
  let M : Matrix (Fin n) (Fin n) F := multMatrixR fF n (Z_u.map iF)
  have hM_eq : M = (multMatrixR fK n Z_u).map iF :=
    (multMatrix_map_eq iF hf_mon).symm
  have hP_eq : f_τ.map iF = M.charpoly := by
    dsimp only [f_τ]
    rw [hM_eq, Matrix.charpoly_map]
  rw [hP_eq]
  -- Construct `L := AdjoinRoot fF` (a field since `Irreducible fF`) and `ψ : L →+* Matrix (Fin n) (Fin n) F`:
  letI : Fact (Irreducible fF) := ⟨hfF_irred⟩
  let L := AdjoinRoot fF
  let φ := multMatrixAlgHom fF n hfF_mon hfF_deg
  have hφ_fF : φ fF = 0 := by
    apply Matrix.ext; intro i j
    simp only [φ, multMatrixAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, multMatrixR, Matrix.of_apply, Matrix.zero_apply]
    rw [Polynomial.modByMonic_eq_zero_iff_dvd hfF_mon |>.mpr (dvd_mul_right fF _),
      Polynomial.coeff_zero]
  let ψ : L →+* Matrix (Fin n) (Fin n) F :=
    Ideal.Quotient.lift (Ideal.span {fF}) φ.toRingHom fun g hg => by
      rcases Ideal.mem_span_singleton.mp hg with ⟨q, rfl⟩
      simp [hφ_fF]
  have hψ_mk : ∀ g : F[X], ψ (AdjoinRoot.mk fF g) = φ g := fun _ => rfl
  have hψ_alg : ∀ c : F, ψ (algebraMap F L c) = algebraMap F (Matrix (Fin n) (Fin n) F) c := fun c => by
    change ψ (AdjoinRoot.mk fF (Polynomial.C c)) = _
    rw [hψ_mk]; exact φ.commutes c
  have hψ_aeval : ∀ (x : L) (g : F[X]), ψ (Polynomial.aeval x g) = Polynomial.aeval (ψ x) g := by
    intro x g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow, hψ_alg]
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hψ_inj : Function.Injective ψ := RingHom.injective ψ
  let ζ : L := AdjoinRoot.mk fF (Z_u.map iF)
  have hψζ : ψ ζ = M := hψ_mk (Z_u.map iF)
  -- `ζ` is integral over `F` (since `M.charpoly` is monic and annihilates `M = ψ ζ`):
  have haeval_P_ζ : Polynomial.aeval ζ M.charpoly = 0 := by
    apply hψ_inj
    rw [map_zero, hψ_aeval, hψζ, Matrix.aeval_self_charpoly]
  have hζ_int : IsIntegral F ζ := ⟨M.charpoly, Matrix.charpoly_monic M, haeval_P_ζ⟩
  have hmin_dvd : minpoly F ζ ∣ M.charpoly := minpoly.dvd F ζ haeval_P_ζ
  have hmin_mon : (minpoly F ζ).Monic := minpoly.monic hζ_int
  have hmin_irred : Irreducible (minpoly F ζ) := minpoly.irreducible hζ_int
  -- `M` is annihilated by `minpoly F ζ`:
  have haeval_min_M : Polynomial.aeval M (minpoly F ζ) = 0 := by
    rw [← hψζ, ← hψ_aeval, minpoly.aeval F ζ, map_zero]
  -- Next, `M.charpoly` is separable over `F` because `f_τ` has `n` distinct roots at `a₀`!
  let D : K[X] := (multMatrixR f_τ n (Polynomial.derivative f_τ)).det
  have hD_a0 : D.eval a₀ ≠ 0 := by
    have hD_map : D.eval a₀ =
        (multMatrixR (f_τ.map (Polynomial.evalRingHom a₀)) n
          ((Polynomial.derivative f_τ).map (Polynomial.evalRingHom a₀))).det := by
      dsimp only [D]
      change (Polynomial.evalRingHom a₀) (multMatrixR f_τ n (Polynomial.derivative f_τ)).det = _
      rw [RingHom.map_det (Polynomial.evalRingHom a₀)]
      congr 1
      exact multMatrix_map_eq (Polynomial.evalRingHom a₀) hfτ_mon
    have hderiv_map : (Polynomial.derivative f_τ).map (Polynomial.evalRingHom a₀) =
        (f_τ.map (Polynomial.evalRingHom a₀)).derivative :=
      (Polynomial.derivative_map f_τ (Polynomial.evalRingHom a₀)).symm
    rw [hD_map, hderiv_map, heval_eq, det_multMatrixR_prod_X_sub_C]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [eval_derivative_prod_X_sub_C Finset.univ roots_z i (Finset.mem_univ i)]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hroots_inj h).symm
  -- By `dvd_mul_sub_det_multMatrix`, `f_τ ∣ (derivative f_τ) * q - C D`, so over `F`,
  -- `M.charpoly` and `derivative M.charpoly` are coprime, hence `M.charpoly.Separable`!
  have hP_sep : M.charpoly.Separable := by
    obtain ⟨q_d, hq_d⟩ := dvd_mul_sub_det_multMatrix (f := f_τ) (h := Polynomial.derivative f_τ)
      (n := n) hn hfτ_mon hfτ_deg
    obtain ⟨r_d, hr_d⟩ := hq_d
    have hD_ne : D ≠ 0 := fun h0 => hD_a0 (by rw [h0, Polynomial.eval_zero])
    have hiFD_ne : iF D ≠ 0 := fun h0 => hD_ne (IsFractionRing.injective K[X] F (by rw [map_zero]; exact h0))
    have hcop : IsCoprime M.charpoly (Polynomial.derivative M.charpoly) := by
      refine ⟨-(Polynomial.C (iF D)⁻¹) * r_d.map iF, (Polynomial.C (iF D)⁻¹) * q_d.map iF, ?_⟩
      have hmap : (Polynomial.derivative f_τ).map iF * q_d.map iF - Polynomial.C (iF D) =
          f_τ.map iF * r_d.map iF := by
        have h1 := congr_arg (Polynomial.map iF) hr_d
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C] at h1
        exact h1
      rw [← hP_eq, Polynomial.derivative_map]
      calc -(Polynomial.C (iF D)⁻¹) * r_d.map iF * f_τ.map iF +
              Polynomial.C (iF D)⁻¹ * q_d.map iF * (Polynomial.derivative f_τ).map iF
          = Polynomial.C (iF D)⁻¹ * ((Polynomial.derivative f_τ).map iF * q_d.map iF -
              f_τ.map iF * r_d.map iF) := by ring
        _ = Polynomial.C (iF D)⁻¹ * Polynomial.C (iF D) := by rw [← hmap]; ring
        _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hiFD_ne, Polynomial.C_1]
    exact hcop
  -- Every root of `M.charpoly` in `Ω := AlgebraicClosure F` is a root of `minpoly F ζ`!
  let Ω := AlgebraicClosure F
  let iΩ : F →+* Ω := algebraMap F Ω
  have hroot_sub : ∀ lam : Ω, (M.charpoly.map iΩ).IsRoot lam →
      ((minpoly F ζ).map iΩ).IsRoot lam := by
    intro lam hlam
    have hdet0 : (Matrix.scalar (Fin n) lam - M.map iΩ).det = 0 := by
      have hchar : (M.map iΩ).charpoly.eval lam = 0 := by
        rwa [Matrix.charpoly_map]
      rw [Matrix.charpoly, Matrix.charmatrix] at hchar
      have hev : ((Matrix.scalar (Fin n) Polynomial.X - (M.map iΩ).map Polynomial.C).det).eval lam =
          (Matrix.scalar (Fin n) lam - M.map iΩ).det := by
        change (Polynomial.evalRingHom lam)
          (Matrix.scalar (Fin n) Polynomial.X - (M.map iΩ).map Polynomial.C).det = _
        rw [RingHom.map_det (Polynomial.evalRingHom lam)]
        congr 1; apply Matrix.ext; intro i j
        simp [Matrix.scalar_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      rwa [← hev]
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hMv : (M.map iΩ).mulVec v = lam • v := by
      have h1 : (Matrix.scalar (Fin n) lam).mulVec v - (M.map iΩ).mulVec v = 0 := by
        simpa [Matrix.sub_mulVec] using hv_eq
      have h2 : (Matrix.scalar (Fin n) lam).mulVec v = lam • v := by
        ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
      rw [h2, sub_eq_zero] at h1
      exact h1.symm
    have hMpow : ∀ k : ℕ, ((M.map iΩ) ^ k).mulVec v = lam ^ k • v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have haeval_v : ∀ g : F[X],
        (Polynomial.aeval (M.map iΩ) g).mulVec v = (Polynomial.aeval lam g) • v := by
      intro g
      induction g using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
        rw [smul_mul_assoc, one_mul, Matrix.smul_mulVec, hMpow k, smul_mul_assoc, one_mul]
        ext i
        simp [Algebra.smul_def, mul_assoc]
    have hmin_MΩ : Polynomial.aeval (M.map iΩ) (minpoly F ζ) = 0 := by
      have hcomm : ∀ g : F[X],
          Polynomial.aeval (M.map iΩ) g = iΩ.mapMatrix (Polynomial.aeval M g) := by
        intro g
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        apply RingHom.ext; intro c
        apply Matrix.ext; intro i j
        by_cases hij : i = j
        · subst hij
          simp only [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, RingHom.mapMatrix_apply,
            Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          rw [Algebra.smul_def, mul_one]
        · simp [hij, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
      rw [hcomm (minpoly F ζ), haeval_min_M, map_zero]
    have h0 : (Polynomial.aeval lam (minpoly F ζ)) • v = 0 := by
      rw [← haeval_v, hmin_MΩ, Matrix.zero_mulVec]
    have hval0 : Polynomial.aeval lam (minpoly F ζ) = 0 := by
      rcases smul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h hv_ne
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hval0
  -- Compare cardinalities of root sets in `Ω`:
  have hPΩ_sep : (M.charpoly.map iΩ).Separable := hP_sep.map
  have hPΩ_splits : (M.charpoly.map iΩ).Splits := IsAlgClosed.splits _
  have hPΩ_card : (M.charpoly.map iΩ).roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPΩ_sep),
      Polynomial.splits_iff_card_roots.mp hPΩ_splits,
      (Matrix.charpoly_monic M).natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hminΩ_ne : (minpoly F ζ).map iΩ ≠ 0 := (hmin_mon.map iΩ).ne_zero
  have hcard_le : n ≤ (minpoly F ζ).natDegree := by
    rw [← hPΩ_card]
    have hsub : (M.charpoly.map iΩ).roots.toFinset ⊆ ((minpoly F ζ).map iΩ).roots.toFinset := by
      intro lam hlam
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hminΩ_ne]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M |>.map iΩ).ne_zero] at hlam
      exact hroot_sub lam hlam
    calc (M.charpoly.map iΩ).roots.toFinset.card
        ≤ ((minpoly F ζ).map iΩ).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ ((minpoly F ζ).map iΩ).roots.card := Multiset.toFinset_card_le _
      _ ≤ ((minpoly F ζ).map iΩ).natDegree := Polynomial.card_roots' _
      _ = (minpoly F ζ).natDegree := hmin_mon.natDegree_map iΩ
  -- Since `minpoly F ζ ∣ M.charpoly`, both are monic, and `n ≤ (minpoly F ζ).natDegree`, they are equal!
  obtain ⟨q_m, hq_m⟩ := hmin_dvd
  have hq_m_mon : q_m.Monic := by
    have h1 := Matrix.charpoly_monic M
    rw [hq_m] at h1
    exact Polynomial.Monic.of_mul_monic_left hmin_mon h1
  have hq_m_deg : q_m.natDegree = 0 := by
    have hdeg := congr_arg Polynomial.natDegree hq_m
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      hmin_mon.natDegree_mul hq_m_mon] at hdeg
    omega
  have hq_m_one : q_m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_m_mon hq_m_deg
  rw [hq_m, hq_m_one, mul_one]
  exact hmin_irred

/-- For any finite field `k` of cardinality `q` and `m ≥ 1`, there is a `q`-Frobenius ring
endomorphism `frobQ : AlgebraicClosure k →+* AlgebraicClosure k` (`x ↦ x ^ q`) that fixes `k`,
and its `m`-th iterate's fixed subfield `k_m` has cardinality `q ^ m`. -/
lemma exists_frobQ_and_subfield {k : Type*} [Field k] [Fintype k] (m : ℕ) (hm : 1 ≤ m) :
    ∃ (frobQ : AlgebraicClosure k →+* AlgebraicClosure k)
      (k_m : Subfield (AlgebraicClosure k)) (_ : Fintype k_m),
      (∀ x : AlgebraicClosure k, frobQ x = x ^ (Fintype.card k)) ∧
      (∀ c : k, frobQ (algebraMap k (AlgebraicClosure k) c) = algebraMap k (AlgebraicClosure k) c) ∧
      (∀ x : AlgebraicClosure k, x ∈ k_m ↔ x ^ ((Fintype.card k) ^ m) = x) ∧
      Fintype.card k_m = (Fintype.card k) ^ m := by
  classical
  let q := Fintype.card k
  let K := AlgebraicClosure k
  obtain ⟨p, hp_prime, r, hchar_k, hq_eq⟩ :
      ∃ (p : ℕ) (_ : p.Prime) (r : ℕ), CharP k p ∧ q = p ^ r := by
    obtain ⟨p, hp⟩ := CharP.exists k
    haveI : CharP k p := hp
    have hp_prime : p.Prime := CharP.char_is_prime k p
    haveI : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨r, hr⟩ := FiniteField.card k p
    exact ⟨p, hp_prime, r.1, hp, hr.2⟩
  haveI : CharP k p := hchar_k
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hq_pos : 0 < q := Fintype.card_pos
  have hqm_pos : 0 < q ^ m := pow_pos hq_pos m
  have hadd_q : ∀ x y : K, (x + y) ^ q = x ^ q + y ^ q := by
    intro x y; rw [hq_eq, add_pow_char_pow]
  have hadd_qm : ∀ x y : K, (x + y) ^ (q ^ m) = x ^ (q ^ m) + y ^ (q ^ m) := by
    intro x y; rw [hq_eq, ← pow_mul, add_pow_char_pow]
  let frobQ : K →+* K :=
    { toFun := fun x => x ^ q
      map_one' := one_pow q
      map_mul' := fun x y => mul_pow x y q
      map_zero' := zero_pow (by omega)
      map_add' := hadd_q }
  let frobQm : K →+* K :=
    { toFun := fun x => x ^ (q ^ m)
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow (by omega)
      map_add' := hadd_qm }
  let k_m : Subfield K :=
    { carrier := {x : K | x ^ (q ^ m) = x}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at *; rw [mul_pow, ha, hb]
      one_mem' := one_pow _
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at *; rw [hadd_qm, ha, hb]
      zero_mem' := zero_pow (by omega)
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at *
        have h := hadd_qm a (-a)
        rw [add_neg_cancel, zero_pow (by omega), ha] at h
        exact eq_neg_of_add_eq_zero_right h.symm
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at *; rw [inv_pow, ha] }
  -- Show `k_m` is finite with cardinality `q ^ m` via roots of `X ^ (q ^ m) - X` in `K`:
  let P : K[X] := Polynomial.X ^ (q ^ m) - Polynomial.X
  have hP_deg : P.natDegree = q ^ m := by
    have hq_gt : 1 < q := Fintype.one_lt_card
    have hqm_gt : 1 < q ^ m := one_lt_pow₀ hq_gt (by omega)
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  have hP_ne : P ≠ 0 := by
    intro h0; have := congr_arg Polynomial.natDegree h0
    rw [hP_deg, Polynomial.natDegree_zero] at this; omega
  have hP_deriv : Polynomial.derivative P = -1 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hqm_zero : ((q ^ m : ℕ) : K) = 0 := by
      rw [hq_eq, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero K p]
      have hr_pos : 0 < r := by
        by_contra hr0; push_neg at hr0
        have hr0' : r = 0 := Nat.eq_zero_of_le_zero hr0
        rw [hr0', pow_zero] at hq_eq
        exact absurd hq_eq (ne_of_gt (Fintype.one_lt_card (α := k)))
      exact zero_pow (Nat.mul_pos hr_pos (by omega)).ne'
    rw [hqm_zero, map_zero, zero_mul, zero_sub]
  have hP_sep : P.Separable := by
    rw [Polynomial.Separable]
    refine ⟨0, -1, ?_⟩
    rw [hP_deriv]; ring
  have hmem_iff : ∀ x : K, x ∈ k_m ↔ x ∈ P.roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [k_m, P, sub_eq_zero]
  let e : k_m ≃ P.roots.toFinset :=
    { toFun := fun x => ⟨x.1, (hmem_iff x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hmem_iff x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype k_m := Fintype.ofEquiv P.roots.toFinset e.symm
  have hcard_km : Fintype.card k_m = q ^ m := by
    rw [Fintype.card_congr e, Fintype.card_coe,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP_sep),
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P), hP_deg]
  refine ⟨frobQ, k_m, inferInstance, fun _ => rfl, ?_, fun _ => Iff.rfl, hcard_km⟩
  intro c
  change (algebraMap k K c) ^ q = algebraMap k K c
  rw [← map_pow, FiniteField.pow_card c]

/-- **Effective Function Field Chebotarev for Curves over `𝔽_q`**:
Given a finite field `k` of cardinality `q`, a geometrically irreducible, `Y`-monic
polynomial `f(X, Y) ∈ k[X][Y]` of `Y`-degree `n ≥ 1` and `X`-degree `≤ d`, a finite group `G`
of cardinality `n`, a nonzero denominator `c ∈ k[X]`, a bad locus `D_bad ∈ k[X]`, and explicit
polynomials `P : G → k[X][Y]` (with `hasWtLe d (P g) W_G`) implementing a regular Galois action
of `G` on the roots of `f` over `K̄ = AlgebraicClosure k`:

For EVERY `τ₀ ∈ G`, whenever `chebotarevCurveThreshold n d W_G (D_bad.natDegree + c.natDegree) < q`,
there exist `a ∈ k` (with `D_bad.eval a ≠ 0` and `c.eval a ≠ 0`) and a root `b ∈ K̄` of
`f(a, Y) = 0` such that **`b ^ q = evalXY (P τ₀) a b / c.eval a`**. -/
theorem function_field_chebotarev_curves {k G : Type*} [Field k] [Fintype k] [DecidableEq k]
    [Group G] [Fintype G] [DecidableEq G]
    (f : k[X][X]) (n d W_G : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hcardG : Fintype.card G = n)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) (hf_x : hasXDegLe f d)
    (hf_irred : Irreducible (f.map (Polynomial.mapRingHom (algebraMap k (AlgebraicClosure k)))))
    (c D_bad : k[X]) (hc_ne : c ≠ 0) (hD_ne : D_bad ≠ 0)
    (P : G → k[X][X]) (hP_wt : ∀ g : G, hasWtLe d (P g) W_G)
    (hact_root : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b : AlgebraicClosure k), evalXY f (algebraMap k _ a) b = 0 →
      ∀ g : G, evalXY f (algebraMap k _ a)
        (evalXY (P g) (algebraMap k _ a) b / algebraMap k _ (c.eval a)) = 0)
    (hact_one : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b : AlgebraicClosure k), evalXY f (algebraMap k _ a) b = 0 →
      evalXY (P 1) (algebraMap k _ a) b / algebraMap k _ (c.eval a) = b)
    (hact_mul : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b : AlgebraicClosure k), evalXY f (algebraMap k _ a) b = 0 →
      ∀ g h : G,
        evalXY (P (g * h)) (algebraMap k _ a) b / algebraMap k _ (c.eval a) =
        evalXY (P h) (algebraMap k _ a)
          (evalXY (P g) (algebraMap k _ a) b / algebraMap k _ (c.eval a)) /
          algebraMap k _ (c.eval a))
    (hact_inj : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b : AlgebraicClosure k), evalXY f (algebraMap k _ a) b = 0 →
      Function.Injective fun g : G =>
        evalXY (P g) (algebraMap k _ a) b / algebraMap k _ (c.eval a))
    (hq : chebotarevCurveThreshold n d W_G (D_bad.natDegree + c.natDegree) < Fintype.card k)
    (τ₀ : G) :
    ∃ (a : k) (b : AlgebraicClosure k),
      D_bad.eval a ≠ 0 ∧ c.eval a ≠ 0 ∧
      evalXY f (algebraMap k _ a) b = 0 ∧
      b ^ (Fintype.card k) =
        evalXY (P τ₀) (algebraMap k _ a) b / algebraMap k _ (c.eval a) := by
  classical
  let q := Fintype.card k
  let K := AlgebraicClosure k
  let iK : k →+* K := algebraMap k K
  let iKX : k[X] →+* K[X] := Polynomial.mapRingHom iK
  let fK : K[X][X] := f.map iKX
  let d_bad := D_bad.natDegree + c.natDegree
  let d_tw := n * (W_G + (n - 1) * d) + 1
  have hq_step : stepanovThreshold n d_tw < q :=
    lt_of_le_of_lt (le_max_left _ _) hq
  have hq_n2 : n ^ 2 + d_tw + d_bad + 1 < q :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hq_count : 2 * n * (d_bad + 2 * n ^ 3 * d_tw) + 1 < q :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  -- Get `frobQ : K →+* K` (`x ↦ x ^ q`):
  obtain ⟨frobQ, _, _, hfrobQ_eq, hfrobQ_k, _, _⟩ := exists_frobQ_and_subfield (k := k) 1 le_rfl
  -- Helper: `evalXY` via `map`:
  have hevalXY_map : ∀ (h : k[X][X]) (a : k) (b : K),
      evalXY h (iK a) b = ((h.map iKX).map (Polynomial.evalRingHom (iK a))).eval b := by
    intro h a b
    dsimp only [evalXY]
    rw [Polynomial.eval_map, Polynomial.eval₂_map]
    congr 1
    apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_eval₂RingHom,
      iKX, Polynomial.coe_mapRingHom]
    exact (Polynomial.eval_map (f := iK) (x := iK a) (p := p)).symm
  -- Helper: `evalXY` of a `k[X][X]` polynomial commutes with `frobQ`:
  have hevalXY_frobQ : ∀ (h : k[X][X]) (a : k) (b : K),
      (evalXY h (iK a) b) ^ q = evalXY h (iK a) (b ^ q) := by
    intro h a b
    rw [← hfrobQ_eq, ← hfrobQ_eq]
    dsimp only [evalXY]
    rw [Polynomial.hom_eval₂]
    congr 1
    apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext hfrobQ_k
    · exact hfrobQ_k a
  -- Helper: `evalXY` of `f` has a root in `K` at every `a : k`:
  have hexists_root : ∀ (a : k), ∃ b : K, evalXY f (iK a) b = 0 := by
    intro a
    let fa : K[X] := (f.map iKX).map (Polynomial.evalRingHom (iK a))
    have hfa_mon : fa.Monic := (hf_mon.map iKX).map _
    have hfa_deg : fa.natDegree = n := by rw [(hf_mon.map iKX).natDegree_map, hf_mon.natDegree_map, hf_deg]
    have hfa_deg_pos : 0 < fa.degree := by
      rw [Polynomial.degree_eq_natDegree hfa_mon.ne_zero, hfa_deg]
      exact WithBot.coe_pos.mpr hn
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root fa (ne_of_gt hfa_deg_pos)
    exact ⟨b, by rw [hevalXY_map]; exact hb⟩
  -- Helper: at every good `a : k` and root `b` of `f(a, Y) = 0`, `f(a, Y) = ∏ g : G, (Y - C (act g b))`:
  let act (a : k) (g : G) (b : K) : K :=
    evalXY (P g) (iK a) b / iK (c.eval a)
  have hfiber_prod : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ b : K, evalXY f (iK a) b = 0 →
      fK.map (Polynomial.evalRingHom (iK a)) =
        ∏ g : G, (Polynomial.X - Polynomial.C (act a g b)) := by
    intro a hDa hca b hb
    let fa : K[X] := fK.map (Polynomial.evalRingHom (iK a))
    have hfa_mon : fa.Monic := (hf_mon.map iKX).map _
    have hfa_deg : fa.natDegree = n := by
      rw [(hf_mon.map iKX).natDegree_map, hf_mon.natDegree_map, hf_deg]
    let Q : K[X] := ∏ g : G, (Polynomial.X - Polynomial.C (act a g b))
    have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQ_deg : Q.natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp [hcardG]
    have hQ_dvd : Q ∣ fa := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro g₁ _ g₂ _ hne
        exact Polynomial.pairwise_coprime_X_sub_C (hact_inj a hDa hca b hb) hne
      · intro g _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        have hroot := hact_root a hDa hca b hb g
        rw [← hevalXY_map]; exact hroot
    obtain ⟨r, hr⟩ := hQ_dvd
    have hr_mon : r.Monic := by
      rw [hr] at hfa_mon
      exact Polynomial.Monic.of_mul_monic_left hQ_mon hfa_mon
    have hr_deg : r.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hr
      rw [hfa_deg, hQ_mon.natDegree_mul hr_mon, hQ_deg] at this; omega
    change fa = Q
    rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hr_mon hr_deg, mul_one]
  -- Helper: at every good `a : k` and root `b`, `b ^ q` is also a root, so there is a unique `Frob_a ∈ G` with `b ^ q = act a Frob_a b`:
  have hexists_frob_elem : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ b : K, evalXY f (iK a) b = 0 →
      ∃! g : G, b ^ q = act a g b := by
    intro a hDa hca b hb
    have hbq_root : evalXY f (iK a) (b ^ q) = 0 := by
      rw [← hevalXY_frobQ f a b, hb, zero_pow (Fintype.card_pos.ne')]
    have hprod := hfiber_prod a hDa hca b hb
    have hev0 : (fK.map (Polynomial.evalRingHom (iK a))).eval (b ^ q) = 0 := by
      rw [← hevalXY_map]; exact hbq_root
    rw [hprod, Polynomial.eval_prod] at hev0
    obtain ⟨g, _, hg⟩ := Finset.prod_eq_zero_iff.mp hev0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hg
    exact ⟨g, hg, fun g' hg' => hact_inj a hDa hca b hb (hg'.symm.trans hg)⟩
  -- Pick ONE good point `a₀ ∈ k` (since `q > d_bad`) and one root `b₀ ∈ K` of `f(a₀, Y) = 0`:
  let S_bad_base : Finset k := Finset.univ.filter fun a : k => D_bad.eval a = 0 ∨ c.eval a = 0
  have hS_bad_base_card : S_bad_base.card ≤ d_bad := by
    have hsub : S_bad_base ⊆ D_bad.roots.toFinset ∪ c.roots.toFinset := by
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with h1 | h2
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr h1))
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc_ne).mpr h2))
    calc S_bad_base.card
        ≤ (D_bad.roots.toFinset ∪ c.roots.toFinset).card := Finset.card_le_card hsub
      _ ≤ D_bad.roots.toFinset.card + c.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ D_bad.roots.card + c.roots.card :=
          add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
      _ ≤ D_bad.natDegree + c.natDegree :=
          add_le_add (Polynomial.card_roots' _) (Polynomial.card_roots' _)
  have ha0_exists : ∃ a₀ : k, D_bad.eval a₀ ≠ 0 ∧ c.eval a₀ ≠ 0 := by
    have hlt : S_bad_base.card < (Finset.univ : Finset k).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [S_bad_base, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at ha₀
    exact ⟨a₀, ha₀.1, ha₀.2⟩
  obtain ⟨a₀, hDa₀, hca₀⟩ := ha0_exists
  obtain ⟨b₀, hb₀⟩ := hexists_root a₀
  -- **CORE CONSTRUCTION**: For EACH `τ ∈ G`, construct a descended twist curve `f_τ0 ∈ k[X][Z]`
  -- (monic of `Z`-degree `n`, `X`-degree `≤ d_tw`, geometrically irreducible) and its discriminant
  -- `D_τ ∈ k[X]` (nonzero of degree `≤ 2 * n^2 * d_tw`) such that at every good `a ∈ k` with
  -- `D_τ.eval a ≠ 0`, the smooth `k`-points of `f_τ0(a, Z) = 0` count `{b' root of f(a, Y) | b'^q = act a τ b'}`!
  have htwist_exists : ∀ τ : G,
      ∃ (f_τ0 : k[X][X]) (D_τ : k[X]),
        f_τ0.Monic ∧ f_τ0.natDegree = n ∧ hasXDegLe f_τ0 d_tw ∧
        Irreducible (f_τ0.map iKX) ∧ ¬ f_τ0 ∣ Polynomial.derivative f_τ0 ∧
        D_τ ≠ 0 ∧ D_τ.natDegree ≤ 2 * n ^ 2 * d_tw ∧
        (∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 → D_τ.eval a ≠ 0 →
          ∀ (b : K), evalXY f (iK a) b = 0 →
          (Finset.univ.filter fun z : k =>
            evalXY f_τ0 a z = 0 ∧ evalXY (Polynomial.derivative f_τ0) a z ≠ 0).card =
          (Finset.univ.filter fun σ : G =>
            (act a σ b) ^ q = act a τ (act a σ b)).card) := by
    intro τ
    let m := orderOf τ
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (orderOf_pos τ)
    have hτm : τ ^ m = 1 := pow_orderOf_eq_one τ
    obtain ⟨_, k_m, hk_m_fin, _, _, hkm_mem, hkm_card⟩ :=
      exists_frobQ_and_subfield (k := k) m hm_pos
    letI : Fintype k_m := hk_m_fin
    -- Embed `k` into `k_m` (since `x ∈ k ⟹ x^q = x ⟹ x^(q^m) = x`):
    let k_to_km : k →+* k_m :=
      { toFun := fun x => ⟨iK x, (hkm_mem (iK x)).mpr (by
          have hpow : ∀ t : ℕ, (iK x) ^ (q ^ t) = iK x := by
            intro t; induction t with
            | zero => simp
            | succ t ih => rw [pow_succ, pow_mul, ih, ← map_pow, FiniteField.pow_card]
          exact hpow m)⟩
        map_one' := Subtype.ext (map_one iK)
        map_mul' := fun x y => Subtype.ext (map_mul iK x y)
        map_zero' := Subtype.ext (map_zero iK)
        map_add' := fun x y => Subtype.ext (map_add iK x y) }
    letI : Algebra k k_m := k_to_km.toAlgebra
    -- For each `u : k_m`, define `Z_u ∈ K[X][Y]`:
    let Z_of (u : k_m) : K[X][X] :=
      ∑ r : Fin m, Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) * (P (τ ^ r.1)).map iKX
    -- Find `u ∈ k_m` such that `σ ↦ evalXY (Z_of u) (iK a₀) (act a₀ σ b₀)` is INJECTIVE on `G`!
    have hu_exists : ∃ u : k_m,
        Function.Injective fun σ : G => evalXY (Z_of u) (iK a₀) (act a₀ σ b₀) := by
      let bad_pair (p : G × G) : Finset k_m :=
        if p.1 = p.2 then ∅
        else Finset.univ.filter fun u : k_m =>
          evalXY (Z_of u) (iK a₀) (act a₀ p.1 b₀) = evalXY (Z_of u) (iK a₀) (act a₀ p.2 b₀)
      have hbad_card : ∀ p : G × G, (bad_pair p).card ≤ q ^ (m - 1) := by
        intro ⟨σ₁, σ₂⟩
        dsimp only [bad_pair]
        split_ifs with h12
        · simp
        · let w : Fin m → K := fun r =>
            evalXY (P (τ ^ r.1)) (iK a₀) (act a₀ σ₁ b₀) -
              evalXY (P (τ ^ r.1)) (iK a₀) (act a₀ σ₂ b₀)
          have hw_ne : w ≠ 0 := by
            intro hw0
            have h0 := congr_fun hw0 ⟨0, hm_pos⟩
            simp only [w, pow_zero, Pi.zero_apply, sub_eq_zero] at h0
            have hca0K : iK (c.eval a₀) ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ iK.injective
              (mem_nonZeroDivisors_of_ne_zero hca₀)
            have hdiv : act a₀ 1 (act a₀ σ₁ b₀) = act a₀ 1 (act a₀ σ₂ b₀) := by
              dsimp only [act]; rw [h0]
            have h1 := hact_one a₀ hDa₀ hca₀ (act a₀ σ₁ b₀) (hact_root a₀ hDa₀ hca₀ b₀ hb₀ σ₁)
            have h2 := hact_one a₀ hDa₀ hca₀ (act a₀ σ₂ b₀) (hact_root a₀ hDa₀ hca₀ b₀ hb₀ σ₂)
            have hdiv' : act a₀ σ₁ b₀ = act a₀ σ₂ b₀ := by
              calc act a₀ σ₁ b₀ = act a₀ 1 (act a₀ σ₁ b₀) := h1.symm
                _ = act a₀ 1 (act a₀ σ₂ b₀) := hdiv
                _ = act a₀ σ₂ b₀ := h2
            exact h12 (hact_inj a₀ hDa₀ hca₀ b₀ hb₀ hdiv')
          have hsub : (Finset.univ.filter fun u : k_m =>
              evalXY (Z_of u) (iK a₀) (act a₀ σ₁ b₀) =
              evalXY (Z_of u) (iK a₀) (act a₀ σ₂ b₀)) ⊆
              (Finset.univ.filter fun u : k_m =>
                ∑ r : Fin m, (algebraMap k_m K u) ^ (q ^ r.1) * w r = 0) := by
            intro u hu
            have heq := (Finset.mem_filter.mp hu).2
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            have hev_Z : ∀ b' : K, evalXY (Z_of u) (iK a₀) b' =
                ∑ r : Fin m, (u.1 : K) ^ (q ^ r.1) * evalXY (P (τ ^ r.1)) (iK a₀) b' := by
              intro b'
              dsimp only [Z_of, evalXY]
              change Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K K) (iK a₀)) b'
                (∑ r : Fin m, Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) * (P (τ ^ r.1)).map iKX) = _
              rw [map_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
                Polynomial.eval₂_map]
              congr 1
              congr 1
              apply RingHom.ext; intro p
              simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, iKX,
                Polynomial.coe_mapRingHom]
              change Polynomial.eval₂ (RingHom.id K) (iK a₀) (p.map iK) = Polynomial.eval₂ iK (iK a₀) p
              rw [Polynomial.eval₂_map]; rfl
            rw [hev_Z, hev_Z] at heq
            have hdiff : ∑ r : Fin m, (u.1 : K) ^ (q ^ r.1) * w r = 0 := by
              simp only [w, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
              exact heq
            exact hdiff
          exact le_trans (Finset.card_le_card hsub) (card_frobenius_kernel_le m hm_pos w hw_ne)
      let bad_all : Finset k_m := Finset.univ.biUnion bad_pair
      have hbad_all_card : bad_all.card < (Finset.univ : Finset k_m).card := by
        calc bad_all.card
            ≤ ∑ p : G × G, (bad_pair p).card := Finset.card_biUnion_le
          _ ≤ ∑ _p : G × G, q ^ (m - 1) := Finset.sum_le_sum fun p _ => hbad_card p
          _ = n ^ 2 * q ^ (m - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcardG, smul_eq_mul, sq]
          _ < q * q ^ (m - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos Fintype.card_pos _)
          _ = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm_pos]
          _ = (Finset.univ : Finset k_m).card := by rw [Finset.card_univ, hkm_card]
      obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_all_card
      refine ⟨u, fun σ₁ σ₂ heq => ?_⟩
      by_contra hne
      apply hu_not
      rw [Finset.mem_biUnion]
      refine ⟨(σ₁, σ₂), Finset.mem_univ _, ?_⟩
      simp [bad_pair, hne, heq]
    obtain ⟨u, hu_inj⟩ := hu_exists
    -- Define `f_τ := (multMatrixR fK n (Z_of u)).charpoly ∈ K[X][Z]`:
    let Z_u : K[X][X] := Z_of u
    let f_τ : K[X][X] := (multMatrixR fK n Z_u).charpoly
    have hfK_mon : fK.Monic := hf_mon.map iKX
    have hfK_deg : fK.natDegree = n := by rw [hf_mon.natDegree_map, hf_deg]
    have hfτ_mon : f_τ.Monic := Matrix.charpoly_monic _
    have hfτ_deg : f_τ.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    -- Specialization formula for `f_τ` at any good `a : k` and root `b : K` of `f(a, Y) = 0`:
    have hfτ_eval : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
        ∀ (b : K), evalXY f (iK a) b = 0 →
        f_τ.map (Polynomial.evalRingHom (iK a)) =
          ∏ σ : G, (Polynomial.X - Polynomial.C (evalXY Z_u (iK a) (act a σ b))) := by
      intro a hDa hca b hb
      dsimp only [f_τ]
      rw [← Matrix.charpoly_map]
      have hM_ev : (multMatrixR fK n Z_u).map (Polynomial.evalRingHom (iK a)) =
          multMatrixR (fK.map (Polynomial.evalRingHom (iK a))) n
            (Z_u.map (Polynomial.evalRingHom (iK a))) :=
        multMatrix_map_eq (Polynomial.evalRingHom (iK a)) hfK_mon
      rw [hM_ev]
      let eG : Fin n ≃ G := (Fintype.equivFinOfCardEq hcardG).symm
      have hprod := hfiber_prod a hDa hca b hb
      have hprod_fin : fK.map (Polynomial.evalRingHom (iK a)) =
          ∏ i : Fin n, (Polynomial.X - Polynomial.C (act a (eG i) b)) := by
        rw [hprod]
        exact (Equiv.prod_comp eG fun g => Polynomial.X - Polynomial.C (act a g b)).symm
      rw [charpoly_multMatrixR_eq_prod (hfK_mon.map _)
        (by rw [hfK_mon.natDegree_map, hfK_deg]) (fun i => act a (eG i) b) hprod_fin]
      rw [Equiv.prod_comp eG fun g =>
        Polynomial.X - Polynomial.C ((Z_u.map (Polynomial.evalRingHom (iK a))).eval (act a g b))]
      refine Finset.prod_congr rfl fun σ _ => ?_
      congr 2
      dsimp only [evalXY]
      rw [Polynomial.eval_map]; rfl
    -- Frobenius action on `evalXY Z_u (iK a) (act a σ b)`:
    have hZ_frob : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
        ∀ (b : K), evalXY f (iK a) b = 0 →
        ∀ (frob_a : G), b ^ q = act a frob_a b →
        ∀ σ : G, (evalXY Z_u (iK a) (act a σ b)) ^ q =
          evalXY Z_u (iK a) (act a (frob_a * σ * τ⁻¹) b) := by
      intro a hDa hca b hb frob_a hfrob_a σ
      have hev_Z : ∀ b' : K, evalXY Z_u (iK a) b' =
          ∑ r : Fin m, (u.1 : K) ^ (q ^ r.1) * evalXY (P (τ ^ r.1)) (iK a) b' := by
        intro b'
        dsimp only [Z_u, Z_of, evalXY]
        change Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K K) (iK a)) b'
          (∑ r : Fin m, Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) * (P (τ ^ r.1)).map iKX) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_map]
        congr 1
        congr 1
        apply RingHom.ext; intro p
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, iKX,
          Polynomial.coe_mapRingHom]
        change Polynomial.eval₂ (RingHom.id K) (iK a) (p.map iK) = Polynomial.eval₂ iK (iK a) p
        rw [Polynomial.eval₂_map]; rfl
      rw [hev_Z, hev_Z, ← hfrobQ_eq, map_sum]
      -- Reindex `r ↦ (r + 1) mod m`:
      let shift : Fin m ≃ Fin m :=
        { toFun := fun r => ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun r => ⟨(r.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun r => by
            ext; dsimp
            by_cases h : r.1 + 1 < m
            · rw [Nat.mod_eq_of_lt h, show r.1 + 1 + m - 1 = r.1 + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
            · have hr : r.1 + 1 = m := by omega
              rw [hr, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          right_inv := fun r => by
            ext; dsimp
            by_cases h : r.1 = 0
            · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                show m - 1 + 1 = m by omega, Nat.mod_self]
            · have hr_lt : r.1 - 1 < m := by omega
              rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hr_lt, show r.1 - 1 + 1 = r.1 by omega,
                Nat.mod_eq_of_lt r.2] }
      rw [← Equiv.sum_comp shift.symm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, hfrobQ_eq, hfrobQ_eq, ← pow_mul, ← pow_succ, hevalXY_frobQ]
      -- First factor: `(u.1 : K) ^ (q ^ ((shift.symm r).1 + 1)) = (u.1 : K) ^ (q ^ r.1)`:
      have hu_pow : (u.1 : K) ^ (q ^ ((shift.symm r).1 + 1)) = (u.1 : K) ^ (q ^ r.1) := by
        by_cases hr0 : r.1 = 0
        · have h1 : (shift.symm r).1 + 1 = m := by
            simp only [shift, Equiv.coe_fn_symm_mk, hr0, zero_add]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, hr0, pow_zero, pow_one, (hkm_mem u.1).mp u.2]
        · have h1 : (shift.symm r).1 + 1 = r.1 := by
            simp only [shift, Equiv.coe_fn_symm_mk]
            rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1]
      -- Second factor: `(act a σ b) ^ q = act a (frob_a * σ) b`:
      have hact_q : (act a σ b) ^ q = act a (frob_a * σ) b := by
        dsimp only [act]
        rw [div_pow, hevalXY_frobQ, show iK (c.eval a) ^ q = iK (c.eval a) from
          (hfrobQ_eq _).symm.trans (hfrobQ_k _), hfrob_a]
        exact (hact_mul a hDa hca b hb frob_a σ).symm
      have hτ_shift : τ ^ (shift.symm r).1 = τ⁻¹ * τ ^ r.1 := by
        by_cases hr0 : r.1 = 0
        · have h1 : (shift.symm r).1 = m - 1 := by
            simp only [shift, Equiv.coe_fn_symm_mk, hr0, zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, hr0, pow_zero, mul_one]
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, Nat.sub_add_cancel hm_pos, hτm]
        · have h1 : (shift.symm r).1 + 1 = r.1 := by
            simp only [shift, Equiv.coe_fn_symm_mk]
            rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
          rw [← h1, pow_succ', inv_mul_cancel_left]
      have hP_eq_val : evalXY (P (τ ^ (shift.symm r).1)) (iK a) ((act a σ b) ^ q) =
          evalXY (P (τ ^ r.1)) (iK a) (act a (frob_a * σ * τ⁻¹) b) := by
        have hcaK : iK (c.eval a) ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ iK.injective
          (mem_nonZeroDivisors_of_ne_zero hca)
        rw [hact_q]
        apply mul_right_cancel₀ (inv_ne_zero hcaK)
        rw [← div_eq_mul_inv, ← div_eq_mul_inv]
        have h1 := hact_mul a hDa hca b hb (frob_a * σ) (τ ^ (shift.symm r).1)
        have h2 := hact_mul a hDa hca b hb (frob_a * σ * τ⁻¹) (τ ^ r.1)
        dsimp only [act] at h1 h2 ⊢
        rw [← h1, ← h2, hτ_shift]
        simp only [mul_assoc]
      rw [hu_pow, hP_eq_val]
    -- `X`-degree bound on every coefficient of `f_τ`:
    have hZ_wt : hasWtLe d Z_u W_G := by
      intro j hj
      have hcsum : ∀ (s : Finset (Fin m)) (g : Fin m → K[X][X]),
          (∑ r ∈ s, g r).coeff j = ∑ r ∈ s, (g r).coeff j := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      dsimp only [Z_u, Z_of]; rw [hcsum]
      have hdeg_le : (∑ r : Fin m, (Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) *
          (P (τ ^ r.1)).map iKX).coeff j).natDegree + j * d ≤ W_G := by
        by_cases hjd : j * d ≤ W_G
        · have hle : (∑ r : Fin m, (Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) *
              (P (τ ^ r.1)).map iKX).coeff j).natDegree ≤ W_G - j * d := by
            refine natDegree_sum_le Finset.univ _ _ fun r _ => ?_
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
            by_cases hpr : (P (τ ^ r.1)).coeff j = 0
            · simp [hpr]
            · have hwt := hP_wt (τ ^ r.1) j hpr
              dsimp only [iKX, Polynomial.coe_mapRingHom]
              have h1 := le_trans
                (natDegree_C_mul_le ((u.1 : K) ^ (q ^ r.1)) (((P (τ ^ r.1)).coeff j).map iK))
                (Polynomial.natDegree_map_le (f := iK))
              omega
          omega
        · exfalso; apply hj
          dsimp only [Z_u, Z_of]; rw [hcsum]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
          have hpr : (P (τ ^ r.1)).coeff j = 0 := by
            by_contra hne
            have := hP_wt (τ ^ r.1) j hne; omega
          simp [hpr]
      exact hdeg_le
    have hM_deg : ∀ i j : Fin n, (multMatrix fK n Z_u i j).natDegree ≤ W_G + (n - 1) * d := by
      have hfK_x : hasXDegLe fK d := fun j => by
        rw [Polynomial.coeff_map]; exact le_trans (Polynomial.natDegree_map_le (f := iK)) (hf_x j)
      exact multMatrix_natDegree_le hfK_mon hfK_deg hfK_x hZ_wt
    have hfτ_x : hasXDegLe f_τ (n * (W_G + (n - 1) * d)) := by
      let B := W_G + (n - 1) * d
      have hterm_deg : ∀ (σ : Equiv.Perm (Fin n)) (k : ℕ),
          ((∏ i : Fin n, (Matrix.charmatrix (multMatrix fK n Z_u) (σ i) i)).coeff k).natDegree ≤
            n * B := by
        intro σ
        have hind : ∀ (s : Finset (Fin n)) (k : ℕ),
            ((∏ i ∈ s, (Matrix.charmatrix (multMatrix fK n Z_u) (σ i) i)).coeff k).natDegree ≤
              s.card * B := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro k; simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
            by_cases hk : k = 0
            · subst hk; simp
            · simp [Polynomial.coeff_one, hk]
          | insert a s ha ih =>
            intro k
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
              Polynomial.coeff_mul, add_mul, one_mul]
            refine natDegree_sum_le _ _ _ fun pq hpq => ?_
            have hentry : ∀ t : ℕ,
                ((Matrix.charmatrix (multMatrix fK n Z_u) (σ a) a).coeff t).natDegree ≤ B := by
              intro t
              simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
                Matrix.diagonal_apply, Polynomial.coeff_sub]
              by_cases h1 : σ a = a
              · rw [if_pos h1]
                change ((Polynomial.X : K[X][X]).coeff t -
                  (Polynomial.C (multMatrix fK n Z_u (σ a) a)).coeff t).natDegree ≤ B
                rw [Polynomial.coeff_C]
                by_cases h2 : t = 0
                · subst h2; simp only [Polynomial.coeff_X_zero, zero_sub, Polynomial.natDegree_neg]
                  exact hM_deg _ _
                · rw [ite_eq_right_iff.mpr (fun h => absurd h h2), sub_zero]
                  by_cases h3 : t = 1
                  · subst h3; simp
                  · rw [Polynomial.coeff_X, ite_eq_right_iff.mpr (fun h => absurd h.symm h3)]; simp
              · rw [if_neg h1]
                change ((0 : K[X][X]).coeff t -
                  (Polynomial.C (multMatrix fK n Z_u (σ a) a)).coeff t).natDegree ≤ B
                rw [Polynomial.coeff_zero, zero_sub, Polynomial.natDegree_neg, Polynomial.coeff_C]
                split_ifs
                · exact hM_deg _ _
                · simp
            have hle := add_le_add (hentry pq.1) (ih pq.2)
            exact le_trans (Polynomial.natDegree_mul_le) (by omega)
        intro k
        simpa [Finset.card_univ, Fintype.card_fin] using hind Finset.univ k
      intro j
      dsimp only [f_τ]
      rw [Matrix.charpoly, Matrix.det_apply]
      have hcsum : ∀ (s : Finset (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n) → K[X][X]),
          (∑ σ ∈ s, g σ).coeff j = ∑ σ ∈ s, (g σ).coeff j := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hcsum]
      refine natDegree_sum_le Finset.univ _ _ fun σ _ => ?_
      rw [Polynomial.coeff_smul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
      · rw [one_smul]; exact hterm_deg σ j
      · rw [Units.neg_smul, one_smul, Polynomial.natDegree_neg]; exact hterm_deg σ j
    -- **DESCENT**: Every coefficient `c_j(X) ∈ K[X]` of `f_τ` is fixed by `frobQ`, so `f_τ = f_τ0.map iKX`!
    have hfτ_frob : ∀ j : ℕ, (f_τ.coeff j).map frobQ = f_τ.coeff j := by
      intro j
      have hagree : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
          ((f_τ.coeff j).map frobQ - f_τ.coeff j).eval (iK a) = 0 := by
        intro a hDa hca
        obtain ⟨b, hb⟩ := hexists_root a
        obtain ⟨frob_a, hfrob_a, _⟩ := hexists_frob_elem a hDa hca b hb
        -- `frobQ` fixes `f_τ(a, Z) = ∏ σ, (Z - C (evalXY Z_u a (act a σ b)))`!
        have hfix_poly : (f_τ.map (Polynomial.evalRingHom (iK a))).map frobQ =
            f_τ.map (Polynomial.evalRingHom (iK a)) := by
          rw [hfτ_eval a hDa hca b hb, Polynomial.map_prod]
          let perm : G ≃ G := (Equiv.mulLeft frob_a).trans (Equiv.mulRight τ⁻¹)
          conv_rhs => rw [← Equiv.prod_comp perm]
          refine Finset.prod_congr rfl fun σ _ => ?_
          simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hfrobQ_eq]
          change Polynomial.X - Polynomial.C ((evalXY Z_u (iK a) (act a σ b)) ^ q) =
            Polynomial.X - Polynomial.C (evalXY Z_u (iK a) (act a (frob_a * σ * τ⁻¹) b))
          rw [hZ_frob a hDa hca b hb frob_a hfrob_a σ]
        have hcoeff := congr_arg (fun p => p.coeff j) hfix_poly
        simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hcoeff
        have hev_map : ((f_τ.coeff j).map frobQ).eval (iK a) =
            frobQ ((f_τ.coeff j).eval (iK a)) := by
          rw [Polynomial.eval_map]
          have h := Polynomial.hom_eval₂ (f_τ.coeff j) (RingHom.id K) frobQ (iK a)
          rw [RingHom.comp_id, hfrobQ_k] at h
          exact h.symm
        rw [Polynomial.eval_sub, hev_map, hcoeff, sub_self]
      by_contra hne
      have hsub_ne : (f_τ.coeff j).map frobQ - f_τ.coeff j ≠ 0 := sub_ne_zero.mpr hne
      have hsub_deg : ((f_τ.coeff j).map frobQ - f_τ.coeff j).natDegree ≤ d_tw := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_map_le (f := frobQ)) (le_trans (hfτ_x j) (by omega))
        · exact le_trans (hfτ_x j) (by omega)
      have hcard_good : q - d_bad ≤ (Finset.univ \ S_bad_base).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        omega
      have hcard_roots : (Finset.univ \ S_bad_base).card ≤
          (((f_τ.coeff j).map frobQ - f_τ.coeff j).roots.toFinset).card := by
        refine Finset.card_le_card_of_injOn iK ?_ (fun _ _ _ _ h => iK.injective h)
        intro a ha
        have ha' : D_bad.eval a ≠ 0 ∧ c.eval a ≠ 0 := by
          have ha0 := Finset.mem_coe.mp ha
          dsimp only [S_bad_base] at ha0
          rw [Finset.mem_sdiff, Finset.mem_filter] at ha0
          push Not at ha0
          exact ha0.2 (Finset.mem_univ a)
        change iK a ∈ ((f_τ.coeff j).map frobQ - f_τ.coeff j).roots.toFinset
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def]
        exact hagree a ha'.1 ha'.2
      have hle : q - d_bad ≤ d_tw :=
        le_trans hcard_good (le_trans hcard_roots (le_trans (Multiset.toFinset_card_le _)
          (le_trans (Polynomial.card_roots' _) hsub_deg)))
      omega
    -- Pull `f_τ` back to `f_τ0 : k[X][X]` (every coefficient `x ∈ K` with `x^q = x` lies in `iK '' Set.univ`!):
    have hfixed_in_k : ∀ x : K, frobQ x = x → ∃ c : k, iK c = x := by
      intro x hx
      -- `X^q - X` has `q` distinct roots `{iK c | c : k}`, so every root is of the form `iK c`!
      let Pq : K[X] := Polynomial.X ^ q - Polynomial.X
      have hPq_eq : Pq = ∏ c : k, (Polynomial.X - Polynomial.C (iK c)) := by
        have hPq_mon : Pq.Monic := by
          dsimp only [Pq]
          exact Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow q)
            (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr Fintype.one_lt_card)
        have hPq_deg : Pq.natDegree = q := by
          dsimp only [Pq]
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow q
          · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact Fintype.one_lt_card
        let Q : K[X] := ∏ c : k, (Polynomial.X - Polynomial.C (iK c))
        have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
        have hQ_deg : Q.natDegree = q := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
          simp [q]
        have hQ_dvd : Q ∣ Pq := by
          refine Finset.prod_dvd_of_coprime ?_ ?_
          · intro c₁ _ c₂ _ hne
            exact Polynomial.pairwise_coprime_X_sub_C iK.injective hne
          · intro c _
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [Pq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
            rw [← map_pow, FiniteField.pow_card]
        obtain ⟨r, hr⟩ := hQ_dvd
        have hr_mon : r.Monic := by
          rw [hr] at hPq_mon
          exact Polynomial.Monic.of_mul_monic_left hQ_mon hPq_mon
        have hr_deg : r.natDegree = 0 := by
          have := congr_arg Polynomial.natDegree hr
          rw [hPq_deg, hQ_mon.natDegree_mul hr_mon, hQ_deg] at this; omega
        change Pq = Q
        rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hr_mon hr_deg, mul_one]
      have hx0 : Pq.eval x = 0 := by
        simp only [Pq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact (hfrobQ_eq x).symm.trans hx
      rw [hPq_eq, Polynomial.eval_prod] at hx0
      obtain ⟨c, _, hc⟩ := Finset.prod_eq_zero_iff.mp hx0
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hc
      exact ⟨c, hc.symm⟩
    have hcoeff_descend : ∀ j : ℕ, ∃ p : k[X], p.map iK = f_τ.coeff j := by
      intro j
      have hfix := hfτ_frob j
      have hcoef : ∀ t : ℕ, ∃ c : k, iK c = (f_τ.coeff j).coeff t := fun t =>
        hfixed_in_k _ (by have := congr_arg (fun p => p.coeff t) hfix; simpa using this)
      choose g hg using hcoef
      refine ⟨∑ t ∈ Finset.range ((f_τ.coeff j).natDegree + 1),
        Polynomial.C (g t) * Polynomial.X ^ t, ?_⟩
      apply Polynomial.ext; intro t
      rw [Polynomial.coeff_map]
      have hcsum : ∀ (s : Finset ℕ) (h : ℕ → k[X]),
          (∑ r ∈ s, h r).coeff t = ∑ r ∈ s, (h r).coeff t := by
        intro s h; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hcsum, map_sum]
      by_cases ht : t < (f_τ.coeff j).natDegree + 1
      · rw [Finset.sum_eq_single t]
        · simp [hg t]
        · intro r _ hr; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hr]
        · intro habs; exact absurd (Finset.mem_range.mpr ht) habs
      · rw [Finset.sum_eq_zero (fun r hr => by
          have hrt : r ≠ t := by have := Finset.mem_range.mp hr; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hrt])]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    choose c_desc hc_desc using hcoeff_descend
    let f_τ0 : k[X][X] := ∑ j ∈ Finset.range (n + 1), Polynomial.C (c_desc j) * Polynomial.X ^ j
    have hfτ0_map : f_τ0.map iKX = f_τ := by
      apply Polynomial.ext; intro j
      rw [Polynomial.coeff_map]
      have hcsum : ∀ (s : Finset ℕ) (h : ℕ → k[X][X]),
          (∑ r ∈ s, h r).coeff j = ∑ r ∈ s, (h r).coeff j := by
        intro s h; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      dsimp only [f_τ0]; rw [hcsum, map_sum]
      by_cases hj : j < n + 1
      · rw [Finset.sum_eq_single j]
        · simp [iKX, hc_desc j]
        · intro r _ hr; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hr]
        · intro habs; exact absurd (Finset.mem_range.mpr hj) habs
      · rw [Finset.sum_eq_zero (fun r hr => by
          have hrj : r ≠ j := by have := Finset.mem_range.mp hr; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hrj])]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hiKX_inj : Function.Injective iKX := Polynomial.map_injective iK iK.injective
    have hfτ0_deg : f_τ0.natDegree = n := by
      have h1 : (f_τ0.map iKX).natDegree = f_τ0.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hiKX_inj _
      rw [← h1, hfτ0_map, hfτ_deg]
    have hfτ0_mon : f_τ0.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hfτ0_deg]
      apply hiKX_inj
      rw [map_one, ← Polynomial.coeff_map, hfτ0_map, ← hfτ_deg]
      exact hfτ_mon.leadingCoeff
    have hfτ0_x : hasXDegLe f_τ0 d_tw := by
      intro j
      have h1 : ((f_τ0.coeff j).map iK).natDegree = (f_τ0.coeff j).natDegree :=
        Polynomial.natDegree_map_eq_of_injective iK.injective _
      rw [← h1]
      change (iKX (f_τ0.coeff j)).natDegree ≤ d_tw
      rw [← Polynomial.coeff_map, hfτ0_map]
      exact le_trans (hfτ_x j) (by omega)
    -- **GEOMETRIC IRREDUCIBILITY** of `f_τ = f_τ0.map iKX`:
    have hfτ_irred : Irreducible (f_τ0.map iKX) := by
      rw [hfτ0_map]
      let eG : Fin n ≃ G := (Fintype.equivFinOfCardEq hcardG).symm
      refine irreducible_charpoly_of_separable_eval fK Z_u n hn hfK_mon hfK_deg hf_irred
        (iK a₀) (fun i => evalXY Z_u (iK a₀) (act a₀ (eG i) b₀))
        (hu_inj.comp eG.injective) ?_
      rw [hfτ_eval a₀ hDa₀ hca₀ b₀ hb₀]
      exact (Equiv.prod_comp eG fun g => Polynomial.X - Polynomial.C (evalXY Z_u (iK a₀) (act a₀ g b₀))).symm
    -- **DISCRIMINANT** `D_τ := (multMatrixR f_τ0 n (derivative f_τ0)).det ∈ k[X]`:
    let D_τ : k[X] := (multMatrixR f_τ0 n (Polynomial.derivative f_τ0)).det
    have hDτ_eval_ne : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
        ∀ (b : K), evalXY f (iK a) b = 0 →
        (D_τ.eval a ≠ 0 ↔ Function.Injective fun σ : G => evalXY Z_u (iK a) (act a σ b)) := by
      intro a hDa hca b hb
      let eG : Fin n ≃ G := (Fintype.equivFinOfCardEq hcardG).symm
      let zs : Fin n → K := fun i => evalXY Z_u (iK a) (act a (eG i) b)
      have hD_val : iK (D_τ.eval a) =
          ∏ i : Fin n, ((∏ j : Fin n, (Polynomial.X - Polynomial.C (zs j))).derivative.eval (zs i)) := by
        have h1 : iK (D_τ.eval a) =
            (multMatrixR (f_τ.map (Polynomial.evalRingHom (iK a))) n
              ((Polynomial.derivative f_τ).map (Polynomial.evalRingHom (iK a)))).det := by
          dsimp only [D_τ]
          have hev_iK : iK (D_τ.eval a) = (D_τ.map iK).eval (iK a) := by
            rw [Polynomial.eval_map]
            have h := Polynomial.hom_eval₂ D_τ (RingHom.id k) iK a
            rw [RingHom.comp_id] at h
            exact h
          rw [hev_iK]
          change (Polynomial.evalRingHom (iK a)) (iKX (multMatrixR f_τ0 n (Polynomial.derivative f_τ0)).det) = _
          rw [RingHom.map_det iKX, RingHom.map_det (Polynomial.evalRingHom (iK a))]
          congr 1
          have h1' : iKX.mapMatrix (multMatrixR f_τ0 n (Polynomial.derivative f_τ0)) =
              multMatrixR (f_τ0.map iKX) n ((Polynomial.derivative f_τ0).map iKX) :=
            multMatrix_map_eq iKX hfτ0_mon
          rw [h1']
          have h2' : (Polynomial.evalRingHom (iK a)).mapMatrix
                (multMatrixR (f_τ0.map iKX) n ((Polynomial.derivative f_τ0).map iKX)) =
              multMatrixR ((f_τ0.map iKX).map (Polynomial.evalRingHom (iK a))) n
                (((Polynomial.derivative f_τ0).map iKX).map (Polynomial.evalRingHom (iK a))) :=
            multMatrix_map_eq (Polynomial.evalRingHom (iK a)) (hfτ0_mon.map iKX)
          rw [h2', hfτ0_map]
          have h3' : (Polynomial.derivative f_τ0).map iKX = Polynomial.derivative f_τ := by
            rw [← hfτ0_map, Polynomial.derivative_map]
          rw [h3']
        rw [h1]
        have hderiv_map : (Polynomial.derivative f_τ).map (Polynomial.evalRingHom (iK a)) =
            (f_τ.map (Polynomial.evalRingHom (iK a))).derivative :=
          (Polynomial.derivative_map f_τ (Polynomial.evalRingHom (iK a))).symm
        rw [hderiv_map]
        have hprod : f_τ.map (Polynomial.evalRingHom (iK a)) =
            ∏ j : Fin n, (Polynomial.X - Polynomial.C (zs j)) := by
          rw [hfτ_eval a hDa hca b hb]
          exact (Equiv.prod_comp eG fun g => Polynomial.X - Polynomial.C (evalXY Z_u (iK a) (act a g b))).symm
        rw [hprod]
        exact det_multMatrixR_prod_X_sub_C n zs _
      have hderiv_eval : ∀ i : Fin n,
          (∏ j : Fin n, (Polynomial.X - Polynomial.C (zs j))).derivative.eval (zs i) =
          ∏ j ∈ Finset.univ.erase i, (zs i - zs j) := fun i =>
        eval_derivative_prod_X_sub_C Finset.univ zs i (Finset.mem_univ i)
      have hprod_ne : (iK (D_τ.eval a) ≠ 0) ↔ Function.Injective zs := by
        rw [hD_val]
        simp_rw [hderiv_eval, Finset.prod_ne_zero_iff, Finset.mem_erase, Finset.mem_univ,
          true_implies, and_true, sub_ne_zero]
        constructor
        · intro h i j hij
          by_contra hne; exact h i j (Ne.symm hne) hij
        · intro hinj i j hji heq; exact hji (hinj heq).symm
      have hiff_iK : D_τ.eval a ≠ 0 ↔ iK (D_τ.eval a) ≠ 0 :=
        ⟨fun h => map_ne_zero_of_mem_nonZeroDivisors _ iK.injective (mem_nonZeroDivisors_of_ne_zero h),
         fun h h0 => h (by rw [h0, map_zero])⟩
      rw [hiff_iK, hprod_ne]
      exact ⟨fun hinj σ₁ σ₂ h => by
        have := hinj (show zs (eG.symm σ₁) = zs (eG.symm σ₂) by
          dsimp only [zs]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h)
        exact eG.symm.injective this, fun hinj => hinj.comp eG.injective⟩
    have hDτ_ne : D_τ ≠ 0 := by
      have hne := (hDτ_eval_ne a₀ hDa₀ hca₀ b₀ hb₀).mpr hu_inj
      intro h0; exact hne (by rw [h0, Polynomial.eval_zero])
    have hDτ_deg : D_τ.natDegree ≤ 2 * n ^ 2 * d_tw := by
      have hd_wt : hasWtLe d_tw (Polynomial.derivative f_τ0) (n * d_tw) := by
        intro j hj
        rw [Polynomial.coeff_derivative] at hj ⊢
        by_cases hj_le : j + 1 ≤ n
        · have h1 : (f_τ0.coeff (j + 1)).natDegree ≤ d_tw := hfτ0_x (j + 1)
          have h2 : (((j + 1 : ℕ) : k[X])).natDegree = 0 := by
            rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
          have hmul : (f_τ0.coeff (j + 1) * ((j : k[X]) + 1)).natDegree ≤ d_tw := by
            have hcast : ((j : k[X]) + 1) = ((j + 1 : ℕ) : k[X]) := by push_cast; rfl
            rw [hcast]
            refine le_trans Polynomial.natDegree_mul_le ?_; omega
          have hjd : (j + 1) * d_tw ≤ n * d_tw := Nat.mul_le_mul_right d_tw hj_le
          rw [add_mul, one_mul] at hjd
          calc (f_τ0.coeff (j + 1) * ((j : k[X]) + 1)).natDegree + j * d_tw
              ≤ d_tw + j * d_tw := Nat.add_le_add_right hmul (j * d_tw)
            _ = j * d_tw + d_tw := add_comm _ _
            _ ≤ n * d_tw := hjd
        · exfalso; apply hj
          have h0 : f_τ0.coeff (j + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h0]
      have hM_d := multMatrix_natDegree_le hfτ0_mon hfτ0_deg hfτ0_x hd_wt
      have hdet := matrix_det_natDegree_le (multMatrix f_τ0 n (Polynomial.derivative f_τ0))
        (n * d_tw + (n - 1) * d_tw) hM_d
      have hle : n * (n * d_tw + (n - 1) * d_tw) ≤ 2 * n ^ 2 * d_tw := by
        have h1 : n * d_tw + (n - 1) * d_tw ≤ 2 * n * d_tw := by
          have : (n - 1) * d_tw ≤ n * d_tw := Nat.mul_le_mul_right d_tw (Nat.sub_le n 1)
          calc n * d_tw + (n - 1) * d_tw
              ≤ n * d_tw + n * d_tw := Nat.add_le_add_left this _
            _ = 2 * n * d_tw := by ring
        calc n * (n * d_tw + (n - 1) * d_tw)
            ≤ n * (2 * n * d_tw) := Nat.mul_le_mul_left n h1
          _ = 2 * n ^ 2 * d_tw := by ring
      exact le_trans hdet hle
    have hfτ0_sep : ¬ f_τ0 ∣ Polynomial.derivative f_τ0 := by
      intro hdvd
      have hM0 : multMatrixR f_τ0 n (Polynomial.derivative f_τ0) = 0 := by
        apply Matrix.ext; intro i j
        simp only [multMatrixR, Matrix.of_apply, Matrix.zero_apply]
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hfτ0_mon).mpr (dvd_mul_of_dvd_left hdvd _),
          Polynomial.coeff_zero]
      have hdet0 : D_τ = 0 := by
        dsimp only [D_τ]; rw [hM0]
        haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        exact Matrix.det_zero
      exact hDτ_ne hdet0
    -- **POINT-COUNTING BIJECTION** at any good `a : k` with `D_τ.eval a ≠ 0`:
    refine ⟨f_τ0, D_τ, hfτ0_mon, hfτ0_deg, hfτ0_x, hfτ_irred, hfτ0_sep, hDτ_ne, hDτ_deg, ?_⟩
    intro a hDa hca hDτa b hb
    have hinj_a := (hDτ_eval_ne a hDa hca b hb).mp hDτa
    obtain ⟨frob_a, hfrob_a, _⟩ := hexists_frob_elem a hDa hca b hb
    -- Map `σ ↦ evalXY Z_u (iK a) (act a σ b)` bijects `{σ : G | (act a σ b)^q = act a τ (act a σ b)}`
    -- onto `{z : k | evalXY f_τ0 a z = 0 ∧ evalXY (derivative f_τ0) a z ≠ 0}`!
    have hcard_eq : (Finset.univ.filter fun z : k =>
          evalXY f_τ0 a z = 0 ∧ evalXY (Polynomial.derivative f_τ0) a z ≠ 0).card =
        (Finset.univ.filter fun σ : G => (act a σ b) ^ q = act a τ (act a σ b)).card := by
      -- Map both sets into `K` via `iK` and `σ ↦ evalXY Z_u (iK a) (act a σ b)`!
      let S_z := Finset.univ.filter fun z : k =>
        evalXY f_τ0 a z = 0 ∧ evalXY (Polynomial.derivative f_τ0) a z ≠ 0
      let S_σ := Finset.univ.filter fun σ : G => (act a σ b) ^ q = act a τ (act a σ b)
      have himg : S_z.image iK = S_σ.image (fun σ => evalXY Z_u (iK a) (act a σ b)) := by
        have hiK_evalXY : ∀ (h : k[X][X]) (z : k),
            iK (evalXY h a z) = ((h.map iKX).map (Polynomial.evalRingHom (iK a))).eval (iK z) := by
          intro h z
          rw [← hevalXY_map]
          dsimp only [evalXY]
          rw [Polynomial.hom_eval₂]
          congr 1
          apply RingHom.ext; intro p
          simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
          rfl
        have hact_q_fn : ∀ σ : G, (act a σ b) ^ q = act a (frob_a * σ) b := by
          intro σ; dsimp only [act]
          rw [div_pow, hevalXY_frobQ, show iK (c.eval a) ^ q = iK (c.eval a) from
            (hfrobQ_eq _).symm.trans (hfrobQ_k _), hfrob_a]
          exact (hact_mul a hDa hca b hb frob_a σ).symm
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S_z, S_σ]
        constructor
        · rintro ⟨z, ⟨hz0, _⟩, rfl⟩
          have hroot : (f_τ.map (Polynomial.evalRingHom (iK a))).eval (iK z) = 0 := by
            rw [← hfτ0_map, ← hiK_evalXY f_τ0 z, hz0, map_zero]
          rw [hfτ_eval a hDa hca b hb, Polynomial.eval_prod] at hroot
          obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp hroot
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hσ
          refine ⟨σ, ?_, hσ.symm⟩
          have hfix : (evalXY Z_u (iK a) (act a σ b)) ^ q = evalXY Z_u (iK a) (act a σ b) := by
            rw [← hσ, ← map_pow, FiniteField.pow_card]
          rw [hZ_frob a hDa hca b hb frob_a hfrob_a σ] at hfix
          have hgrp : frob_a * σ * τ⁻¹ = σ := hinj_a hfix
          have hgrp' : frob_a * σ = σ * τ := eq_mul_of_mul_inv_eq hgrp
          rw [hact_q_fn σ, hgrp']
          exact hact_mul a hDa hca b hb σ τ
        · rintro ⟨σ, hσ, rfl⟩
          rw [hact_q_fn σ] at hσ
          have hσ' : act a (frob_a * σ) b = act a (σ * τ) b :=
            hσ.trans (hact_mul a hDa hca b hb σ τ).symm
          have hgrp : frob_a * σ = σ * τ := hact_inj a hDa hca b hb hσ'
          have hgrp' : frob_a * σ * τ⁻¹ = σ := by rw [hgrp, mul_inv_cancel_right]
          have hfix : frobQ (evalXY Z_u (iK a) (act a σ b)) = evalXY Z_u (iK a) (act a σ b) := by
            rw [hfrobQ_eq, hZ_frob a hDa hca b hb frob_a hfrob_a σ, hgrp']
          obtain ⟨z, hz⟩ := hfixed_in_k _ hfix
          refine ⟨z, ⟨?_, ?_⟩, hz⟩
          · apply iK.injective
            rw [map_zero, hiK_evalXY f_τ0 z, hfτ0_map, hz, hfτ_eval a hDa hca b hb,
              Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
          · intro hd0
            have h1 : (f_τ.map (Polynomial.evalRingHom (iK a))).derivative.eval (iK z) = 0 := by
              rw [← hfτ0_map]
              have hd1 : ((f_τ0.map iKX).map (Polynomial.evalRingHom (iK a))).derivative =
                  ((Polynomial.derivative f_τ0).map iKX).map (Polynomial.evalRingHom (iK a)) := by
                rw [Polynomial.derivative_map, Polynomial.derivative_map]
              rw [hd1, ← hiK_evalXY (Polynomial.derivative f_τ0) z, hd0, map_zero]
            rw [hz, hfτ_eval a hDa hca b hb,
              eval_derivative_prod_X_sub_C Finset.univ (fun g => evalXY Z_u (iK a) (act a g b)) σ
                (Finset.mem_univ σ)] at h1
            obtain ⟨σ', hσ'_mem, hσ'_eq⟩ := Finset.prod_eq_zero_iff.mp h1
            have hne : σ' ≠ σ := (Finset.mem_erase.mp hσ'_mem).1
            exact hne (hinj_a (sub_eq_zero.mp hσ'_eq).symm)
      rw [← Finset.card_image_of_injective S_z iK.injective,
        ← Finset.card_image_of_injective S_σ hinj_a, himg]
    exact hcard_eq
  -- Choose `(f_τ0, D_τ)` for EVERY `τ : G`!
  choose f_tw D_tw hf_tw_mon hf_tw_deg hf_tw_x hf_tw_irred hf_tw_sep hD_tw_ne hD_tw_deg htw_count using
    htwist_exists
  -- Let `B` be the union of `S_bad_base` and all `{a : k | D_tw τ a = 0}`:
  let B : Finset k := S_bad_base ∪ Finset.univ.biUnion fun τ : G =>
    Finset.univ.filter fun a : k => (D_tw τ).eval a = 0
  have hB_card : B.card ≤ d_bad + 2 * n ^ 3 * d_tw := by
    calc B.card
        ≤ S_bad_base.card + (Finset.univ.biUnion fun τ : G =>
            Finset.univ.filter fun a : k => (D_tw τ).eval a = 0).card := Finset.card_union_le _ _
      _ ≤ d_bad + ∑ τ : G, (Finset.univ.filter fun a : k => (D_tw τ).eval a = 0).card :=
          add_le_add hS_bad_base_card Finset.card_biUnion_le
      _ ≤ d_bad + ∑ τ : G, 2 * n ^ 2 * d_tw := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun τ _ => ?_) _
          have hsub : (Finset.univ.filter fun a : k => (D_tw τ).eval a = 0) ⊆
              (D_tw τ).roots.toFinset := by
            intro a ha
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hD_tw_ne τ)).mpr
              (Finset.mem_filter.mp ha).2)
          exact le_trans (Finset.card_le_card hsub)
            (le_trans (Multiset.toFinset_card_le _)
              (le_trans (Polynomial.card_roots' _) (hD_tw_deg τ)))
      _ = d_bad + 2 * n ^ 3 * d_tw := by
          rw [Finset.sum_const, Finset.card_univ, hcardG, smul_eq_mul]
          ring
  -- Define `N_τ(a)` and total `N_τ`:
  let N_a (τ : G) (a : k) : ℕ :=
    (Finset.univ.filter fun z : k =>
      evalXY (f_tw τ) a z = 0 ∧ evalXY (Polynomial.derivative (f_tw τ)) a z ≠ 0).card
  let N_tot (τ : G) : ℕ :=
    (Finset.univ.filter fun p : k × k =>
      evalXY (f_tw τ) p.1 p.2 = 0 ∧ evalXY (Polynomial.derivative (f_tw τ)) p.1 p.2 ≠ 0).card
  have hN_tot_eq : ∀ τ : G, N_tot τ = ∑ a : k, N_a τ a := by
    intro τ
    dsimp only [N_tot, N_a]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp_all
    · intro p₁ _ p₂ _ h; ext <;> [exact congr_arg Sigma.fst h; exact eq_of_heq (Sigma.ext_iff.mp h).2]
    · intro ⟨a, z⟩ h; exact ⟨(a, z), by simp_all, rfl⟩
  -- At EVERY `a ∈ k \ B`, `∑ τ : G, N_a τ a = n`!
  have hsum_good : ∀ a ∈ Finset.univ \ B, ∑ τ : G, N_a τ a = n := by
    intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, B, Finset.mem_union, not_or,
      S_bad_base, Finset.mem_filter, Finset.mem_biUnion, not_exists] at ha
    have hDa : D_bad.eval a ≠ 0 := ha.1.1
    have hca : c.eval a ≠ 0 := ha.1.2
    have hDτa : ∀ τ : G, (D_tw τ).eval a ≠ 0 := fun τ => ha.2 τ
    obtain ⟨b, hb⟩ := hexists_root a
    have h1 : ∑ τ : G, N_a τ a =
        ∑ τ : G, (Finset.univ.filter fun σ : G => (act a σ b) ^ q = act a τ (act a σ b)).card :=
      Finset.sum_congr rfl fun τ _ => htw_count τ a hDa hca (hDτa τ) b hb
    rw [h1]
    -- Double count `(τ, σ)` with `(act a σ b)^q = act a τ (act a σ b)`: for each `σ`, there is a UNIQUE `τ`!
    have h2 : ∑ τ : G, (Finset.univ.filter fun σ : G => (act a σ b) ^ q = act a τ (act a σ b)).card =
        ∑ σ : G, (Finset.univ.filter fun τ : G => (act a σ b) ^ q = act a τ (act a σ b)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [h2]
    have h3 : ∀ σ : G,
        (Finset.univ.filter fun τ : G => (act a σ b) ^ q = act a τ (act a σ b)).card = 1 := by
      intro σ
      obtain ⟨τ, hτ, hτ_uniq⟩ := hexists_frob_elem a hDa hca (act a σ b)
        (hact_root a hDa hca b hb σ)
      rw [Finset.card_eq_one]
      exact ⟨τ, Finset.ext fun τ' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hτ_uniq τ' h, fun h => h ▸ hτ⟩⟩
    simp_rw [h3, Finset.sum_const, Finset.card_univ, hcardG, smul_eq_mul, mul_one]
  -- **CONTRADICTION ARGUMENT**: There exists `a ∈ k \ B` with `N_a τ₀ a ≥ 1`!
  have hexists_good_a : ∃ a ∈ Finset.univ \ B, 1 ≤ N_a τ₀ a := by
    by_contra hnone
    push_neg at hnone
    have hzero : ∀ a ∈ Finset.univ \ B, N_a τ₀ a = 0 := fun a ha => Nat.lt_one_iff.mp (hnone a ha)
    have hsum_erase : ∀ a ∈ Finset.univ \ B, ∑ τ ∈ Finset.univ.erase τ₀, N_a τ a = n := by
      intro a ha
      have := hsum_good a ha
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀), hzero a ha, zero_add] at this
      exact this
    -- Sum over `a ∈ Finset.univ \ B`:
    have hlb : n * (q - B.card) ≤ ∑ τ ∈ Finset.univ.erase τ₀, N_tot τ := by
      have h1 : n * (Finset.univ \ B).card = ∑ a ∈ Finset.univ \ B, ∑ τ ∈ Finset.univ.erase τ₀, N_a τ a := by
        rw [Finset.sum_congr rfl hsum_erase, Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : (Finset.univ \ B).card = q - B.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      rw [← h2, h1, Finset.sum_comm]
      refine Finset.sum_le_sum fun τ _ => ?_
      rw [hN_tot_eq τ]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    -- Apply `stepanov_curve_upper_bound` to each `τ ∈ Finset.univ.erase τ₀`:
    have hub : ∀ τ : G, 2 * n * N_tot τ ≤ (2 * n + 1) * q := fun τ =>
      stepanov_curve_upper_bound (f_tw τ) n d_tw hn (by omega)
        (hf_tw_mon τ) (hf_tw_deg τ) (hf_tw_x τ) (hf_tw_irred τ) (hf_tw_sep τ) hq_step
    have hmul := Nat.mul_le_mul_left (2 * n) hlb
    rw [Finset.mul_sum] at hmul
    have hchain : 2 * n * (n * (q - B.card)) ≤ (n - 1) * ((2 * n + 1) * q) := by
      calc 2 * n * (n * (q - B.card))
          ≤ ∑ τ ∈ Finset.univ.erase τ₀, 2 * n * N_tot τ := hmul
        _ ≤ ∑ _τ ∈ Finset.univ.erase τ₀, (2 * n + 1) * q :=
            Finset.sum_le_sum fun τ _ => hub τ
        _ = (n - 1) * ((2 * n + 1) * q) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hcardG, smul_eq_mul]
    -- Now deduce `q ≤ 2 * n * B.card ≤ 2 * n * (d_bad + 2 * n^3 * d_tw)`, contradicting `hq_count`!
    have hB_lt_q : B.card ≤ q := by
      have : d_bad + 2 * n ^ 3 * d_tw ≤ 2 * n * (d_bad + 2 * n ^ 3 * d_tw) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hstep1 : 2 * n ^ 2 * q - 2 * n ^ 2 * B.card = 2 * n * (n * (q - B.card)) := by
      rw [Nat.mul_sub, Nat.mul_sub]; ring_nf
    have hstep2 : (n - 1) * ((2 * n + 1) * q) + (n + 1) * q = 2 * n ^ 2 * q := by
      zify [hn]
      ring
    have hstep3 : (n + 1) * q ≤ 2 * n ^ 2 * B.card := by
      omega
    have hstep4 : n * q ≤ 2 * n ^ 2 * (d_bad + 2 * n ^ 3 * d_tw) := by
      calc n * q
          ≤ (n + 1) * q := Nat.mul_le_mul_right q (Nat.le_succ n)
        _ ≤ 2 * n ^ 2 * B.card := hstep3
        _ ≤ 2 * n ^ 2 * (d_bad + 2 * n ^ 3 * d_tw) := Nat.mul_le_mul_left _ hB_card
    have hstep5 : q ≤ 2 * n * (d_bad + 2 * n ^ 3 * d_tw) := by
      have : n * q ≤ n * (2 * n * (d_bad + 2 * n ^ 3 * d_tw)) := by
        simpa [show n * (2 * n * (d_bad + 2 * n ^ 3 * d_tw)) = 2 * n ^ 2 * (d_bad + 2 * n ^ 3 * d_tw) by ring] using hstep4
      exact Nat.le_of_mul_le_mul_left this (by omega)
    omega
  -- Extract the witness `(a, b')`!
  obtain ⟨a, ha, hpos⟩ := hexists_good_a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, B, Finset.mem_union, not_or,
    S_bad_base, Finset.mem_filter, Finset.mem_biUnion, not_exists] at ha
  have hDa : D_bad.eval a ≠ 0 := ha.1.1
  have hca : c.eval a ≠ 0 := ha.1.2
  have hDτa : (D_tw τ₀).eval a ≠ 0 := ha.2 τ₀
  obtain ⟨b, hb⟩ := hexists_root a
  have hcard_pos : 0 < (Finset.univ.filter fun σ : G =>
      (act a σ b) ^ q = act a τ₀ (act a σ b)).card := by
    rw [← htw_count τ₀ a hDa hca hDτa b hb]
    exact hpos
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcard_pos
  have hσ_eq := (Finset.mem_filter.mp hσ).2
  exact ⟨a, act a σ b, hDa, hca, hact_root a hDa hca b hb σ, hσ_eq⟩

end

end FODecide.FinFields
