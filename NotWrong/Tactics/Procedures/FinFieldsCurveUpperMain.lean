/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsCurveUpper
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Stepanov's Elementary Upper Bound — Main Proof

Completes the proof of `stepanov_curve_upper_bound`:
For a finite field `k` of cardinality `q > stepanovThreshold n d` and a geometrically irreducible,
`Y`-monic, `Y`-separable polynomial `f(X, Y) ∈ k[X][Y]` of `Y`-degree `n ≥ 1` and `X`-degree `≤ d`:
`2 * n * #{(a, b) ∈ k × k | f(a, b) = 0 ∧ f_Y(a, b) ≠ 0} ≤ (2 * n + 1) * q`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial PowerSeries Matrix

noncomputable section

/-! ### Section 1: Adjugate identity & nonvanishing of `det (multMatrix f n h)` -/

section DetMultMatrix

variable {K : Type*} [Field K]

/-- Fundamental adjugate identity for `multMatrix`:
there exists `q_h ∈ K[X][Y]` such that `(h * q_h) %ₘ f = Polynomial.C (multMatrix f n h).det %ₘ f`
(in fact `f ∣ h * q_h - Polynomial.C (multMatrix f n h).det`). -/
lemma dvd_mul_sub_det_multMatrix {f h : K[X][X]} {n : ℕ} (hn : 1 ≤ n)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) :
    ∃ q_h : K[X][X], f ∣ h * q_h - Polynomial.C (multMatrix f n h).det := by
  let M := multMatrix f n h
  let adj := M.adjugate
  let q_h : K[X][X] := ∑ j : Fin n, Polynomial.C (adj j ⟨0, hn⟩) * Polynomial.X ^ (j : ℕ)
  refine ⟨q_h, ?_⟩
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hf_mon]
  have hmod_sum : ∀ (s : Finset (Fin n)) (g : Fin n → K[X][X]),
      (∑ r ∈ s, g r) %ₘ f = ∑ r ∈ s, (g r %ₘ f) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.zero_modByMonic]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
  have hcoeff_sum : ∀ (s : Finset (Fin n)) (g : Fin n → K[X][X]) (m : ℕ),
      (∑ r ∈ s, g r).coeff m = ∑ r ∈ s, (g r).coeff m := by
    intro s g m
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  -- Show `(h * q_h) %ₘ f = Polynomial.C M.det`
  have hhq : (h * q_h) %ₘ f = Polynomial.C M.det := by
    have hmul_sum : h * q_h =
        ∑ j : Fin n, Polynomial.C (adj j ⟨0, hn⟩) * (h * Polynomial.X ^ (j : ℕ)) := by
      dsimp only [q_h]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul_sum, hmod_sum]
    have hterm : ∀ j : Fin n,
        (Polynomial.C (adj j ⟨0, hn⟩) * (h * Polynomial.X ^ (j : ℕ))) %ₘ f =
          ∑ i : Fin n, Polynomial.C (M i j * adj j ⟨0, hn⟩) * Polynomial.X ^ (i : ℕ) := by
      intro j
      have hdiv := (Polynomial.modByMonic_add_div (h * Polynomial.X ^ (j : ℕ)) f).symm
      have hmul0 : (Polynomial.C (adj j ⟨0, hn⟩) *
          (f * ((h * Polynomial.X ^ (j : ℕ)) /ₘ f))) %ₘ f = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mpr
          ⟨Polynomial.C (adj j ⟨0, hn⟩) * ((h * Polynomial.X ^ (j : ℕ)) /ₘ f), by ring⟩
      have hrem_deg : ((h * Polynomial.X ^ (j : ℕ)) %ₘ f).degree < (n : WithBot ℕ) := by
        have hlt := Polynomial.degree_modByMonic_lt (h * Polynomial.X ^ (j : ℕ)) hf_mon
        rwa [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg] at hlt
      have hrem_eq : (h * Polynomial.X ^ (j : ℕ)) %ₘ f =
          ∑ i : Fin n, Polynomial.C (M i j) * Polynomial.X ^ (i : ℕ) := by
        apply Polynomial.ext; intro m
        rw [hcoeff_sum]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hm : m < n
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp [M, multMatrix]
          · intro r _ hr; rw [if_neg]; intro heq; exact hr (Fin.ext heq.symm)
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · rw [Finset.sum_eq_zero (fun r _ => if_neg (by omega))]
          exact (Polynomial.degree_lt_iff_coeff_zero _ n).mp hrem_deg m (by omega)
      conv_lhs => rw [hdiv, mul_add, Polynomial.add_modByMonic, hmul0, add_zero]
      have hdeg_self : (Polynomial.C (adj j ⟨0, hn⟩) * ((h * Polynomial.X ^ (j : ℕ)) %ₘ f)).degree <
          f.degree := by
        refine lt_of_le_of_lt (le_trans (Polynomial.degree_mul_le _ _) ?_)
          (Polynomial.degree_modByMonic_lt (h * Polynomial.X ^ (j : ℕ)) hf_mon)
        calc Polynomial.degree (Polynomial.C (adj j ⟨0, hn⟩)) +
                Polynomial.degree ((h * Polynomial.X ^ (j : ℕ)) %ₘ f)
            ≤ 0 + Polynomial.degree ((h * Polynomial.X ^ (j : ℕ)) %ₘ f) :=
              add_le_add_left Polynomial.degree_C_le _
          _ = Polynomial.degree ((h * Polynomial.X ^ (j : ℕ)) %ₘ f) := zero_add _
      rw [(Polynomial.modByMonic_eq_self_iff hf_mon).mpr hdeg_self, hrem_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← mul_assoc, ← map_mul, mul_comm (adj j ⟨0, hn⟩) (M i j)]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Polynomial.ext; intro m
    rw [hcoeff_sum]
    simp only [hcoeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m < n
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp only [↓reduceIte]
        have hMA : ∑ j : Fin n, M ⟨m, hm⟩ j * adj j ⟨0, hn⟩ = (M * adj) ⟨m, hm⟩ ⟨0, hn⟩ := rfl
        rw [hMA, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · have hne : (⟨m, hm⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h => hm0 (congr_arg Fin.val h)
          rw [if_neg hne, mul_zero, Polynomial.coeff_C_ne_zero hm0]
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => if_neg fun h => hi (Fin.ext h.symm)
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero fun j _ => if_neg (by omega))]
      rw [Polynomial.coeff_C_ne_zero (by omega)]
  have hC_mod : Polynomial.C M.det %ₘ f = Polynomial.C M.det := by
    apply (Polynomial.modByMonic_eq_self_iff hf_mon).mpr
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]
    exact WithBot.coe_lt_coe.mpr hn
  rw [Polynomial.sub_modByMonic, hhq, hC_mod, sub_self]

/-- If `f ∈ K[X][Y]` is irreducible and monic of degree `n ≥ 1`, and `¬ f ∣ h`,
then `(multMatrix f n h).det ≠ 0` in `K[X]`! -/
lemma det_multMatrix_ne_zero_of_not_dvd {f h : K[X][X]} {n : ℕ} (hn : 1 ≤ n)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n)
    (hf_irred : Irreducible f) (hndvd : ¬ f ∣ h) :
    (multMatrix f n h).det ≠ 0 := by
  intro hdet0
  -- Work over `RatFunc K = Frac(K[X])`: if `det M = 0`, there is a nonzero vector `v : Fin n → RatFunc K`
  -- with `M *ᵥ v = 0`; clearing denominators gives a nonzero `w : Fin n → K[X]` with `M *ᵥ w = 0`,
  -- which means `P = ∑ j, C (w j) * Y^j` has `deg_Y P < n`, `P ≠ 0`, and `f ∣ h * P`!
  -- Since `f` is irreducible and `¬ f ∣ h`, `f ∣ P`, contradicting `deg_Y P < n`!
  let F := FractionRing K[X]
  let iF : K[X] →+* F := algebraMap K[X] F
  let MF : Matrix (Fin n) (Fin n) F := (multMatrix f n h).map iF
  have hdetF : MF.det = 0 := by
    change (iF.mapMatrix (multMatrix f n h)).det = 0
    rw [← iF.map_det, hdet0, map_zero]
  -- Since `det MF = 0`, `∃ v ≠ 0, MF *ᵥ v = 0`!
  have hex_v : ∃ v : Fin n → F, v ≠ 0 ∧ MF *ᵥ v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdetF
  rcases hex_v with ⟨v, hv0, hmv⟩
  -- Clear denominators in `F = FractionRing K[X]`!
  have hclear : ∀ j : Fin n, ∃ num den : K[X], den ≠ 0 ∧ v j = iF num * (iF den)⁻¹ := by
    intro j
    rcases IsLocalization.mk'_surjective (nonZeroDivisors K[X]) (v j) with ⟨⟨num, den⟩, hdj⟩
    refine ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
    have hspec : iF den.1 * v j = iF num := by
      rw [← hdj]; exact IsLocalization.mk'_spec' F num den
    have hne : iF den.1 ≠ 0 := fun hz =>
      mem_nonZeroDivisors_iff_ne_zero.mp den.2
        (IsFractionRing.injective K[X] F (by simpa [iF] using hz))
    calc v j = (iF den.1)⁻¹ * (iF den.1 * v j) := by field_simp [hne]
      _ = (iF den.1)⁻¹ * iF num := by rw [hspec]
      _ = iF num * (iF den.1)⁻¹ := mul_comm _ _
  choose num den hden_ne hveq using hclear
  let D : K[X] := ∏ j : Fin n, den j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let w : Fin n → K[X] := fun j => num j * ∏ r ∈ Finset.univ.erase j, den r
  have hw_eq : ∀ j : Fin n, iF (w j) = iF D * v j := by
    intro j
    rw [hveq j]
    have hD_split : D = den j * ∏ r ∈ Finset.univ.erase j, den r :=
      (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
    have hne : iF (den j) ≠ 0 := fun hz =>
      hden_ne j (IsFractionRing.injective K[X] F (by simpa [iF] using hz))
    simp only [w, hD_split, map_mul]
    field_simp [hne]
  have hw0 : w ≠ 0 := by
    intro hwz
    apply hv0
    ext j
    have h1 := hw_eq j
    rw [hwz, Pi.zero_apply, map_zero] at h1
    have hD_neF : iF D ≠ 0 := fun hz =>
      hD_ne (IsFractionRing.injective K[X] F (by simpa [iF] using hz))
    exact (mul_eq_zero.mp h1.symm).resolve_left hD_neF
  have hMw : multMatrix f n h *ᵥ w = 0 := by
    funext i
    apply IsFractionRing.injective K[X] F
    change iF ((multMatrix f n h *ᵥ w) i) = iF 0
    rw [map_zero]
    have h1 : iF ((multMatrix f n h *ᵥ w) i) = (MF *ᵥ (fun j => iF (w j))) i := by
      simp [Matrix.mulVec, dotProduct, MF, map_sum, map_mul]
    rw [h1]
    have h2 : (fun j => iF (w j)) = iF D • v := by ext j; simp [hw_eq]
    rw [h2, Matrix.mulVec_smul, hmv, smul_zero, Pi.zero_apply]
  -- Define `P := ∑ j, C (w j) * Y^j`: `P ≠ 0`, `deg P < n`, and `(h * P) %ₘ f = 0`!
  let P : K[X][X] := ∑ j : Fin n, Polynomial.C (w j) * Polynomial.X ^ (j : ℕ)
  have hcoeff_sum : ∀ (s : Finset (Fin n)) (g : Fin n → K[X][X]) (m : ℕ),
      (∑ r ∈ s, g r).coeff m = ∑ r ∈ s, (g r).coeff m := by
    intro s g m
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hP_coeff : ∀ j : Fin n, P.coeff (j : ℕ) = w j := by
    intro j
    dsimp only [P]; rw [hcoeff_sum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (fun h => hr (Fin.ext h.symm)), mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hP_ne : P ≠ 0 := by
    intro hP0; apply hw0; ext j
    rw [← hP_coeff j, hP0, Polynomial.coeff_zero, Pi.zero_apply]
  have hP_deg : P.natDegree < n := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hP_ne).mpr ?_
    refine (Polynomial.degree_lt_iff_coeff_zero P n).mpr fun m hm => ?_
    dsimp only [P]; rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  -- Show `(h * P) %ₘ f = 0`, i.e., `f ∣ h * P`!
  have hmod_sum : ∀ (s : Finset (Fin n)) (g : Fin n → K[X][X]),
      (∑ r ∈ s, g r) %ₘ f = ∑ r ∈ s, (g r %ₘ f) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.zero_modByMonic]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
  have hdiv_hP : f ∣ h * P := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hf_mon]
    have hmul : h * P = ∑ j : Fin n, Polynomial.C (w j) * (h * Polynomial.X ^ (j : ℕ)) := by
      dsimp only [P]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, hmod_sum]
    apply Polynomial.ext; intro m
    rw [hcoeff_sum, Polynomial.coeff_zero]
    have hterm : ∀ j : Fin n,
        (Polynomial.C (w j) * (h * Polynomial.X ^ (j : ℕ))) %ₘ f =
          Polynomial.C (w j) * ((h * Polynomial.X ^ (j : ℕ)) %ₘ f) := by
      intro j
      have hdiv := (Polynomial.modByMonic_add_div (h * Polynomial.X ^ (j : ℕ)) f).symm
      have hmul0 : (Polynomial.C (w j) * (f * ((h * Polynomial.X ^ (j : ℕ)) /ₘ f))) %ₘ f = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mpr
          ⟨Polynomial.C (w j) * ((h * Polynomial.X ^ (j : ℕ)) /ₘ f), by ring⟩
      conv_lhs => rw [hdiv, mul_add, Polynomial.add_modByMonic, hmul0, add_zero]
      apply (Polynomial.modByMonic_eq_self_iff hf_mon).mpr
      refine lt_of_le_of_lt (le_trans (Polynomial.degree_mul_le _ _) ?_)
        (Polynomial.degree_modByMonic_lt (h * Polynomial.X ^ (j : ℕ)) hf_mon)
      calc Polynomial.degree (Polynomial.C (w j)) +
              Polynomial.degree ((h * Polynomial.X ^ (j : ℕ)) %ₘ f)
          ≤ 0 + Polynomial.degree ((h * Polynomial.X ^ (j : ℕ)) %ₘ f) :=
            add_le_add_left Polynomial.degree_C_le _
        _ = Polynomial.degree ((h * Polynomial.X ^ (j : ℕ)) %ₘ f) := zero_add _
    simp_rw [hterm, Polynomial.coeff_C_mul]
    by_cases hm : m < n
    · have hi := congr_fun hMw ⟨m, hm⟩
      simp only [Matrix.mulVec, dotProduct, multMatrix, Matrix.of_apply, Pi.zero_apply] at hi
      simpa [mul_comm] using hi
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hrem_deg : ((h * Polynomial.X ^ (j : ℕ)) %ₘ f).degree < (n : WithBot ℕ) := by
        have hlt := Polynomial.degree_modByMonic_lt (h * Polynomial.X ^ (j : ℕ)) hf_mon
        rwa [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg] at hlt
      rw [(Polynomial.degree_lt_iff_coeff_zero _ n).mp hrem_deg m (by omega), mul_zero]
  -- Since `f` is irreducible in the UFD `K[X][Y]`, `f` is prime, so `f ∣ h` or `f ∣ P`!
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irred
  rcases hf_prime.dvd_or_dvd hdiv_hP with hfh | hfP
  · exact hndvd hfh
  · rcases hfP with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun hz => hP_ne (by simp [hQ, hz])
    have hdeg_eq : P.natDegree = f.natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hf_mon.ne_zero hQ_ne]
    omega

end DetMultMatrix

/-! ### Section 2: Smooth `K̄`-point & Linear Independence over `K̄^q` -/

section LinearIndep

/-- Existence of a smooth `K̄`-point `(a₀, b₀)` of a `Y`-monic, `Y`-separable, irreducible
polynomial `f ∈ K̄[X][Y]` over an algebraically closed field `K̄`! -/
lemma exists_smooth_point_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X][X]} {n : ℕ} (hn : 1 ≤ n)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n)
    (hf_irred : Irreducible f) (hf_sep : ¬ f ∣ Polynomial.derivative f) :
    ∃ a b : K, evalXY f a b = 0 ∧ evalXY (Polynomial.derivative f) a b ≠ 0 := by
  -- `det (multMatrix f n (derivative f))` is a nonzero polynomial in `K[X]`!
  let D : K[X] := (multMatrix f n (Polynomial.derivative f)).det
  have hD_ne : D ≠ 0 := det_multMatrix_ne_zero_of_not_dvd hn hf_mon hf_deg hf_irred hf_sep
  -- Since `K` is algebraically closed, `K` is infinite, so `∃ a : K, D.eval a ≠ 0`!
  classical
  have hex_a : ∃ a : K, D.eval a ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hinf : Infinite K := IsAlgClosed.instInfinite
    have hsub : (Set.univ : Set K) ⊆ (D.roots.toFinset : Set K) := by
      intro a _
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hD_ne).mpr (hall a)))
    exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
  rcases hex_a with ⟨a, ha⟩
  -- Specialize `f` at `X = a`: `fa := f.map (evalRingHom a)` is monic of degree `n ≥ 1` in `K[Y]`!
  let fa : K[X] := f.map (Polynomial.evalRingHom a)
  have hfa_mon : fa.Monic := hf_mon.map _
  have hfa_deg : fa.natDegree = n := by
    rw [hf_mon.natDegree_map, hf_deg]
  -- Since `K` is algebraically closed and `fa.natDegree = n ≥ 1`, `fa` has a root `b : K`!
  rcases IsAlgClosed.exists_root fa (by
    rw [Polynomial.degree_eq_natDegree hfa_mon.ne_zero, hfa_deg]
    exact_mod_cast (by omega : n ≠ 0)) with ⟨b, hb⟩
  have hfab : evalXY f a b = 0 := by
    have h1 : evalXY f a b = Polynomial.eval b fa := by
      simp [fa, evalXY, Polynomial.eval_map]; rfl
    rw [h1]; exact hb
  refine ⟨a, b, hfab, ?_⟩
  · -- By `dvd_mul_sub_det_multMatrix`, `f ∣ derivative f * q - C D`.
    -- Evaluating at `(a, b)` gives `0 = evalXY (derivative f) a b * evalXY q a b - D.eval a`!
    rcases dvd_mul_sub_det_multMatrix hn hf_mon hf_deg (h := Polynomial.derivative f) with ⟨q, ⟨r, hr⟩⟩
    intro hfy0
    have hev := congr_arg (fun P => evalXY P a b) hr
    have hsub : evalXY (Polynomial.derivative f * q - Polynomial.C D) a b =
        evalXY (Polynomial.derivative f) a b * evalXY q a b - D.eval a := by
      rw [sub_eq_add_neg, evalXY_add, evalXY_mul, ← neg_one_mul, evalXY_mul]
      have hneg1 : evalXY (-1 : K[X][X]) a b = -1 := by
        change Polynomial.eval₂ _ _ (-1 : K[X][X]) = -1
        simp
      have hCD : evalXY (Polynomial.C D) a b = D.eval a := by
        simp [evalXY, Polynomial.eval₂_C]
      rw [hneg1, hCD]; ring
    rw [hsub, evalXY_mul, hfab, zero_mul, hfy0, zero_mul, zero_sub, neg_eq_zero] at hev
    exact ha hev

/-- **10-line Linear Independence Lemma over `K^q`**:
If `K` is a field of characteristic `p`, `q = p ^ e`, and `ψ : ι → K⟦X⟧` satisfies that every
nonzero `K`-linear combination `∑ i, C (c i) * ψ i` has `PowerSeries.order < q`, then for any
`F : ι → K⟦X⟧` with `F ≠ 0`, `∑ i, (F i) ^ q * ψ i ≠ 0`! -/
lemma sum_pow_q_mul_ne_zero {K : Type*} [Field K] {p e : ℕ} [Fact p.Prime] [CharP K p]
    {ι : Type*} [Fintype ι]
    (ψ : ι → PowerSeries K)
    (hψ : ∀ c : ι → K, c ≠ 0 →
      PowerSeries.order (∑ i : ι, PowerSeries.C (c i) * ψ i) < ((p ^ e : ℕ) : ENat))
    (F : ι → PowerSeries K) (hF : F ≠ 0) :
    ∑ i : ι, (F i) ^ (p ^ e) * ψ i ≠ 0 := by
  classical
  intro hsum0
  -- Find the minimum `order (F i)` over all `i` with `F i ≠ 0`!
  let S : Finset ι := Finset.univ.filter fun i => F i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hF; funext i
    by_contra hi
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  let ordNat : ι → ℕ := fun i => (PowerSeries.order (F i)).toNat
  have hord_eq : ∀ i ∈ S, ((ordNat i : ℕ) : ENat) = PowerSeries.order (F i) := by
    intro i hi
    have hi0 : F i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hne : PowerSeries.order (F i) ≠ ⊤ := by
      rwa [ne_eq, PowerSeries.order_eq_top]
    exact ENat.coe_toNat hne
  let v_min : ℕ := S.inf' hS_ne ordNat
  rcases Finset.exists_mem_eq_inf' hS_ne ordNat with ⟨i₀, hi₀S, hi₀_eq⟩
  -- For every `i`, `coeff j (F i) = 0` for all `j < v_min`, so we can write
  -- `F i = C (coeff v_min (F i)) * X ^ v_min + X ^ (v_min + 1) * H i`!
  have hdecomp : ∀ i : ι, ∃ H : PowerSeries K,
      F i = PowerSeries.C (PowerSeries.coeff v_min (F i)) * PowerSeries.X ^ v_min +
        PowerSeries.X ^ (v_min + 1) * H := by
    intro i
    refine ⟨PowerSeries.mk fun j => PowerSeries.coeff (j + v_min + 1) (F i), ?_⟩
    ext m
    simp only [map_add, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow_mul']
    by_cases hlt : m < v_min
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      by_cases hi0 : F i = 0
      · simp [hi0]
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
        have hle : v_min ≤ ordNat i := Finset.inf'_le ordNat hiS
        have hlt_ord : (m : ENat) < PowerSeries.order (F i) := by
          rw [← hord_eq i hiS]; exact_mod_cast (by omega : m < ordNat i)
        exact PowerSeries.coeff_of_lt_order m hlt_ord
    · by_cases heq : m = v_min
      · subst heq; simp
      · have hge : v_min + 1 ≤ m := by omega
        rw [if_neg (by omega), if_pos hge, zero_add, PowerSeries.coeff_mk]
        have hsub : m - (v_min + 1) + v_min + 1 = m := by omega
        rw [hsub]
  choose H hH using hdecomp
  -- Raise to the `p^e`-th power using Frobenius `add_pow_char_pow` in `PowerSeries K`!
  haveI : CharP (PowerSeries K) p :=
    charP_of_injective_ringHom (f := PowerSeries.C (R := K)) PowerSeries.C_injective p
  have hpow_eq : ∀ i : ι,
      (F i) ^ (p ^ e) =
        PowerSeries.X ^ (p ^ e * v_min) *
          (PowerSeries.C ((PowerSeries.coeff v_min (F i)) ^ (p ^ e)) +
            PowerSeries.X ^ (p ^ e) * (H i) ^ (p ^ e)) := by
    intro i
    conv_lhs => rw [hH i]
    rw [add_pow_char_pow, mul_pow, mul_pow, ← map_pow, ← pow_mul, ← pow_mul]
    have hexp : (v_min + 1) * p ^ e = p ^ e * v_min + p ^ e := by ring
    rw [mul_comm v_min (p ^ e), hexp, pow_add]
    ring
  simp_rw [hpow_eq, mul_assoc] at hsum0
  rw [← Finset.mul_sum] at hsum0
  have hX_ne : (PowerSeries.X : PowerSeries K) ^ (p ^ e * v_min) ≠ 0 :=
    pow_ne_zero _ PowerSeries.X_ne_zero
  have hinner0 : ∑ i : ι,
      (PowerSeries.C ((PowerSeries.coeff v_min (F i)) ^ (p ^ e)) +
        PowerSeries.X ^ (p ^ e) * (H i) ^ (p ^ e)) * ψ i = 0 :=
    (mul_eq_zero.mp hsum0).resolve_left hX_ne
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hinner0
  let c : ι → K := fun i => (PowerSeries.coeff v_min (F i)) ^ (p ^ e)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hci0 : (PowerSeries.coeff v_min (F i₀)) ^ (p ^ e) = 0 := congr_fun hc0 i₀
    have hcoeff0 : PowerSeries.coeff v_min (F i₀) = 0 := eq_zero_of_pow_eq_zero hci0
    have hi₀_ne : F i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
    have hv_eq : v_min = (PowerSeries.order (F i₀)).toNat := hi₀_eq
    have hnz := PowerSeries.coeff_order (φ := F i₀) hi₀_ne
    rw [← hv_eq] at hnz
    exact hnz hcoeff0
  have hord_lt : PowerSeries.order (∑ i : ι, PowerSeries.C (c i) * ψ i) < ((p ^ e : ℕ) : ENat) :=
    hψ c hc_ne
  have hlin_eq : ∑ i : ι, PowerSeries.C (c i) * ψ i =
      -(PowerSeries.X ^ (p ^ e) * ∑ i : ι, (H i) ^ (p ^ e) * ψ i) :=
    eq_neg_of_add_eq_zero_left hinner0
  have hord_ge : ((p ^ e : ℕ) : ENat) ≤ PowerSeries.order (∑ i : ι, PowerSeries.C (c i) * ψ i) := by
    rw [hlin_eq, PowerSeries.order_neg, PowerSeries.order_mul, PowerSeries.order_X_pow]
    exact le_self_add
  exact not_lt_of_ge hord_ge hord_lt

end LinearIndep

/-! ### Section 3: Multiplicity Divisibility via Block Triangularity -/

section MultiplicityDvd

/-- Multiplication matrix of `Φ ∈ R[Y]` modulo monic `f ∈ R[Y]` of degree `n` (over any `CommRing R`). -/
def multMatrixR {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) (Φ : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ((Φ * Polynomial.X ^ (j : ℕ)) %ₘ f).coeff (i : ℕ)

/-- Mapping coefficients of `f, Φ ∈ k[X][Y]` by `ev : k[X] →+* R` commutes with `multMatrix`! -/
lemma multMatrix_map_eq {k R : Type*} [CommRing k] [CommRing R] (ev : k[X] →+* R)
    {f Φ : k[X][X]} {n : ℕ} (hf_mon : f.Monic) :
    (multMatrix f n Φ).map ev = multMatrixR (f.map ev) n (Φ.map ev) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.map_apply, multMatrix, multMatrixR, Matrix.of_apply]
  have hmod : ((Φ * Polynomial.X ^ (j : ℕ)) %ₘ f).map ev =
      (Φ.map ev * Polynomial.X ^ (j : ℕ)) %ₘ (f.map ev) := by
    rw [Polynomial.map_modByMonic ev hf_mon, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rw [← Polynomial.coeff_map, hmod]

/-- **25-line Block-Triangular Determinant Factorization**:
Over ANY commutative ring `R`, if `Q ∈ R[Y]` is monic of degree `m` and `β ∈ R`, then
`det (multMatrixR ((Y - C β) * Q) (m + 1) Φ) = Φ.eval β * det (multMatrixR Q m Φ)`! -/
lemma det_multMatrixR_X_sub_C_mul {R : Type*} [CommRing R]
    (Q Φ : R[X]) (β : R) (m : ℕ) (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = m) :
    (multMatrixR ((Polynomial.X - Polynomial.C β) * Q) (m + 1) Φ).det =
      Φ.eval β * (multMatrixR Q m Φ).det := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  let L : R[X] := Polynomial.X - Polynomial.C β
  have hL_mon : L.Monic := Polynomial.monic_X_sub_C β
  let f : R[X] := L * Q
  have hf_mon : f.Monic := hL_mon.mul hQ_mon
  have hf_deg : f.natDegree = m + 1 := by
    rw [hL_mon.natDegree_mul hQ_mon, Polynomial.natDegree_X_sub_C, hQ_deg, add_comm]
  -- Upper-triangular change-of-basis matrix `U` with `1`s on the diagonal:
  -- column `0` = `1`, column `j + 1` = `(Y - β) * Y^j = Y^{j+1} - β * Y^j`!
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j =>
      if (i : ℕ) = (j : ℕ) then 1
      else if (i : ℕ) + 1 = (j : ℕ) then -β
      else 0
  have hU_det : U.det = 1 := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
    · simp only [map_one, Units.val_one, one_smul, Equiv.Perm.one_apply]
      refine Finset.prod_eq_one fun i _ => by simp [U]
    · intro σ _ hσ1
      -- Since `σ ≠ 1`, there exists `i` with `(i : ℕ) < (σ i : ℕ)`!
      have hex : ∃ i : Fin (m + 1), (i : ℕ) < (σ i : ℕ) := by
        by_contra hall
        push_neg at hall
        have hsum_eq : ∑ i : Fin (m + 1), (σ i : ℕ) = ∑ i : Fin (m + 1), (i : ℕ) :=
          Equiv.sum_comp σ (fun i : Fin (m + 1) => (i : ℕ))
        have hpt : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), (σ i : ℕ) = (i : ℕ) := by
          intro i hi
          have hle := Finset.sum_eq_sum_iff_of_le (fun j _ => hall j) |>.mp hsum_eq i hi
          exact hle
        exact hσ1 (Equiv.ext fun i => Fin.ext (hpt i (Finset.mem_univ i)))
      rcases hex with ⟨i, hi⟩
      have hzero : U (σ i) i = 0 := by
        simp only [U, Matrix.of_apply, if_neg (by omega : ¬ (σ i : ℕ) = (i : ℕ)),
          if_neg (by omega : ¬ (σ i : ℕ) + 1 = (i : ℕ))]
      rw [Finset.prod_eq_zero (f := fun j : Fin (m + 1) => U (σ j) j) (Finset.mem_univ i) hzero,
        smul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  -- Write `Φ = C (Φ.eval β) + L * H` where `H = Φ /ₘ L`, and let `h_rem := H %ₘ Q`!
  have hΦ_div : Φ = Polynomial.C (Φ.eval β) + L * (Φ /ₘ L) := by
    have h1 := (Polynomial.modByMonic_add_div Φ L).symm
    dsimp only [L] at h1 ⊢
    rwa [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
  let h_rem : R[X] := (Φ /ₘ L) %ₘ Q
  -- Block matrix `B`:
  -- column `0` = `(Φ.eval β, h_rem.coeff 0, ..., h_rem.coeff (m - 1))`
  -- column `j + 1` = `(0, column j of multMatrixR Q m Φ)`!
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j =>
      if h0 : (j : ℕ) = 0 then
        if (i : ℕ) = 0 then Φ.eval β else h_rem.coeff ((i : ℕ) - 1)
      else
        if hi0 : (i : ℕ) = 0 then 0
        else multMatrixR Q m Φ ⟨(i : ℕ) - 1, by omega⟩ ⟨(j : ℕ) - 1, by omega⟩
  -- Compute `B.det = Φ.eval β * (multMatrixR Q m Φ).det` by Laplace expansion along row `0`!
  have hB_det : B.det = Φ.eval β * (multMatrixR Q m Φ).det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, B, Matrix.of_apply, ↓reduceDIte, ↓reduceIte]
      congr 1
    · intro j _ hj0
      have hjv : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
      simp only [B, Matrix.of_apply, dif_neg hjv, Fin.val_zero, ↓reduceDIte, mul_zero, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  -- Helper: `(L * P) %ₘ f = L * (P %ₘ Q)` for any `P : R[X]`!
  have hL_mod : ∀ P : R[X], (L * P) %ₘ f = L * (P %ₘ Q) := by
    intro P
    have hdiv := (Polynomial.modByMonic_add_div P Q).symm
    have hmul0 : (L * (Q * (P /ₘ Q))) %ₘ f = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mpr ⟨P /ₘ Q, by dsimp only [f]; ring⟩
    conv_lhs => rw [hdiv, mul_add, Polynomial.add_modByMonic, hmul0, add_zero]
    apply (Polynomial.modByMonic_eq_self_iff hf_mon).mpr
    have hdeg_lt := Polynomial.degree_modByMonic_lt P hQ_mon
    calc (L * (P %ₘ Q)).degree
        ≤ L.degree + (P %ₘ Q).degree := Polynomial.degree_mul_le _ _
      _ < L.degree + Q.degree := by
        rw [Polynomial.degree_eq_natDegree hL_mon.ne_zero]
        exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) hdeg_lt
      _ = f.degree := by
        rw [Polynomial.degree_mul' (by rw [hL_mon.leadingCoeff, one_mul, hQ_mon.leadingCoeff]; exact one_ne_zero)]
  -- Helper: `(U *ᵥ v) i` is the `i`-th coeff of `C (v 0) + L * ∑ r : Fin m, C (v r.succ) * X^r`!
  have hU_mulVec : ∀ (v : Fin (m + 1) → R) (P : R[X]),
      P.degree < (m : WithBot ℕ) →
      (∀ r : Fin m, P.coeff (r : ℕ) = v r.succ) →
      ∀ i : Fin (m + 1), (U *ᵥ v) i = (Polynomial.C (v 0) + L * P).coeff (i : ℕ) := by
    intro v P hP_deg hP_coeff i
    simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply]
    have hLP : (Polynomial.C (v 0) + L * P).coeff (i : ℕ) =
        (if (i : ℕ) = 0 then v 0 else 0) +
          ((if (i : ℕ) = 0 then 0 else P.coeff ((i : ℕ) - 1)) - β * P.coeff (i : ℕ)) := by
      simp only [L, sub_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      cases hi : (i : ℕ) with
      | zero => simp
      | succ k => simp
    rw [hLP]
    cases hi : (i : ℕ) with
    | zero =>
      -- `i = 0`: `U 0 0 = 1`, `U 0 1 = -β` (if `m ≥ 1`), rest `0`!
      have hi_eq : i = 0 := Fin.ext hi
      subst hi_eq
      cases m with
      | zero =>
        have hP0 : P = 0 := Polynomial.ext fun r =>
          (Polynomial.degree_lt_iff_coeff_zero P 0).mp (by simpa using hP_deg) r (Nat.zero_le r)
        simp [hP0]
      | succ m' =>
        have hsum2 : ∑ j : Fin (m' + 2),
            (if (0 : ℕ) = (j : ℕ) then (1 : R) else if (0 : ℕ) + 1 = (j : ℕ) then -β else 0) * v j =
            v 0 + (-β) * v ⟨1, by omega⟩ := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ, zero_add,
            Nat.succ_ne_zero, Nat.add_eq_left, add_eq_zero, one_ne_zero, and_false]
          have hrest : ∑ x : Fin m',
              (if (0 : ℕ) = (x : ℕ) + 1 + 1 then (1 : R)
               else if (1 : ℕ) = (x : ℕ) + 1 + 1 then -β else 0) * v x.succ.succ = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), if_neg (by omega), zero_mul]
          rw [hrest, add_zero]
          rfl
        rw [hsum2, hP_coeff ⟨0, by omega⟩]
        change v 0 + -β * v ⟨1, _⟩ = v 0 + (0 - β * v ⟨1, _⟩)
        ring
    | succ k =>
      -- `i = k + 1`: `U i i = 1`, `U i (i + 1) = -β` (if `k + 1 < m`), rest `0`!
      have hi_lt : k < m := by have := i.2; omega
      have hPi_prev : P.coeff k = v i := by
        have h1 := hP_coeff ⟨k, hi_lt⟩
        have h2 : (⟨k, hi_lt⟩ : Fin m).succ = i := Fin.ext (by simp [hi])
        rwa [h2] at h1
      by_cases hk : k + 1 < m
      · have hPi : P.coeff (k + 1) = v ⟨k + 2, by omega⟩ := by
          have h1 := hP_coeff ⟨k + 1, hk⟩
          have h2 : (⟨k + 1, hk⟩ : Fin m).succ = ⟨k + 2, by omega⟩ := Fin.ext rfl
          rwa [h2] at h1
        have hsum : ∑ j : Fin (m + 1),
            (if (i : ℕ) = (j : ℕ) then (1 : R) else if (i : ℕ) + 1 = (j : ℕ) then -β else 0) * v j =
            v i + (-β) * v ⟨k + 2, by omega⟩ := by
          have hmem1 : i ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ i
          let i2 : Fin (m + 1) := ⟨k + 2, by omega⟩
          have hne : i2 ≠ i := fun h => by have := congr_arg Fin.val h; simp [i2, hi] at this
          rw [← Finset.add_sum_erase _ _ hmem1]
          have hmem2 : i2 ∈ (Finset.univ : Finset (Fin (m + 1))).erase i :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem2]
          have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin (m + 1))).erase i).erase i2,
              (if (i : ℕ) = (j : ℕ) then (1 : R) else if (i : ℕ) + 1 = (j : ℕ) then -β else 0) * v j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have h1 : j ≠ i2 := (Finset.mem_erase.mp hj).1
            have h2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hj1 : (i : ℕ) ≠ (j : ℕ) := fun h => h2 (Fin.ext h.symm)
            have hj2 : (i : ℕ) + 1 ≠ (j : ℕ) := fun h => h1 (Fin.ext (by simp [i2]; omega))
            rw [if_neg hj1, if_neg hj2, zero_mul]
          rw [hrest, add_zero, if_pos rfl, one_mul]
          simp only [i2, hi, if_neg (by omega : ¬ k + 1 = k + 2), ↓reduceIte]
        rw [← hi, hsum, hi]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel, hPi_prev, hPi]
        ring
      · have hPi : P.coeff (k + 1) = 0 :=
          (Polynomial.degree_lt_iff_coeff_zero P m).mp hP_deg (k + 1) (by omega)
        have hsum : ∑ j : Fin (m + 1),
            (if (i : ℕ) = (j : ℕ) then (1 : R) else if (i : ℕ) + 1 = (j : ℕ) then -β else 0) * v j =
            v i := by
          rw [Finset.sum_eq_single i]
          · rw [if_pos rfl, one_mul]
          · intro j _ hj
            have hj1 : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
            have hj2 : (i : ℕ) + 1 ≠ (j : ℕ) := fun h => by have := j.2; omega
            rw [if_neg hj1, if_neg hj2, zero_mul]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [← hi, hsum, hi]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel, hPi_prev, hPi]
        ring
  -- Now verify `multMatrixR f (m + 1) Φ * U = U * B`!
  have hMU : multMatrixR f (m + 1) Φ * U = U * B := by
    apply Matrix.ext; intro i j
    -- Compare column `j` of `M * U` with `U *ᵥ (column j of B)`!
    change (multMatrixR f (m + 1) Φ * U) i j = (U *ᵥ (fun r => B r j)) i
    cases hj : (j : ℕ) with
    | zero =>
      have hj_eq : j = 0 := Fin.ext hj
      subst hj_eq
      -- LHS: `(M * U) i 0 = M i 0 = (Φ %ₘ f).coeff i`
      have hlhs : (multMatrixR f (m + 1) Φ * U) i 0 = (Φ %ₘ f).coeff (i : ℕ) := by
        simp only [Matrix.mul_apply, U, Matrix.of_apply]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [multMatrixR]
        · intro r _ hr
          have hrv : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
          simp [hrv]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      -- RHS: `U *ᵥ (B · 0) = (C (Φ.eval β) + L * h_rem).coeff i`
      have hdeg_rem : h_rem.degree < (m : WithBot ℕ) := by
        have hlt := Polynomial.degree_modByMonic_lt (Φ /ₘ L) hQ_mon
        rwa [Polynomial.degree_eq_natDegree hQ_mon.ne_zero, hQ_deg] at hlt
      have hrhs := hU_mulVec (fun r => B r 0) h_rem hdeg_rem (fun r => by simp [B]) i
      rw [hlhs, hrhs]
      have hB00 : B 0 0 = Φ.eval β := by simp [B]
      rw [hB00]
      -- And `Φ %ₘ f = C (Φ.eval β) + L * h_rem`!
      have hΦ_mod : Φ %ₘ f = Polynomial.C (Φ.eval β) + L * h_rem := by
        conv_lhs => rw [hΦ_div]
        rw [Polynomial.add_modByMonic, hL_mod]
        have hC_mod : Polynomial.C (Φ.eval β) %ₘ f = Polynomial.C (Φ.eval β) := by
          apply (Polynomial.modByMonic_eq_self_iff hf_mon).mpr
          refine lt_of_le_of_lt Polynomial.degree_C_le ?_
          rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]
          exact WithBot.coe_lt_coe.mpr (Nat.succ_pos m)
        rw [hC_mod]
      rw [hΦ_mod]
    | succ k =>
      have hk : k < m := by omega
      -- LHS: `(M * U) i (k + 1) = M i (k + 1) - β * M i k = ((Φ * L * X^k) %ₘ f).coeff i`
      have hlhs : (multMatrixR f (m + 1) Φ * U) i j =
          ((L * (Φ * Polynomial.X ^ k)) %ₘ f).coeff (i : ℕ) := by
        simp only [Matrix.mul_apply, U, Matrix.of_apply]
        have hmem1 : j ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ j
        let j0 : Fin (m + 1) := ⟨k, by omega⟩
        have hne : j0 ≠ j := fun h => by have := congr_arg Fin.val h; simp [j0, hj] at this
        rw [← Finset.add_sum_erase _ _ hmem1]
        have hmem2 : j0 ∈ (Finset.univ : Finset (Fin (m + 1))).erase j :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem2]
        have hrest : ∑ r ∈ ((Finset.univ : Finset (Fin (m + 1))).erase j).erase j0,
            multMatrixR f (m + 1) Φ i r *
              (if (r : ℕ) = (j : ℕ) then (1 : R) else if (r : ℕ) + 1 = (j : ℕ) then -β else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have h1 : r ≠ j0 := (Finset.mem_erase.mp hr).1
          have h2 : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          rw [if_neg (fun h => h2 (Fin.ext h)), if_neg (fun h => h1 (Fin.ext (by simp [j0]; omega))), mul_zero]
        rw [hrest, add_zero, if_pos rfl, mul_one]
        have hjk1 : ¬ (j0 : ℕ) = (j : ℕ) := by simp [j0, hj]
        have hjk2 : (j0 : ℕ) + 1 = (j : ℕ) := by simp [j0, hj]
        rw [if_neg hjk1, if_pos hjk2]
        simp only [multMatrixR, Matrix.of_apply, hj, j0]
        have hpoly : L * (Φ * Polynomial.X ^ k) =
            Φ * Polynomial.X ^ (k + 1) + Polynomial.C (-β) * (Φ * Polynomial.X ^ k) := by
          dsimp only [L]; rw [pow_succ, map_neg]; ring
        rw [hpoly, Polynomial.add_modByMonic, Polynomial.coeff_add]
        congr 1
        have hC_mod : (Polynomial.C (-β) * (Φ * Polynomial.X ^ k)) %ₘ f =
            Polynomial.C (-β) * ((Φ * Polynomial.X ^ k) %ₘ f) := by
          have hdiv := (Polynomial.modByMonic_add_div (Φ * Polynomial.X ^ k) f).symm
          have hmul0 : (Polynomial.C (-β) * (f * ((Φ * Polynomial.X ^ k) /ₘ f))) %ₘ f = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mpr
              ⟨Polynomial.C (-β) * ((Φ * Polynomial.X ^ k) /ₘ f), by ring⟩
          conv_lhs => rw [hdiv, mul_add, Polynomial.add_modByMonic, hmul0, add_zero]
          apply (Polynomial.modByMonic_eq_self_iff hf_mon).mpr
          refine lt_of_le_of_lt (le_trans (Polynomial.degree_mul_le _ _) ?_)
            (Polynomial.degree_modByMonic_lt (Φ * Polynomial.X ^ k) hf_mon)
          calc Polynomial.degree (Polynomial.C (-β)) + Polynomial.degree ((Φ * Polynomial.X ^ k) %ₘ f)
              ≤ 0 + Polynomial.degree ((Φ * Polynomial.X ^ k) %ₘ f) :=
                add_le_add_left Polynomial.degree_C_le _
            _ = Polynomial.degree ((Φ * Polynomial.X ^ k) %ₘ f) := zero_add _
        rw [hC_mod, Polynomial.coeff_C_mul, mul_comm]
      -- RHS: `U *ᵥ (B · j) = (0 + L * ((Φ * X^k) %ₘ Q)).coeff i`
      have hdeg_q : ((Φ * Polynomial.X ^ k) %ₘ Q).degree < (m : WithBot ℕ) := by
        have hlt := Polynomial.degree_modByMonic_lt (Φ * Polynomial.X ^ k) hQ_mon
        rwa [Polynomial.degree_eq_natDegree hQ_mon.ne_zero, hQ_deg] at hlt
      have hrhs := hU_mulVec (fun r => B r j) ((Φ * Polynomial.X ^ k) %ₘ Q) hdeg_q
        (fun r => by
          have hj_ne : (j : ℕ) ≠ 0 := by omega
          simp only [B, Matrix.of_apply, dif_neg hj_ne, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
            Nat.add_sub_cancel, hj]
          rfl) i
      rw [hlhs, hrhs, hL_mod]
      have hB0j : B 0 j = 0 := by
        have hj_ne : (j : ℕ) ≠ 0 := by omega
        simp only [B, Matrix.of_apply, dif_neg hj_ne, Fin.val_zero, ↓reduceDIte]
      rw [hB0j, map_zero, zero_add]
  have hdet := congr_arg Matrix.det hMU
  rw [Matrix.det_mul, Matrix.det_mul, hU_det, mul_one, one_mul, hB_det] at hdet
  exact hdet

/-- Inductively: if `f_R` is monic of degree `n` over an integral domain `R`, and `β : S → R`
is a set of roots of `f_R` with pairwise coprime (in fact unit-difference) values, then
`∏ b ∈ S, Φ.eval (β b) ∣ (multMatrixR f_R n Φ).det` in `R`! -/
lemma prod_eval_dvd_det_multMatrixR {R ι : Type*} [CommRing R] [IsDomain R] [DecidableEq ι]
    (S : Finset ι) (β : ι → R) (hunit : ∀ b₁ ∈ S, ∀ b₂ ∈ S, b₁ ≠ b₂ → IsUnit (β b₁ - β b₂))
    (f Φ : R[X]) (n : ℕ) (hf_mon : f.Monic) (hf_deg : f.natDegree = n)
    (hroot : ∀ b ∈ S, f.eval (β b) = 0) :
    (∏ b ∈ S, Φ.eval (β b)) ∣ (multMatrixR f n Φ).det := by
  induction S using Finset.induction_on generalizing f n with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : f.eval (β a) = 0 := hroot a (Finset.mem_insert_self _ _)
    have hdvd_a : (Polynomial.X - Polynomial.C (β a)) ∣ f := Polynomial.dvd_iff_isRoot.mpr hf_a
    rcases hdvd_a with ⟨Q, hQ⟩
    have hL_mon : (Polynomial.X - Polynomial.C (β a)).Monic := Polynomial.monic_X_sub_C (β a)
    have hQ_mon : Q.Monic := by
      have h1 : (Polynomial.X - Polynomial.C (β a)).leadingCoeff * Q.leadingCoeff = f.leadingCoeff := by
        rw [hQ, Polynomial.leadingCoeff_mul]
      rw [hL_mon.leadingCoeff, one_mul, hf_mon.leadingCoeff] at h1
      exact h1
    have hQ_deg : Q.natDegree + 1 = n := by
      rw [← hf_deg, hQ, Polynomial.natDegree_mul hL_mon.ne_zero hQ_mon.ne_zero,
        Polynomial.natDegree_X_sub_C, add_comm]
    have hrootQ : ∀ b ∈ s, Q.eval (β b) = 0 := by
      intro b hb
      have hfb : f.eval (β b) = 0 := hroot b (Finset.mem_insert_of_mem hb)
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hfb
      have hne : β b - β a ≠ 0 :=
        (hunit b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _) (fun h => ha (h ▸ hb))).ne_zero
      exact (mul_eq_zero.mp hfb).resolve_left hne
    have hdet_eq : (multMatrixR f n Φ).det =
        Φ.eval (β a) * (multMatrixR Q Q.natDegree Φ).det := by
      subst hQ_deg
      rw [hQ]
      exact det_multMatrixR_X_sub_C_mul Q Φ (β a) Q.natDegree hQ_mon rfl
    rw [Finset.prod_insert ha, hdet_eq]
    exact mul_dvd_mul_left _ (ih (fun b₁ hb₁ b₂ hb₂ hne =>
      hunit b₁ (Finset.mem_insert_of_mem hb₁) b₂ (Finset.mem_insert_of_mem hb₂) hne)
      Q Q.natDegree hQ_mon rfl hrootQ)

/-- Power-series divisibility at `X = a + t` implies polynomial divisibility by `(X - C a)^m`! -/
lemma X_sub_C_pow_dvd_of_powerSeries_dvd {k : Type*} [Field k]
    (P : k[X]) (a : k) (m : ℕ)
    (hdvd : (PowerSeries.X : PowerSeries k) ^ m ∣
      Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X) P) :
    (Polynomial.X - Polynomial.C a) ^ m ∣ P := by
  let Q : k[X] := P.comp (Polynomial.X + Polynomial.C a)
  have hQ_ps : (Q : PowerSeries k) =
      Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X) P := by
    change (P.comp (Polynomial.X + Polynomial.C a) : PowerSeries k) = _
    clear hdvd Q
    induction P using Polynomial.induction_on' with
    | add u v ihu ihv => simp [Polynomial.add_comp, map_add, ihu, ihv]
    | monomial n c =>
      simp only [Polynomial.monomial_comp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_add,
        Polynomial.coe_X, add_comm]
  rw [← hQ_ps] at hdvd
  rcases hdvd with ⟨H, hH⟩
  have hQ_coeff : ∀ j < m, Q.coeff j = 0 := by
    intro j hj
    have h1 := congr_arg (PowerSeries.coeff j) hH
    rw [Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at h1
    exact h1
  have hXm_dvd : Polynomial.X ^ m ∣ Q := by
    rw [Polynomial.X_pow_dvd_iff]
    exact hQ_coeff
  rcases hXm_dvd with ⟨R, hR⟩
  refine ⟨R.comp (Polynomial.X - Polynomial.C a), ?_⟩
  have hcomp := congr_arg (fun p : k[X] => p.comp (Polynomial.X - Polynomial.C a)) hR
  simp only [Q, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp,
    Polynomial.pow_comp] at hcomp
  exact hcomp

end MultiplicityDvd

end

end FODecide.FinFields
