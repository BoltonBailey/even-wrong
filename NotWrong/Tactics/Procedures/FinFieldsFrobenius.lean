/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.PSeries

/-!
# Frobenius Realization Theorem over `ℚ`

Using Mathlib's Dirichlet class number formula (`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`),
we prove the Frobenius density / realization theorem for cyclic subgroups of `Gal(L / ℚ)`:

Given any finite Galois number field `L / ℚ`, any `σ : L ≃ₐ[ℚ] L`, and any bound `N : ℕ`,
there exist a rational prime `p > N`, an exponent `k ≥ 1`, and a maximal ideal `P` of `𝓞 L`
lying over `(p : ℤ)` such that `σ` induces the `p ^ k`-th power Frobenius map on `𝓞 L / P`.

This is the exact number-theoretic ingredient needed for the base case (`n = 0`) of Ax's
decision procedure for the theory of finite fields (`finiteFieldsDP`).
-/

@[expose] public section

namespace FODecide.FinFields

open Filter Ideal NumberField IsDedekindDomain
open scoped Topology BigOperators Classical

noncomputable section

/-! ## Section 1: Real log-zeta asymptotics for any number field `K` -/

/-- For `0 ≤ x ≤ 1/2`, `x ≤ -Real.log (1 - x) ≤ x + 2 * x ^ 2`. -/
theorem neg_log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  constructor
  · have h1 := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hinv_pos : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
    have hlog : -Real.log (1 - x) = Real.log (1 - x)⁻¹ := (Real.log_inv (1 - x)).symm
    rw [hlog]
    have h1 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    have h2 : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
      rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith
    linarith

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem normalizedFactors_finset_prod {R : Type*} [CommMonoidWithZero R]
    [IsCancelMulZero R] [Nontrivial R] [NormalizedGCDMonoid R] [UniqueFactorizationMonoid R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ≠ 0) :
    UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, UniqueFactorizationMonoid.normalizedFactors (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
          UniqueFactorizationMonoid.normalizedFactors_mul (hf a (Finset.mem_insert_self a s))
            (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem ideal_associated_iff_eq {R : Type*} [CommRing R] {I J : Ideal R} :
    Associated I J ↔ I = J :=
  ⟨fun ⟨u, hu⟩ => by
      have hu1 : (u : Ideal R) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
      rw [← hu, hu1, Ideal.mul_top],
   fun h => h ▸ Associated.refl I⟩

private theorem ideal_normalize_eq {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    normalize I = I :=
  ideal_associated_iff_eq.mp (normalize_associated I)

private theorem toFinset_card_eq_natCard {α : Type*} {s : Set α} (hs : s.Finite) :
    hs.toFinset.card = Nat.card s := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨x, hs.mem_toFinset.mp hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, hs.mem_toFinset.mpr hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The real Dedekind zeta function of a number field `K`, summed over norm values. -/
def realDedekindZeta (K : Type*) [Field K] [NumberField K] (s : ℝ) : ℝ :=
  ∑' n : ℕ, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s)

/-- The L-series of `dedekindZeta K` is summable for `1 < s.re`. -/
theorem dedekindZeta_LSeriesSummable (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  have htend : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / (n : ℝ))
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr 2
    have hcard_eq : Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ n ∧ I ≠ 0} =
        ∑ k ∈ Finset.Icc 1 n, Nat.card {I : Ideal (𝓞 K) // absNorm I = k} := by
      let B := (Finset.Icc 1 n).biUnion fun k =>
        (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) k).toFinset
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) fun k =>
          (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) k).toFinset := by
        intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun I h1 h2 => by
          have e1 : absNorm I = a := (Set.Finite.mem_toFinset _).mp h1
          have e2 : absNorm I = b := (Set.Finite.mem_toFinset _).mp h2
          exact hab (e1.symm.trans e2)
      have hBcard : B.card = ∑ k ∈ Finset.Icc 1 n, Nat.card {I : Ideal (𝓞 K) // absNorm I = k} := by
        rw [Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun k _ =>
          toFinset_card_eq_natCard (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) k)
      rw [← hBcard]
      have hmem : ∀ I : Ideal (𝓞 K), I ∈ B ↔ absNorm I ≤ n ∧ I ≠ 0 := by
        intro I
        simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        constructor
        · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
          exact ⟨hkn, fun h0 => by rw [h0, map_zero] at hk1; omega⟩
        · rintro ⟨hle, hne⟩
          have hpos : 1 ≤ absNorm I := Nat.pos_of_ne_zero (fun h0 => hne (absNorm_eq_zero_iff.mp h0))
          exact ⟨absNorm I, ⟨hpos, hle⟩, rfl⟩
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun ⟨I, hI⟩ => ⟨I, (hmem I).mpr hI⟩
          invFun := fun ⟨I, hI⟩ => ⟨I, (hmem I).mp hI⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hcard_pos : Nat.card {I : nonZeroDivisors (Ideal (𝓞 K)) // absNorm (I : Ideal (𝓞 K)) ≤ n} =
        Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ n ∧ I ≠ 0} := by
      refine Nat.card_congr
        { toFun := fun ⟨⟨I, hI⟩, hle⟩ => ⟨I, hle, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩
          invFun := fun ⟨I, hle, hne⟩ => ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩, hle⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact hcard_pos.trans hcard_eq
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have hdiv := htend.isBigO_one ℝ
    have h1 : (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,
        (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / (n : ℝ) * (n : ℝ)) =O[atTop]
        fun n : ℕ => (1 : ℝ) * (n : ℝ) := hdiv.mul (Asymptotics.isBigO_refl _ _)
    refine h1.congr' ?_ (Eventually.of_forall fun n => by simp)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ => Nat.cast_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1) hs
  simpa using h

/-- Summability of the real Dedekind zeta terms for `s > 1`. -/
theorem summable_realDedekindZeta_nat (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
  have h := Complex.reCLM.summable (dedekindZeta_LSeriesSummable K (s := (s : ℂ)) (by simpa using hs))
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Complex.reCLM_apply]
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term, Real.zero_rpow (by linarith : -s ≠ 0)]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcpow : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re, Real.rpow_neg hpos.le]

/-- For real `s > 1`, `realDedekindZeta K s` equals the real part of `dedekindZeta K s`. -/
theorem realDedekindZeta_eq_re (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    (dedekindZeta K (s : ℂ)).re = realDedekindZeta K s := by
  unfold dedekindZeta realDedekindZeta LSeries
  have hsum := dedekindZeta_LSeriesSummable K (s := (s : ℂ)) (by simpa using hs)
  rw [Complex.re_tsum hsum]
  congr 1; funext n
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term, Real.zero_rpow (by linarith : -s ≠ 0)]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcpow : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re, Real.rpow_neg hpos.le]

/-- Summability of `(absNorm I : ℝ) ^ (-s)` over nonzero ideals `I` of `𝓞 K` for `s > 1`. -/
theorem summable_ideal_absNorm_rpow (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun I : {I : Ideal (𝓞 K) // I ≠ 0} => (absNorm I.1 : ℝ) ^ (-s) := by
  have hsum_nat := summable_realDedekindZeta_nat K hs
  refine summable_of_sum_le (c := realDedekindZeta K s)
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun F => ?_
  let norms : Finset ℕ := F.image (fun I => absNorm I.1)
  have hgroup : ∑ I ∈ F, (absNorm I.1 : ℝ) ^ (-s) ≤
      ∑ n ∈ norms, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : {I : Ideal (𝓞 K) // I ≠ 0} => absNorm I.1)
          (fun I hI => Finset.mem_image_of_mem (fun I : {I : Ideal (𝓞 K) // I ≠ 0} => absNorm I.1) hI)]
    refine Finset.sum_le_sum fun n _ => ?_
    have hcongr : ∑ I ∈ F.filter (fun I => absNorm I.1 = n), (absNorm I.1 : ℝ) ^ (-s) =
        ((F.filter (fun I => absNorm I.1 = n)).card : ℝ) * (n : ℝ) ^ (-s) := by
      rw [Finset.sum_congr rfl (fun I hI => by rw [(Finset.mem_filter.mp hI).2]),
          Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hfin := Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
    have hcard_eq : hfin.toFinset.card = Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
      toFinset_card_eq_natCard hfin
    rw [← hcard_eq]
    have hsub : (F.filter (fun I => absNorm I.1 = n)).image Subtype.val ⊆ hfin.toFinset := by
      intro I hI
      rcases Finset.mem_image.mp hI with ⟨x, hx, rfl⟩
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    have hcard_le : (F.filter (fun I => absNorm I.1 = n)).card ≤ hfin.toFinset.card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact_mod_cast hcard_le
  exact le_trans hgroup (Summable.sum_le_tsum norms
    (fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsum_nat)

/-- `realDedekindZeta K s` equals the sum over all nonzero ideals `I` of `(absNorm I : ℝ) ^ (-s)`. -/
theorem realDedekindZeta_eq_tsum_ideals (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    realDedekindZeta K s = ∑' I : {I : Ideal (𝓞 K) // I ≠ 0}, (absNorm I.1 : ℝ) ^ (-s) := by
  have hsumI := summable_ideal_absNorm_rpow K hs
  have hsum_nat := summable_realDedekindZeta_nat K hs
  apply le_antisymm
  · -- `realDedekindZeta K s ≤ ∑' I, ...`: show every finite sum over `n ∈ S` is `≤ ∑' I`
    refine Summable.tsum_le_of_sum_le hsum_nat fun S => ?_
    let S' := S.filter (· ≠ 0)
    have hzero : ∑ n ∈ S, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) =
        ∑ n ∈ S', (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) fun n hn hnot => ?_
      have hn0 : n = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
      subst hn0; simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    rw [hzero]
    let B : Finset {I : Ideal (𝓞 K) // I ≠ 0} := S'.biUnion fun n =>
      ((Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset.filter (fun I => I ≠ 0)).attach.image
        fun x => ⟨x.1, ((Finset.mem_filter (p := fun I : Ideal (𝓞 K) => I ≠ 0)).mp x.2).2⟩
    have hBsum : ∑ n ∈ S', (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) =
        ∑ I ∈ B, (absNorm I.1 : ℝ) ^ (-s) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
        have hfin := Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
        have hinj : Set.InjOn (fun x : {I // I ∈ hfin.toFinset.filter (fun I => I ≠ 0)} =>
            (⟨x.1, ((Finset.mem_filter (p := fun I : Ideal (𝓞 K) => I ≠ 0)).mp x.2).2⟩ : {I : Ideal (𝓞 K) // I ≠ 0}))
            ↑(hfin.toFinset.filter (fun I => I ≠ 0)).attach :=
          fun a _ b _ h => Subtype.ext (by simpa using congr_arg Subtype.val h)
        rw [Finset.sum_image hinj]
        have hfilt_eq : hfin.toFinset.filter (fun I => I ≠ 0) = hfin.toFinset := by
          ext I; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, and_iff_left_iff_imp]
          intro hnorm h0; rw [h0, map_zero] at hnorm; exact hn0 hnorm.symm
        dsimp only
        rw [Finset.sum_attach (hfin.toFinset.filter (fun I => I ≠ 0)) (fun I => (absNorm I : ℝ) ^ (-s)),
            hfilt_eq]
        rw [Finset.sum_congr rfl (fun I hI => by rw [hfin.mem_toFinset.mp hI]),
            Finset.sum_const, nsmul_eq_mul, toFinset_card_eq_natCard hfin]
        rfl
      · intro n₁ _ n₂ _ hne
        exact Finset.disjoint_left.mpr fun I h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, hb, hab⟩
          have e1 : absNorm a.1 = n₁ := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp a.2).1
          have e2 : absNorm b.1 = n₂ := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp b.2).1
          have hab' : b.1 = a.1 := congr_arg Subtype.val hab
          exact hne (e1.symm.trans (hab' ▸ e2))
    rw [hBsum]
    exact Summable.sum_le_tsum B (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsumI
  · -- `∑' I, ... ≤ realDedekindZeta K s`: already proved for every finite `F` above!
    refine Summable.tsum_le_of_sum_le hsumI fun F => ?_
    let norms : Finset ℕ := F.image (fun I => absNorm I.1)
    have hgroup : ∑ I ∈ F, (absNorm I.1 : ℝ) ^ (-s) ≤
        ∑ n ∈ norms, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : {I : Ideal (𝓞 K) // I ≠ 0} => absNorm I.1)
            (fun I hI => Finset.mem_image_of_mem (fun I : {I : Ideal (𝓞 K) // I ≠ 0} => absNorm I.1) hI)]
      refine Finset.sum_le_sum fun n _ => ?_
      have hcongr : ∑ I ∈ F.filter (fun I => absNorm I.1 = n), (absNorm I.1 : ℝ) ^ (-s) =
          ((F.filter (fun I => absNorm I.1 = n)).card : ℝ) * (n : ℝ) ^ (-s) := by
        rw [Finset.sum_congr rfl (fun I hI => by rw [(Finset.mem_filter.mp hI).2]),
            Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hfin := Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
      have hcard_eq : hfin.toFinset.card = Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
        toFinset_card_eq_natCard hfin
      rw [← hcard_eq]
      have hsub : (F.filter (fun I => absNorm I.1 = n)).image Subtype.val ⊆ hfin.toFinset := by
        intro I hI
        rcases Finset.mem_image.mp hI with ⟨x, hx, rfl⟩
        exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
      have hcard_le : (F.filter (fun I => absNorm I.1 = n)).card ≤ hfin.toFinset.card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact Finset.card_le_card hsub
      exact_mod_cast hcard_le
    exact le_trans hgroup (Summable.sum_le_tsum norms
      (fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsum_nat)

/-- For any nonzero prime ideal `𝔭`, `2 ≤ absNorm 𝔭.asIdeal`. -/
theorem two_le_absNorm_prime (K : Type*) [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    2 ≤ absNorm 𝔭.asIdeal := by
  have h1 : absNorm 𝔭.asIdeal ≠ 1 := by
    intro h
    exact 𝔭.isPrime.ne_top (absNorm_eq_one_iff.mp h)
  have h0 : absNorm 𝔭.asIdeal ≠ 0 := by
    intro h
    exact 𝔭.ne_bot (absNorm_eq_zero_iff.mp h)
  omega

/-- Summability of `(absNorm 𝔭.asIdeal : ℝ) ^ (-s)` over `HeightOneSpectrum (𝓞 K)` for `s > 1`. -/
theorem summable_prime_absNorm_rpow (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) => (absNorm 𝔭.asIdeal : ℝ) ^ (-s) := by
  have hsumI := summable_ideal_absNorm_rpow K hs
  refine summable_of_sum_le (c := ∑' I : {I : Ideal (𝓞 K) // I ≠ 0}, (absNorm I.1 : ℝ) ^ (-s))
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun S => ?_
  let emb : HeightOneSpectrum (𝓞 K) → {I : Ideal (𝓞 K) // I ≠ 0} := fun 𝔭 => ⟨𝔭.asIdeal, 𝔭.ne_bot⟩
  have hemb : Function.Injective emb := fun a b h => HeightOneSpectrum.ext (congr_arg Subtype.val h)
  have hsum_eq : ∑ 𝔭 ∈ S, (absNorm 𝔭.asIdeal : ℝ) ^ (-s) =
      ∑ I ∈ S.image emb, (absNorm I.1 : ℝ) ^ (-s) := by
    rw [Finset.sum_image (fun a _ b _ h => hemb h)]
  rw [hsum_eq]
  exact Summable.sum_le_tsum (S.image emb) (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsumI

/-- Finite Euler product lower bound: for any finite set `S` of prime ideals and `s > 1`,
`∏ 𝔭 ∈ S, (1 - (absNorm 𝔭.asIdeal : ℝ) ^ (-s))⁻¹ ≤ realDedekindZeta K s`. -/
theorem finset_euler_prod_le_realDedekindZeta (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    ∏ 𝔭 ∈ S, (1 - (absNorm 𝔭.asIdeal : ℝ) ^ (-s))⁻¹ ≤ realDedekindZeta K s := by
  have hpartial : ∀ M : ℕ, ∏ 𝔭 ∈ S, ∑ e ∈ Finset.range (M + 1), ((absNorm 𝔭.asIdeal : ℝ) ^ (-s)) ^ e ≤
      realDedekindZeta K s := by
    intro M
    rw [Finset.prod_sum]
    let Φ : ((𝔭 : HeightOneSpectrum (𝓞 K)) → 𝔭 ∈ S → ℕ) → {I : Ideal (𝓞 K) // I ≠ 0} :=
      fun f => ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.asIdeal ^ (f 𝔭.1 𝔭.2), by
        rw [Finset.prod_ne_zero_iff]
        intro 𝔭 _
        exact pow_ne_zero _ 𝔭.1.ne_bot⟩
    have hΦ_inj : Set.InjOn Φ (S.pi fun _ => Finset.range (M + 1)) := by
      intro f _ g _ hfg
      have heq : ∏ 𝔭 ∈ S.attach, 𝔭.1.asIdeal ^ (f 𝔭.1 𝔭.2) =
          ∏ 𝔭 ∈ S.attach, 𝔭.1.asIdeal ^ (g 𝔭.1 𝔭.2) := congr_arg Subtype.val hfg
      funext 𝔭 h𝔭
      have hcount : ∀ h : (𝔮 : HeightOneSpectrum (𝓞 K)) → 𝔮 ∈ S → ℕ,
          (UniqueFactorizationMonoid.normalizedFactors (∏ 𝔮 ∈ S.attach, 𝔮.1.asIdeal ^ (h 𝔮.1 𝔮.2))).count
            (normalize 𝔭.asIdeal) = h 𝔭 h𝔭 := by
        intro h
        have hne : ∀ 𝔮 ∈ S.attach, 𝔮.1.asIdeal ^ (h 𝔮.1 𝔮.2) ≠ 0 :=
          fun 𝔮 _ => pow_ne_zero _ 𝔮.1.ne_bot
        rw [normalizedFactors_finset_prod S.attach _ hne]
        simp only [Multiset.count_sum', UniqueFactorizationMonoid.normalizedFactors_pow,
          Multiset.count_nsmul]
        have hirr : ∀ 𝔮 : HeightOneSpectrum (𝓞 K),
            UniqueFactorizationMonoid.normalizedFactors 𝔮.asIdeal = {normalize 𝔮.asIdeal} :=
          fun 𝔮 => UniqueFactorizationMonoid.normalizedFactors_irreducible
            (UniqueFactorizationMonoid.irreducible_iff_prime.mpr (Ideal.prime_of_isPrime 𝔮.ne_bot 𝔮.isPrime))
        simp only [hirr, Multiset.count_singleton]
        rw [Finset.sum_eq_single ⟨𝔭, h𝔭⟩]
        · simp
        · intro 𝔮 _ hne'
          have hne_as : 𝔮.1.asIdeal ≠ 𝔭.asIdeal := fun h' => hne' (Subtype.ext (HeightOneSpectrum.ext h'))
          simp [ideal_normalize_eq, hne_as.symm]
        · intro hmem; exact absurd (Finset.mem_attach S ⟨𝔭, h𝔭⟩) hmem
      rw [← hcount f, heq, hcount g]
    have hterm : ∀ f ∈ S.pi (fun _ => Finset.range (M + 1)),
        ∏ 𝔭 ∈ S.attach, ((absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) ^ (f 𝔭.1 𝔭.2) =
        (absNorm (Φ f).1 : ℝ) ^ (-s) := by
      intro f _
      simp only [Φ, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
      rw [finset_prod_rpow _ _ _ (fun 𝔭 _ => pow_nonneg (Nat.cast_nonneg _) _)]
      refine Finset.prod_congr rfl fun 𝔭 _ => ?_
      rw [← Real.rpow_natCast ((absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)),
          ← Real.rpow_natCast (absNorm 𝔭.1.asIdeal : ℝ),
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
    rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_image (f := fun I : {I : Ideal (𝓞 K) // I ≠ 0} => (absNorm I.1 : ℝ) ^ (-s)) hΦ_inj,
        realDedekindZeta_eq_tsum_ideals K hs]
    exact Summable.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (summable_ideal_absNorm_rpow K hs)
  have htend : Tendsto (fun M : ℕ =>
      ∏ 𝔭 ∈ S, ∑ e ∈ Finset.range (M + 1), ((absNorm 𝔭.asIdeal : ℝ) ^ (-s)) ^ e)
      atTop (𝓝 (∏ 𝔭 ∈ S, (1 - (absNorm 𝔭.asIdeal : ℝ) ^ (-s))⁻¹)) := by
    refine tendsto_finset_prod_real S _ _ fun 𝔭 _ => ?_
    have hlt1 : (absNorm 𝔭.asIdeal : ℝ) ^ (-s) < 1 := by
      have h2 : (2 : ℝ) ≤ (absNorm 𝔭.asIdeal : ℝ) := by exact_mod_cast two_le_absNorm_prime K 𝔭
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have h0 : 0 ≤ (absNorm 𝔭.asIdeal : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hg := hasSum_geometric_of_lt_one h0 hlt1
    have hseq := hg.tendsto_sum_nat
    exact hseq.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto htend (Eventually.of_forall hpartial)

/-- Finite Euler product upper bound: for any `M : ℕ` and `s > 1`, letting `S_M` be the finite set
of prime ideals with `absNorm ≤ M`, the sum of `(absNorm I)^(-s)` over nonzero ideals with `absNorm I ≤ M`
is bounded above by `∏ 𝔭 ∈ S_M, (1 - (absNorm 𝔭)^(-s))⁻¹`. -/
theorem sum_ideals_le_finset_euler_prod (K : Type*) [Field K] [NumberField K]
    (M : ℕ) {s : ℝ} (hs : 1 < s) :
    ∑ I ∈ (Finset.Icc 1 M).biUnion (fun n =>
        (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset),
      (absNorm I : ℝ) ^ (-s) ≤
    ∏ 𝔭 ∈ ((Finset.Icc 1 M).biUnion (fun n =>
        (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset)).filter
        (fun I => I.IsPrime),
      (1 - (absNorm 𝔭 : ℝ) ^ (-s))⁻¹ := by
  set B := (Finset.Icc 1 M).biUnion (fun n =>
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset)
  set P := B.filter (fun I => I.IsPrime)
  have hle_sum : ∑ I ∈ B, (absNorm I : ℝ) ^ (-s) ≤
      ∏ 𝔭 ∈ P, ∑ e ∈ Finset.range (M + 1), ((absNorm 𝔭 : ℝ) ^ (-s)) ^ e := by
    rw [Finset.prod_sum]
    let ψ : Ideal (𝓞 K) → ((𝔭 : Ideal (𝓞 K)) → 𝔭 ∈ P → ℕ) :=
      fun I 𝔭 _ => (UniqueFactorizationMonoid.normalizedFactors I).count (normalize 𝔭)
    have hψ_mem : ∀ I ∈ B, ψ I ∈ P.pi (fun _ => Finset.range (M + 1)) := by
      intro I hI
      rw [Finset.mem_pi]
      intro 𝔭 h𝔭
      rw [Finset.mem_range]
      have hI_mem : 1 ≤ absNorm I ∧ absNorm I ≤ M := by
        simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hI
        rcases hI with ⟨n, ⟨hn1, hnM⟩, rfl⟩; exact ⟨hn1, hnM⟩
      have hI0 : I ≠ 0 := fun h0 => by rw [h0, map_zero] at hI_mem; omega
      have h𝔭P : 𝔭.IsPrime := (Finset.mem_filter.mp h𝔭).2
      have h𝔭B : 𝔭 ∈ B := (Finset.mem_filter.mp h𝔭).1
      have h𝔭0 : 𝔭 ≠ 0 := by
        simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at h𝔭B
        rcases h𝔭B with ⟨n, ⟨hn1, _⟩, rfl⟩
        intro h0; rw [h0, map_zero] at hn1; omega
      have h2 : 2 ≤ absNorm 𝔭 := two_le_absNorm_prime K ⟨𝔭, h𝔭P, h𝔭0⟩
      have hdvd : 𝔭 ^ (ψ I 𝔭 h𝔭) ∣ I := by
        have hfac := UniqueFactorizationMonoid.prod_normalizedFactors hI0
        have hle_m : Multiset.replicate (ψ I 𝔭 h𝔭) (normalize 𝔭) ≤
            UniqueFactorizationMonoid.normalizedFactors I :=
          Multiset.le_count_iff_replicate_le.mp (le_refl _)
        have hprod_dvd : (Multiset.replicate (ψ I 𝔭 h𝔭) (normalize 𝔭)).prod ∣
            (UniqueFactorizationMonoid.normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hle_m
        rw [Multiset.prod_replicate, ideal_normalize_eq] at hprod_dvd
        exact hprod_dvd.trans hfac.dvd
      have hndvd : (absNorm 𝔭) ^ (ψ I 𝔭 h𝔭) ∣ absNorm I := by
        rw [← map_pow]; exact map_dvd absNorm hdvd
      have hle_n : (absNorm 𝔭) ^ (ψ I 𝔭 h𝔭) ≤ absNorm I := Nat.le_of_dvd (by omega) hndvd
      have h2pow : 2 ^ (ψ I 𝔭 h𝔭) ≤ (absNorm 𝔭) ^ (ψ I 𝔭 h𝔭) := Nat.pow_le_pow_left h2 _
      have hlt_pow : ψ I 𝔭 h𝔭 < 2 ^ (ψ I 𝔭 h𝔭) := Nat.lt_two_pow_self
      omega
    have hψ_prod : ∀ I ∈ B, I = ∏ 𝔭 ∈ P.attach, 𝔭.1 ^ (ψ I 𝔭.1 𝔭.2) := by
      intro I hI
      have hI_mem : 1 ≤ absNorm I ∧ absNorm I ≤ M := by
        simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hI
        rcases hI with ⟨n, ⟨hn1, hnM⟩, rfl⟩; exact ⟨hn1, hnM⟩
      have hI0 : I ≠ 0 := fun h0 => by rw [h0, map_zero] at hI_mem; omega
      have hfac := UniqueFactorizationMonoid.prod_normalizedFactors hI0
      rw [← ideal_associated_iff_eq]
      refine hfac.symm.trans ?_
      have hmemP : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors I, q ∈ P.image normalize := by
        intro q hq
        have hqirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
        have hqprime : q.IsPrime :=
          Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hqirr)
        have hqdvd : q ∣ I := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hqirr.ne_zero hI0).mpr (by
            rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hqirr, Multiset.singleton_le]
            rwa [UniqueFactorizationMonoid.normalize_normalized_factor q hq])
        have hqnorm_dvd : absNorm q ∣ absNorm I := map_dvd absNorm hqdvd
        have hqnorm_pos : 1 ≤ absNorm q := Nat.pos_of_dvd_of_pos hqnorm_dvd (by omega)
        have hqnorm_le : absNorm q ≤ M := le_trans (Nat.le_of_dvd (by omega) hqnorm_dvd) hI_mem.2
        have hqB : q ∈ B := by
          simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
          exact ⟨absNorm q, ⟨hqnorm_pos, hqnorm_le⟩, rfl⟩
        have hqP : q ∈ P := Finset.mem_filter.mpr ⟨hqB, hqprime⟩
        rw [Finset.mem_image]
        exact ⟨q, hqP, UniqueFactorizationMonoid.normalize_normalized_factor q hq⟩
      have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod =
          ∏ 𝔭 ∈ P.attach, (normalize 𝔭.1) ^ (ψ I 𝔭.1 𝔭.2) := by
        have hmult_prod : ∀ m : Multiset (Ideal (𝓞 K)), m.prod = ∏ x ∈ m.toFinset, x ^ m.count x := by
          intro m
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a m ih =>
              rw [Multiset.prod_cons, ih]
              by_cases ha : a ∈ m.toFinset
              · rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem ha,
                    ← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase m.toFinset _ ha]
                rw [Multiset.count_cons_self, pow_succ', mul_assoc]
                congr 2
                refine Finset.prod_congr rfl fun x hx => ?_
                rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
              · rw [Multiset.toFinset_cons, Finset.prod_insert ha, Multiset.count_cons_self,
                    Multiset.count_eq_zero.mpr (fun h => ha (Multiset.mem_toFinset.mpr h)), pow_one]
                congr 1
                refine Finset.prod_congr rfl fun x hx => ?_
                have hne : x ≠ a := fun h => ha (h ▸ hx)
                rw [Multiset.count_cons_of_ne hne]
        rw [hmult_prod (UniqueFactorizationMonoid.normalizedFactors I)]
        have hinj : Set.InjOn normalize (P : Set (Ideal (𝓞 K))) := fun a _ b _ h => by
          rwa [ideal_normalize_eq, ideal_normalize_eq] at h
        rw [Finset.prod_subset (s₁ := (UniqueFactorizationMonoid.normalizedFactors I).toFinset)
              (s₂ := P.image normalize)
              (fun q hq => hmemP q (Multiset.mem_toFinset.mp hq))
              (fun q _ hnot => by
                have hc : (UniqueFactorizationMonoid.normalizedFactors I).count q = 0 :=
                  Multiset.count_eq_zero.mpr (fun hm => hnot (Multiset.mem_toFinset.mpr hm))
                rw [hc, pow_zero])]
        rw [Finset.prod_image hinj, ← Finset.prod_attach]
      rw [hprod_eq]
      simp only [ideal_normalize_eq]
      exact Associated.refl _
    have hψ_inj : Set.InjOn ψ B := by
      intro I hI J hJ hEq
      rw [hψ_prod I hI, hψ_prod J hJ]
      refine Finset.prod_congr rfl fun 𝔭 _ => ?_
      rw [congr_fun (congr_fun hEq 𝔭.1) 𝔭.2]
    have hterm : ∀ I ∈ B, (absNorm I : ℝ) ^ (-s) =
        ∏ 𝔭 ∈ P.attach, ((absNorm 𝔭.1 : ℝ) ^ (-s)) ^ (ψ I 𝔭.1 𝔭.2) := by
      intro I hI
      conv_lhs => rw [hψ_prod I hI]
      simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
      rw [finset_prod_rpow _ _ _ (fun 𝔭 _ => pow_nonneg (Nat.cast_nonneg _) _)]
      refine Finset.prod_congr rfl fun 𝔭 _ => ?_
      rw [← Real.rpow_natCast ((absNorm 𝔭.1 : ℝ) ^ (-s)),
          ← Real.rpow_natCast (absNorm 𝔭.1 : ℝ),
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
    rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_image (f := fun p : (𝔭 : Ideal (𝓞 K)) → 𝔭 ∈ P → ℕ =>
            ∏ 𝔭 ∈ P.attach, ((absNorm 𝔭.1 : ℝ) ^ (-s)) ^ (p 𝔭.1 𝔭.2)) hψ_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun f hf => by rcases Finset.mem_image.mp hf with ⟨I, hI, rfl⟩; exact hψ_mem I hI)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
  refine le_trans hle_sum ?_
  have hprod_le : ∀ (S : Finset (Ideal (𝓞 K))) (f g : Ideal (𝓞 K) → ℝ),
      (∀ i ∈ S, 0 ≤ f i) → (∀ i ∈ S, f i ≤ g i) → ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
    intro S f g hf hfg
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
              (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (le_trans (hf a (Finset.mem_insert_self a S)) (hfg a (Finset.mem_insert_self a S)))
  apply hprod_le P
  · intro 𝔭 _
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  · intro 𝔭 h𝔭
    have h𝔭P : 𝔭.IsPrime := (Finset.mem_filter.mp h𝔭).2
    have h𝔭B : 𝔭 ∈ B := (Finset.mem_filter.mp h𝔭).1
    have h𝔭0 : 𝔭 ≠ 0 := by
      simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at h𝔭B
      rcases h𝔭B with ⟨n, ⟨hn1, _⟩, rfl⟩
      intro h0; rw [h0, map_zero] at hn1; omega
    have h2 : (2 : ℝ) ≤ (absNorm 𝔭 : ℝ) := by exact_mod_cast two_le_absNorm_prime K ⟨𝔭, h𝔭P, h𝔭0⟩
    have hlt1 : (absNorm 𝔭 : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have h0 : 0 ≤ (absNorm 𝔭 : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hg := hasSum_geometric_of_lt_one h0 hlt1
    exact sum_le_hasSum (Finset.range (M + 1)) (fun _ _ => pow_nonneg h0 _) hg

/-- For any number field `K`, `|Real.log (realDedekindZeta K s) - ∑' 𝔭, (absNorm 𝔭)^(-s)|`
is bounded uniformly for all `s > 1` by `2 * ∑' 𝔭, (absNorm 𝔭)^(-2)`. -/
theorem abs_log_realDedekindZeta_sub_primeSum_le (K : Type*) [Field K] [NumberField K]
    {s : ℝ} (hs : 1 < s) :
    |Real.log (realDedekindZeta K s) -
        ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)| ≤
      2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hζ_pos : 0 < realDedekindZeta K s := by
    rw [realDedekindZeta_eq_tsum_ideals K hs]
    have h1 : (1 : ℝ) ≤ ∑' I : {I : Ideal (𝓞 K) // I ≠ 0}, (absNorm I.1 : ℝ) ^ (-s) := by
      have hle := Summable.le_tsum (summable_ideal_absNorm_rpow K hs) ⟨⊤, top_ne_bot⟩
        (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      simpa using hle
    linarith
  have hprime_le : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 := by
    intro 𝔭
    have h2 : (2 : ℝ) ≤ (absNorm 𝔭.asIdeal : ℝ) := by exact_mod_cast two_le_absNorm_prime K 𝔭
    calc (absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤ (absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (absNorm 𝔭.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have hlower : ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤
      Real.log (realDedekindZeta K s) := by
    refine Summable.tsum_le_of_sum_le (summable_prime_absNorm_rpow K hs) fun S => ?_
    have heul := finset_euler_prod_le_realDedekindZeta K S hs
    have hprod_pos : 0 < ∏ 𝔭 ∈ S, (1 - (absNorm 𝔭.asIdeal : ℝ) ^ (-s))⁻¹ :=
      Finset.prod_pos fun 𝔭 _ => inv_pos.mpr (by linarith [hprime_le 𝔭])
    have hlog := Real.log_le_log hprod_pos heul
    rw [Real.log_prod (fun 𝔭 _ => ne_of_gt (inv_pos.mpr (by linarith [hprime_le 𝔭])))] at hlog
    refine le_trans ?_ hlog
    refine Finset.sum_le_sum fun 𝔭 _ => ?_
    rw [Real.log_inv]
    exact (neg_log_one_sub_bounds (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hprime_le 𝔭)).1
  have hupper : Real.log (realDedekindZeta K s) ≤
      (∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) +
      2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ) := by
    set RHS := (∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) +
      2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ)
    suffices hle_exp : realDedekindZeta K s ≤ Real.exp RHS by
      have := Real.log_le_log hζ_pos hle_exp
      rwa [Real.log_exp] at this
    have hpartial_le : ∀ M : ℕ,
        ∑ n ∈ Finset.Icc 1 M, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) ≤
        Real.exp RHS := by
      intro M
      set B := (Finset.Icc 1 M).biUnion (fun n =>
        (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset)
      set P := B.filter (fun I => I.IsPrime)
      have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) =
          ∑ I ∈ B, (absNorm I : ℝ) ^ (-s) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          have hfin := Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
          rw [Finset.sum_congr rfl (fun I hI => by rw [(Set.Finite.mem_toFinset hfin).mp hI])]
          rw [Finset.sum_const, nsmul_eq_mul, toFinset_card_eq_natCard hfin]
          rfl
        · intro n₁ _ n₂ _ hne
          exact Finset.disjoint_left.mpr fun I h1 h2 => by
            have e1 : absNorm I = n₁ := (Set.Finite.mem_toFinset _).mp h1
            have e2 : absNorm I = n₂ := (Set.Finite.mem_toFinset _).mp h2
            exact hne (e1.symm.trans e2)
      rw [hsum_eq]
      refine le_trans (sum_ideals_le_finset_euler_prod K M hs) ?_
      have hP_ne0 : ∀ 𝔭 ∈ P, 𝔭 ≠ ⊥ := by
        intro 𝔭 h𝔭 h0
        have h𝔭B : 𝔭 ∈ B := (Finset.mem_filter.mp h𝔭).1
        simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at h𝔭B
        rcases h𝔭B with ⟨n, ⟨hn1, _⟩, rfl⟩
        rw [h0, absNorm_bot] at hn1; omega
      have hprod_pos : 0 < ∏ 𝔭 ∈ P, (1 - (absNorm 𝔭 : ℝ) ^ (-s))⁻¹ :=
        Finset.prod_pos fun 𝔭 h𝔭 =>
          inv_pos.mpr (by linarith [hprime_le ⟨𝔭, (Finset.mem_filter.mp h𝔭).2, hP_ne0 𝔭 h𝔭⟩])
      rw [← Real.exp_log hprod_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_prod (fun 𝔭 h𝔭 =>
        ne_of_gt (inv_pos.mpr (by linarith [hprime_le ⟨𝔭, (Finset.mem_filter.mp h𝔭).2, hP_ne0 𝔭 h𝔭⟩])))]
      let P' : Finset (HeightOneSpectrum (𝓞 K)) := P.attach.image fun 𝔭 =>
        ⟨𝔭.1, (Finset.mem_filter.mp 𝔭.2).2, hP_ne0 𝔭.1 𝔭.2⟩
      have hlog_eq : ∑ 𝔭 ∈ P, Real.log (1 - (absNorm 𝔭 : ℝ) ^ (-s))⁻¹ =
          ∑ 𝔭 ∈ P', -Real.log (1 - (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (congr_arg HeightOneSpectrum.asIdeal h))]
        rw [← Finset.sum_attach P]
        refine Finset.sum_congr rfl fun 𝔭 _ => Real.log_inv _
      rw [hlog_eq]
      calc ∑ 𝔭 ∈ P', -Real.log (1 - (absNorm 𝔭.asIdeal : ℝ) ^ (-s))
          ≤ ∑ 𝔭 ∈ P', ((absNorm 𝔭.asIdeal : ℝ) ^ (-s) + 2 * ((absNorm 𝔭.asIdeal : ℝ) ^ (-s)) ^ 2) :=
            Finset.sum_le_sum fun 𝔭 _ =>
              (neg_log_one_sub_bounds (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hprime_le 𝔭)).2
        _ = (∑ 𝔭 ∈ P', (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) +
            2 * (∑ 𝔭 ∈ P', ((absNorm 𝔭.asIdeal : ℝ) ^ (-s)) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) +
            2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ) := by
            refine add_le_add
              (Summable.sum_le_tsum P' (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (summable_prime_absNorm_rpow K hs))
              (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            refine le_trans (Finset.sum_le_sum fun 𝔭 _ => ?_)
              (Summable.sum_le_tsum P' (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (summable_prime_absNorm_rpow K (by norm_num : (1 : ℝ) < 2)))
            have h2 : (1 : ℝ) ≤ (absNorm 𝔭.asIdeal : ℝ) := by
              have := two_le_absNorm_prime K 𝔭; exact_mod_cast (by omega : 1 ≤ absNorm 𝔭.asIdeal)
            rw [← Real.rpow_natCast ((absNorm 𝔭.asIdeal : ℝ) ^ (-s)) 2,
                ← Real.rpow_mul (by linarith)]
            exact Real.rpow_le_rpow_of_exponent_le h2 (by push_cast; linarith)
    have hsum_nat := summable_realDedekindZeta_nat K hs
    have htend := hsum_nat.hasSum.tendsto_sum_nat
    have htend' : Tendsto (fun M : ℕ =>
        ∑ n ∈ Finset.Icc 1 M, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s))
        atTop (𝓝 (realDedekindZeta K s)) := by
      refine (htend.comp (tendsto_add_atTop_nat 1)).congr fun M => ?_
      simp only [Function.comp_apply]
      rw [show Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp)]
      simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    exact le_of_tendsto htend' (Eventually.of_forall hpartial_le)
  rw [abs_le]
  have hnonneg : 0 ≤ 2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ) :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  constructor <;> linarith

end

end FODecide.FinFields
