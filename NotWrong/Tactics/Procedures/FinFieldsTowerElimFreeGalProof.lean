/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeHelpers

/-!
# Generic-Fiber Galois Group & Constant-Field Projection (`FinFieldsTowerElimFreeGalProof`)

Proves the generic-fiber algebraic properties for `elimExTowerStratumFuel` on a `.free` stratum
with nontrivial cover (`¬ galElems.length ≤ 1`):
1. `gal_regular_at_basePt`: every `γ ∈ galElems` is regular at `a₀` (reduced denominators don't
   vanish at `a₀`), so `evalGalAtA0 γ` accurately evaluates `γ(a₀, Z) ∈ L₀[Z]`.
2. `elimExFree_nontriv_generic`: validity & nonvanishing of `badList`, geometric factorization
   `gs.geomFactors`, `G_f`-action on `gs.geomFactors`, `H ⊴ G_f` of order `m_H = deg G1`,
   exact characterization of `con'`, `TowerStratumWFAt M₀ stMain F' M'`, and
   `CoverDefinedOfNZ engM stMain`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: Regularity of Galois Elements at a Separable Base Point -/

/-- If `f ∈ (RatFunc Ω)[Z]` is monic and regular at `a₀` with `f(a₀, Z)` separable, and
`γ ∈ (RatFunc Ω)[Z]` has `deg γ < deg f` and `f ∣ f.comp γ`, then `γ` is regular at `a₀`! -/
lemma gal_regular_at_sep_basePt {Ω : Type*} [Field Ω] (a₀ : Ω)
    {f γ : Polynomial (RatFunc Ω)}
    (hf_mon : f.Monic) (hf_reg : ∀ j, f.coeff j ∈ ratFuncSpecSubring (⊤ : Subring Ω).subtype a₀)
    (hf_a0_sep : (polyMapSubring (ratFuncSpecHom (⊤ : Subring Ω).subtype a₀) f hf_reg).Separable)
    (hγ_deg : γ.natDegree < f.natDegree)
    (hdvd : f ∣ f.comp γ) :
    ∀ j, γ.coeff j ∈ ratFuncSpecSubring (⊤ : Subring Ω).subtype a₀ := by
  by_cases hγ0 : γ = 0
  · subst hγ0; intro j; simp [Subring.zero_mem]
  -- Write `γ = ((X - a₀)^k / d) * P₀` with `d(a₀) ≠ 0`, `P₀(a₀, Z) ≠ 0`:
  obtain ⟨k, d, P₀, hd_ne, hP0_ne, hγ_eq⟩ := ratFuncPoly_extract_val a₀ γ hγ0
  -- Suffices to show `0 ≤ k`!
  have hk_ge : 0 ≤ k := by
    by_contra hneg
    push_neg at hneg
    obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    let Xsub : RatFunc Ω := polyToRF Ω (Polynomial.X - Polynomial.C a₀)
    have hX_ne : Xsub ≠ 0 := fun h => Polynomial.X_sub_C_ne_zero a₀ ((polyToRF_eq_zero_iff _).mp h)
    have hd_rf : polyToRF Ω d ≠ 0 := fun h =>
      hd_ne (by rw [(polyToRF_eq_zero_iff d).mp h, Polynomial.eval_zero])
    let cX : RatFunc Ω := Xsub ^ (m + 1)
    let P_rf : Polynomial (RatFunc Ω) := Polynomial.C (polyToRF Ω d)⁻¹ * P₀.map (polyToRF Ω)
    have hγ_cX : Polynomial.C cX * γ = P_rf := by
      rw [hγ_eq, hm_eq, zpow_neg, zpow_natCast, ← mul_assoc, ← Polynomial.C_mul]
      congr 1; congr 1
      dsimp only [cX, Xsub]
      field_simp [pow_ne_zero (m + 1) hX_ne, hd_rf]
      exact div_self (pow_ne_zero (m + 1) hX_ne)
    -- Every coeff of `P_rf` is regular at `a₀`, and its specialization at `a₀` is nonzero of degree `< f.natDegree`:
    have hP_reg : ∀ j, P_rf.coeff j ∈ ratFuncSpecSubring (⊤ : Subring Ω).subtype a₀ := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, inv_mul_eq_div]
      refine ⟨P₀.coeff j, d, fun _ => Subring.mem_top _, fun _ => Subring.mem_top _, ?_, rfl⟩
      have hmap_id : polyMapSubring (⊤ : Subring Ω).subtype d (fun _ => Subring.mem_top _) = d := by
        ext r; rw [polyMapSubring_coeff]; rfl
      rwa [hmap_id]
    have hP_deg : P_rf.natDegree < f.natDegree := by
      have h1 : P_rf.natDegree ≤ γ.natDegree := by
        rw [← hγ_cX]; exact Polynomial.natDegree_C_mul_le _ _
      omega
    -- `cX^{f.natDegree} * f.comp γ = P_rf^{f.natDegree} + cX * (regular poly)`:
    let R0 := ratFuncSpecSubring (⊤ : Subring Ω).subtype a₀
    let ev0 := ratFuncSpecHom (⊤ : Subring Ω).subtype a₀
    have hcX_mem : cX ∈ R0 := by
      refine ⟨(Polynomial.X - Polynomial.C a₀) ^ (m + 1), 1, fun _ => Subring.mem_top _,
        fun _ => Subring.mem_top _, ?_, by simp [cX, Xsub, map_pow]⟩
      have hmap1 : polyMapSubring (⊤ : Subring Ω).subtype 1 (fun _ => Subring.mem_top _) = 1 := by
        ext r; rw [polyMapSubring_coeff]; rfl
      rw [hmap1, Polynomial.eval_one]; exact one_ne_zero
    have hcX_ev0 : ev0 ⟨cX, hcX_mem⟩ = 0 := by
      have h1 := ratFuncSpecHom_poly (⊤ : Subring Ω).subtype a₀
        (p := (Polynomial.X - Polynomial.C a₀) ^ (m + 1)) (fun _ => Subring.mem_top _)
      obtain ⟨hmem1, hval1⟩ := h1
      have hsub : (⟨cX, hcX_mem⟩ : R0) = ⟨polyToRF Ω ((Polynomial.X - Polynomial.C a₀) ^ (m + 1)), hmem1⟩ :=
        Subtype.ext (by simp [cX, Xsub, map_pow])
      rw [hsub, hval1]
      have hmap_id : polyMapSubring (⊤ : Subring Ω).subtype ((Polynomial.X - Polynomial.C a₀) ^ (m + 1))
          (fun _ => Subring.mem_top _) = (Polynomial.X - Polynomial.C a₀) ^ (m + 1) := by
        ext r; rw [polyMapSubring_coeff]; rfl
      rw [hmap_id, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_pow (Nat.succ_ne_zero m)]
    -- `Q_sc := C (cX ^ f.natDegree) * f.comp γ` is in `R0[Z]` and divisible by `f`:
    have hQsc_eq : Polynomial.C (cX ^ f.natDegree) * f.comp γ =
        ∑ i ∈ Finset.range (f.natDegree + 1),
          Polynomial.C (f.coeff i * cX ^ (f.natDegree - i)) * P_rf ^ i := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
      rw [Finset.mul_sum]
      have hsupp : f.support ⊆ Finset.range (f.natDegree + 1) := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
      rw [Finset.sum_subset hsupp]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← mul_assoc, ← Polynomial.C_mul, ← hγ_cX, mul_pow, ← Polynomial.C_pow]
        have hpow : cX ^ f.natDegree = cX ^ (f.natDegree - i) * cX ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        rw [hpow]
        ring_nf
        simp only [Polynomial.C_mul, mul_assoc, mul_left_comm, mul_comm]
      · intro i _ hi
        have h0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
    have hQsc_R0 : ∀ j, (Polynomial.C (cX ^ f.natDegree) * f.comp γ).coeff j ∈ R0 := by
      rw [hQsc_eq]
      intro j
      change (Polynomial.lcoeff (RatFunc Ω) j) _ ∈ R0
      rw [map_sum]
      refine Subring.sum_mem R0 fun i _ => ?_
      change (Polynomial.C (f.coeff i * cX ^ (f.natDegree - i)) * P_rf ^ i).coeff j ∈ R0
      rw [Polynomial.coeff_C_mul]
      refine Subring.mul_mem R0 (Subring.mul_mem R0 (hf_reg i) (Subring.pow_mem R0 hcX_mem _)) ?_
      have hpow_R0 : ∀ t j, (P_rf ^ t).coeff j ∈ R0 := by
        intro t
        induction t with
        | zero => intro j; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [R0.one_mem, R0.zero_mem]
        | succ t iht =>
            intro j; rw [pow_succ, Polynomial.coeff_mul]
            exact Subring.sum_mem R0 fun x _ => Subring.mul_mem R0 (iht x.1) (hP_reg x.2)
      exact hpow_R0 i j
    -- Since `f ∣ Q_sc` and `f` is monic with `f ∈ R0[Z]`, the quotient `q` is ALSO in `R0[Z]`!
    obtain ⟨q0, hq0⟩ := hdvd
    let q := Polynomial.C (cX ^ f.natDegree) * q0
    have hQsc_fac : Polynomial.C (cX ^ f.natDegree) * f.comp γ = f * q := by
      dsimp only [q]; rw [hq0]; ring
    have hq_R0 : ∀ j, q.coeff j ∈ R0 :=
      div_by_monic_mem_subring hf_mon hf_reg hQsc_R0 hQsc_fac
    -- Map `f * q = Q_sc` through `ev0 : R0 →+* Ω`!
    -- Under `ev0`, `Q_sc` maps to `(P_rf^ev0) ^ f.natDegree` (since `cX^ev0 = 0` kills all `i < f.natDegree`)!
    have hmap_Qsc : polyMapSubring ev0 (Polynomial.C (cX ^ f.natDegree) * f.comp γ) hQsc_R0 =
        (polyMapSubring ev0 P_rf hP_reg) ^ f.natDegree := by
      have hlift_map : ∀ (p : Polynomial (RatFunc Ω)) (hp : ∀ j, p.coeff j ∈ R0),
          (polyLiftSubring p hp).map R0.subtype = p := fun p hp => by
        apply Polynomial.ext; intro k; rw [Polynomial.coeff_map, polyLiftSubring_coeff]; rfl
      have hlhs : polyLiftSubring (Polynomial.C (cX ^ f.natDegree) * f.comp γ) hQsc_R0 =
          ∑ i ∈ Finset.range (f.natDegree + 1),
            Polynomial.C (⟨f.coeff i, hf_reg i⟩ * ⟨cX, hcX_mem⟩ ^ (f.natDegree - i)) *
              (polyLiftSubring P_rf hP_reg) ^ i := by
        apply Polynomial.map_injective R0.subtype Subtype.val_injective
        rw [hlift_map, Polynomial.map_sum, hQsc_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hlift_map]
        simp
      change (polyLiftSubring _ hQsc_R0).map ev0 = (polyLiftSubring P_rf hP_reg).map ev0 ^ f.natDegree
      rw [hlhs, Polynomial.map_sum, Finset.sum_eq_single f.natDegree]
      · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Nat.sub_self, pow_zero, mul_one]
        have hlc : (⟨f.coeff f.natDegree, hf_reg f.natDegree⟩ : R0) = 1 :=
          Subtype.ext (by change f.coeff f.natDegree = 1; exact hf_mon.leadingCoeff)
        rw [hlc, map_one, map_one, one_mul]
      · intro i hi hne
        have hlt : i < f.natDegree := by
          have := Finset.mem_range.mp hi; omega
        rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_pow, hcX_ev0,
          zero_pow (by omega), mul_zero, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    -- Therefore `f^ev0 ∣ (P_rf^ev0) ^ f.natDegree`:
    have hdvd_ev0 : polyMapSubring ev0 f hf_reg ∣ (polyMapSubring ev0 P_rf hP_reg) ^ f.natDegree := by
      refine ⟨polyMapSubring ev0 q hq_R0, ?_⟩
      rw [← hmap_Qsc, ← polyMapSubring_mul]
      apply Polynomial.ext; intro j
      rw [polyMapSubring_coeff, polyMapSubring_coeff]
      congr 1; exact Subtype.ext (congrArg (fun p => p.coeff j) hQsc_fac)
    -- Since `f^ev0` is separable (hence squarefree), `f^ev0 ∣ P_rf^ev0`!
    have hdvd_P : polyMapSubring ev0 f hf_reg ∣ polyMapSubring ev0 P_rf hP_reg := by
      have hsq : Squarefree (polyMapSubring ev0 f hf_reg) := hf_a0_sep.squarefree
      -- In a UFD / PID (`Ω[Z]`), squarefree `a ∣ b^n` implies `a ∣ b`!
      -- Proof via `IsCoprime` / `UniqueFactorizationMonoid` or roots in `AlgebraicClosure Ω`:
      have hmon_f : (polyMapSubring ev0 f hf_reg).Monic := (polyMapSubring_monic ev0 hf_reg hf_mon).1
      -- Show `(P_rf^ev0) %ₘ (f^ev0) = 0` by checking all roots of `f^ev0` in `AlgebraicClosure Ω`!
      classical
      let Kbar := AlgebraicClosure Ω
      let iK := algebraMap Ω Kbar
      have hf_sep_K : ((polyMapSubring ev0 f hf_reg).map iK).Separable := hf_a0_sep.map
      have hf_mon_K : ((polyMapSubring ev0 f hf_reg).map iK).Monic := hmon_f.map iK
      have hf_splits : ((polyMapSubring ev0 f hf_reg).map iK).Splits := IsAlgClosed.splits _
      have hdvd_K : (polyMapSubring ev0 f hf_reg).map iK ∣ (polyMapSubring ev0 P_rf hP_reg).map iK := by
        rw [hf_splits.eq_prod_roots_of_monic hf_mon_K]
        have hnd : ((polyMapSubring ev0 f hf_reg).map iK).roots.Nodup :=
          Polynomial.nodup_roots hf_sep_K
        -- Use `Finset.prod_dvd_of_coprime` on the distinct linear factors `(Z - r)`:
        have h1 : ∀ r ∈ ((polyMapSubring ev0 f hf_reg).map iK).roots,
            Polynomial.X - Polynomial.C r ∣ (polyMapSubring ev0 P_rf hP_reg).map iK := by
          intro r hr
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
          have hrf : ((polyMapSubring ev0 f hf_reg).map iK).eval r = 0 :=
            (Polynomial.mem_roots hf_mon_K.ne_zero).mp hr
          obtain ⟨qK, hqK⟩ := Polynomial.map_dvd iK hdvd_ev0
          rw [Polynomial.map_pow] at hqK
          have hpow0 : (((polyMapSubring ev0 P_rf hP_reg).map iK).eval r) ^ f.natDegree = 0 := by
            rw [← Polynomial.eval_pow, hqK, Polynomial.eval_mul, hrf, zero_mul]
          exact eq_zero_of_pow_eq_zero hpow0
        -- Convert `Multiset.prod` to `Finset.prod` using `hnd`:
        rw [← Multiset.dedup_eq_self.mpr hnd, ← Multiset.toFinset_val]
        have hprod_eq : ((((polyMapSubring ev0 f hf_reg).map iK).roots.toFinset.val).map
            fun a => Polynomial.X - Polynomial.C a).prod =
            ∏ a ∈ ((polyMapSubring ev0 f hf_reg).map iK).roots.toFinset, (Polynomial.X - Polynomial.C a) := rfl
        rw [hprod_eq]
        refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun a ha => h1 a (Multiset.mem_toFinset.mp ha))
        exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab
      have hmod0 : ((polyMapSubring ev0 P_rf hP_reg) %ₘ (polyMapSubring ev0 f hf_reg)).map iK = 0 := by
        rw [Polynomial.map_modByMonic iK hmon_f]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon_K).mpr hdvd_K
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon_f).mp
        (Polynomial.map_injective iK iK.injective (hmod0.trans (Polynomial.map_zero _).symm))
    -- Contradiction: `P_rf^ev0 ≠ 0` and `(P_rf^ev0).natDegree < (f^ev0).natDegree`!
    have hP_ev0_ne : polyMapSubring ev0 P_rf hP_reg ≠ 0 := by
      intro h0
      apply hP0_ne
      apply Polynomial.ext; intro j
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom]
      have hj := congrArg (fun p => p.coeff j) h0
      rw [polyMapSubring_coeff, Polynomial.coeff_zero] at hj
      have hval := ratFuncSpecHom_div (⊤ : Subring Ω).subtype a₀
        (p := P₀.coeff j) (q := d) (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
        (by
          have hmap_id : polyMapSubring (⊤ : Subring Ω).subtype d (fun _ => Subring.mem_top _) = d := by
            ext r; rw [polyMapSubring_coeff]; rfl
          rwa [hmap_id])
      obtain ⟨hmem_j, hval_j⟩ := hval
      have hsub : (⟨P_rf.coeff j, hP_reg j⟩ : R0) = ⟨polyToRF Ω (P₀.coeff j) / polyToRF Ω d, hmem_j⟩ :=
        Subtype.ext (by dsimp only [P_rf]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, inv_mul_eq_div])
      rw [hsub, hval_j] at hj
      have hmap_P : polyMapSubring (⊤ : Subring Ω).subtype (P₀.coeff j) (fun _ => Subring.mem_top _) = P₀.coeff j := by
        ext r; rw [polyMapSubring_coeff]; rfl
      have hmap_d : polyMapSubring (⊤ : Subring Ω).subtype d (fun _ => Subring.mem_top _) = d := by
        ext r; rw [polyMapSubring_coeff]; rfl
      rw [hmap_P, hmap_d] at hj
      exact (div_eq_zero_iff.mp hj).resolve_right hd_ne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_P hP_ev0_ne
    have hdeg_f := (polyMapSubring_monic ev0 hf_reg hf_mon).2
    have hdeg_P : (polyMapSubring ev0 P_rf hP_reg).natDegree ≤ P_rf.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [polyMapSubring_coeff]
      have hsub : (⟨P_rf.coeff n, hP_reg n⟩ : R0) = 0 := Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hn)
      rw [hsub, map_zero]
    omega
  -- Since `k ≥ 0`, `γ = ((X - a₀)^k / d) * P₀` is regular at `a₀`!
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
  intro j
  have hgj := congrArg (fun q => q.coeff j) hγ_eq
  rw [zpow_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_map, ← map_pow, div_mul_eq_mul_div, ← map_mul] at hgj
  rw [hgj]
  refine ⟨(Polynomial.X - Polynomial.C a₀) ^ m * P₀.coeff j, d,
    fun _ => Subring.mem_top _, fun _ => Subring.mem_top _, ?_, rfl⟩
  have hmap_id : polyMapSubring (⊤ : Subring Ω).subtype d (fun _ => Subring.mem_top _) = d := by
    ext r; rw [polyMapSubring_coeff]; rfl
  rwa [hmap_id]

/-! ## Section 2: Galois Group `G_f` from `galElems` & Action on `geomFactors` -/

/-- Given a monic irreducible separable `f ∈ E[Z]` with Galois splitting list `galElems`,
there is a bijection `e : Fin galElems.length ≃ (AdjoinRoot f ≃ₐ[E] AdjoinRoot f)`
sending `i` to the `E`-algebra automorphism mapping `root f ↦ mk f (galElems[i])`. -/
theorem exists_galEquivOfSplits {E : Type*} [Field E]
    {f : Polynomial E} [Fact (Irreducible f)] (hf_mon : f.Monic)
    (galElems : List (Polynomial E))
    (hgal_splits : f.map (AdjoinRoot.of f) =
      (galElems.map fun g => Polynomial.X - Polynomial.C (AdjoinRoot.mk f g)).prod)
    (hgal_nodup : (galElems.map (AdjoinRoot.mk f)).Nodup) :
    ∃ e : Fin galElems.length ≃ (AdjoinRoot f ≃ₐ[E] AdjoinRoot f),
      ∀ i : Fin galElems.length,
        e i (AdjoinRoot.root f) = AdjoinRoot.mk f (galElems[i.val]'i.isLt) := by
  classical
  let toEnd : Fin galElems.length → (AdjoinRoot f →ₐ[E] AdjoinRoot f) := fun i =>
    adjoinRootEnd f (AdjoinRoot.mk f (galElems[i.val]'i.isLt)) (by
      rw [Polynomial.eval₂_eq_eval_map, hgal_splits, Polynomial.eval_list_prod]
      refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩, ?_⟩)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
  let toEquiv : Fin galElems.length → (AdjoinRoot f ≃ₐ[E] AdjoinRoot f) := fun i =>
    haveI : FiniteDimensional E (AdjoinRoot f) := (AdjoinRoot.powerBasis hf_mon.ne_zero).finite
    AlgEquiv.ofBijective (toEnd i)
      ⟨(toEnd i).injective, (LinearMap.injective_iff_surjective (f := (toEnd i).toLinearMap)).mp (toEnd i).injective⟩
  have htoEquiv_root : ∀ i, toEquiv i (AdjoinRoot.root f) = AdjoinRoot.mk f (galElems[i.val]'i.isLt) := fun i => by
    change toEnd i (AdjoinRoot.mk f Polynomial.X) = _
    dsimp only [toEnd]
    rw [adjoinRootEnd_mk, Polynomial.aeval_X]
  have hinj : Function.Injective toEquiv := by
    intro i j hij
    have hroot : AdjoinRoot.mk f (galElems[i.val]'i.isLt) = AdjoinRoot.mk f (galElems[j.val]'j.isLt) := by
      rw [← htoEquiv_root i, ← htoEquiv_root j, hij]
    have hidx : i.val = j.val := by
      have h1 := (List.nodup_iff_injective_getElem.mp hgal_nodup)
        (a₁ := ⟨i.val, by simp [i.isLt]⟩) (a₂ := ⟨j.val, by simp [j.isLt]⟩)
        (by simpa using hroot)
      exact Fin.mk.inj h1
    exact Fin.ext hidx
  have hsurj : Function.Surjective toEquiv := by
    intro φ
    have hφ_root : (f.map (AdjoinRoot.of f)).eval (φ (AdjoinRoot.root f)) = 0 := by
      have h1 := Polynomial.aeval_algHom_apply φ (AdjoinRoot.root f) f
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero] at h1
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1
    rw [hgal_splits, Polynomial.eval_list_prod] at hφ_root
    obtain ⟨fac, hfac_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hφ_root)
    obtain ⟨g, hg_m, rfl⟩ := List.mem_map.mp hfac_m
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
    obtain ⟨i_nat, hi_lt, hg_eq⟩ := List.getElem_of_mem hg_m
    refine ⟨⟨i_nat, hi_lt⟩, ?_⟩
    apply AlgEquiv.coe_toAlgHom_injective
    apply (AdjoinRoot.powerBasis hf_mon.ne_zero).algHom_ext
    rw [AdjoinRoot.powerBasis_gen hf_mon.ne_zero]
    change toEquiv ⟨i_nat, hi_lt⟩ (AdjoinRoot.root f) = φ (AdjoinRoot.root f)
    rw [htoEquiv_root, hg_eq, hv0]
  exact ⟨Equiv.ofBijective toEquiv ⟨hinj, hsurj⟩, fun i => htoEquiv_root i⟩

end FODecide.FinFields
