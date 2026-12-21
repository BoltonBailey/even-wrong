/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeNontrivCon

/-!
# Free Existential Elimination — Nontrivial Cover Covering & Backward (`FinFieldsTowerElimFreeNontrivSpec`)

Proves:
1. `biv_gal_action_poly_div`: exact polynomial divisibility in `R_L[X][W]` for the `cGal`-cleared
   Galois action on every geometric factor `G ∈ geomFactors`, yielding both:
   - the specialization action identity `(act g G)^ψ(x, P_g(x, w)/cGal(x)) = 0` for Chebotarev, and
   - the rational-function divisibility `H_G ∣ H_{act g G}.comp γ_K̄` in `(RatFunc K̄)[Z]` for the
     backward direction (even when `D^φ'(x₀) = 0`).
2. `elimExFree_nontriv_covering`: covering (`stMain.PointOn engM hK a` from `∀ b ∈ badList, ...`).
3. `elimExFree_nontriv_bwd`: backward direction
   (`stMain.PointOn a → (∃ x₀, st.PointOn (x₀, a) ∧ st.Holds (x₀, a)) → stMain.Holds a`).
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: Exact Cleared-Denominator Galois Action in `R_L[X][W]` -/

/-- Lift a bivariate polynomial `G ∈ L₀[X][W]` whose coefficients all lie in `R_L` to `R_L[X][W]`. -/
noncomputable def liftBivToSubring {L₀ : Type*} [Field L₀] {R_L : Subring L₀}
    (G : Polynomial (Polynomial L₀)) (hG : ∀ j k, (G.coeff j).coeff k ∈ R_L) :
    Polynomial (Polynomial R_L) :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    Polynomial.monomial j
      (∑ k ∈ Finset.range ((G.coeff j).natDegree + 1),
        Polynomial.monomial k ⟨(G.coeff j).coeff k, hG j k⟩)

lemma liftBivToSubring_map {L₀ : Type*} [Field L₀] {R_L : Subring L₀}
    (G : Polynomial (Polynomial L₀)) (hG : ∀ j k, (G.coeff j).coeff k ∈ R_L) :
    (liftBivToSubring G hG).map (Polynomial.mapRingHom R_L.subtype) = G := by
  ext j k
  dsimp only [liftBivToSubring]
  rw [Polynomial.map_sum]
  change (Polynomial.lcoeff (Polynomial L₀) j _).coeff k = _
  rw [map_sum]
  by_cases hj : j < G.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · change (((Polynomial.monomial j _).map (Polynomial.mapRingHom R_L.subtype)).coeff j).coeff k = _
      rw [Polynomial.map_monomial, Polynomial.coeff_monomial_same, Polynomial.coe_mapRingHom,
          Polynomial.map_sum]
      change Polynomial.lcoeff L₀ k _ = _
      rw [map_sum]
      by_cases hk : k < (G.coeff j).natDegree + 1
      · rw [Finset.sum_eq_single k]
        · change ((Polynomial.monomial k _).map R_L.subtype).coeff k = _
          rw [Polynomial.map_monomial, Polynomial.coeff_monomial_same]; rfl
        · intro l _ hlk
          change ((Polynomial.monomial l _).map R_L.subtype).coeff k = 0
          rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [hlk]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [Finset.sum_eq_zero (fun l hl => by
            have := Finset.mem_range.mp hl
            change ((Polynomial.monomial l _).map R_L.subtype).coeff k = 0
            rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [show l ≠ k by omega])]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro l _ hlj
      change ((Polynomial.monomial l _).map (Polynomial.mapRingHom R_L.subtype)).coeff j = 0
      rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [hlj]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero (fun l hl => by
        have := Finset.mem_range.mp hl
        change ((Polynomial.monomial l _).map (Polynomial.mapRingHom R_L.subtype)).coeff j = 0
        rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [show l ≠ j by omega]),
        Polynomial.coeff_zero]
    have h0 : G.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, Polynomial.coeff_zero]

/-- Specialize a bivariate polynomial `G ∈ L₀[X][W]` with coefficients in `R_L` along `ψ : R_L →+* Ω`. -/
noncomputable def bivMapSubring {L₀ Ω : Type*} [Field L₀] [Field Ω] {R_L : Subring L₀}
    (ψ : R_L →+* Ω) (G : Polynomial (Polynomial L₀)) (hG : ∀ j k, (G.coeff j).coeff k ∈ R_L) :
    Polynomial (Polynomial Ω) :=
  (liftBivToSubring G hG).map (Polynomial.mapRingHom ψ)

lemma bivMapSubring_coeff {L₀ Ω : Type*} [Field L₀] [Field Ω] {R_L : Subring L₀}
    (ψ : R_L →+* Ω) (G : Polynomial (Polynomial L₀)) (hG : ∀ j k, (G.coeff j).coeff k ∈ R_L)
    (j k : ℕ) :
    ((bivMapSubring ψ G hG).coeff j).coeff k = ψ ⟨(G.coeff j).coeff k, hG j k⟩ := by
  dsimp only [bivMapSubring, liftBivToSubring]
  rw [Polynomial.map_sum]
  change (Polynomial.lcoeff (Polynomial Ω) j _).coeff k = _
  rw [map_sum]
  by_cases hj : j < G.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · change (((Polynomial.monomial j _).map (Polynomial.mapRingHom ψ)).coeff j).coeff k = _
      rw [Polynomial.map_monomial, Polynomial.coeff_monomial_same, Polynomial.coe_mapRingHom,
          Polynomial.map_sum]
      change Polynomial.lcoeff Ω k _ = _
      rw [map_sum]
      by_cases hk : k < (G.coeff j).natDegree + 1
      · rw [Finset.sum_eq_single k]
        · change ((Polynomial.monomial k _).map ψ).coeff k = _
          rw [Polynomial.map_monomial, Polynomial.coeff_monomial_same]
        · intro l _ hlk
          change ((Polynomial.monomial l _).map ψ).coeff k = 0
          rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [hlk]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [Finset.sum_eq_zero (fun l hl => by
            have := Finset.mem_range.mp hl
            change ((Polynomial.monomial l _).map ψ).coeff k = 0
            rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [show l ≠ k by omega])]
        have h0 : (⟨(G.coeff j).coeff k, hG j k⟩ : R_L) = 0 :=
          Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
        rw [h0, map_zero]
    · intro l _ hlj
      change ((Polynomial.monomial l _).map (Polynomial.mapRingHom ψ)).coeff j = 0
      rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [hlj]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero (fun l hl => by
        have := Finset.mem_range.mp hl
        change ((Polynomial.monomial l _).map (Polynomial.mapRingHom ψ)).coeff j = 0
        rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [show l ≠ j by omega]),
        Polynomial.coeff_zero]
    have h0 : (⟨(G.coeff j).coeff k, hG j k⟩ : R_L) = 0 :=
      Subtype.ext (by
        change (G.coeff j).coeff k = 0
        have hGj : G.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hGj, Polynomial.coeff_zero])
    rw [h0, map_zero]

lemma bivMapSubring_monic {L₀ Ω : Type*} [Field L₀] [Field Ω] {R_L : Subring L₀}
    (ψ : R_L →+* Ω) {G : Polynomial (Polynomial L₀)} (hG : ∀ j k, (G.coeff j).coeff k ∈ R_L)
    (hmon : G.Monic) :
    (bivMapSubring ψ G hG).Monic ∧ (bivMapSubring ψ G hG).natDegree = G.natDegree := by
  have hdeg_le : (bivMapSubring ψ G hG).natDegree ≤ G.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    ext k; rw [bivMapSubring_coeff, Polynomial.coeff_zero]
    have h0 : (⟨(G.coeff j).coeff k, hG j k⟩ : R_L) = 0 :=
      Subtype.ext (by change (G.coeff j).coeff k = 0; rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero])
    rw [h0, map_zero]
  have hlc : (bivMapSubring ψ G hG).coeff G.natDegree = 1 := by
    ext k; rw [bivMapSubring_coeff]
    have h1 : G.coeff G.natDegree = 1 := hmon.leadingCoeff
    by_cases hk : k = 0
    · subst hk; simp only [Polynomial.coeff_one_zero]
      have hsub : (⟨(G.coeff G.natDegree).coeff 0, hG G.natDegree 0⟩ : R_L) = 1 :=
        Subtype.ext (by change (G.coeff G.natDegree).coeff 0 = 1; rw [h1, Polynomial.coeff_one_zero])
      rw [hsub, map_one]
    · rw [Polynomial.coeff_one, if_neg hk]
      have hsub : (⟨(G.coeff G.natDegree).coeff k, hG G.natDegree k⟩ : R_L) = 0 :=
        Subtype.ext (by change (G.coeff G.natDegree).coeff k = 0; rw [h1, Polynomial.coeff_one, if_neg hk])
      rw [hsub, map_zero]
  have hdeg_ge : G.natDegree ≤ (bivMapSubring ψ G hG).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hlc]; exact one_ne_zero)
  have hdeg : (bivMapSubring ψ G hG).natDegree = G.natDegree := le_antisymm hdeg_le hdeg_ge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]; exact hlc, hdeg⟩

lemma bivMapSubring_mul {L₀ Ω : Type*} [Field L₀] [Field Ω] {R_L : Subring L₀}
    (ψ : R_L →+* Ω) {G₁ G₂ : Polynomial (Polynomial L₀)}
    (hG₁ : ∀ j k, (G₁.coeff j).coeff k ∈ R_L) (hG₂ : ∀ j k, (G₂.coeff j).coeff k ∈ R_L)
    (hG₁₂ : ∀ j k, ((G₁ * G₂).coeff j).coeff k ∈ R_L) :
    bivMapSubring ψ (G₁ * G₂) hG₁₂ = bivMapSubring ψ G₁ hG₁ * bivMapSubring ψ G₂ hG₂ := by
  have hlift_mul : liftBivToSubring (G₁ * G₂) hG₁₂ = liftBivToSubring G₁ hG₁ * liftBivToSubring G₂ hG₂ := by
    apply Polynomial.map_injective (Polynomial.mapRingHom R_L.subtype)
      (Polynomial.map_injective R_L.subtype R_L.subtype_injective)
    rw [Polynomial.map_mul, liftBivToSubring_map, liftBivToSubring_map, liftBivToSubring_map]
  dsimp only [bivMapSubring]
  rw [hlift_mul, Polynomial.map_mul]

/-- If `G, H ∈ L₀[X][W]` have coefficients in `R_L`, `G` is monic, `c ∈ L₀[X]` has coefficients in `R_L`,
`P ∈ L₀[X][W]` has coefficients in `R_L`, and `G.map (polyToRF L₀) ∣ (H.map (polyToRF L₀)).comp (P.map (polyToRF L₀) / C (polyToRF L₀ c))`
in `(RatFunc L₀)[W]` (with `c ≠ 0`), then in `Ω[X][W]` after applying `ψ : R_L →+* Ω` (with `c^ψ ≠ 0`),
we have:
1. `((bivMapSubring ψ G hG).map (polyToRF Ω)) ∣ ((bivMapSubring ψ H hH).map (polyToRF Ω)).comp ((bivMapSubring ψ P hP).map (polyToRF Ω) * C (polyToRF Ω c_ψ)⁻¹)`
2. For any `x, w : Ω` with `c_ψ.eval x ≠ 0` and `(bivMapSubring ψ G hG).map (evalRingHom x) |>.eval w = 0`,
   `(bivMapSubring ψ H hH).map (evalRingHom x) |>.eval (((bivMapSubring ψ P hP).map (evalRingHom x)).eval w / c_ψ.eval x) = 0`. -/
lemma biv_monic_div_comp_spec {L₀ Ω : Type*} [Field L₀] [Field Ω] {R_L : Subring L₀}
    (ψ : R_L →+* Ω)
    {G H P : Polynomial (Polynomial L₀)} {c : Polynomial L₀}
    (hG : ∀ j k, (G.coeff j).coeff k ∈ R_L) (hG_mon : G.Monic)
    (hH : ∀ j k, (H.coeff j).coeff k ∈ R_L)
    (hP : ∀ j k, (P.coeff j).coeff k ∈ R_L)
    (hc : ∀ k, c.coeff k ∈ R_L) (hc_ne : c ≠ 0)
    (hdvd : G.map (polyToRF L₀) ∣
      (H.map (polyToRF L₀)).comp (Polynomial.C (polyToRF L₀ c)⁻¹ * P.map (polyToRF L₀))) :
    let G_Ω := bivMapSubring ψ G hG
    let H_Ω := bivMapSubring ψ H hH
    let P_Ω := bivMapSubring ψ P hP
    let c_Ω := polyMapSubring ψ c hc
    (c_Ω ≠ 0 →
      G_Ω.map (polyToRF Ω) ∣
        (H_Ω.map (polyToRF Ω)).comp (Polynomial.C (polyToRF Ω c_Ω)⁻¹ * P_Ω.map (polyToRF Ω))) ∧
    (∀ (x w : Ω), c_Ω.eval x ≠ 0 →
      (G_Ω.map (Polynomial.evalRingHom x)).eval w = 0 →
      (H_Ω.map (Polynomial.evalRingHom x)).eval
        (((P_Ω.map (Polynomial.evalRingHom x)).eval w) / c_Ω.eval x) = 0) := by
  let G_R := liftBivToSubring G hG
  let H_R := liftBivToSubring H hH
  let P_R := liftBivToSubring P hP
  let c_R : Polynomial R_L :=
    ∑ k ∈ Finset.range (c.natDegree + 1), Polynomial.monomial k ⟨c.coeff k, hc k⟩
  have hcR_map : c_R.map R_L.subtype = c := by
    ext k; dsimp only [c_R]; rw [Polynomial.map_sum]
    change Polynomial.lcoeff L₀ k _ = _; rw [map_sum]
    by_cases hk : k < c.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · change ((Polynomial.monomial k _).map R_L.subtype).coeff k = _
        rw [Polynomial.map_monomial, Polynomial.coeff_monomial_same]; rfl
      · intro l _ hlk
        change ((Polynomial.monomial l _).map R_L.subtype).coeff k = 0
        rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [hlk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero (fun l hl => by
          have := Finset.mem_range.mp hl
          change ((Polynomial.monomial l _).map R_L.subtype).coeff k = 0
          rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [show l ≠ k by omega])]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hcR_ψ : c_R.map ψ = polyMapSubring ψ c hc := by
    ext k; rw [Polynomial.coeff_map, polyMapSubring_coeff]
    congr 1; apply Subtype.ext
    have h1 := congrArg (fun p : Polynomial L₀ => p.coeff k) hcR_map
    rwa [Polynomial.coeff_map] at h1
  let dH := H.natDegree
  -- Build homogenized polynomial `M_R = ∑ j ≤ dH, C (H_R.coeff j * c_R^(dH - j)) * P_R^j ∈ R_L[X][W]`:
  let M_R : Polynomial (Polynomial R_L) :=
    ∑ j ∈ Finset.range (dH + 1),
      Polynomial.C (H_R.coeff j * c_R ^ (dH - j)) * P_R ^ j
  -- `G_R` is monic over `R_L[X]`:
  have hGR_mon : G_R.Monic := by
    have hmap := liftBivToSubring_map G hG
    have hinj : Function.Injective (Polynomial.mapRingHom R_L.subtype) :=
      Polynomial.map_injective R_L.subtype R_L.subtype_injective
    have hdeg : G_R.natDegree = G.natDegree := by
      rw [← hmap]; exact (Polynomial.natDegree_map_eq_of_injective hinj G_R).symm
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply hinj
    have h1 := congrArg (fun p : Polynomial (Polynomial L₀) => p.coeff G.natDegree) hmap
    rw [Polynomial.coeff_map] at h1
    exact h1.trans (hG_mon.leadingCoeff.trans (map_one _).symm)
  -- `M_R.map (polyToRF L₀ ∘ map R_L.subtype) = C (polyToRF L₀ c)^dH * (H.map polyToRF).comp (C (polyToRF c)⁻¹ * P.map polyToRF)`:
  let liftL : Polynomial R_L →+* RatFunc L₀ := (polyToRF L₀).comp (Polynomial.mapRingHom R_L.subtype)
  have hM_rf : M_R.map liftL =
      Polynomial.C ((polyToRF L₀ c) ^ dH) *
        (H.map (polyToRF L₀)).comp (Polynomial.C (polyToRF L₀ c)⁻¹ * P.map (polyToRF L₀)) := by
    have hc_rf_ne : polyToRF L₀ c ≠ 0 := mt (polyToRF_eq_zero_iff c).mp hc_ne
    dsimp only [M_R]
    rw [Polynomial.map_sum, Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    have hsub_supp : (H.map (polyToRF L₀)).support ⊆ Finset.range (dH + 1) := by
      intro j hj
      rw [Finset.mem_range]
      have h1 : j ≤ (H.map (polyToRF L₀)).natDegree := Polynomial.le_natDegree_of_mem_supp j hj
      have h2 : (H.map (polyToRF L₀)).natDegree ≤ dH := Polynomial.natDegree_map_le
      omega
    rw [Finset.sum_subset hsub_supp (fun j _ hj_not => by
      rw [Polynomial.notMem_support_iff.mp hj_not, map_zero, zero_mul]), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj_mem
    have hj : j ≤ dH := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, map_pow]
    have hHj : liftL (H_R.coeff j) = polyToRF L₀ (H.coeff j) := by
      dsimp only [liftL]; rw [RingHom.comp_apply]
      congr 1
      have h1 := congrArg (fun p : Polynomial (Polynomial L₀) => p.coeff j) (liftBivToSubring_map H hH)
      rwa [Polynomial.coeff_map] at h1
    have hP_m : P_R.map liftL = P.map (polyToRF L₀) := by
      dsimp only [liftL]; rw [← Polynomial.map_map, liftBivToSubring_map]
    have hc_m : liftL c_R = polyToRF L₀ c := by
      dsimp only [liftL]; rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, hcR_map]
    rw [hHj, hP_m, hc_m, Polynomial.coeff_map, mul_pow, ← Polynomial.C_pow]
    have hexp : polyToRF L₀ c ^ (dH - j) = polyToRF L₀ c ^ dH * ((polyToRF L₀ c)⁻¹) ^ j := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero j hc_rf_ne), ← pow_add,
          show dH - j + j = dH by omega]
    rw [hexp, map_mul, map_mul]
    ring
  -- By monic division `M_R = G_R * Q_R + R_R` in `R_L[X][W]`, show `R_R = 0`:
  set Q_R := M_R /ₘ G_R
  set R_R := M_R %ₘ G_R
  have hdiv_R : M_R = G_R * Q_R + R_R := (Polynomial.modByMonic_add_div M_R G_R).symm.trans (add_comm _ _)
  have hR_zero : R_R = 0 := by
    by_contra hR_ne
    haveI : Nontrivial R_L := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
    have hlt := Polynomial.natDegree_lt_natDegree hR_ne (Polynomial.degree_modByMonic_lt M_R hGR_mon)
    have hlift_inj : Function.Injective liftL :=
      polyToRF_injective.comp (Polynomial.map_injective R_L.subtype R_L.subtype_injective)
    have hmap_div : M_R.map liftL = G.map (polyToRF L₀) * Q_R.map liftL + R_R.map liftL := by
      have h1 := congrArg (Polynomial.map liftL) hdiv_R
      have hG_m : G_R.map liftL = G.map (polyToRF L₀) := by
        dsimp only [liftL]; rw [← Polynomial.map_map, liftBivToSubring_map]
      simpa only [Polynomial.map_add, Polynomial.map_mul, hG_m] using h1
    have hG_dvd_M : G.map (polyToRF L₀) ∣ M_R.map liftL := by
      rw [hM_rf]; exact dvd_mul_of_dvd_right hdvd _
    have hG_dvd_R : G.map (polyToRF L₀) ∣ R_R.map liftL := by
      obtain ⟨u, hu⟩ := hG_dvd_M
      exact ⟨u - Q_R.map liftL, by linear_combination hu - hmap_div⟩
    have hR_map_ne : R_R.map liftL ≠ 0 := fun h0 =>
      hR_ne (Polynomial.map_injective liftL hlift_inj (h0.trans (Polynomial.map_zero _).symm))
    have hle := Polynomial.natDegree_le_of_dvd hG_dvd_R hR_map_ne
    rw [Polynomial.natDegree_map_eq_of_injective hlift_inj] at hle
    have hG_deg : (G.map (polyToRF L₀)).natDegree = G_R.natDegree := by
      have hG_m : G_R.map liftL = G.map (polyToRF L₀) := by
        dsimp only [liftL]; rw [← Polynomial.map_map, liftBivToSubring_map]
      rw [← hG_m, Polynomial.natDegree_map_eq_of_injective hlift_inj]
    omega
  have hMR_eq : M_R = G_R * Q_R := by rw [hdiv_R, hR_zero, add_zero]
  -- Apply `Polynomial.map (Polynomial.mapRingHom ψ)` to `hMR_eq`:
  have hM_ψ : M_R.map (Polynomial.mapRingHom ψ) =
      bivMapSubring ψ G hG * Q_R.map (Polynomial.mapRingHom ψ) := by
    have := congrArg (Polynomial.map (Polynomial.mapRingHom ψ)) hMR_eq
    dsimp only [bivMapSubring]
    simpa only [Polynomial.map_mul] using this
  -- Both conclusions follow directly from `hM_ψ`!
  constructor
  · intro hcΩ_ne
    have hcΩ_rf_ne : polyToRF Ω (polyMapSubring ψ c hc) ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hcΩ_ne
    have h1 := congrArg (Polynomial.map (polyToRF Ω)) hM_ψ
    rw [Polynomial.map_mul] at h1
    -- Show LHS equals `C (polyToRF Ω c_Ω)^dH * (H_Ω.map polyToRF).comp (C (polyToRF c_Ω)⁻¹ * P_Ω.map polyToRF)`:
    have hLHS : (M_R.map (Polynomial.mapRingHom ψ)).map (polyToRF Ω) =
        Polynomial.C ((polyToRF Ω (polyMapSubring ψ c hc)) ^ dH) *
          ((bivMapSubring ψ H hH).map (polyToRF Ω)).comp
            (Polynomial.C (polyToRF Ω (polyMapSubring ψ c hc))⁻¹ * (bivMapSubring ψ P hP).map (polyToRF Ω)) := by
      dsimp only [M_R]
      rw [Polynomial.map_sum, Polynomial.map_sum, Polynomial.comp_eq_sum_left, Polynomial.sum_def]
      have hsub_supp : ((bivMapSubring ψ H hH).map (polyToRF Ω)).support ⊆ Finset.range (dH + 1) := by
        intro j hj
        rw [Finset.mem_range]
        have hle1 := Polynomial.le_natDegree_of_mem_supp j hj
        have hle2 : ((bivMapSubring ψ H hH).map (polyToRF Ω)).natDegree ≤ (bivMapSubring ψ H hH).natDegree :=
          Polynomial.natDegree_map_le
        have hle3 : (bivMapSubring ψ H hH).natDegree ≤ dH := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
          ext k; rw [bivMapSubring_coeff, Polynomial.coeff_zero]
          have h0 : (⟨(H.coeff m).coeff k, hH m k⟩ : R_L) = 0 :=
            Subtype.ext (by change (H.coeff m).coeff k = 0; rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, Polynomial.coeff_zero])
          rw [h0, map_zero]
        omega
      rw [Finset.sum_subset hsub_supp (fun j _ hj_not => by
        rw [Polynomial.notMem_support_iff.mp hj_not, map_zero, zero_mul]), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj_mem
      have hj : j ≤ dH := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          map_mul, map_pow, map_mul, map_pow, Polynomial.coe_mapRingHom, hcR_ψ]
      have hHj : (H_R.coeff j).map ψ = (bivMapSubring ψ H hH).coeff j := by
        dsimp only [bivMapSubring]; rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      rw [hHj, Polynomial.coeff_map, mul_pow, ← Polynomial.C_pow]
      have hexp : polyToRF Ω (polyMapSubring ψ c hc) ^ (dH - j) =
          polyToRF Ω (polyMapSubring ψ c hc) ^ dH * ((polyToRF Ω (polyMapSubring ψ c hc))⁻¹) ^ j := by
        rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero j hcΩ_rf_ne), ← pow_add,
            show dH - j + j = dH by omega]
      rw [hexp, map_mul, map_mul]
      dsimp only [bivMapSubring]
      ring
    rw [hLHS] at h1
    refine ⟨Polynomial.C ((polyToRF Ω (polyMapSubring ψ c hc)) ^ dH)⁻¹ *
      (Q_R.map (Polynomial.mapRingHom ψ)).map (polyToRF Ω), ?_⟩
    have hinv : Polynomial.C ((polyToRF Ω (polyMapSubring ψ c hc)) ^ dH)⁻¹ *
        Polynomial.C ((polyToRF Ω (polyMapSubring ψ c hc)) ^ dH) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero dH hcΩ_rf_ne), map_one]
    calc ((bivMapSubring ψ H hH).map (polyToRF Ω)).comp
          (Polynomial.C (polyToRF Ω (polyMapSubring ψ c hc))⁻¹ * (bivMapSubring ψ P hP).map (polyToRF Ω))
        = Polynomial.C ((polyToRF Ω (polyMapSubring ψ c hc)) ^ dH)⁻¹ *
            (Polynomial.C ((polyToRF Ω (polyMapSubring ψ c hc)) ^ dH) *
              ((bivMapSubring ψ H hH).map (polyToRF Ω)).comp
                (Polynomial.C (polyToRF Ω (polyMapSubring ψ c hc))⁻¹ * (bivMapSubring ψ P hP).map (polyToRF Ω))) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [h1]; ring
  · intro x w hc_x hG_w
    have hev := congrArg (fun q : Polynomial (Polynomial Ω) => (q.map (Polynomial.evalRingHom x)).eval w) hM_ψ
    rw [Polynomial.map_mul, Polynomial.eval_mul, hG_w, zero_mul] at hev
    -- Compute LHS:
    have hLHS : ((M_R.map (Polynomial.mapRingHom ψ)).map (Polynomial.evalRingHom x)).eval w =
        (polyMapSubring ψ c hc).eval x ^ dH *
          ((bivMapSubring ψ H hH).map (Polynomial.evalRingHom x)).eval
            (((bivMapSubring ψ P hP).map (Polynomial.evalRingHom x)).eval w / (polyMapSubring ψ c hc).eval x) := by
      dsimp only [M_R]
      rw [Polynomial.map_sum, Polynomial.map_sum]
      change (Polynomial.evalRingHom w) _ = _
      rw [map_sum]
      have hH_eval_deg : ((bivMapSubring ψ H hH).map (Polynomial.evalRingHom x)).natDegree < dH + 1 := by
        have hle1 : ((bivMapSubring ψ H hH).map (Polynomial.evalRingHom x)).natDegree ≤
            (bivMapSubring ψ H hH).natDegree := Polynomial.natDegree_map_le
        have hle2 : (bivMapSubring ψ H hH).natDegree ≤ dH := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
          ext k; rw [bivMapSubring_coeff, Polynomial.coeff_zero]
          have h0 : (⟨(H.coeff m).coeff k, hH m k⟩ : R_L) = 0 :=
            Subtype.ext (by change (H.coeff m).coeff k = 0; rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, Polynomial.coeff_zero])
          rw [h0, map_zero]
        exact Nat.lt_succ_of_le (le_trans hle1 hle2)
      rw [Polynomial.eval_eq_sum_range' (p := (bivMapSubring ψ H hH).map (Polynomial.evalRingHom x)) hH_eval_deg]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj_mem
      have hj : j ≤ dH := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      change ((Polynomial.C (H_R.coeff j * c_R ^ (dH - j)) * P_R ^ j).map (Polynomial.mapRingHom ψ) |>.map
        (Polynomial.evalRingHom x)).eval w = _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_pow, hcR_ψ]
      have hHj : (H_R.coeff j).map ψ = (bivMapSubring ψ H hH).coeff j := by
        dsimp only [bivMapSubring]; rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      rw [hHj, Polynomial.coeff_map, Polynomial.coe_evalRingHom, div_pow]
      have hexp : (polyMapSubring ψ c hc).eval x ^ (dH - j) * (polyMapSubring ψ c hc).eval x ^ j =
          (polyMapSubring ψ c hc).eval x ^ dH := by
        rw [← pow_add, show dH - j + j = dH by omega]
      have hPj : P_R.map (Polynomial.mapRingHom ψ) = bivMapSubring ψ P hP := rfl
      rw [hPj]
      field_simp [hc_x]
      rw [← hexp]; ring
    rw [hLHS] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero dH hc_x)

/-! ## Section 2: Covering Direction (`elimExFree_nontriv_covering`) -/

private lemma polyTrim_mem_orig_nt {α : Type} (K_c : CompField α) (p : Poly α) :
    ∀ c ∈ polyTrim K_c p, c ∈ p := by
  induction p with
  | nil => intro c hc; simp [polyTrim] at hc
  | cons a rest ih =>
      intro c hc
      dsimp only [polyTrim] at hc
      split_ifs at hc with h
      · simp at hc
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih c hc')

private lemma polyTrim_idem_nt {α : Type} (K_c : CompField α) (p : Poly α) :
    polyTrim K_c (polyTrim K_c p) = polyTrim K_c p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      dsimp only [polyTrim]
      cases h : ((polyTrim K_c rest).isEmpty && K_c.isZero a)
      · simp only [Bool.false_eq_true, ↓reduceIte, polyTrim, ih, h]
      · simp only [↓reduceIte, polyTrim]

private lemma elemHeightTower_le_poly {α₀ : Type} {n : ℕ} {s : TowerShape n}
    (eh : α₀ → ℕ) (p : Poly (s.Elem α₀)) {c : s.Elem α₀} (hc : c ∈ p) :
    elemHeightTower eh c ≤ polyHeightTower eh p := by
  dsimp only [polyHeightTower]
  have haux : ∀ (l : List (s.Elem α₀)) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc (elemHeightTower eh x)) init ∧
      ∀ x ∈ l, elemHeightTower eh x ≤ l.foldl (fun acc x => max acc (elemHeightTower eh x)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a tl ih =>
        intro init
        obtain ⟨h1, h2⟩ := ih (max init (elemHeightTower eh a))
        refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 x hx'
  exact (haux p 1).2 c hc

private lemma polyHeightTower_le_polyList {α₀ : Type} {n : ℕ} {s : TowerShape n}
    (eh : α₀ → ℕ) (ps : List (Poly (s.Elem α₀))) {p : Poly (s.Elem α₀)} (hp : p ∈ ps) :
    polyHeightTower eh p ≤ polyListHeightTower eh ps := by
  dsimp only [polyListHeightTower]
  have haux : ∀ (l : List (Poly (s.Elem α₀))) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc (polyHeightTower eh x)) init ∧
      ∀ x ∈ l, polyHeightTower eh x ≤ l.foldl (fun acc x => max acc (polyHeightTower eh x)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a tl ih =>
        intro init
        obtain ⟨h1, h2⟩ := ih (max init (polyHeightTower eh a))
        refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 x hx'
  exact (haux ps 1).2 p hp

private lemma elemHeightTower_le_list {α₀ : Type} {n : ℕ} {s : TowerShape n}
    (eh : α₀ → ℕ) (l : List (s.Elem α₀)) {c : s.Elem α₀} (hc : c ∈ l) :
    elemHeightTower eh c ≤ listHeightTower eh l := by
  dsimp only [listHeightTower]
  exact elemHeightTower_le_poly eh l hc

/-- Covering direction for `elimExTowerStratumFuel` on a `.free` nontrivial stratum:
if `a : Fin n → K` has a tower specialization `(R', φ')` where every `b ∈ badList` is nonzero
(when defined), and `hGS ≤ bound`, then `stMain.PointOn engM hK a`! -/
theorem elimExFree_nontriv_covering {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'}
    {nonzeros : List (RatFuncPoly (s'.Elem α₀))}
    {coverPoly : Poly (RatFuncPoly (s'.Elem α₀))}
    {galElems : List (Poly (RatFuncPoly (s'.Elem α₀)))}
    {con : List Bool}
    {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
    (hB' : TowerWF M₀ B' F' M')
    (hwf : TowerStratumWFAt M₀
      (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con)
      (RatFunc F') (ratFuncModel M'))
    (hnontriv : ¬ galElems.length ≤ 1) :
    let st : TowerStratum α₀ (n + 1) :=
      TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con
    let K' := B'.field eng.K₀
    let covTrim := polyTrim (ratFuncField K') coverPoly
    let gs := eng.geomSplit B' covTrim
    let L0 := extField K' gs.minpoly
    let df := polyDeg (ratFuncField K') covTrim
    let Fbiv := rfClearDenom K' covTrim
    let D := Fbiv.getLastD (polyOne K')
    let FmonK : Poly (Poly (s'.Elem α₀)) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K' else polyMul K' c (polyPow K' D (df - 1 - j))
    let cGal : Poly (s'.Elem α₀) :=
      galElems.foldl (fun acc γ =>
        γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) (polyPow K' D df)
    let discCov := polyResultant (ratFuncField K') covTrim (polyDeriv (ratFuncField K') covTrim)
    let D_a0 := polyEval L0 (D.map (polyC K')) gs.basePt
    let con' : List Bool :=
      match gs.geomFactors.head? with
      | none => gs.galElems.map fun _ => false
      | some G1 =>
          let G1_a0 := rfEvalBase L0 G1 gs.basePt
          let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
          let D_a0_inv := L0.inv D_a0
          let activeGals := (galElems.zip con).filterMap fun (γ, b) =>
            if b then some γ else none
          let evalGalAtA0 (γ : Poly (RatFuncPoly (s'.Elem α₀))) : Poly (Poly (s'.Elem α₀)) :=
            γ.map fun rf =>
              let g := polyGcd K' rf.num rf.den
              let num' := if polyDeg K' g == 0 then rf.num else polyDiv K' rf.num g
              let den' := if polyDeg K' g == 0 then rf.den else polyDiv K' rf.den g
              let nv := polyEval L0 (num'.map (polyC K')) gs.basePt
              let dv := polyEval L0 (den'.map (polyC K')) gs.basePt
              L0.mul nv (L0.inv dv)
          gs.galElems.map fun τ =>
            match R1.head? with
            | none => false
            | some r1 =>
                activeGals.any fun γ =>
                  let γ_a0 := evalGalAtA0 γ
                  let z1 := L0.mul D_a0_inv r1
                  let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
                  let τG1 := bivGalApply K' gs.minpoly τ G1
                  let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
                  L0.isZero (polyEval L0 τG1_a0 γr1)
    let witNorms := gs.witnesses.map fun w => polyResultant K' gs.minpoly w
    let da0Norm := polyResultant K' gs.minpoly D_a0
    let FmonL := FmonK.map fun cX => cX.map (polyC K')
    let Fmon_a0 := rfEvalBase L0 FmonL gs.basePt
    let discFa0 := polyResultant L0 Fmon_a0 (polyDeriv L0 Fmon_a0)
    let discFa0Norm := polyResultant K' gs.minpoly discFa0
    let nzLCs := nonzeros.flatMap fun u => [polyLC K' u.num, polyLC K' u.den]
    let discGS := polyResultant K' gs.minpoly (polyDeriv K' gs.minpoly)
    let gsDens := polyDenoms eng.K₀ B' gs.minpoly ++
      gs.galElems.flatMap (polyDenoms eng.K₀ B') ++
      polyDenoms eng.K₀ B' gs.basePt ++
      gs.rootsW.flatMap (polyDenoms eng.K₀ B') ++
      gs.witnesses.flatMap (polyDenoms eng.K₀ B') ++
      gs.geomFactors.flatMap (fun G => G.flatMap (fun p => p.flatMap (polyDenoms eng.K₀ B'))) ++
      nonzeros.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
      coverPoly.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
      galElems.flatMap (fun γ => γ.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den)) ++
      polyDenoms eng.K₀ B' D ++
      polyDenoms eng.K₀ B' discCov.num ++ polyDenoms eng.K₀ B' discCov.den ++
      polyDenoms eng.K₀ B' cGal
    let badList := (discGS :: da0Norm :: discFa0Norm ::
      polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
      elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
      elemDenoms eng.K₀ B' discFa0Norm ++
      witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++ gsDens ++
      towerDenoms eng.K₀ B').filter
      fun c => !K'.isZero c
    let stMain : TowerStratum α₀ n := {
      shape := s', tower := B', nonzeros := badList,
      coverPoly := gs.minpoly, galElems := gs.galElems, con := con'
    }
    let hGS1 := max (max (towerStratumHeight eng.elemHeight st) (elemHeightTower eng.elemHeight discGS))
      (max (max (polyHeightTower eng.elemHeight gs.basePt) (polyListHeightTower eng.elemHeight gs.rootsW))
           (max (polyListHeightTower eng.elemHeight gs.witnesses) (listHeightTower eng.elemHeight witNorms)))
    let hGS2 := max (max (max (elemHeightTower eng.elemHeight da0Norm) (elemHeightTower eng.elemHeight discFa0Norm))
                         (max (polyHeightTower eng.elemHeight cGal) (polyHeightTower eng.elemHeight D)))
      (max (max (polyHeightTower eng.elemHeight discCov.num) (polyHeightTower eng.elemHeight discCov.den))
           (max (polyHeightTower eng.elemHeight gs.minpoly) (polyListHeightTower eng.elemHeight gs.galElems)))
    let hGF := gs.geomFactors.foldl
      (fun acc G => max acc (G.foldl (fun a2 p => max a2 (polyListHeightTower eng.elemHeight p)) 1)) 1
    let hGS := max (max hGS1 hGS2) hGF
    ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      hGS ≤ bound → ∀ (a : Fin n → K) (x₀ : K),
        TowerDefinedAt engM hK (.free B') (Fin.cons x₀ a) →
        ∀ {R' : Subring F'} {φ' : R' →+* K}, TowerSpec engM hK hB' a R' φ' →
          (∀ b ∈ badList, ElemDefinedAt engM hK B' a b →
            ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0) →
          stMain.PointOn engM hK a := by
  intro st K' covTrim gs L0 df Fbiv D FmonK cGal discCov D_a0 con' witNorms da0Norm FmonL
    Fmon_a0 discFa0 discFa0Norm nzLCs discGS gsDens badList stMain hGS1 hGS2 hGF hGS
    K _ _ bound hK hh_bound a x₀ hdef_free R' φ' hsp' hbad_nz
  obtain ⟨hm_v, hm_irred, G1, eG, eL, act, H, hH_norm, hG1_head, hG1_mem, heG, heL,
    hact_one, hact_mul, hact_mem, hact_trans, hact_comm, hH_iff, hH_card, hact_root,
    hcon'_iff, hstMain_wf, hstMain_cov, htd_sub, hbad_ok⟩ :=
    elimExFree_nontriv_con_and_wf engM hB' hwf hnontriv
  have hdef_B' : TowerDefinedAt engM hK B' a := hdef_free
  -- Helper: any valid element of height `≤ bound` whose `elemDenoms` are in `badList` is `ElemDefinedAt`:
  have hdef_of_denoms : ∀ (e : s'.Elem α₀), M'.valid e → elemHeightTower eng.elemHeight e ≤ bound →
      (∀ d ∈ elemDenoms eng.K₀ B' e, d ∈ badList) → ElemDefinedAt engM hK B' a e := by
    intro e he hh hd_in
    rcases elemDefinedAt_or_exists_denom_zero hsp' e he hh with hdef | ⟨d, hd, hd_def, _, hd0⟩
    · exact hdef
    · obtain ⟨_, hd_ne⟩ := hbad_nz d (hd_in d hd) hd_def
      exact absurd hd0 hd_ne
  have hmem_bad : ∀ d, M'.valid d → M'.toF d ≠ 0 →
      d ∈ (discGS :: da0Norm :: discFa0Norm ::
        polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
        elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
        elemDenoms eng.K₀ B' discFa0Norm ++
        witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++ gsDens ++
        towerDenoms eng.K₀ B') → d ∈ badList := by
    intro d hdv hdz hmem
    refine List.mem_filter.mpr ⟨hmem, ?_⟩
    have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv).not.mpr hdz)
    change (!K'.isZero d) = true; rw [hz]; rfl
  -- Heights of `st` components:
  have hst_h : towerStratumHeight eng.elemHeight st ≤ bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_bound)))
  -- Helper for `gsDens` sub-lists:
  have hgsDens_in : ∀ d, M'.valid d → M'.toF d ≠ 0 → d ∈ gsDens → d ∈ badList := fun d hdv hdz hmem =>
    hmem_bad d hdv hdz (List.mem_append_left _ (List.mem_append_right _ hmem))
  have hpoly_def_of_gsDens : ∀ p : Poly (s'.Elem α₀), M'.PolyValid p → polyHeightTower eng.elemHeight p ≤ bound →
      (∀ d ∈ polyDenoms eng.K₀ B' p, d ∈ gsDens) →
      ∀ c ∈ p, ElemDefinedAt engM hK B' a c := by
    intro p hp hph hden c hc
    refine hdef_of_denoms c (hp c hc) (le_trans (elemHeightTower_le_poly eng.elemHeight p hc) hph) fun d hd => ?_
    have hdv := elemDenoms_valid hB' c (hp c hc) d hd
    exact hgsDens_in d hdv.1 hdv.2 (hden d (List.mem_flatMap.mpr ⟨c, hc, hd⟩))
  -- Establish `ElemDefinedAt` for each polynomial whose denoms are in `gsDens`:
  have hm_def : ∀ c ∈ gs.minpoly, ElemDefinedAt engM hK B' a c :=
    hpoly_def_of_gsDens gs.minpoly hm_v
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) hh_bound)))))
      (fun d hd => by simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; left; left; left; left; left; exact hd)
  have hgal_def : ∀ g ∈ gs.galElems, ∀ c ∈ g, ElemDefinedAt engM hK B' a c := fun g hg =>
    hpoly_def_of_gsDens g (hstMain_wf.gal_valid g hg).1
      (le_trans (polyHeightTower_le_polyList eng.elemHeight gs.galElems hg)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) hh_bound))))))
      (fun d hd => by
        simp only [gsDens, List.mem_append]
        left; left; left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨g, hg, hd⟩)
  -- `discGS` is defined and nonzero:
  have hdiscGS_v : M'.valid discGS :=
    (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v (M'.polyValid_deriv hm_v)).1
  have hdiscGS_h : elemHeightTower eng.elemHeight discGS ≤ bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_bound)))
  have hdiscGS_def : ElemDefinedAt engM hK B' a discGS :=
    hdef_of_denoms discGS hdiscGS_v hdiscGS_h fun d hd => by
      have hdv := elemDenoms_valid hB' discGS hdiscGS_v d hd
      exact hmem_bad d hdv.1 hdv.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))))))))))))))
  -- All elements of `badList` are defined and nonzero:
  have hnz_pt : ∀ b ∈ badList,
      ElemDefinedAt engM hK B' a b ∧ ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0 := by
    intro b hb
    have hb_def : ElemDefinedAt engM hK B' a b := by
      have hbv := (hbad_ok b hb).1
      -- Every `b ∈ badList` is either one of the main elements (whose denoms are in `badList`) or a denom of one!
      have hb1 := (List.mem_filter.mp hb).1
      -- Helper: if `e` is defined & valid, every `d ∈ elemDenoms e` is defined!
      have hden_def : ∀ (e : s'.Elem α₀), M'.valid e → ElemDefinedAt engM hK B' a e →
          ∀ d ∈ elemDenoms eng.K₀ B' e, ElemDefinedAt engM hK B' a d := fun e he hde d hd =>
        (elemDenoms_of_elemDefinedAt hsp' e he hde d hd).1
      -- Helper for `polyLC`: if every coeff of `p` is defined and `M'.polyToF p ≠ 0`, `polyLC K' p` is defined:
      have hlc_def : ∀ (p : Poly (s'.Elem α₀)), M'.PolyValid p → (∀ c ∈ p, ElemDefinedAt engM hK B' a c) →
          M'.toF (polyLC K' p) ≠ 0 → ElemDefinedAt engM hK B' a (polyLC K' p) := by
        intro p hp hp_def hlc_ne
        have hp_nz : M'.polyToF p ≠ 0 := by
          intro h0; apply hlc_ne
          have ht0 : polyTrim K' p = [] := by
            have := M'.polyToF_trim hp; rw [h0] at this
            by_contra hne
            have hlen := polyTrim_length_eq_natDegree_add_one_gen M' hp
            cases ht : polyTrim K' p with
            | nil => exact hne ht
            | cons x tl =>
                -- If `polyTrim K' p = x :: tl`, last coeff is nonzero, contradicting `polyToF (polyTrim K' p) = 0`:
                have ht_id := polyTrim_idem_nt K' p
                rw [ht] at ht_id this
                -- Check last element of `x :: tl`:
                have hlast : ∀ (a : s'.Elem α₀) (l : Poly (s'.Elem α₀)),
                    polyTrim K' (a :: l) = a :: l → M'.PolyValid (a :: l) → M'.polyToF (a :: l) ≠ 0 := by
                  intro a l
                  induction l generalizing a with
                  | nil =>
                      intro ht1 hv1 h01
                      dsimp only [polyTrim] at ht1
                      have hz : K'.isZero a = false := by
                        by_cases h : K'.isZero a = true
                        · simp [h] at ht1
                        · exact Bool.eq_false_iff.mpr h
                      have ha0 : M'.toF a = 0 := by
                        have := congrArg (fun q : Polynomial F' => q.coeff 0) h01
                        simpa [CompFieldModel.polyToF] using this
                      exact Bool.noConfusion (hz.symm.trans ((M'.isZero_iff (hv1 a (List.mem_cons_self ..))).mpr ha0))
                  | cons y tl' ih =>
                      intro ht1 hv1 h01
                      have htl_trim : polyTrim K' (y :: tl') = y :: tl' := by
                        have ht1' : (if (polyTrim K' (y :: tl')).isEmpty && K'.isZero a then []
                            else a :: polyTrim K' (y :: tl')) = a :: y :: tl' := ht1
                        by_cases h : ((polyTrim K' (y :: tl')).isEmpty && K'.isZero a) = true
                        · rw [if_pos h] at ht1'; cases ht1'
                        · rw [if_neg h] at ht1'; exact (List.cons.inj ht1').2
                      have htl_ne := ih y htl_trim (fun c hc => hv1 c (List.mem_cons_of_mem _ hc))
                      apply htl_ne
                      ext k
                      have := congrArg (fun q : Polynomial F' => q.coeff (k + 1)) h01
                      simpa [CompFieldModel.polyToF] using this
                exact hlast x tl ht_id (ht ▸ M'.polyValid_trim hp) this
          dsimp only [polyLC]; rw [ht0]; exact M'.toF_zero
        have hmem : polyLC K' p ∈ p := by
          have h1 := polyLC_mem_polyTrim M' hp hp_nz
          have h2 := polyTrim_mem_orig_nt K' p _ h1
          simpa [polyLC, polyTrim_idem_nt] using h2
        exact hp_def _ hmem
      -- Now establish `ElemDefinedAt` for all remaining polynomials in `hGS`:
      have hcov_deg2 : 2 ≤ ((ratFuncModel M').polyToF coverPoly).natDegree := by
        have hlen : galElems.length = ((ratFuncModel M').polyToF coverPoly).natDegree := hwf.gal_length
        omega
      obtain ⟨_, _, hD_v, hD_ne, _, _, _, _, _, _⟩ :=
        fmonK_scale_and_degD M' hwf.cover_valid hwf.cover_monic hwf.cover_irred hcov_deg2
      have htrim_v := (ratFuncModel M').polyValid_trim hwf.cover_valid
      have hdiscCov_v := ((ratFuncModel M').polyResultant_spec
        (algebraMap (RatFunc F') (AlgebraicClosure (RatFunc F'))) htrim_v
        ((ratFuncModel M').polyValid_deriv htrim_v)).1
      have hcGal_v := (cGal_divisibility M' D df hD_v hD_ne galElems
        (fun γ hγ => (hwf.gal_valid γ hγ).1)).1
      have hD_def : ∀ c ∈ D, ElemDefinedAt engM hK B' a c :=
        hpoly_def_of_gsDens D hD_v
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_bound)))))
          (fun d hd => by simp only [gsDens, List.mem_append]; left; left; left; right; exact hd)
      have hdiscCov_num_def : ∀ c ∈ discCov.num, ElemDefinedAt engM hK B' a c :=
        hpoly_def_of_gsDens discCov.num hdiscCov_v.1
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_bound)))))
          (fun d hd => by simp only [gsDens, List.mem_append]; left; left; right; exact hd)
      have hdiscCov_den_def : ∀ c ∈ discCov.den, ElemDefinedAt engM hK B' a c :=
        hpoly_def_of_gsDens discCov.den hdiscCov_v.2.1
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_bound)))))
          (fun d hd => by simp only [gsDens, List.mem_append]; left; right; exact hd)
      have hcGal_def : ∀ c ∈ cGal, ElemDefinedAt engM hK B' a c :=
        hpoly_def_of_gsDens cGal hcGal_v
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_bound)))))
          (fun d hd => by simp only [gsDens, List.mem_append]; right; exact hd)
      have hda0Norm_v : M'.valid da0Norm := by
        haveI : Fact (Irreducible (M'.polyToF gs.minpoly)) := ⟨hm_irred⟩
        have hgs_spec := engM.geomSplit_spec hB' covTrim htrim_v
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_monic)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_irred)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_sep)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hcov_deg2)
        obtain ⟨hm_v', hm_irred', hm_mon', _, _, _, _, _, ha0_v', _, _, _, _, _, _, _⟩ := hgs_spec
        have hDL : (M'.extFieldModel gs.minpoly hm_v').PolyValid (D.map (polyC K')) := by
          intro c hc; rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
          exact ⟨M'.polyValid_C (hD_v x hx), Or.inr (by
            rw [M'.polyToF_C (hD_v x hx), Polynomial.natDegree_C]
            by_contra h0; have h0' : (M'.polyToF gs.minpoly).natDegree = 0 := by omega
            exact hm_irred'.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon' h0']; exact isUnit_one))⟩
        exact (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v'
          ((M'.extFieldModel gs.minpoly hm_v').polyToF_eval hDL ha0_v').2.1).1
      have hda0Norm_def : ElemDefinedAt engM hK B' a da0Norm := by
        refine hdef_of_denoms da0Norm hda0Norm_v
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_bound))))) fun d hd => ?_
        have hdv := elemDenoms_valid hB' da0Norm hda0Norm_v d hd
        exact hmem_bad d hdv.1 hdv.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hd)))))))
      have hdiscFa0Norm_v : M'.valid discFa0Norm := by
        have hgs_spec := engM.geomSplit_spec hB' covTrim htrim_v
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_monic)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_irred)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_sep)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hcov_deg2)
        obtain ⟨hm_v', hm_irred', hm_mon', _, _, _, _, _, ha0_v', _, _, _, _, _, _, _⟩ := hgs_spec
        haveI : Fact (Irreducible (M'.polyToF gs.minpoly)) := ⟨hm_irred'⟩
        obtain ⟨_, _, _, _, hFmonK_v, _, _, _, _, _⟩ :=
          fmonK_scale_and_degD M' hwf.cover_valid hwf.cover_monic hwf.cover_irred hcov_deg2
        have hFmonL_v := (liftBivToExt_spec M' hm_v' hm_mon' FmonK hFmonK_v).1
        have hFa0_v := (rfEvalBase_spec (M'.extFieldModel gs.minpoly hm_v') hFmonL_v ha0_v').1
        have hdisc_v := ((M'.extFieldModel gs.minpoly hm_v').polyResultant_spec
          (algebraMap (AdjoinRoot (M'.polyToF gs.minpoly)) (AlgebraicClosure (AdjoinRoot (M'.polyToF gs.minpoly))))
          hFa0_v ((M'.extFieldModel gs.minpoly hm_v').polyValid_deriv hFa0_v)).1
        exact (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v' hdisc_v.1).1
      have hdiscFa0Norm_def : ElemDefinedAt engM hK B' a discFa0Norm := by
        refine hdef_of_denoms discFa0Norm hdiscFa0Norm_v
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_bound))))) fun d hd => ?_
        have hdv := elemDenoms_valid hB' discFa0Norm hdiscFa0Norm_v d hd
        exact hmem_bad d hdv.1 hdv.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hd))))))
      -- Also `witNorms`, `gs.basePt`, `gs.rootsW`, `gs.witnesses`, `gs.geomFactors`, `nonzeros`, `coverPoly`, `galElems`:
      have hgs_all_v : (M'.PolyValid gs.basePt) ∧ (∀ r ∈ gs.rootsW, M'.PolyValid r) ∧
          (∀ w ∈ gs.witnesses, M'.PolyValid w) ∧
          (∀ G ∈ gs.geomFactors, ∀ p ∈ G, ∀ q ∈ p, M'.PolyValid q) := by
        have hgs_spec := engM.geomSplit_spec hB' covTrim htrim_v
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_monic)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_irred)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_sep)
          (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hcov_deg2)
        have htrim_idem : polyTrim (ratFuncField K') covTrim = covTrim := by
          have haux : ∀ p : Poly (RatFuncPoly (s'.Elem α₀)),
              polyTrim (ratFuncField K') (polyTrim (ratFuncField K') p) = polyTrim (ratFuncField K') p := by
            intro p; induction p with
            | nil => rfl
            | cons a tl ih =>
                dsimp only [polyTrim]
                cases h : ((polyTrim (ratFuncField K') tl).isEmpty && (ratFuncField K').isZero a)
                · simp only [Bool.false_eq_true, ↓reduceIte, polyTrim, ih, h]
                · simp only [↓reduceIte, polyTrim]
          exact haux coverPoly
        dsimp only at hgs_spec; rw [htrim_idem] at hgs_spec
        obtain ⟨hm_v', hm_irred', hm_mon', _, _, _, _, _, ha0_v', hroots_v', hroots_nd', _, _, hFmonL_a0', hgf_eq', hwit_eq'⟩ := hgs_spec
        haveI : Fact (Irreducible (M'.polyToF gs.minpoly)) := ⟨hm_irred'⟩
        obtain ⟨hdf_eq, _, _, _, hFmonK_v, hFmonK_mon, hFmonK_deg, _, _, _⟩ :=
          fmonK_scale_and_degD M' hwf.cover_valid hwf.cover_monic hwf.cover_irred hcov_deg2
        obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M' hm_v' hm_mon' FmonK hFmonK_v
        have hFmonL_mon : ((M'.extFieldModel gs.minpoly hm_v').bivToF FmonL).Monic := by
          rw [hFmonL_eq]; exact hFmonK_mon.map _
        have hFmonL_deg : ((M'.extFieldModel gs.minpoly hm_v').bivToF FmonL).natDegree = df := by
          rw [hFmonL_eq, hFmonK_mon.natDegree_map, hFmonK_deg]
        have hgf_spec := (M'.extFieldModel gs.minpoly hm_v').geomFactor_spec.{0, 0} hFmonL_v hFmonL_mon
          (by rw [hFmonL_deg]; have : df = ((ratFuncModel M').polyToF coverPoly).natDegree := hdf_eq; omega)
          ha0_v' hroots_v' hroots_nd' hFmonL_a0'
        rw [← hgf_eq'] at hgf_spec
        refine ⟨ha0_v'.1, fun r hr => (hroots_v' r hr).1, fun w hw => ?_, fun G hG p hp q hq => (hgf_spec.1 G hG).1 p hp q hq |>.1⟩
        rw [hwit_eq', hG1_head] at hw
        exact (ostrowskiWitnesses_valid_nonzero (M'.extFieldModel gs.minpoly hm_v')
          (hgf_spec.1 G1 hG1_mem).1 ha0_v' hroots_v' w hw).1.1
      have hwitNorm_def : ∀ wn ∈ witNorms, ElemDefinedAt engM hK B' a wn := by
        intro wn hwn
        rcases List.mem_map.mp hwn with ⟨w, hw, rfl⟩
        have hwv : M'.valid (polyResultant K' gs.minpoly w) :=
          (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v (hgs_all_v.2.2.1 w hw)).1
        refine hdef_of_denoms _ hwv
          (le_trans (elemHeightTower_le_list eng.elemHeight witNorms hwn)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_bound)))))) fun d hd => ?_
        have hdv := elemDenoms_valid hB' _ hwv d hd
        exact hmem_bad d hdv.1 hdv.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨polyResultant K' gs.minpoly w, hwn, hd⟩)))))
      -- `st` height bounds for `nonzeros`, `coverPoly`, `galElems`:
      have hfold_max : ∀ {α : Type} (f : α → ℕ) (l : List α) (init : ℕ),
          init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
          ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init := by
        intro α f l; induction l with
        | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
        | cons a tl ih =>
            intro init; obtain ⟨ha, hb⟩ := ih (max init (f a))
            refine ⟨le_trans (le_max_left _ _) ha, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_trans (le_max_right _ _) ha
            · exact hb x hx'
      have hfold_mono : ∀ {α : Type} (f : α → ℕ) (l : List α) {i₁ i₂ : ℕ}, i₁ ≤ i₂ →
          l.foldl (fun acc x => max acc (f x)) i₁ ≤ l.foldl (fun acc x => max acc (f x)) i₂ := by
        intro α f l; induction l with
        | nil => intro _ _ h; exact h
        | cons a tl ih => intro _ _ h; exact ih (max_le_max_right _ h)
      have hrf_h : ∀ (u : RatFuncPoly (s'.Elem α₀)),
          elemHeightTower (s := .free s') eng.elemHeight u ≤ bound →
          polyHeightTower eng.elemHeight u.num ≤ bound ∧ polyHeightTower eng.elemHeight u.den ≤ bound := by
        intro u hu
        have hnum_le : polyHeightTower eng.elemHeight u.num ≤ elemHeightTower (s := .free s') eng.elemHeight u :=
          (hfold_max _ u.den _).1
        have hden_le : polyHeightTower eng.elemHeight u.den ≤ elemHeightTower (s := .free s') eng.elemHeight u :=
          hfold_mono _ u.den (hfold_max _ u.num 1).1
        exact ⟨le_trans hnum_le hu, le_trans hden_le hu⟩
      have hst_nz_h : ∀ u ∈ nonzeros,
          polyHeightTower eng.elemHeight u.num ≤ bound ∧ polyHeightTower eng.elemHeight u.den ≤ bound := by
        intro u hu
        have h1 : elemHeightTower (s := .free s') eng.elemHeight u ≤ towerStratumHeight eng.elemHeight st := by
          dsimp only [towerStratumHeight, st]
          exact le_trans ((hfold_max _ nonzeros _).2 u hu)
            (le_trans (le_max_left _ _) (hfold_max _ galElems _).1)
        exact hrf_h u (le_trans h1 hst_h)
      have hst_cov_h : ∀ u ∈ coverPoly,
          polyHeightTower eng.elemHeight u.num ≤ bound ∧ polyHeightTower eng.elemHeight u.den ≤ bound := by
        intro u hu
        have h1 : elemHeightTower (s := .free s') eng.elemHeight u ≤ towerStratumHeight eng.elemHeight st := by
          dsimp only [towerStratumHeight, st]
          have hcov_mem : elemHeightTower (s := .free s') eng.elemHeight u ≤
              polyHeightTower (s := .free s') eng.elemHeight coverPoly := by
            dsimp only [polyHeightTower]
            exact (hfold_max _ coverPoly 1).2 u hu
          exact le_trans hcov_mem (le_trans (le_max_right _ _) (hfold_max _ galElems _).1)
        exact hrf_h u (le_trans h1 hst_h)
      have hst_gal_h : ∀ γ ∈ galElems, ∀ u ∈ γ,
          polyHeightTower eng.elemHeight u.num ≤ bound ∧ polyHeightTower eng.elemHeight u.den ≤ bound := by
        intro γ hγ u hu
        have h1 : elemHeightTower (s := .free s') eng.elemHeight u ≤ towerStratumHeight eng.elemHeight st := by
          dsimp only [towerStratumHeight, st]
          have hγ_mem : elemHeightTower (s := .free s') eng.elemHeight u ≤
              polyHeightTower (s := .free s') eng.elemHeight γ := by
            dsimp only [polyHeightTower]
            exact (hfold_max _ γ 1).2 u hu
          exact le_trans hγ_mem ((hfold_max _ galElems _).2 γ hγ)
        exact hrf_h u (le_trans h1 hst_h)
      have hnz_num_def : ∀ u ∈ nonzeros, ∀ c ∈ u.num, ElemDefinedAt engM hK B' a c := fun u hu =>
        hpoly_def_of_gsDens u.num (hwf.nonzeros_valid u hu).1 (hst_nz_h u hu).1 fun d hd => by
          simp only [gsDens, List.mem_append]; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hd⟩
      have hnz_den_def : ∀ u ∈ nonzeros, ∀ c ∈ u.den, ElemDefinedAt engM hK B' a c := fun u hu =>
        hpoly_def_of_gsDens u.den (hwf.nonzeros_valid u hu).2.1 (hst_nz_h u hu).2 fun d hd => by
          simp only [gsDens, List.mem_append]; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hd⟩
      have hcov_num_def : ∀ u ∈ coverPoly, ∀ c ∈ u.num, ElemDefinedAt engM hK B' a c := fun u hu =>
        hpoly_def_of_gsDens u.num (hwf.cover_valid u hu).1 (hst_cov_h u hu).1 fun d hd => by
          simp only [gsDens, List.mem_append]; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hd⟩
      have hcov_den_def : ∀ u ∈ coverPoly, ∀ c ∈ u.den, ElemDefinedAt engM hK B' a c := fun u hu =>
        hpoly_def_of_gsDens u.den (hwf.cover_valid u hu).2.1 (hst_cov_h u hu).2 fun d hd => by
          simp only [gsDens, List.mem_append]; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hd⟩
      have hgal_num_def : ∀ γ ∈ galElems, ∀ u ∈ γ, ∀ c ∈ u.num, ElemDefinedAt engM hK B' a c := fun γ hγ u hu =>
        hpoly_def_of_gsDens u.num ((hwf.gal_valid γ hγ).1 u hu).1 (hst_gal_h γ hγ u hu).1 fun d hd => by
          simp only [gsDens, List.mem_append]; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨γ, hγ, List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hd⟩⟩
      have hgal_den_def : ∀ γ ∈ galElems, ∀ u ∈ γ, ∀ c ∈ u.den, ElemDefinedAt engM hK B' a c := fun γ hγ u hu =>
        hpoly_def_of_gsDens u.den ((hwf.gal_valid γ hγ).1 u hu).2.1 (hst_gal_h γ hγ u hu).2 fun d hd => by
          simp only [gsDens, List.mem_append]; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨γ, hγ, List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hd⟩⟩
      have hbasePt_def : ∀ c ∈ gs.basePt, ElemDefinedAt engM hK B' a c :=
        hpoly_def_of_gsDens gs.basePt hgs_all_v.1
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_bound)))))
          (fun d hd => by simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; left; left; left; right; exact hd)
      have hroots_def : ∀ r ∈ gs.rootsW, ∀ c ∈ r, ElemDefinedAt engM hK B' a c := fun r hr =>
        hpoly_def_of_gsDens r (hgs_all_v.2.1 r hr)
          (le_trans (polyHeightTower_le_polyList eng.elemHeight gs.rootsW hr)
            (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_bound))))))
          (fun d hd => by
            simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨r, hr, hd⟩)
      have hwits_def : ∀ w ∈ gs.witnesses, ∀ c ∈ w, ElemDefinedAt engM hK B' a c := fun w hw =>
        hpoly_def_of_gsDens w (hgs_all_v.2.2.1 w hw)
          (le_trans (polyHeightTower_le_polyList eng.elemHeight gs.witnesses hw)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_bound))))))
          (fun d hd => by
            simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨w, hw, hd⟩)
      have hgf_h : ∀ G ∈ gs.geomFactors, ∀ p ∈ G, ∀ q ∈ p, polyHeightTower eng.elemHeight q ≤ bound := by
        intro G hG p hp q hq
        have hfold_inner : ∀ (ps : List (Poly (Poly (s'.Elem α₀)))) (init : ℕ),
            init ≤ ps.foldl (fun a2 r => max a2 (polyListHeightTower eng.elemHeight r)) init ∧
            ∀ r ∈ ps, polyListHeightTower eng.elemHeight r ≤
              ps.foldl (fun a2 r => max a2 (polyListHeightTower eng.elemHeight r)) init := by
          intro ps; induction ps with
          | nil => intro _; exact ⟨le_rfl, fun _ h => by simp at h⟩
          | cons r tl ih =>
              intro init; obtain ⟨h1, h2⟩ := ih (max init (polyListHeightTower eng.elemHeight r))
              refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_trans (le_max_right _ _) h1
              · exact h2 x hx'
        have hfold_outer : ∀ (Gs : List (Poly (Poly (Poly (s'.Elem α₀))))) (init : ℕ),
            init ≤ Gs.foldl (fun acc H => max acc (H.foldl (fun a2 r => max a2 (polyListHeightTower eng.elemHeight r)) 1)) init ∧
            ∀ H ∈ Gs, H.foldl (fun a2 r => max a2 (polyListHeightTower eng.elemHeight r)) 1 ≤
              Gs.foldl (fun acc H => max acc (H.foldl (fun a2 r => max a2 (polyListHeightTower eng.elemHeight r)) 1)) init := by
          intro Gs; induction Gs with
          | nil => intro _; exact ⟨le_rfl, fun _ h => by simp at h⟩
          | cons H tl ih =>
              intro init; obtain ⟨h1, h2⟩ := ih (max init (H.foldl (fun a2 r => max a2 (polyListHeightTower eng.elemHeight r)) 1))
              refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_trans (le_max_right _ _) h1
              · exact h2 x hx'
        exact le_trans (polyHeightTower_le_polyList eng.elemHeight p hq)
          (le_trans ((hfold_inner G 1).2 p hp)
            (le_trans ((hfold_outer gs.geomFactors 1).2 G hG) (le_trans (le_max_right _ _) hh_bound)))
      have hgf_def : ∀ G ∈ gs.geomFactors, ∀ p ∈ G, ∀ q ∈ p, ∀ c ∈ q, ElemDefinedAt engM hK B' a c :=
        fun G hG p hp q hq =>
          hpoly_def_of_gsDens q (hgs_all_v.2.2.2 G hG p hp q hq) (hgf_h G hG p hp q hq) fun d hd => by
            simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨G, hG, List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨q, hq, hd⟩⟩⟩
      -- Case-split on `hb1`:
      simp only [witNorms, nzLCs, gsDens, polyDenoms, List.mem_append, List.mem_cons, List.mem_flatMap,
        List.mem_map, List.not_mem_nil, or_false] at hb1
      rcases hb1 with (((((((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | hd1) | hd2) | hd3) |
        ⟨w, hw, rfl⟩) | ⟨wn, ⟨w0, hw0, rfl⟩, hd⟩) | ⟨u, hu, hlc⟩) | hgsD) | htd))
      · exact hdiscGS_def
      · exact hda0Norm_def
      · exact hdiscFa0Norm_def
      · exact hlc_def D hD_v hD_def (hbad_ok _ hb).2
      · exact hlc_def discCov.num hdiscCov_v.1 hdiscCov_num_def (hbad_ok _ hb).2
      · exact hlc_def discCov.den hdiscCov_v.2.1 hdiscCov_den_def (hbad_ok _ hb).2
      · exact hlc_def cGal hcGal_v hcGal_def (hbad_ok _ hb).2
      · exact hden_def discGS hdiscGS_v hdiscGS_def b hd1
      · exact hden_def da0Norm hda0Norm_v hda0Norm_def b hd2
      · exact hden_def discFa0Norm hdiscFa0Norm_v hdiscFa0Norm_def b hd3
      · exact hwitNorm_def _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
      · exact hden_def _ (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v (hgs_all_v.2.2.1 w0 hw0)).1
          (hwitNorm_def _ (List.mem_map.mpr ⟨w0, hw0, rfl⟩)) b hd
      · rcases hlc with rfl | rfl
        · exact hlc_def u.num (hwf.nonzeros_valid u hu).1 (hnz_num_def u hu) (hbad_ok _ hb).2
        · exact hlc_def u.den (hwf.nonzeros_valid u hu).2.1 (hnz_den_def u hu) (hbad_ok _ hb).2
      · rcases hgsD with (((((((((((⟨c, hc, h1⟩ | ⟨g, hg, c, hc, h2⟩) | ⟨c, hc, h3⟩) | ⟨r, hr, c, hc, h4⟩) |
          ⟨w, hw, c, hc, h5⟩) | ⟨G, hG, p, hp, q, hq, c, hc, h6⟩) | ⟨u, hu, h7⟩) | ⟨u, hu, h8⟩) |
          ⟨γ, hγ, u, hu, h9⟩) | ⟨c, hc, h10⟩) | ⟨c, hc, h11⟩) | ⟨c, hc, h12⟩) | ⟨c, hc, h13⟩
        · exact hden_def c (hm_v c hc) (hm_def c hc) b h1
        · exact hden_def c ((hstMain_wf.gal_valid g hg).1 c hc) (hgal_def g hg c hc) b h2
        · exact hden_def c (hgs_all_v.1 c hc) (hbasePt_def c hc) b h3
        · exact hden_def c (hgs_all_v.2.1 r hr c hc) (hroots_def r hr c hc) b h4
        · exact hden_def c (hgs_all_v.2.2.1 w hw c hc) (hwits_def w hw c hc) b h5
        · exact hden_def c (hgs_all_v.2.2.2 G hG p hp q hq c hc) (hgf_def G hG p hp q hq c hc) b h6
        · rcases h7 with ⟨c, hc, h7a⟩ | ⟨c, hc, h7b⟩
          · exact hden_def c ((hwf.nonzeros_valid u hu).1 c hc) (hnz_num_def u hu c hc) b h7a
          · exact hden_def c ((hwf.nonzeros_valid u hu).2.1 c hc) (hnz_den_def u hu c hc) b h7b
        · rcases h8 with ⟨c, hc, h8a⟩ | ⟨c, hc, h8b⟩
          · exact hden_def c ((hwf.cover_valid u hu).1 c hc) (hcov_num_def u hu c hc) b h8a
          · exact hden_def c ((hwf.cover_valid u hu).2.1 c hc) (hcov_den_def u hu c hc) b h8b
        · rcases h9 with ⟨c, hc, h9a⟩ | ⟨c, hc, h9b⟩
          · exact hden_def c (((hwf.gal_valid γ hγ).1 u hu).1 c hc) (hgal_num_def γ hγ u hu c hc) b h9a
          · exact hden_def c (((hwf.gal_valid γ hγ).1 u hu).2.1 c hc) (hgal_den_def γ hγ u hu c hc) b h9b
        · exact hden_def c (hD_v c hc) (hD_def c hc) b h10
        · exact hden_def c (hdiscCov_v.1 c hc) (hdiscCov_num_def c hc) b h11
        · exact hden_def c (hdiscCov_v.2.1 c hc) (hdiscCov_den_def c hc) b h12
        · exact hden_def c (hcGal_v c hc) (hcGal_def c hc) b h13
      · exact towerDenoms_defined_of_towerDefinedAt hsp' hdef_B' b htd
    exact ⟨hb_def, hbad_nz b hb hb_def⟩
  -- Finally, `gs.minpoly^φ'` is separable because `discGS ∈ badList` is nonzero under `φ'`!
  have hm_R' : ∀ j, (M'.polyToF gs.minpoly).coeff j ∈ R' := poly_mem_subring_of_defined hsp' hm_def
  have hm_deg_pos : 1 ≤ (M'.polyToF gs.minpoly).natDegree := by
    by_contra h0
    have h0' : (M'.polyToF gs.minpoly).natDegree = 0 := by omega
    exact hm_irred.not_isUnit (by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hstMain_wf.cover_monic h0']; exact isUnit_one)
  have hdiscGS_ne_F' : M'.toF discGS ≠ 0 := by
    have hm_top : ∀ j, (M'.polyToF gs.minpoly).coeff j ∈ (⊤ : Subring F') := fun _ => Subring.mem_top _
    obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff (⊤ : Subring F').subtype hm_v
      hstMain_wf.cover_monic hm_deg_pos hm_top
    have hsep_top : (polyMapSubring (⊤ : Subring F').subtype (M'.polyToF gs.minpoly) hm_top).Separable := by
      have heq : polyMapSubring (⊤ : Subring F').subtype (M'.polyToF gs.minpoly) hm_top =
          M'.polyToF gs.minpoly := by
        ext k; rw [polyMapSubring_coeff]; rfl
      rw [heq]; exact hstMain_wf.cover_sep
    exact hiff.mpr hsep_top
  have hdiscGS_mem_bad : discGS ∈ badList :=
    hmem_bad discGS hdiscGS_v hdiscGS_ne_F' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_self ..))))))))
  obtain ⟨_, hdiscGS_R', hdiscGS_φ_ne⟩ := hnz_pt discGS hdiscGS_mem_bad
  have hm_sep_K : (polyMapSubring φ' (M'.polyToF gs.minpoly) hm_R').Separable := by
    obtain ⟨_, hres_R', hiff⟩ := polyResultant_deriv_sep_iff φ' hm_v hstMain_wf.cover_monic hm_deg_pos hm_R'
    exact hiff.mp hdiscGS_φ_ne
  exact ⟨F', inferInstance, M', hB', R', φ', hsp', hnz_pt, hm_def, hgal_def, hm_R', hm_sep_K⟩

end FODecide.FinFields
