/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeGalProof
public import NotWrong.Tactics.Procedures.FinFieldsTowerElimAlgNontrivProof

/-!
# Galois Action on Geometric Factors (`FinFieldsTowerElimFreeActionProof`)

Proves `geomFactor_gal_action`: for a monic irreducible separable `f ∈ (RatFunc F')[Z]` with
Galois group `G_f := AdjoinRoot f ≃ₐ[RatFunc F'] AdjoinRoot f`, monicized bivariate model
`Fmon ∈ F'[X][W]` (`W = D(X) * Z`), and geometrically irreducible factorization
`Fmon = ∏ G_i` over `L₀ = AdjoinRoot m`:
1. `Gal(L₀ / F')` acts transitively on `geomFactors`.
2. `G_f` acts transitively on `geomFactors` (`act (g * h) G = act h (act g G)`),
   commuting with `Gal(L₀ / F')`.
3. The stabilizer `H := { g : G_f | act g G₁ = G₁ }` is a normal subgroup `H ⊴ G_f` of order
   `Fintype.card H = G₁.natDegree`.
4. For any conjugacy-closed subset `Con ⊆ G_f`, the projected set
   `{ τ ∈ Gal(L₀ / F') | ∃ g ∈ Con, τ(G₁) = act g G₁ }` is conjugacy-closed in `Gal(L₀ / F')`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-- Helper: lift a ring homomorphism `ι : A →+* B` between fields to `RatFunc A →+* RatFunc B`. -/
noncomputable def ratFuncMapRingHom {A B : Type*} [Field A] [Field B] (ι : A →+* B) :
    RatFunc A →+* RatFunc B :=
  IsFractionRing.lift (g := (algebraMap (Polynomial B) (RatFunc B)).comp (Polynomial.mapRingHom ι))
    ((IsFractionRing.injective (Polynomial B) (RatFunc B)).comp (Polynomial.map_injective ι ι.injective))

lemma ratFuncMapRingHom_polyToRF {A B : Type*} [Field A] [Field B] (ι : A →+* B)
    (p : Polynomial A) :
    ratFuncMapRingHom ι (polyToRF A p) = polyToRF B (p.map ι) :=
  IsFractionRing.lift_algebraMap _ p

/-- A monic irreducible polynomial `G ∈ L₀[X][W]` remains irreducible in `(RatFunc L₀)[W]`. -/
lemma monic_irred_to_ratFunc {L₀ : Type*} [Field L₀] {G : Polynomial (Polynomial L₀)}
    (hG_mon : G.Monic) (hG_irred : Irreducible G) :
    Irreducible (G.map (polyToRF L₀)) :=
  (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hG_mon.isPrimitive).mp hG_irred

/-- Evaluation of `Fmon(X, D(X) * Z)` as `D(X)^df * f(X, Z)` in `(RatFunc L₀)[Z]`,
transporting roots `w` of `Fmon` to roots `w / D` of `f`. -/
lemma scaleZ_eval_eq {E : Type*} [Field E] {Fmon f : Polynomial E} {D : E} (hD : D ≠ 0)
    (hscale : Fmon.comp (Polynomial.C D * Polynomial.X) = Polynomial.C (D ^ f.natDegree) * f)
    {Ω : Type*} [Field Ω] (ι : E →+* Ω) (w : Ω) :
    (Fmon.map ι).eval w = 0 ↔ (f.map ι).eval (w / ι D) = 0 := by
  have hD_ne : ι D ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors ι ι.injective (mem_nonZeroDivisors_of_ne_zero hD)
  have h1 := congrArg (Polynomial.map ι) hscale
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, map_pow] at h1
  have h2 := congrArg (Polynomial.eval (w / ι D)) h1
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_div_cancel₀ w hD_ne, Polynomial.eval_mul, Polynomial.eval_C] at h2
  rw [h2, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero _ hD_ne), fun h => Or.inr h⟩

/-- Two monic irreducibles in `E[W]` where one divides the other are equal. -/
private lemma eq_of_monic_irred_dvd {E : Type*} [Field E] {p q : Polynomial E}
    (hp_mon : p.Monic) (hp_irr : Irreducible p) (hq_mon : q.Monic) (hq_irr : Irreducible q)
    (hdvd : p ∣ q) : p = q := by
  obtain ⟨r, hr⟩ := hdvd
  rcases hq_irr.isUnit_or_isUnit hr with hu | hu
  · exact absurd hu hp_irr.not_isUnit
  · exact Polynomial.eq_of_monic_of_associated hp_mon hq_mon ⟨hu.unit, hr.symm⟩

/-- In a PID `E[W]`, if `p` is monic irreducible and divides a product of monic irreducibles
`l.prod`, then `p ∈ l`. -/
lemma mem_of_dvd_list_prod_monic_irred {E : Type*} [Field E]
    {p : Polynomial E} (hp_mon : p.Monic) (hp_irred : Irreducible p)
    {l : List (Polynomial E)} (hl : ∀ q ∈ l, q.Monic ∧ Irreducible q)
    (hdvd : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil =>
      rw [List.prod_nil] at hdvd
      exact absurd (isUnit_of_dvd_one hdvd) hp_irred.not_isUnit
  | cons q tl ih =>
      rw [List.prod_cons] at hdvd
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irred).dvd_or_dvd hdvd with h1 | h2
      · have hq := hl q (List.mem_cons_self ..)
        rw [eq_of_monic_irred_dvd hp_mon hp_irred hq.1 hq.2 h1]
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h2)

/-- Two polynomials in `L₀[X][W]` with the same image in `(RatFunc L₀)[W]` are equal. -/
lemma biv_eq_of_map_polyToRF_eq {L₀ : Type*} [Field L₀] {G₁ G₂ : Polynomial (Polynomial L₀)}
    (h : G₁.map (polyToRF L₀) = G₂.map (polyToRF L₀)) : G₁ = G₂ :=
  Polynomial.map_injective (polyToRF L₀) polyToRF_injective h

/-- An irreducible polynomial over a field is separable iff its derivative is nonzero. -/
private lemma irred_separable_iff_deriv_ne_zero {E : Type*} [Field E] {p : Polynomial E}
    (hp : Irreducible p) : p.Separable ↔ Polynomial.derivative p ≠ 0 := by
  constructor
  · intro hsep h0
    have hcop : IsCoprime p (Polynomial.derivative p) := hsep
    rw [h0, isCoprime_zero_right] at hcop
    exact hp.not_isUnit hcop
  · intro hne
    change IsCoprime p (Polynomial.derivative p)
    refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt := Polynomial.natDegree_derivative_lt hp.natDegree_pos.ne'
    omega

/-- Galois fixed-element descent for `AdjoinRoot m` when `m` is monic, irreducible, separable, and splits. -/
private lemma adjoinRoot_fixed_mem_range_pure {F' : Type} [Field F']
    {m : Polynomial F'} [Fact (Irreducible m)] (hm_mon : m.Monic) (hm_sep : m.Separable)
    (hm_splits : (m.map (AdjoinRoot.of m)).Splits)
    {x : AdjoinRoot m} (hfix : ∀ σ : AdjoinRoot m ≃ₐ[F'] AdjoinRoot m, σ x = x) :
    ∃ c : F', AdjoinRoot.of m c = x := by
  haveI : FiniteDimensional F' (AdjoinRoot m) := (AdjoinRoot.powerBasis hm_mon.ne_zero).finite
  haveI : IsSplittingField F' (AdjoinRoot m) m :=
    ⟨hm_splits, by
      rw [eq_top_iff]; intro y _
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
      rw [← AdjoinRoot.aeval_eq]
      have hmem : AdjoinRoot.root m ∈ m.rootSet (AdjoinRoot m) := by
        rw [Polynomial.mem_rootSet_of_ne hm_mon.ne_zero, Polynomial.aeval_def,
            AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
      have hle : Algebra.adjoin F' {AdjoinRoot.root m} ≤
          Algebra.adjoin F' (m.rootSet (AdjoinRoot m)) :=
        Algebra.adjoin_le fun z hz => Algebra.subset_adjoin (by rw [Set.mem_singleton_iff.mp hz]; exact hmem)
      exact hle (Polynomial.aeval_mem_adjoin_singleton F' (AdjoinRoot.root m))⟩
  haveI : IsGalois F' (AdjoinRoot m) := IsGalois.of_separable_splitting_field hm_sep
  have hx : x ∈ IntermediateField.fixedField (⊤ : Subgroup (AdjoinRoot m ≃ₐ[F'] AdjoinRoot m)) :=
    fun ⟨σ, _⟩ => hfix σ
  have hff := IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F' (AdjoinRoot m))
  have htop : IntermediateField.fixingSubgroup (⊥ : IntermediateField F' (AdjoinRoot m)) = ⊤ :=
    eq_top_iff.mpr fun σ _ => fun ⟨y, hy⟩ => by
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy; exact σ.commutes c
  rw [htop] at hff
  rw [hff] at hx
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx
  exact ⟨c, hc⟩

set_option maxHeartbeats 600000 in
/-- **Main Algebraic Theorem for Free Nontrivial Cover**. -/
theorem geomFactor_gal_action {F' : Type} [Field F']
    {m : Polynomial F'} [hFactM : Fact (Irreducible m)] (hm_mon : m.Monic) (hm_sep : m.Separable)
    (hm_splits : (m.map (AdjoinRoot.of m)).Splits)
    {f : Polynomial (RatFunc F')} [hFactF : Fact (Irreducible f)] (hf_mon : f.Monic)
    (hf_sep : f.Separable)
    (hf_splits : (f.map (AdjoinRoot.of f)).Splits)
    {D : Polynomial F'} (hD_ne : D ≠ 0)
    {Fmon : Polynomial (Polynomial F')} (hFmon_mon : Fmon.Monic)
    (hscale : (Fmon.map (polyToRF F')).comp (Polynomial.C (polyToRF F' D) * Polynomial.X) =
      Polynomial.C ((polyToRF F' D) ^ f.natDegree) * f)
    {geomFactors : List (Polynomial (Polynomial (AdjoinRoot m)))}
    (hgeom_all : ∀ G ∈ geomFactors, G.Monic ∧ 1 ≤ G.natDegree ∧
      ∀ (Ω : Type) [Field Ω] (ι : AdjoinRoot m →+* Ω),
        Irreducible (G.map (Polynomial.mapRingHom ι)))
    (hgeom_prod : geomFactors.prod = Fmon.map (Polynomial.mapRingHom (AdjoinRoot.of m)))
    (hgeom_nodup : geomFactors.Nodup)
    {G₁ : Polynomial (Polynomial (AdjoinRoot m))} (hG₁_mem : G₁ ∈ geomFactors) :
    let L₀ := AdjoinRoot m
    let G_f := (AdjoinRoot f ≃ₐ[RatFunc F'] AdjoinRoot f)
    let i₀ := AdjoinRoot.of m
    let iRF : RatFunc F' →+* RatFunc L₀ := ratFuncMapRingHom i₀
    let liftW : Polynomial (Polynomial L₀) → Polynomial (RatFunc L₀) := Polynomial.map (polyToRF L₀)
    ∃ (act : G_f → Polynomial (Polynomial L₀) → Polynomial (Polynomial L₀))
      (H : Subgroup G_f),
      H.Normal ∧
      (∀ g : G_f, g ∈ H ↔ act g G₁ = G₁) ∧
      (haveI : FiniteDimensional (RatFunc F') (AdjoinRoot f) := (AdjoinRoot.powerBasis hf_mon.ne_zero).finite
       haveI : Fintype G_f := Fintype.ofFinite G_f
       haveI : DecidablePred (· ∈ H) := Classical.decPred _
       Fintype.card H = G₁.natDegree) ∧
      (∀ G ∈ geomFactors, act 1 G = G) ∧
      (∀ g h : G_f, ∀ G ∈ geomFactors, act (g * h) G = act h (act g G)) ∧
      (∀ g : G_f, ∀ G ∈ geomFactors, act g G ∈ geomFactors) ∧
      (∀ (τ : L₀ ≃ₐ[F'] L₀) (G : Polynomial (Polynomial L₀)), G ∈ geomFactors →
        G.map (Polynomial.mapRingHom τ.toRingHom) ∈ geomFactors) ∧
      (∀ (τ : L₀ ≃ₐ[F'] L₀) (g : G_f) (G : Polynomial (Polynomial L₀)), G ∈ geomFactors →
        (act g G).map (Polynomial.mapRingHom τ.toRingHom) =
          act g (G.map (Polynomial.mapRingHom τ.toRingHom))) ∧
      (∀ G ∈ geomFactors, ∃ τ : L₀ ≃ₐ[F'] L₀, G₁.map (Polynomial.mapRingHom τ.toRingHom) = G) ∧
      (∀ G ∈ geomFactors, ∃ g : G_f, act g G₁ = G) ∧
      (∀ (g : G_f) (G : Polynomial (Polynomial L₀)), G ∈ geomFactors →
        ∀ (γ : Polynomial (RatFunc F')),
          g (AdjoinRoot.root f) = AdjoinRoot.mk f γ →
          ∀ (Ω : Type) [Field Ω] (ι : RatFunc L₀ →+* Ω) (w : Ω),
            ((liftW G).map ι).eval w = 0 →
            ((liftW (act g G)).map ι).eval
              (ι (polyToRF L₀ (D.map i₀)) *
                ((γ.map (ι.comp iRF)).eval (w / ι (polyToRF L₀ (D.map i₀))))) = 0) ∧
      (∀ (Con : G_f → Prop), (∀ g h : G_f, Con g → Con (h⁻¹ * g * h)) →
        ∀ (τ₁ τ₂ σ : L₀ ≃ₐ[F'] L₀), τ₂ = σ * τ₁ * σ⁻¹ →
          (∃ g : G_f, Con g ∧ G₁.map (Polynomial.mapRingHom τ₁.toRingHom) = act g G₁) →
          (∃ g : G_f, Con g ∧ G₁.map (Polynomial.mapRingHom τ₂.toRingHom) = act g G₁)) := by
  classical
  let L₀ := AdjoinRoot m
  let G_f := (AdjoinRoot f ≃ₐ[RatFunc F'] AdjoinRoot f)
  let i₀ : F' →+* L₀ := AdjoinRoot.of m
  let iRF : RatFunc F' →+* RatFunc L₀ := ratFuncMapRingHom i₀
  let liftW : Polynomial (Polynomial L₀) → Polynomial (RatFunc L₀) := Polynomial.map (polyToRF L₀)
  let D_L : RatFunc L₀ := polyToRF L₀ (D.map i₀)
  haveI : FiniteDimensional F' L₀ := (AdjoinRoot.powerBasis hm_mon.ne_zero).finite
  haveI : FiniteDimensional (RatFunc F') (AdjoinRoot f) := (AdjoinRoot.powerBasis hf_mon.ne_zero).finite
  have hD_L_ne : D_L ≠ 0 := by
    intro h0
    have h1 := (polyToRF_eq_zero_iff (D.map i₀)).mp h0
    exact hD_ne (Polynomial.map_injective i₀ i₀.injective (h1.trans (Polynomial.map_zero _).symm))
  have hDL_eq : iRF (polyToRF F' D) = D_L := ratFuncMapRingHom_polyToRF i₀ D
  have hsc_L : (((Fmon.map (polyToRF F')).map iRF).comp (Polynomial.C D_L * Polynomial.X)) =
      Polynomial.C (D_L ^ (f.map iRF).natDegree) * f.map iRF := by
    have h1 := congrArg (Polynomial.map iRF) hscale
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, map_pow, hDL_eq, ← hf_mon.natDegree_map iRF] at h1
    exact h1
  -- `Fmon` in `(RatFunc F')[W]` is irreducible:
  have hFmon_irred_F' : Irreducible (Fmon.map (polyToRF F')) := by
    have hD_rf : polyToRF F' D ≠ 0 := fun h => hD_ne ((polyToRF_eq_zero_iff D).mp h)
    let eScale : Polynomial (RatFunc F') ≃ₐ[RatFunc F'] Polynomial (RatFunc F') :=
      AlgEquiv.ofAlgHom
        (Polynomial.aeval (Polynomial.C (polyToRF F' D) * Polynomial.X))
        (Polynomial.aeval (Polynomial.C (polyToRF F' D)⁻¹ * Polynomial.X))
        (Polynomial.algHom_ext (by
          simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
            Polynomial.aeval_mul, Polynomial.aeval_C]
          change Polynomial.C (polyToRF F' D)⁻¹ * (Polynomial.C (polyToRF F' D) * Polynomial.X) = Polynomial.X
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_rf, map_one, one_mul]))
        (Polynomial.algHom_ext (by
          simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
            Polynomial.aeval_mul, Polynomial.aeval_C]
          change Polynomial.C (polyToRF F' D) * (Polynomial.C (polyToRF F' D)⁻¹ * Polynomial.X) = Polynomial.X
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hD_rf, map_one, one_mul]))
    have he_apply : eScale (Fmon.map (polyToRF F')) =
        Polynomial.C ((polyToRF F' D) ^ f.natDegree) * f := by
      change Polynomial.aeval (Polynomial.C (polyToRF F' D) * Polynomial.X) (Fmon.map (polyToRF F')) = _
      rw [Polynomial.aeval_def]
      exact hscale
    have hirr_rhs : Irreducible (Polynomial.C ((polyToRF F' D) ^ f.natDegree) * f) :=
      (Associated.irreducible_iff (associated_unit_mul_left _ _
        (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hD_rf))))).mpr hFactF.out
    exact (MulEquiv.irreducible_iff eScale.toRingEquiv.toMulEquiv).mp (he_apply.symm ▸ hirr_rhs)
  have hgeom_rf : ∀ G ∈ geomFactors, (liftW G).Monic ∧ Irreducible (liftW G) := by
    intro G hG
    obtain ⟨hmon, _, hirr⟩ := hgeom_all G hG
    have hirr_L0 : Irreducible G := by
      have h1 := hirr L₀ (RingHom.id L₀)
      have h2 : G.map (Polynomial.mapRingHom (RingHom.id L₀)) = G := by
        simp [Polynomial.mapRingHom_id]
      rwa [h2] at h1
    exact ⟨hmon.map (polyToRF L₀), monic_irred_to_ratFunc hmon hirr_L0⟩
  have hFmon_lift : liftW (Fmon.map (Polynomial.mapRingHom i₀)) = (Fmon.map (polyToRF F')).map iRF := by
    dsimp only [liftW]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1; apply RingHom.ext; intro p
    exact (ratFuncMapRingHom_polyToRF i₀ p).symm
  have hFmon_prod_rf : (Fmon.map (polyToRF F')).map iRF = (geomFactors.map liftW).prod := by
    rw [← hFmon_lift, ← hgeom_prod]; dsimp only [liftW]; rw [Polynomial.map_list_prod]
  have hFmon_sep_rf : ((Fmon.map (polyToRF F')).map iRF).Separable := by
    have hD_rf : polyToRF F' D ≠ 0 := fun h => hD_ne ((polyToRF_eq_zero_iff D).mp h)
    have hFmon_sep_F' : (Fmon.map (polyToRF F')).Separable := by
      rw [irred_separable_iff_deriv_ne_zero hFmon_irred_F']
      intro hderiv0
      have hsc_deriv := congrArg Polynomial.derivative hscale
      rw [Polynomial.derivative_comp, hderiv0, Polynomial.zero_comp, mul_zero,
          Polynomial.derivative_C_mul] at hsc_deriv
      have hf_d0 : Polynomial.derivative f = 0 :=
        (mul_eq_zero.mp hsc_deriv.symm).resolve_left (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hD_rf))
      exact (irred_separable_iff_deriv_ne_zero hFactF.out).mp hf_sep hf_d0
    exact hFmon_sep_F'.map
  -- Step 1: `Gal(L₀ / F')` permutes `geomFactors` transitively!
  have hτ_mem : ∀ (τ : L₀ ≃ₐ[F'] L₀) (G : Polynomial (Polynomial L₀)), G ∈ geomFactors →
      G.map (Polynomial.mapRingHom τ.toRingHom) ∈ geomFactors := by
    intro τ G hG
    let Gτ := G.map (Polynomial.mapRingHom τ.toRingHom)
    have hGτ_mon : (liftW Gτ).Monic :=
      ((hgeom_all G hG).1.map (Polynomial.mapRingHom τ.toRingHom)).map (polyToRF L₀)
    have hGτ_irred : Irreducible (liftW Gτ) :=
      monic_irred_to_ratFunc ((hgeom_all G hG).1.map _) ((hgeom_all G hG).2.2 L₀ τ.toRingHom)
    have hτ_Fmon : (Fmon.map (Polynomial.mapRingHom i₀)).map (Polynomial.mapRingHom τ.toRingHom) =
        Fmon.map (Polynomial.mapRingHom i₀) := by
      rw [Polynomial.map_map]; congr 1
      apply RingHom.ext; intro p
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
      congr 1; exact RingHom.ext fun c => τ.commutes c
    have hdvd_biv : Gτ ∣ Fmon.map (Polynomial.mapRingHom i₀) := by
      rw [← hτ_Fmon, ← hgeom_prod]
      exact Polynomial.map_dvd (Polynomial.mapRingHom τ.toRingHom) (List.dvd_prod hG)
    have hdvd_rf : liftW Gτ ∣ (geomFactors.map liftW).prod := by
      rw [← hFmon_prod_rf, ← hFmon_lift]
      exact Polynomial.map_dvd (polyToRF L₀) hdvd_biv
    have hmem_rf : liftW Gτ ∈ geomFactors.map liftW :=
      mem_of_dvd_list_prod_monic_irred hGτ_mon hGτ_irred
        (fun q hq => by obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hq; exact hgeom_rf H hH) hdvd_rf
    obtain ⟨H, hH, hHeq⟩ := List.mem_map.mp hmem_rf
    change Gτ ∈ geomFactors
    rwa [biv_eq_of_map_polyToRF_eq hHeq.symm]
  have hτ_trans : ∀ G ∈ geomFactors, ∃ τ : L₀ ≃ₐ[F'] L₀,
      G₁.map (Polynomial.mapRingHom τ.toRingHom) = G := by
    haveI : Fintype (L₀ ≃ₐ[F'] L₀) := Fintype.ofFinite _
    let orb : Finset (Polynomial (Polynomial L₀)) :=
      Finset.univ.image fun τ : L₀ ≃ₐ[F'] L₀ => G₁.map (Polynomial.mapRingHom τ.toRingHom)
    have horb_sub : ∀ H ∈ orb, H ∈ geomFactors := by
      intro H hH; obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hH; exact hτ_mem τ G₁ hG₁_mem
    have hG₁_orb : G₁ ∈ orb :=
      Finset.mem_image.mpr ⟨AlgEquiv.refl, Finset.mem_univ _, by simp [Polynomial.mapRingHom_id]⟩
    let P_orb : Polynomial (Polynomial L₀) := ∏ H ∈ orb, H
    have hPorb_fix : ∀ σ : L₀ ≃ₐ[F'] L₀, P_orb.map (Polynomial.mapRingHom σ.toRingHom) = P_orb := by
      intro σ; dsimp only [P_orb]; rw [Polynomial.map_prod]
      refine Finset.prod_bij (fun H _ => H.map (Polynomial.mapRingHom σ.toRingHom))
        (fun H hH => by
          obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hH
          refine Finset.mem_image.mpr ⟨σ * τ, Finset.mem_univ _, ?_⟩
          rw [Polynomial.map_map]; congr 1; apply RingHom.ext; intro p; simp; rfl)
        (fun H₁ _ H₂ _ heq => Polynomial.map_injective _ (Polynomial.map_injective _ σ.injective) heq)
        (fun H hH => by
          obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hH
          refine ⟨G₁.map (Polynomial.mapRingHom (σ⁻¹ * τ).toRingHom),
            Finset.mem_image.mpr ⟨σ⁻¹ * τ, Finset.mem_univ _, rfl⟩, ?_⟩
          rw [Polynomial.map_map]; congr 1; apply RingHom.ext; intro p
          simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
          congr 1; exact RingHom.ext fun x => by simp)
        (fun _ _ => rfl)
    have hcoeff_desc : ∀ j k : ℕ, ∃ c : F', i₀ c = (P_orb.coeff j).coeff k := by
      intro j k
      have hfix : ∀ σ : L₀ ≃ₐ[F'] L₀, σ ((P_orb.coeff j).coeff k) = (P_orb.coeff j).coeff k := by
        intro σ
        have h1 := congrArg (fun P => (P.coeff j).coeff k) (hPorb_fix σ)
        simpa [Polynomial.coeff_map] using h1
      exact adjoinRoot_fixed_mem_range_pure hm_mon hm_sep hm_splits hfix
    let P_F' : Polynomial (Polynomial F') :=
      ∑ j ∈ Finset.range (P_orb.natDegree + 1),
        Polynomial.monomial j (∑ k ∈ Finset.range ((P_orb.coeff j).natDegree + 1),
          Polynomial.monomial k (hcoeff_desc j k).choose)
    have hPF'_map : P_F'.map (Polynomial.mapRingHom i₀) = P_orb := by
      apply Polynomial.ext; intro j
      rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      change (Polynomial.lcoeff (Polynomial F') j P_F').map i₀ = P_orb.coeff j
      dsimp only [P_F']; rw [map_sum]
      by_cases hj : j < P_orb.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · change ((Polynomial.monomial j _ : Polynomial (Polynomial F')).coeff j).map i₀ = P_orb.coeff j
          rw [Polynomial.coeff_monomial_same]
          apply Polynomial.ext; intro k
          rw [Polynomial.coeff_map]
          change i₀ (Polynomial.lcoeff F' k _) = (P_orb.coeff j).coeff k
          rw [map_sum]
          by_cases hk : k < (P_orb.coeff j).natDegree + 1
          · rw [Finset.sum_eq_single k]
            · change i₀ ((Polynomial.monomial k _).coeff k) = _
              rw [Polynomial.coeff_monomial_same]
              exact (hcoeff_desc j k).choose_spec
            · intro l _ hlk; change (Polynomial.monomial l _).coeff k = 0; simp [Polynomial.coeff_monomial, hlk]
            · intro h; exact absurd (Finset.mem_range.mpr hk) h
          · rw [Finset.sum_eq_zero (fun l hl => by
              change (Polynomial.monomial l _).coeff k = 0
              simp [Polynomial.coeff_monomial, show l ≠ k from by have := Finset.mem_range.mp hl; omega]),
              map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · intro l _ hlj; change (Polynomial.monomial l _).coeff j = 0; simp [Polynomial.coeff_monomial, hlj]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · rw [Finset.sum_eq_zero (fun l hl => by
          change (Polynomial.monomial l _).coeff j = 0
          simp [Polynomial.coeff_monomial, show l ≠ j from by have := Finset.mem_range.mp hl; omega]),
          Polynomial.map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hPorb_dvd : P_orb ∣ Fmon.map (Polynomial.mapRingHom i₀) := by
      have hprod_eq : geomFactors.prod = ∏ x ∈ geomFactors.toFinset, x := by
        simpa using (List.prod_toFinset id hgeom_nodup).symm
      rw [← hgeom_prod, hprod_eq]
      exact Finset.prod_dvd_prod_of_subset orb geomFactors.toFinset id
        (fun H hH => List.mem_toFinset.mpr (horb_sub H hH))
    have hPF'_lift : (P_F'.map (polyToRF F')).map iRF = liftW P_orb := by
      rw [← hPF'_map]; dsimp only [liftW]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; apply RingHom.ext; intro p; exact ratFuncMapRingHom_polyToRF i₀ p
    have hPF'_mon : (P_F'.map (polyToRF F')).Monic := by
      have hPorb_mon : P_orb.Monic := Finset.prod_induction _ (fun P : Polynomial (Polynomial L₀) => P.Monic)
        (fun _ _ ha hb => ha.mul hb) Polynomial.monic_one (fun H hH => (hgeom_all H (horb_sub H hH)).1)
      exact Polynomial.monic_map_iff.mp (by rw [hPF'_lift]; exact hPorb_mon.map (polyToRF L₀))
    have hPF'_dvd_F' : P_F'.map (polyToRF F') ∣ Fmon.map (polyToRF F') := by
      have hdvd_L : (P_F'.map (polyToRF F')).map iRF ∣ (Fmon.map (polyToRF F')).map iRF := by
        rw [hPF'_lift, ← hFmon_lift]; exact Polynomial.map_dvd (polyToRF L₀) hPorb_dvd
      have hmod0 : ((Fmon.map (polyToRF F')) %ₘ (P_F'.map (polyToRF F'))).map iRF = 0 := by
        rw [Polynomial.map_modByMonic iRF hPF'_mon]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (hPF'_mon.map iRF)).mpr hdvd_L
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hPF'_mon).mp
        (Polynomial.map_injective iRF iRF.injective (hmod0.trans (Polynomial.map_zero _).symm))
    have hPF'_deg : 1 ≤ (P_F'.map (polyToRF F')).natDegree := by
      rw [← hPF'_mon.natDegree_map iRF, hPF'_lift]
      have hG1_dvd_Porb : liftW G₁ ∣ liftW P_orb :=
        Polynomial.map_dvd (polyToRF L₀) (Finset.dvd_prod_of_mem id hG₁_orb)
      have hPorb_ne : liftW P_orb ≠ 0 := by rw [← hPF'_lift]; exact (hPF'_mon.map iRF).ne_zero
      have hle := Polynomial.natDegree_le_of_dvd hG1_dvd_Porb hPorb_ne
      rw [(hgeom_all G₁ hG₁_mem).1.natDegree_map] at hle
      exact le_trans (hgeom_all G₁ hG₁_mem).2.1 hle
    have hPF'_not_unit : ¬IsUnit (P_F'.map (polyToRF F')) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    have hPF'_eq_Fmon : P_F'.map (polyToRF F') = Fmon.map (polyToRF F') := by
      obtain ⟨r, hr⟩ := hPF'_dvd_F'
      rcases hFmon_irred_F'.isUnit_or_isUnit hr with hu | hu
      · exact absurd hu hPF'_not_unit
      · exact Polynomial.eq_of_monic_of_associated hPF'_mon (hFmon_mon.map (polyToRF F')) ⟨hu.unit, hr.symm⟩
    have hPorb_eq_Fmon : P_orb = Fmon.map (Polynomial.mapRingHom i₀) := by
      apply biv_eq_of_map_polyToRF_eq
      change liftW P_orb = liftW (Fmon.map (Polynomial.mapRingHom i₀))
      rw [hFmon_lift, ← hPF'_eq_Fmon, hPF'_lift]
    intro G hG
    have hG_dvd : liftW G ∣ (orb.toList.map liftW).prod := by
      have h1 : (orb.toList.map liftW).prod = liftW P_orb := by
        dsimp only [P_orb, liftW]; rw [← Finset.prod_toList, Polynomial.map_list_prod]
      rw [h1, hPorb_eq_Fmon, ← hgeom_prod]; dsimp only [liftW]; rw [Polynomial.map_list_prod]
      exact List.dvd_prod (List.mem_map.mpr ⟨G, hG, rfl⟩)
    have hG_mem_list : liftW G ∈ orb.toList.map liftW :=
      mem_of_dvd_list_prod_monic_irred (hgeom_rf G hG).1 (hgeom_rf G hG).2
        (fun q hq => by
          obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hq
          exact hgeom_rf H (horb_sub H (Finset.mem_toList.mp hH))) hG_dvd
    obtain ⟨H, hH, hHeq⟩ := List.mem_map.mp hG_mem_list
    have hG_orb : G ∈ orb := by rw [← biv_eq_of_map_polyToRF_eq hHeq]; exact Finset.mem_toList.mp hH
    obtain ⟨τ, _, hτ_eq⟩ := Finset.mem_image.mp hG_orb
    exact ⟨τ, hτ_eq⟩
  -- Step 2: Action of `G_f` on `geomFactors`!
  have hact_exists : ∀ (g : G_f) (G : Polynomial (Polynomial L₀)), G ∈ geomFactors →
      ∃! H ∈ geomFactors,
        ∀ (γ : Polynomial (RatFunc F')), g (AdjoinRoot.root f) = AdjoinRoot.mk f γ →
        ∀ (Ω : Type) [Field Ω] (ι : RatFunc L₀ →+* Ω) (w : Ω),
          ((liftW G).map ι).eval w = 0 →
          ((liftW H).map ι).eval
            (ι D_L * ((γ.map (ι.comp iRF)).eval (w / ι D_L))) = 0 := by
    intro g G hG
    haveI : Fact (Irreducible (liftW G)) := ⟨(hgeom_rf G hG).2⟩
    let L_G := AdjoinRoot (liftW G)
    let i_G : RatFunc L₀ →+* L_G := AdjoinRoot.of (liftW G)
    let w_G : L_G := AdjoinRoot.root (liftW G)
    have hw_G_root : ((liftW G).map i_G).eval w_G = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]; exact AdjoinRoot.eval₂_root (liftW G)
    have hw_Fmon : (((Fmon.map (polyToRF F')).map iRF).map i_G).eval w_G = 0 := by
      rw [hFmon_prod_rf, Polynomial.map_list_prod, Polynomial.eval_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨G, hG, rfl⟩, rfl⟩, hw_G_root⟩)
    have hz_f : ((f.map iRF).map i_G).eval (w_G / i_G D_L) = 0 :=
      (scaleZ_eval_eq hD_L_ne hsc_L i_G w_G).mp hw_Fmon
    have hz_f' : Polynomial.eval₂ (i_G.comp iRF) (w_G / i_G D_L) f = 0 := by
      rwa [Polynomial.eval₂_eq_eval_map, ← Polynomial.map_map]
    let j_G : AdjoinRoot f →+* L_G := AdjoinRoot.lift (i_G.comp iRF) (w_G / i_G D_L) hz_f'
    let w' : L_G := i_G D_L * j_G (g (AdjoinRoot.root f))
    have hw'_Fmon : (((Fmon.map (polyToRF F')).map iRF).map i_G).eval w' = 0 := by
      rw [scaleZ_eval_eq hD_L_ne hsc_L i_G w']
      have hdiv : w' / i_G D_L = j_G (g (AdjoinRoot.root f)) := by
        dsimp only [w']; exact mul_div_cancel_left₀ _ (map_ne_zero_of_mem_nonZeroDivisors i_G i_G.injective
          (mem_nonZeroDivisors_of_ne_zero hD_L_ne))
      rw [hdiv, Polynomial.map_map, ← Polynomial.eval₂_eq_eval_map]
      have hhom := Polynomial.hom_eval₂ f (AdjoinRoot.of f) (j_G.comp g.toRingHom) (AdjoinRoot.root f)
      have hcomp : (j_G.comp g.toRingHom).comp (AdjoinRoot.of f) = i_G.comp iRF := by
        apply RingHom.ext; intro c
        change j_G (g (AdjoinRoot.of f c)) = i_G (iRF c)
        rw [← AdjoinRoot.algebraMap_eq, g.commutes, AdjoinRoot.algebraMap_eq]
        exact AdjoinRoot.lift_of hz_f'
      rw [hcomp] at hhom
      change Polynomial.eval₂ (i_G.comp iRF) ((j_G.comp g.toRingHom) (AdjoinRoot.root f)) f = 0
      rw [← hhom, AdjoinRoot.eval₂_root, map_zero]
    rw [hFmon_prod_rf, Polynomial.map_list_prod, Polynomial.eval_list_prod] at hw'_Fmon
    obtain ⟨fac, hfac_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hw'_Fmon)
    obtain ⟨p_rf, hp_m, rfl⟩ := List.mem_map.mp hfac_m
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hp_m
    refine ⟨H, ⟨hH, ?_⟩, ?_⟩
    · intro γ hγ Ω _ ι w hw
      have hw' : Polynomial.eval₂ ι w (liftW G) = 0 := by rwa [Polynomial.eval₂_eq_eval_map]
      let κ : L_G →+* Ω := AdjoinRoot.lift ι w hw'
      have hκ_of : ∀ x, κ (i_G x) = ι x := fun x => AdjoinRoot.lift_of hw'
      have hκ_root : κ w_G = w := AdjoinRoot.lift_root hw'
      have hκ_w' : κ w' = ι D_L * ((γ.map (ι.comp iRF)).eval (w / ι D_L)) := by
        dsimp only [w']
        rw [map_mul, hκ_of, hγ]
        congr 1
        have hj_mk : j_G (AdjoinRoot.mk f γ) = Polynomial.eval₂ (i_G.comp iRF) (w_G / i_G D_L) γ :=
          AdjoinRoot.lift_mk hz_f' γ
        rw [hj_mk, Polynomial.hom_eval₂ γ (i_G.comp iRF) κ (w_G / i_G D_L)]
        have hcomp : κ.comp (i_G.comp iRF) = ι.comp iRF := RingHom.ext fun c => by simp [hκ_of]
        rw [hcomp, map_div₀, hκ_root, hκ_of, Polynomial.eval₂_eq_eval_map]
      rw [← hκ_w']
      have hhom := Polynomial.hom_eval₂ (liftW H) i_G κ w'
      rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map] at hhom
      have hcomp2 : κ.comp i_G = ι := RingHom.ext hκ_of
      rw [hcomp2] at hhom
      rw [← hhom, hv0, map_zero]
    · intro H' ⟨hH', hH'_spec⟩
      obtain ⟨γ, hγ⟩ := AdjoinRoot.mk_surjective (g (AdjoinRoot.root f))
      have hH'_ev : ((liftW H').map i_G).eval w' = 0 := by
        have h1 := hH'_spec γ hγ.symm L_G i_G w_G hw_G_root
        have hj_mk : j_G (AdjoinRoot.mk f γ) = (γ.map (i_G.comp iRF)).eval (w_G / i_G D_L) := by
          rw [AdjoinRoot.lift_mk hz_f' γ, Polynomial.eval₂_eq_eval_map]
        have hw'_eq : w' = i_G D_L * (γ.map (i_G.comp iRF)).eval (w_G / i_G D_L) := by
          dsimp only [w']; rw [← hγ, hj_mk]
        rwa [← hw'_eq] at h1
      by_contra hne
      have hcop : IsCoprime (liftW H) (liftW H') :=
        ((hgeom_rf H hH).2.coprime_iff_not_dvd).mpr fun hdvd =>
          hne (biv_eq_of_map_polyToRF_eq (eq_of_monic_irred_dvd (hgeom_rf H hH).1 (hgeom_rf H hH).2
            (hgeom_rf H' hH').1 (hgeom_rf H' hH').2 hdvd)).symm
      have hpair : liftW H * liftW H' ∣ (Fmon.map (polyToRF F')).map iRF := by
        rw [hFmon_prod_rf]
        exact hcop.mul_dvd (List.dvd_prod (List.mem_map.mpr ⟨H, hH, rfl⟩))
          (List.dvd_prod (List.mem_map.mpr ⟨H', hH', rfl⟩))
      have hsq : (Polynomial.X - Polynomial.C w') * (Polynomial.X - Polynomial.C w') ∣
          ((Fmon.map (polyToRF F')).map iRF).map i_G := by
        have hd1 : Polynomial.X - Polynomial.C w' ∣ (liftW H).map i_G := Polynomial.dvd_iff_isRoot.mpr hv0
        have hd2 : Polynomial.X - Polynomial.C w' ∣ (liftW H').map i_G := Polynomial.dvd_iff_isRoot.mpr hH'_ev
        have hd3 := Polynomial.map_dvd i_G hpair
        rw [Polynomial.map_mul] at hd3
        exact dvd_trans (mul_dvd_mul hd1 hd2) hd3
      exact (Polynomial.irreducible_X_sub_C w').not_isUnit (hFmon_sep_rf.map.squarefree _ hsq)
  let act : G_f → Polynomial (Polynomial L₀) → Polynomial (Polynomial L₀) := fun g G =>
    if hG : G ∈ geomFactors then (hact_exists g G hG).choose else G
  have hact_mem : ∀ g G, G ∈ geomFactors → act g G ∈ geomFactors := fun g G hG => by
    simp only [act, dif_pos hG]; exact (hact_exists g G hG).choose_spec.1.1
  have hact_spec : ∀ g G (hG : G ∈ geomFactors),
      ∀ (γ : Polynomial (RatFunc F')), g (AdjoinRoot.root f) = AdjoinRoot.mk f γ →
      ∀ (Ω : Type) [Field Ω] (ι : RatFunc L₀ →+* Ω) (w : Ω),
        ((liftW G).map ι).eval w = 0 →
        ((liftW (act g G)).map ι).eval
          (ι D_L * ((γ.map (ι.comp iRF)).eval (w / ι D_L))) = 0 := fun g G hG => by
    simp only [act, dif_pos hG]; exact (hact_exists g G hG).choose_spec.1.2
  have hact_eq_of_root : ∀ g G (hG : G ∈ geomFactors) H (hH : H ∈ geomFactors)
      (Ω : Type) [Field Ω] (ι : RatFunc L₀ →+* Ω) (w : Ω) (γ : Polynomial (RatFunc F')),
      g (AdjoinRoot.root f) = AdjoinRoot.mk f γ →
      ((liftW G).map ι).eval w = 0 →
      ((liftW H).map ι).eval (ι D_L * ((γ.map (ι.comp iRF)).eval (w / ι D_L))) = 0 →
      act g G = H := by
    intro g G hG H hH Ω _ ι w γ hγ hw hH_ev
    have hact_ev := hact_spec g G hG γ hγ Ω ι w hw
    by_contra hne
    have hcop : IsCoprime (liftW (act g G)) (liftW H) :=
      ((hgeom_rf _ (hact_mem g G hG)).2.coprime_iff_not_dvd).mpr fun hdvd =>
        hne (biv_eq_of_map_polyToRF_eq (eq_of_monic_irred_dvd
          (hgeom_rf _ (hact_mem g G hG)).1 (hgeom_rf _ (hact_mem g G hG)).2
          (hgeom_rf H hH).1 (hgeom_rf H hH).2 hdvd))
    have hpair : liftW (act g G) * liftW H ∣ (Fmon.map (polyToRF F')).map iRF := by
      rw [hFmon_prod_rf]
      exact hcop.mul_dvd (List.dvd_prod (List.mem_map.mpr ⟨_, hact_mem g G hG, rfl⟩))
        (List.dvd_prod (List.mem_map.mpr ⟨H, hH, rfl⟩))
    let w' := ι D_L * ((γ.map (ι.comp iRF)).eval (w / ι D_L))
    have hsq : (Polynomial.X - Polynomial.C w') * (Polynomial.X - Polynomial.C w') ∣
        ((Fmon.map (polyToRF F')).map iRF).map ι := by
      have hd1 : Polynomial.X - Polynomial.C w' ∣ (liftW (act g G)).map ι := Polynomial.dvd_iff_isRoot.mpr hact_ev
      have hd2 : Polynomial.X - Polynomial.C w' ∣ (liftW H).map ι := Polynomial.dvd_iff_isRoot.mpr hH_ev
      have hd3 := Polynomial.map_dvd ι hpair
      rw [Polynomial.map_mul] at hd3
      exact dvd_trans (mul_dvd_mul hd1 hd2) hd3
    exact (Polynomial.irreducible_X_sub_C w').not_isUnit (hFmon_sep_rf.map.squarefree _ hsq)
  -- `act 1 G = G`:
  have hact_one : ∀ G ∈ geomFactors, act 1 G = G := by
    intro G hG
    haveI : Fact (Irreducible (liftW G)) := ⟨(hgeom_rf G hG).2⟩
    refine hact_eq_of_root 1 G hG G hG (AdjoinRoot (liftW G)) (AdjoinRoot.of (liftW G))
      (AdjoinRoot.root (liftW G)) Polynomial.X rfl
      (by rw [← Polynomial.eval₂_eq_eval_map]; exact AdjoinRoot.eval₂_root (liftW G)) ?_
    simp only [Polynomial.map_X, Polynomial.eval_X]
    rw [mul_div_cancel₀ _ (map_ne_zero_of_mem_nonZeroDivisors _ (AdjoinRoot.of (liftW G)).injective
      (mem_nonZeroDivisors_of_ne_zero hD_L_ne))]
    rw [← Polynomial.eval₂_eq_eval_map]; exact AdjoinRoot.eval₂_root (liftW G)
  -- `act (g * h) G = act h (act g G)`:
  have hact_mul : ∀ g h : G_f, ∀ G ∈ geomFactors, act (g * h) G = act h (act g G) := by
    intro g h G hG
    haveI : Fact (Irreducible (liftW G)) := ⟨(hgeom_rf G hG).2⟩
    let L_G := AdjoinRoot (liftW G)
    let i_G : RatFunc L₀ →+* L_G := AdjoinRoot.of (liftW G)
    let w_G : L_G := AdjoinRoot.root (liftW G)
    have hw_G : ((liftW G).map i_G).eval w_G = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]; exact AdjoinRoot.eval₂_root (liftW G)
    obtain ⟨γg, hγg⟩ := AdjoinRoot.mk_surjective (g (AdjoinRoot.root f))
    obtain ⟨γh, hγh⟩ := AdjoinRoot.mk_surjective (h (AdjoinRoot.root f))
    have hgh_root : (g * h) (AdjoinRoot.root f) = AdjoinRoot.mk f (γh.comp γg) := by
      change g (h (AdjoinRoot.root f)) = _
      rw [← hγh]
      have h1 : g (AdjoinRoot.mk f γh) = Polynomial.eval₂ (AdjoinRoot.of f) (g (AdjoinRoot.root f)) γh := by
        have h2 := Polynomial.aeval_algHom_apply g.toAlgHom (AdjoinRoot.root f) γh
        rw [AdjoinRoot.aeval_eq] at h2
        change g.toAlgHom (AdjoinRoot.mk f γh) = _
        rw [← h2, Polynomial.aeval_def]; rfl
      rw [h1, ← hγg]
      refine Polynomial.induction_on' γh (fun p q hp hq => ?_) (fun d c => ?_)
      · simp only [Polynomial.add_comp, map_add, Polynomial.eval₂_add, hp, hq]
      · simp only [Polynomial.monomial_comp, map_mul, map_pow, AdjoinRoot.mk_C, Polynomial.eval₂_monomial]
    refine hact_eq_of_root (g * h) G hG (act h (act g G)) (hact_mem h _ (hact_mem g G hG))
      L_G i_G w_G (γh.comp γg) hgh_root hw_G ?_
    have hD_iG : i_G D_L ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors i_G i_G.injective (mem_nonZeroDivisors_of_ne_zero hD_L_ne)
    have hw1 : ((liftW (act g G)).map i_G).eval
        (i_G D_L * ((γg.map (i_G.comp iRF)).eval (w_G / i_G D_L))) = 0 :=
      hact_spec g G hG γg hγg.symm L_G i_G w_G hw_G
    have hw2 := hact_spec h (act g G) (hact_mem g G hG) γh hγh.symm L_G i_G _ hw1
    rw [mul_div_cancel_left₀ _ hD_iG, ← Polynomial.eval_comp, ← Polynomial.map_comp] at hw2
    exact hw2
  -- Commutativity with `τ : L₀ ≃ₐ[F'] L₀`:
  have hact_comm_τ : ∀ (τ : L₀ ≃ₐ[F'] L₀) (g : G_f) (G : Polynomial (Polynomial L₀)), G ∈ geomFactors →
      (act g G).map (Polynomial.mapRingHom τ.toRingHom) =
        act g (G.map (Polynomial.mapRingHom τ.toRingHom)) := by
    intro τ g G hG
    haveI : Fact (Irreducible (liftW G)) := ⟨(hgeom_rf G hG).2⟩
    let L_G := AdjoinRoot (liftW G)
    let i_G : RatFunc L₀ →+* L_G := AdjoinRoot.of (liftW G)
    let w_G : L_G := AdjoinRoot.root (liftW G)
    have hw_G : ((liftW G).map i_G).eval w_G = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]; exact AdjoinRoot.eval₂_root (liftW G)
    obtain ⟨γ, hγ⟩ := AdjoinRoot.mk_surjective (g (AdjoinRoot.root f))
    let τRF : RatFunc L₀ →+* RatFunc L₀ := ratFuncMapRingHom τ.toRingHom
    let τRF_inv : RatFunc L₀ →+* RatFunc L₀ := ratFuncMapRingHom τ.symm.toRingHom
    have hτRF_inv_comp : τRF_inv.comp τRF = RingHom.id (RatFunc L₀) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial L₀))
      apply RingHom.ext; intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, τRF, τRF_inv,
        show algebraMap (Polynomial L₀) (RatFunc L₀) p = polyToRF L₀ p from rfl,
        ratFuncMapRingHom_polyToRF, Polynomial.map_map]
      have hid : τ.symm.toRingHom.comp τ.toRingHom = RingHom.id L₀ := RingHom.ext fun x => τ.symm_apply_apply x
      rw [hid, Polynomial.map_id]
    have hτRF_iRF : τRF_inv.comp iRF = iRF := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial F'))
      apply RingHom.ext; intro p
      simp only [RingHom.comp_apply, iRF, τRF_inv,
        show algebraMap (Polynomial F') (RatFunc F') p = polyToRF F' p from rfl,
        ratFuncMapRingHom_polyToRF, Polynomial.map_map]
      congr 2; exact RingHom.ext fun c => τ.symm.commutes c
    have hlift_τ : ∀ H : Polynomial (Polynomial L₀),
        liftW (H.map (Polynomial.mapRingHom τ.toRingHom)) = (liftW H).map τRF := fun H => by
      dsimp only [liftW, τRF]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; apply RingHom.ext; intro p; exact (ratFuncMapRingHom_polyToRF τ.toRingHom p).symm
    let ι : RatFunc L₀ →+* L_G := i_G.comp τRF_inv
    have hι_iRF : ι.comp iRF = i_G.comp iRF := by dsimp only [ι]; rw [RingHom.comp_assoc, hτRF_iRF]
    have hι_DL : ι D_L = i_G D_L := by
      rw [← hDL_eq]; exact congrArg (fun h : RatFunc F' →+* L_G => h (polyToRF F' D)) hι_iRF
    have hι_map_τ : ∀ H : Polynomial (Polynomial L₀),
        (liftW (H.map (Polynomial.mapRingHom τ.toRingHom))).map ι = (liftW H).map i_G := fun H => by
      rw [hlift_τ, Polynomial.map_map]
      dsimp only [ι]
      rw [RingHom.comp_assoc, hτRF_inv_comp, RingHom.comp_id]
    symm
    refine hact_eq_of_root g (G.map (Polynomial.mapRingHom τ.toRingHom)) (hτ_mem τ G hG)
      ((act g G).map (Polynomial.mapRingHom τ.toRingHom)) (hτ_mem τ _ (hact_mem g G hG))
      L_G ι w_G γ hγ.symm (by rw [hι_map_τ]; exact hw_G) ?_
    rw [hι_map_τ, hι_DL, hι_iRF]
    exact hact_spec g G hG γ hγ.symm L_G i_G w_G hw_G
  -- Step 3: `H := { g | act g G₁ = G₁ }` is a normal subgroup of `G_f` of order `G₁.natDegree`,
  -- and `G_f` acts transitively on `geomFactors`!
  have hH_fixes_all : ∀ g : G_f, act g G₁ = G₁ → ∀ G ∈ geomFactors, act g G = G := by
    intro g hg G hG
    obtain ⟨τ, rfl⟩ := hτ_trans G hG
    rw [← hact_comm_τ τ g G₁ hG₁_mem, hg]
  let H : Subgroup G_f := {
    carrier := { g : G_f | act g G₁ = G₁ }
    one_mem' := hact_one G₁ hG₁_mem
    mul_mem' := fun {a b} ha hb => by
      change act (a * b) G₁ = G₁
      rw [hact_mul a b G₁ hG₁_mem, ha, hb]
    inv_mem' := fun {a} ha => by
      change act a⁻¹ G₁ = G₁
      have h1 := hact_mul a a⁻¹ G₁ hG₁_mem
      rw [mul_inv_cancel, hact_one G₁ hG₁_mem, ha] at h1
      exact h1.symm
  }
  have hH_normal : H.Normal := ⟨fun g hg h => by
    change act (h * g * h⁻¹) G₁ = G₁
    rw [hact_mul (h * g) h⁻¹ G₁ hG₁_mem, hact_mul h g G₁ hG₁_mem,
      hH_fixes_all g hg _ (hact_mem h G₁ hG₁_mem), ← hact_mul h h⁻¹ G₁ hG₁_mem,
      mul_inv_cancel, hact_one G₁ hG₁_mem]⟩
  let Ω_X := AlgebraicClosure (RatFunc L₀)
  let iΩ : RatFunc L₀ →+* Ω_X := algebraMap (RatFunc L₀) Ω_X
  have hG1_deg_ne0 : ((liftW G₁).map iΩ).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective iΩ.injective,
        Polynomial.degree_map_eq_of_injective polyToRF_injective]
    intro h0
    have hdeg0 : G₁.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
    have hpos := (hgeom_all G₁ hG₁_mem).2.1
    omega
  obtain ⟨w₁, hw₁⟩ := IsAlgClosed.exists_root ((liftW G₁).map iΩ) hG1_deg_ne0
  have hw₁_Fmon : (((Fmon.map (polyToRF F')).map iRF).map iΩ).eval w₁ = 0 := by
    rw [hFmon_prod_rf, Polynomial.map_list_prod, Polynomial.eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨G₁, hG₁_mem, rfl⟩, rfl⟩, hw₁⟩)
  have hz₁_f : ((f.map iRF).map iΩ).eval (w₁ / iΩ D_L) = 0 :=
    (scaleZ_eval_eq hD_L_ne hsc_L iΩ w₁).mp hw₁_Fmon
  have hz₁_f' : Polynomial.eval₂ (iΩ.comp iRF) (w₁ / iΩ D_L) f = 0 := by
    rwa [Polynomial.eval₂_eq_eval_map, ← Polynomial.map_map]
  let jΩ : AdjoinRoot f →+* Ω_X := AdjoinRoot.lift (iΩ.comp iRF) (w₁ / iΩ D_L) hz₁_f'
  have hD_Ω_ne : iΩ D_L ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors iΩ iΩ.injective (mem_nonZeroDivisors_of_ne_zero hD_L_ne)
  let rootOf : G_f → Ω_X := fun g => iΩ D_L * jΩ (g (AdjoinRoot.root f))
  have hrootOf_eq : ∀ (g : G_f) (γ : Polynomial (RatFunc F')), g (AdjoinRoot.root f) = AdjoinRoot.mk f γ →
      rootOf g = iΩ D_L * ((γ.map (iΩ.comp iRF)).eval (w₁ / iΩ D_L)) := by
    intro g γ hγ
    dsimp only [rootOf]
    rw [hγ, AdjoinRoot.lift_mk hz₁_f' γ, Polynomial.eval₂_eq_eval_map]
  have hrootOf_inj : Function.Injective rootOf := by
    intro g₁ g₂ heq
    have h1 : jΩ (g₁ (AdjoinRoot.root f)) = jΩ (g₂ (AdjoinRoot.root f)) := mul_left_cancel₀ hD_Ω_ne heq
    have h2 : g₁ (AdjoinRoot.root f) = g₂ (AdjoinRoot.root f) := jΩ.injective h1
    apply AlgEquiv.coe_toAlgHom_injective
    apply (AdjoinRoot.powerBasis hf_mon.ne_zero).algHom_ext
    rw [AdjoinRoot.powerBasis_gen hf_mon.ne_zero]; exact h2
  have hrootOf_Fmon : ∀ g : G_f, (((Fmon.map (polyToRF F')).map iRF).map iΩ).eval (rootOf g) = 0 := by
    intro g
    obtain ⟨γ, hγ⟩ := AdjoinRoot.mk_surjective (g (AdjoinRoot.root f))
    rw [hrootOf_eq g γ hγ.symm]
    have h1 := hact_spec g G₁ hG₁_mem γ hγ.symm Ω_X iΩ w₁ hw₁
    rw [hFmon_prod_rf, Polynomial.map_list_prod, Polynomial.eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hact_mem g G₁ hG₁_mem, rfl⟩, rfl⟩, h1⟩)
  haveI : Fintype G_f := Fintype.ofFinite G_f
  have hG_f_card : Fintype.card G_f = f.natDegree := by
    haveI : IsSplittingField (RatFunc F') (AdjoinRoot f) f :=
      ⟨hf_splits, by
        rw [eq_top_iff]; intro x _
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
        rw [← AdjoinRoot.aeval_eq]
        have hmem : AdjoinRoot.root f ∈ f.rootSet (AdjoinRoot f) := by
          rw [Polynomial.mem_rootSet_of_ne hf_mon.ne_zero, Polynomial.aeval_def,
              AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
        have hle : Algebra.adjoin (RatFunc F') {AdjoinRoot.root f} ≤
            Algebra.adjoin (RatFunc F') (f.rootSet (AdjoinRoot f)) :=
          Algebra.adjoin_le fun z hz => Algebra.subset_adjoin (by rw [Set.mem_singleton_iff.mp hz]; exact hmem)
        exact hle (Polynomial.aeval_mem_adjoin_singleton (RatFunc F') (AdjoinRoot.root f))⟩
    haveI : IsGalois (RatFunc F') (AdjoinRoot f) := IsGalois.of_separable_splitting_field hf_sep
    have hcard := IsGalois.card_aut_eq_finrank (RatFunc F') (AdjoinRoot f)
    have hfin := AdjoinRoot.powerBasis_dim hf_mon.ne_zero
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis hf_mon.ne_zero).basis, Fintype.card_fin] at hcard
    rw [← Nat.card_eq_fintype_card]
    exact hcard.trans hfin
  have hFmon_deg : (((Fmon.map (polyToRF F')).map iRF).map iΩ).natDegree = f.natDegree := by
    rw [(hFmon_mon.map _ |>.map _).natDegree_map iΩ, (hFmon_mon.map _).natDegree_map iRF]
    have h1 := congrArg Polynomial.natDegree hscale
    have hD_rf : polyToRF F' D ≠ 0 := fun h => hD_ne ((polyToRF_eq_zero_iff D).mp h)
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hD_rf, mul_one,
        Polynomial.natDegree_C_mul (pow_ne_zero _ hD_rf)] at h1
    exact h1
  have hrootOf_surj : ∀ w : Ω_X, (((Fmon.map (polyToRF F')).map iRF).map iΩ).eval w = 0 →
      ∃ g : G_f, rootOf g = w := by
    let Fmon_Ω := ((Fmon.map (polyToRF F')).map iRF).map iΩ
    have hFmon_Ω_mon : Fmon_Ω.Monic := (hFmon_mon.map _ |>.map _).map iΩ
    have hFmon_Ω_sep : Fmon_Ω.Separable := hFmon_sep_rf.map
    have hroots_card : Fmon_Ω.roots.toFinset.card = f.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hFmon_Ω_sep),
          (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Fmon_Ω)).symm, hFmon_deg]
    have himg_sub : Finset.univ.image rootOf ⊆ Fmon_Ω.roots.toFinset := by
      intro w hw
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hFmon_Ω_mon.ne_zero).mpr (hrootOf_Fmon g))
    have himg_eq : Finset.univ.image rootOf = Fmon_Ω.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by
        rw [Finset.card_image_of_injective _ hrootOf_inj, Finset.card_univ, hG_f_card, hroots_card])
    intro w hw
    have hw_mem : w ∈ Finset.univ.image rootOf := by
      rw [himg_eq]; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hFmon_Ω_mon.ne_zero).mpr hw)
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hw_mem
    exact ⟨g, hg⟩
  have hact_trans : ∀ G ∈ geomFactors, ∃ g : G_f, act g G₁ = G := by
    intro G hG
    have hG_deg_ne0 : ((liftW G).map iΩ).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective iΩ.injective,
          Polynomial.degree_map_eq_of_injective polyToRF_injective]
      intro h0
      have hdeg0 : G.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
      have hpos := (hgeom_all G hG).2.1
      omega
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root ((liftW G).map iΩ) hG_deg_ne0
    have hw_Fmon : (((Fmon.map (polyToRF F')).map iRF).map iΩ).eval w = 0 := by
      rw [hFmon_prod_rf, Polynomial.map_list_prod, Polynomial.eval_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨G, hG, rfl⟩, rfl⟩, hw⟩)
    obtain ⟨g, rfl⟩ := hrootOf_surj w hw_Fmon
    obtain ⟨γ, hγ⟩ := AdjoinRoot.mk_surjective (g (AdjoinRoot.root f))
    refine ⟨g, hact_eq_of_root g G₁ hG₁_mem G hG Ω_X iΩ w₁ γ hγ.symm hw₁ ?_⟩
    rwa [← hrootOf_eq g γ hγ.symm]
  have hH_card : (haveI : FiniteDimensional (RatFunc F') (AdjoinRoot f) := (AdjoinRoot.powerBasis hf_mon.ne_zero).finite
      haveI : Fintype G_f := Fintype.ofFinite G_f
      haveI : DecidablePred (· ∈ H) := Classical.decPred _
      Fintype.card H = G₁.natDegree) := by
    let G1_Ω := (liftW G₁).map iΩ
    have hG1_Ω_mon : G1_Ω.Monic := (hgeom_rf G₁ hG₁_mem).1.map iΩ
    have hG1_Ω_sep : G1_Ω.Separable := by
      have hdvd : G1_Ω ∣ ((Fmon.map (polyToRF F')).map iRF).map iΩ := by
        rw [hFmon_prod_rf, Polynomial.map_list_prod]
        exact List.dvd_prod (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨G₁, hG₁_mem, rfl⟩, rfl⟩)
      exact Polynomial.Separable.of_dvd hFmon_sep_rf.map hdvd
    have hG1_roots_card : G1_Ω.roots.toFinset.card = G₁.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hG1_Ω_sep),
          (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits G1_Ω)).symm,
          (hgeom_rf G₁ hG₁_mem).1.natDegree_map iΩ, (hgeom_all G₁ hG₁_mem).1.natDegree_map (polyToRF L₀)]
    have hcard_eq : (Finset.univ.filter (· ∈ H)).card = G₁.natDegree := by
      rw [← hG1_roots_card]
      refine Finset.card_bij (fun g _ => rootOf g) (fun g hg => ?_) (fun g₁ _ g₂ _ heq => hrootOf_inj heq) (fun w hw => ?_)
      · have hgH : act g G₁ = G₁ := (Finset.mem_filter.mp hg).2
        obtain ⟨γ, hγ⟩ := AdjoinRoot.mk_surjective (g (AdjoinRoot.root f))
        have h1 := hact_spec g G₁ hG₁_mem γ hγ.symm Ω_X iΩ w₁ hw₁
        rw [hgH, ← hrootOf_eq g γ hγ.symm] at h1
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG1_Ω_mon.ne_zero).mpr h1)
      · have hw_root : G1_Ω.eval w = 0 := (Polynomial.mem_roots hG1_Ω_mon.ne_zero).mp (Multiset.mem_toFinset.mp hw)
        have hw_Fmon : (((Fmon.map (polyToRF F')).map iRF).map iΩ).eval w = 0 := by
          rw [hFmon_prod_rf, Polynomial.map_list_prod, Polynomial.eval_list_prod]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨G₁, hG₁_mem, rfl⟩, rfl⟩, hw_root⟩)
        obtain ⟨g, rfl⟩ := hrootOf_surj w hw_Fmon
        obtain ⟨γ, hγ⟩ := AdjoinRoot.mk_surjective (g (AdjoinRoot.root f))
        have hgH : act g G₁ = G₁ := hact_eq_of_root g G₁ hG₁_mem G₁ hG₁_mem Ω_X iΩ w₁ γ hγ.symm hw₁
          (by rwa [← hrootOf_eq g γ hγ.symm])
        exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgH⟩, rfl⟩
    have hsub_card : Fintype.card H = (Finset.univ.filter (· ∈ H)).card :=
      Fintype.card_of_subtype (Finset.univ.filter (· ∈ H)) (fun x => by simp)
    convert hsub_card.trans hcard_eq
  -- Step 4: Conjugacy-closure of projected `Con`!
  have hcon_proj_closed : ∀ (Con : G_f → Prop), (∀ g h : G_f, Con g → Con (h⁻¹ * g * h)) →
      ∀ (τ₁ τ₂ σ : L₀ ≃ₐ[F'] L₀), τ₂ = σ * τ₁ * σ⁻¹ →
        (∃ g : G_f, Con g ∧ G₁.map (Polynomial.mapRingHom τ₁.toRingHom) = act g G₁) →
        (∃ g : G_f, Con g ∧ G₁.map (Polynomial.mapRingHom τ₂.toRingHom) = act g G₁) := by
    intro Con hCon τ₁ τ₂ σ hτ₂ ⟨g, hg_con, hg_eq⟩
    obtain ⟨k, hk_eq⟩ := hact_trans (G₁.map (Polynomial.mapRingHom σ.toRingHom)) (hτ_mem σ G₁ hG₁_mem)
    refine ⟨k * g * k⁻¹, ?_, ?_⟩
    · simpa [inv_inv] using hCon g k⁻¹ hg_con
    · have hmap_comp : ∀ (α β : L₀ ≃ₐ[F'] L₀) (P : Polynomial (Polynomial L₀)),
          (P.map (Polynomial.mapRingHom β.toRingHom)).map (Polynomial.mapRingHom α.toRingHom) =
          P.map (Polynomial.mapRingHom (α * β).toRingHom) := fun α β P => by
        rw [Polynomial.map_map]; congr 1; apply RingHom.ext; intro p; simp; rfl
      have h1 : act (k * g * k⁻¹) G₁ = act k⁻¹ (act g (act k G₁)) := by
        rw [hact_mul (k * g) k⁻¹ G₁ hG₁_mem, hact_mul k g G₁ hG₁_mem]
      rw [h1, hk_eq, ← hact_comm_τ σ g G₁ hG₁_mem, ← hg_eq, hmap_comp]
      have h2 : act k⁻¹ (G₁.map (Polynomial.mapRingHom σ.toRingHom)) = G₁ := by
        rw [← hk_eq, ← hact_mul k k⁻¹ G₁ hG₁_mem, mul_inv_cancel, hact_one G₁ hG₁_mem]
      have h3 : act k⁻¹ (G₁.map (Polynomial.mapRingHom (σ * τ₁).toRingHom)) =
          (act k⁻¹ (G₁.map (Polynomial.mapRingHom σ.toRingHom))).map
            (Polynomial.mapRingHom (σ * τ₁ * σ⁻¹).toRingHom) := by
        have hcomp_eq : σ * τ₁ = (σ * τ₁ * σ⁻¹) * σ := by group
        conv_lhs => rw [hcomp_eq, ← hmap_comp, ← hact_comm_τ (σ * τ₁ * σ⁻¹) k⁻¹ _ (hτ_mem σ G₁ hG₁_mem)]
      rw [h3, h2, hτ₂]
  exact ⟨act, H, hH_normal, fun _ => Iff.rfl, hH_card, hact_one, hact_mul, hact_mem,
    hτ_mem, hact_comm_τ, hτ_trans, hact_trans, hact_spec, hcon_proj_closed⟩

end FODecide.FinFields
