/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsFrobeniusRealize

/-!
# Frobenius Realization Theorem over `ℚ` (Main Theorem)

Combines `degOnePrimeSum_sub_log_bounded` (from `FinFieldsFrobeniusProof.lean`),
`cyclic_density_nonvanishing` and `orderOf_frobenius_finField` (from `FinFieldsFrobeniusRealize.lean`),
and Mathlib's Hilbert ramification theory (`Ideal.IsGaloisGroup`, `Ideal.inertia`,
`NumberField.not_dvd_discr_iff_isUnramifiedIn`) to prove:

`exists_prime_frobenius_pow_eq`:
For any finite Galois number field `L / ℚ`, any `σ : L ≃ₐ[ℚ] L`, and any `N : ℕ`, there exist a
rational prime `p > N`, an exponent `k ≥ 1`, and a maximal ideal `P` of `𝓞 L` lying over `(p : ℤ)`
such that `σ` induces the `p ^ k`-th power Frobenius map on `𝓞 L / P`.
-/

@[expose] public section

namespace FODecide.FinFields

open Filter Ideal NumberField IsDedekindDomain MulAction
open scoped Topology BigOperators Pointwise

noncomputable section

/-- The ring automorphism of `S ⧸ P` induced by an element of `stabilizer G P`. -/
def quotAutOfStab {S G : Type*} [CommRing S] [Group G] [MulSemiringAction G S]
    (P : Ideal S) (g : stabilizer G P) : (S ⧸ P) ≃+* (S ⧸ P) :=
  { toFun := Ideal.Quotient.lift P
      ((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingAut G S g.1).toRingHom)
      (fun a ha => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          MulSemiringAction.toRingAut_apply, Ideal.Quotient.eq_zero_iff_mem]
        have h1 : g.1 • a ∈ g.1 • P := Ideal.smul_mem_pointwise_smul g.1 a P ha
        have hstab : g.1 • P = P := g.2
        rwa [hstab] at h1)
    invFun := Ideal.Quotient.lift P
      ((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingAut G S g.1⁻¹).toRingHom)
      (fun a ha => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          MulSemiringAction.toRingAut_apply, Ideal.Quotient.eq_zero_iff_mem]
        have h1 : g.1⁻¹ • a ∈ g.1⁻¹ • P := Ideal.smul_mem_pointwise_smul g.1⁻¹ a P ha
        have hstab : g.1⁻¹ • P = P := (stabilizer G P).inv_mem g.2
        rwa [hstab] at h1)
    left_inv := fun x => by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      simp only [Ideal.Quotient.lift_mk, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply,
        inv_smul_smul]
    right_inv := fun x => by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      simp only [Ideal.Quotient.lift_mk, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply,
        smul_inv_smul]
    map_mul' := fun x y => by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
      simp only [← map_mul, Ideal.Quotient.lift_mk, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MulSemiringAction.toRingAut_apply, smul_mul']
    map_add' := fun x y => by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
      simp only [← map_add, Ideal.Quotient.lift_mk, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MulSemiringAction.toRingAut_apply, smul_add] }

/-- Group homomorphism `stabilizer G P →* ((S ⧸ P) ≃+* (S ⧸ P))`. -/
def quotAutHom {S G : Type*} [CommRing S] [Group G] [MulSemiringAction G S]
    (P : Ideal S) : stabilizer G P →* ((S ⧸ P) ≃+* (S ⧸ P)) where
  toFun := quotAutOfStab P
  map_one' := by
    ext x; rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    simp [quotAutOfStab]
  map_mul' g₁ g₂ := by
    ext x; rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    simp [quotAutOfStab, mul_smul]

/-- For any unramified prime `p` in a Galois number field `L / ℚ` and any prime `P` of `𝓞 L`
lying over `(p : ℤ)`, the decomposition group `stabilizer (L ≃ₐ[ℚ] L) P` is cyclic and generated
by a unique Frobenius element `φ` satisfying `mk P (φ • x) = (mk P x) ^ p` for all `x : 𝓞 L`. -/
theorem exists_frob_of_unramified (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime) (hunr : ¬ (p : ℤ) ∣ discr L)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    letI : MulSemiringAction (L ≃ₐ[ℚ] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
    ∃ φ : L ≃ₐ[ℚ] L,
      φ ∈ stabilizer (L ≃ₐ[ℚ] L) P ∧
      Subgroup.zpowers φ = stabilizer (L ≃ₐ[ℚ] L) P ∧
      ∀ x : 𝓞 L, Ideal.Quotient.mk P (φ • x) = (Ideal.Quotient.mk P x) ^ p := by
  classical
  letI : MulSemiringAction (L ≃ₐ[ℚ] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  haveI : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ideal_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  haveI : (Ideal.span {(p : ℤ)}).IsPrime := hp_ideal_prime
  have hp_ne_bot : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr hp_int.ne_zero
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
  have hP_ne_bot : P ≠ ⊥ := by
    intro h0
    have h1 := P.over_def (Ideal.span {(p : ℤ)})
    rw [h0] at h1
    have h2 : (⊥ : Ideal (𝓞 L)).under ℤ = ⊥ := by
      ext z; simp [Ideal.under]
    exact hp_ne_bot (h1.trans h2)
  haveI : P.IsMaximal := IsPrime.isMaximal inferInstance hP_ne_bot
  have hunr_in : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hp_int).mp hunr
  have hram1 : P.ramificationIdx ℤ = 1 :=
    hunr_in.ramificationIdx_eq_one inferInstance
  have hramIn1 : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P (L ≃ₐ[ℚ] L)]
    exact hram1
  let E := 𝓞 L ⧸ P
  letI : Field E := Ideal.Quotient.field P
  have hcard_ne0 : Nat.card E ≠ 0 := by
    change Submodule.cardQuot P ≠ 0
    rw [← Ideal.absNorm_apply]
    exact absNorm_eq_zero_iff.not.mpr hP_ne_bot
  haveI : Finite E := Nat.finite_of_card_ne_zero hcard_ne0
  letI : Fintype E := Fintype.ofFinite E
  have hcharE : CharP E p := by
    have hp_in_P : ((p : ℤ) : 𝓞 L) ∈ P := by
      have hle : Ideal.span {(p : ℤ)} ≤ P.under ℤ := (P.over_def (Ideal.span {(p : ℤ)})).le
      exact hle (Ideal.mem_span_singleton_self (p : ℤ))
    have h0 : ((p : ℕ) : E) = 0 := by
      change Ideal.Quotient.mk P ((p : ℕ) : 𝓞 L) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simpa using hp_in_P
    exact (CharP.charP_iff_prime_eq_zero hp).mpr h0
  letI : CharP E p := hcharE
  let f := P.inertiaDeg ℤ
  have hf_pos : 1 ≤ f := Ideal.inertiaDeg_pos (R := ℤ) (q := P)
  have hcardE : Fintype.card E = p ^ f := by
    have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
    rw [Int.natAbs_natCast] at h1
    rw [← Nat.card_eq_fintype_card]
    change Submodule.cardQuot P = p ^ f
    rw [← Ideal.absNorm_apply]
    exact h1.symm
  let red := quotAutHom (G := L ≃ₐ[ℚ] L) P
  have hred_inj : Function.Injective red := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hmem_inertia : g.1 ∈ P.inertia (L ≃ₐ[ℚ] L) := by
      intro x
      have h1 := congr_arg (fun e : E ≃+* E => e (Ideal.Quotient.mk P x)) hg
      change Ideal.Quotient.mk P (g.1 • x) = Ideal.Quotient.mk P x at h1
      exact Ideal.Quotient.eq.mp h1
    have hcard_in : Nat.card (P.inertia (L ≃ₐ[ℚ] L)) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}) P, hramIn1]
    have hsub : Subsingleton (P.inertia (L ≃ₐ[ℚ] L)) := (Nat.card_eq_one_iff_unique.mp hcard_in).1
    have heq : (⟨g.1, hmem_inertia⟩ : P.inertia (L ≃ₐ[ℚ] L)) = 1 := Subsingleton.elim _ _
    exact Subtype.ext (congr_arg (Subtype.val : P.inertia (L ≃ₐ[ℚ] L) → L ≃ₐ[ℚ] L) heq)
  have hcard_stab : Nat.card (stabilizer (L ≃ₐ[ℚ] L) P) = f := by
    rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (Ideal.span {(p : ℤ)}) P,
        Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}) P, hramIn1, one_mul]
  have hcard_aut : Nat.card (E ≃+* E) ≤ f := by
    haveI : Fact p.Prime := ⟨hp⟩
    letI : Algebra (ZMod p) E := ZMod.algebra E p
    let toAlg : (E ≃+* E) → (E ≃ₐ[ZMod p] E) := fun e =>
      AlgEquiv.ofRingEquiv (f := e) fun r => by
        rcases ZMod.intCast_surjective r with ⟨n, rfl⟩
        simp
    have htoAlg_inj : Function.Injective toAlg := fun a b h => by
      ext x; exact congr_arg (fun e : E ≃ₐ[ZMod p] E => e x) h
    have hfin : Module.finrank (ZMod p) E = f := by
      have h1 : Fintype.card E = p ^ Module.finrank (ZMod p) E := by
        rw [Module.card_eq_pow_finrank (K := ZMod p) (V := E), ZMod.card]
      rw [hcardE] at h1
      exact (Nat.pow_right_injective hp.one_lt h1).symm
    have hle1 : Nat.card (E ≃+* E) ≤ Nat.card (E ≃ₐ[ZMod p] E) :=
      Nat.card_le_card_of_injective toAlg htoAlg_inj
    have hle2 : Nat.card (E ≃ₐ[ZMod p] E) ≤ Module.finrank (ZMod p) E := by
      rw [Nat.card_eq_fintype_card]
      exact AlgEquiv.card_le (F := ZMod p) (K := E)
    omega
  haveI : Finite (E ≃+* E) :=
    Finite.of_injective (fun e : E ≃+* E => (e : E → E)) DFunLike.coe_injective
  haveI : Fintype (E ≃+* E) := Fintype.ofFinite _
  have hred_bij : Function.Bijective red := by
    have hle_card : Nat.card (stabilizer (L ≃ₐ[ℚ] L) P) ≤ Nat.card (E ≃+* E) :=
      Nat.card_le_card_of_injective red hred_inj
    have hcard_eq : Fintype.card (stabilizer (L ≃ₐ[ℚ] L) P) = Fintype.card (E ≃+* E) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      omega
    exact (Fintype.bijective_iff_injective_and_card red).mpr ⟨hred_inj, hcard_eq⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let frobE : E ≃+* E :=
    { toFun := fun x => x ^ p
      invFun := fun x => x ^ (p ^ (f - 1))
      left_inv := fun x => by
        change (x ^ p) ^ (p ^ (f - 1)) = x
        rw [← pow_mul, ← pow_succ', show f - 1 + 1 = f by omega, ← hcardE]
        exact FiniteField.pow_card x
      right_inv := fun x => by
        change (x ^ (p ^ (f - 1))) ^ p = x
        rw [← pow_mul, ← pow_succ, show f - 1 + 1 = f by omega, ← hcardE]
        exact FiniteField.pow_card x
      map_mul' := fun x y => mul_pow x y p
      map_add' := fun x y => add_pow_char x y p }
  have hord_frobE : orderOf frobE = f := orderOf_frobenius_finField hp hcardE hf_pos
  rcases hred_bij.2 frobE with ⟨φ, hφ⟩
  refine ⟨φ.1, φ.2, ?_, ?_⟩
  · have hle : Subgroup.zpowers φ.1 ≤ stabilizer (L ≃ₐ[ℚ] L) P :=
      Subgroup.zpowers_le.mpr φ.2
    have hord_φ : orderOf φ.1 = f := by
      have h1 : orderOf φ.1 = orderOf φ := Subgroup.orderOf_coe φ
      have h2 : orderOf φ = orderOf (red φ) := (orderOf_injective red hred_inj φ).symm
      rw [h1, h2, hφ, hord_frobE]
    have hcard_zp : Nat.card (Subgroup.zpowers φ.1) = f := by
      rw [Nat.card_zpowers, hord_φ]
    have hfin_eq : Fintype.card (Subgroup.zpowers φ.1) = Fintype.card (stabilizer (L ≃ₐ[ℚ] L) P) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_zp, hcard_stab]
    have hbij : Function.Bijective (Subgroup.inclusion hle) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subgroup.inclusion_injective hle, hfin_eq⟩
    ext g
    constructor
    · exact fun hg => hle hg
    · intro hg
      rcases hbij.2 ⟨g, hg⟩ with ⟨⟨y, hy⟩, hyx⟩
      have : y = g := congr_arg Subtype.val hyx
      exact this ▸ hy
  · intro x
    have h1 := congr_arg (fun e : E ≃+* E => e (Ideal.Quotient.mk P x)) hφ
    simpa [red, quotAutHom, quotAutOfStab, frobE] using h1

/-- For a Galois number field `L / ℚ`, a subgroup `H ≤ Gal(L / ℚ)` with fixed field `K_H`,
an unramified prime `p`, and a prime `P` of `𝓞 L` over `(p : ℤ)`, the number of degree-1 primes
of `𝓞 K_H` over `p` equals the number of cosets `q : Gal(L / ℚ) ⧸ H` fixed by `stabilizer G P`! -/
theorem degOneCount_fixedField_eq (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L))
    (p : ℕ) (hp : p.Prime) (hunr : ¬ (p : ℤ) ∣ discr L)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    letI : MulSemiringAction (L ≃ₐ[ℚ] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
    degOneCount (IntermediateField.fixedField H) p =
      Nat.card {q : (L ≃ₐ[ℚ] L) ⧸ H // ∀ τ ∈ stabilizer (L ≃ₐ[ℚ] L) P, τ • q = q} := by
  classical
  let G := L ≃ₐ[ℚ] L
  letI : MulSemiringAction G (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  haveI : IsGaloisGroup G ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  let K := IntermediateField.fixedField H
  haveI : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.left ℚ K L }
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  haveI : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  have hp_ne_bot : Ideal.span {(p : ℤ)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp_int.ne_zero
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
  -- Algebra `𝓞 K → 𝓞 L`
  letI : Algebra (𝓞 K) (𝓞 L) := RingHom.toAlgebra
    { toFun := fun x => ⟨(x.1 : L), by
        rcases x.2 with ⟨f, hfmon, hfeval⟩
        refine ⟨f, hfmon, ?_⟩
        have := congr_arg (algebraMap K L) hfeval
        simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using this⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K) K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral (𝓞 K) (𝓞 L) :=
    Algebra.IsIntegral.tower_top (R := ℤ) (S := 𝓞 K) (T := 𝓞 L)
  haveI : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
  haveI : FaithfulSMul (𝓞 K) (𝓞 L) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 L)).mpr fun a b h =>
      Subtype.ext (Subtype.ext (congr_arg (Subtype.val : 𝓞 L → L) h))
  haveI : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  haveI : IsIntegralClosure (𝓞 L) (𝓞 K) L :=
    { algebraMap_injective := Subtype.val_injective
      isIntegral_iff := fun {x} => by
        constructor
        · intro hx
          have hxZ : IsIntegral ℤ x := isIntegral_trans x hx
          exact ⟨⟨x, hxZ⟩, rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact IsIntegral.tower_top hy }
  -- `H` acts on `𝓞 L` via `H → G` and is a Galois group for `𝓞 L / 𝓞 K`!
  have hH_gal : IsGaloisGroup H (𝓞 K) (𝓞 L) := by
    letI : MulSemiringAction (L ≃ₐ[K] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 K) K L (𝓞 L)
    haveI : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
    -- `H ≃* (L ≃ₐ[K] L)` via `IntermediateField.fixingSubgroupEquiv`!
    let eH : H ≃* (L ≃ₐ[K] L) :=
      { toFun := fun h =>
          { h.1 with commutes' := fun k => k.2 h }
        invFun := fun σ => ⟨σ.restrictScalars ℚ, by
          -- `σ ∈ fixingSubgroup (fixedField H) = H`!
          have hmem : σ.restrictScalars ℚ ∈ (IntermediateField.fixedField H).fixingSubgroup := by
            intro k; exact σ.commutes k
          rwa [IntermediateField.fixingSubgroup_fixedField H] at hmem⟩
        left_inv := fun h => by ext x; rfl
        right_inv := fun σ => by ext x; rfl
        map_mul' := fun _ _ => by ext x; rfl }
    have hsmul : ∀ (h : H) (x : 𝓞 L), (eH h) • x = h • x := fun h x =>
      IsIntegralClosure.algebraMap_injective (𝓞 L) ℤ L (by
        change algebraMap (𝓞 L) L (galRestrict (𝓞 K) K L (𝓞 L) (eH h) x) =
          algebraMap (𝓞 L) L (galRestrict ℤ ℚ L (𝓞 L) h.1 x)
        rw [algebraMap_galRestrict_apply (𝓞 K) (eH h) x, algebraMap_galRestrict_apply ℤ h.1 x]; rfl)
    exact IsGaloisGroup.of_mulEquiv eH hsmul
  haveI : IsGaloisGroup H (𝓞 K) (𝓞 L) := hH_gal
  -- Bijection between `{q : G ⧸ H // ∀ τ ∈ stabilizer G P, τ • q = q}` and
  -- `{𝔮 : HeightOneSpectrum (𝓞 K) // absNorm 𝔮.asIdeal = p}`!
  -- First characterize `absNorm 𝔮.asIdeal = p` for `𝔮 : HeightOneSpectrum (𝓞 K)`:
  -- `absNorm 𝔮 = p ↔ 𝔮.asIdeal.LiesOver (span {(p : ℤ)}) ∧ 𝔮.asIdeal.inertiaDeg ℤ = 1`!
  have hdeg1_iff : ∀ (𝔮 : HeightOneSpectrum (𝓞 K)),
      absNorm 𝔮.asIdeal = p ↔ 𝔮.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧ 𝔮.asIdeal.inertiaDeg ℤ = 1 := by
    intro 𝔮
    constructor
    · intro hnorm
      have hp_in : ((p : ℤ) : 𝓞 K) ∈ 𝔮.asIdeal := by
        haveI : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
        let E := 𝓞 K ⧸ 𝔮.asIdeal
        letI : Field E := Ideal.Quotient.field 𝔮.asIdeal
        have hcard_ne0 : Nat.card E ≠ 0 := by
          change Submodule.cardQuot 𝔮.asIdeal ≠ 0
          rw [← Ideal.absNorm_apply, hnorm]; exact hp.ne_zero
        haveI : Finite E := Nat.finite_of_card_ne_zero hcard_ne0
        have hcardE : Nat.card E = p := by
          change Submodule.cardQuot 𝔮.asIdeal = p
          rw [← Ideal.absNorm_apply, hnorm]
        have h0 : ((p : ℕ) : E) = 0 := by
          have hdvd : addOrderOf (1 : E) ∣ Nat.card E := addOrderOf_dvd_natCard 1
          have hnsmul : Nat.card E • (1 : E) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
          rw [hcardE, nsmul_eq_mul, mul_one] at hnsmul
          exact hnsmul
        change Ideal.Quotient.mk 𝔮.asIdeal ((p : ℕ) : 𝓞 K) = 0 at h0
        have := Ideal.Quotient.eq_zero_iff_mem.mp h0
        simpa using this
      have hover : 𝔮.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
        (Ideal.liesOver_span_iff 𝔮.isPrime.ne_top hp_int).mpr hp_in
      refine ⟨hover, ?_⟩
      have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) 𝔮.asIdeal
      rw [Int.natAbs_natCast, hnorm] at h1
      have h2 : p ^ 1 = p ^ 𝔮.asIdeal.inertiaDeg ℤ := by rw [pow_one]; exact h1.symm
      exact (Nat.pow_right_injective hp.one_lt h2).symm
    · rintro ⟨hover, hdeg⟩
      have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) 𝔮.asIdeal
      rw [Int.natAbs_natCast, hdeg, pow_one] at h1
      exact h1.symm
  -- For any `g : G`, let `Q_g := g⁻¹ • P` and `𝔮_g := (g⁻¹ • P).under (𝓞 K)`.
  -- Key property: `(g⁻¹ • P).under (𝓞 K)` has `inertiaDeg ℤ = 1` iff `stabilizer G P` fixes `(g : G ⧸ H)`!
  have hunr_in : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hp_int).mp hunr
  have hramIn1 : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P G]
    exact hunr_in.ramificationIdx_eq_one inferInstance
  have hfix_iff_deg1 : ∀ g : G,
      (∀ τ ∈ stabilizer G P, τ • (g : G ⧸ H) = (g : G ⧸ H)) ↔
      ((g⁻¹ • P).under (𝓞 K)).inertiaDeg ℤ = 1 := by
    intro g
    let Q := g⁻¹ • P
    have hQ_mem : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) := by
      rw [← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 L) G (Ideal.span {(p : ℤ)}) P]
      exact ⟨g⁻¹, rfl⟩
    haveI : Q.IsPrime := hQ_mem.1
    haveI : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ_mem.2
    let 𝔮 := Q.under (𝓞 K)
    haveI : 𝔮.IsPrime := Ideal.IsPrime.under (𝓞 K) Q
    haveI : Q.LiesOver 𝔮 := ⟨rfl⟩
    haveI : 𝔮.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.tower_bot Q 𝔮 (Ideal.span {(p : ℤ)})
    have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
      intro h0
      have h1 := ‹𝔮.LiesOver (Ideal.span {(p : ℤ)})›.over
      rw [h0] at h1
      have h2 : (⊥ : Ideal (𝓞 K)).under ℤ = ⊥ := by ext z; simp [Ideal.under]
      exact hp_ne_bot (h1.trans h2)
    haveI : 𝔮.IsMaximal := ‹𝔮.IsPrime›.isMaximal h𝔮_ne_bot
    haveI : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L) 𝔮 :=
      Algebra.HasSeparableResidueFieldsAt.tower_top (A := ℤ) (B := 𝓞 K) (C := 𝓞 L)
        (p := Ideal.span {(p : ℤ)}) (q := 𝔮)
    -- `Q.inertiaDeg ℤ = 𝔮.inertiaDeg ℤ * Q.inertiaDeg (𝓞 K)`!
    have hmul_deg : Q.inertiaDeg ℤ = 𝔮.inertiaDeg ℤ * Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 K) (q := 𝔮) (r := Q)
    -- `|stabilizer G Q| = Q.inertiaDeg ℤ` and `|stabilizer H Q| = Q.inertiaDeg (𝓞 K)` (since unramified)!
    have hcard_GQ : Nat.card (stabilizer G Q) = Q.inertiaDeg ℤ := by
      rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (Ideal.span {(p : ℤ)}) Q,
          Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}) Q, hramIn1, one_mul]
    have hcard_HQ : Nat.card (stabilizer H Q) = Q.inertiaDeg (𝓞 K) := by
      have hcard_inG : Nat.card (Q.inertia G) = 1 := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}) Q, hramIn1]
      have hcard_inH : Nat.card (Q.inertia H) = 1 := by
        have hinj : Function.Injective (fun h : Q.inertia H =>
            (⟨h.1.1, fun x => h.2 x⟩ : Q.inertia G)) := fun a b hab =>
          Subtype.ext (Subtype.ext (congr_arg (Subtype.val : Q.inertia G → G) hab))
        have hle : Nat.card (Q.inertia H) ≤ 1 := hcard_inG ▸ Nat.card_le_card_of_injective _ hinj
        have hpos : 0 < Nat.card (Q.inertia H) := Nat.card_pos
        omega
      have h1 := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := H) 𝔮 Q
      refine (Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)).trans
        (h1.trans (by rw [hcard_inH, one_mul]))
      simp only [mem_stabilizer_iff, Ideal.ext_iff]
      exact forall_congr' fun x => by
        have h1 : x ∈ (h.1 • Q) ↔ h.1⁻¹ • x ∈ Q := Ideal.mem_pointwise_smul_iff_inv_smul_mem
        have h2 : x ∈ (@SMul.smul H (Ideal (𝓞 L))
            Ideal.pointwiseDistribMulAction.toMulAction.toSMul h Q) ↔
            h⁻¹ • x ∈ Q := Ideal.mem_pointwise_smul_iff_inv_smul_mem
        exact iff_congr (h1.trans h2.symm) Iff.rfl
    -- `stabilizer G P` fixes `g H` iff `g⁻¹ (stabilizer G P) g ≤ H` iff `stabilizer G Q ≤ H` iff `|stabilizer H Q| = |stabilizer G Q|`!
    have hstabQ : ∀ σ : G, σ ∈ stabilizer G Q ↔ g * σ * g⁻¹ ∈ stabilizer G P := by
      intro σ
      simp only [mem_stabilizer_iff, Q]
      constructor
      · intro h; rw [mul_smul, mul_smul, h, smul_inv_smul]
      · intro h
        have := congr_arg (g⁻¹ • ·) h
        simpa [mul_smul] using this
    have hfix_iff_sub : (∀ τ ∈ stabilizer G P, τ • (g : G ⧸ H) = (g : G ⧸ H)) ↔ stabilizer G Q ≤ H := by
      constructor
      · intro hfix σ hσ
        have h1 := hfix (g * σ * g⁻¹) ((hstabQ σ).mp hσ)
        change QuotientGroup.mk (g * σ * g⁻¹ * g) = QuotientGroup.mk g at h1
        rw [QuotientGroup.eq] at h1
        have h2 := H.inv_mem h1
        have heq : (g * σ * g⁻¹ * g)⁻¹ * g = σ⁻¹ := by group
        rw [heq] at h1
        simpa using H.inv_mem h1
      · intro hsub τ hτ
        have hmem : g⁻¹ * τ * g ∈ stabilizer G Q := (hstabQ (g⁻¹ * τ * g)).mpr (by
          have heq : g * (g⁻¹ * τ * g) * g⁻¹ = τ := by group
          rw [heq]; exact hτ)
        have hH : g⁻¹ * τ * g ∈ H := hsub hmem
        change QuotientGroup.mk (τ * g) = QuotientGroup.mk g
        rw [QuotientGroup.eq]
        have hinv : (g⁻¹ * τ * g)⁻¹ ∈ H := H.inv_mem hH
        have heq : (g⁻¹ * τ * g)⁻¹ = (τ * g)⁻¹ * g := by group
        rwa [← heq]
    rw [hfix_iff_sub]
    have hdeg_pos : 0 < Q.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos (R := 𝓞 K) (q := Q)
    have hcard_le_iff : stabilizer G Q ≤ H ↔ Nat.card (stabilizer H Q) = Nat.card (stabilizer G Q) := by
      -- `stabilizer H Q` injects into `stabilizer G Q` via `Subtype.val`!
      let emb : stabilizer H Q → stabilizer G Q := fun x => ⟨x.1.1, x.2⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Subtype.ext (Subtype.ext (congr_arg (Subtype.val : stabilizer G Q → G) h))
      constructor
      · intro hsub
        have hemb_surj : Function.Surjective emb := fun y => ⟨⟨⟨y.1, hsub y.2⟩, y.2⟩, rfl⟩
        exact Nat.card_congr (Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩)
      · intro hcard_eq σ hσ
        have hfin_eq : Fintype.card (stabilizer H Q) = Fintype.card (stabilizer G Q) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_eq]
        have hbij := (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hfin_eq⟩
        rcases hbij.2 ⟨σ, hσ⟩ with ⟨x, hx⟩
        have : x.1.1 = σ := congr_arg Subtype.val hx
        exact this ▸ x.1.2
    rw [hcard_le_iff, hcard_HQ, hcard_GQ, hmul_deg]
    constructor
    · intro h; nlinarith
    · intro h; rw [h, one_mul]
  -- Now construct the explicit bijection!
  have hwell_def : ∀ g₁ g₂ : G, (g₁ : G ⧸ H) = (g₂ : G ⧸ H) →
      (g₁⁻¹ • P).under (𝓞 K) = (g₂⁻¹ • P).under (𝓞 K) := by
    intro g₁ g₂ heq
    rw [QuotientGroup.eq] at heq
    let h : H := ⟨g₁⁻¹ * g₂, heq⟩
    have hsmul : h • (g₂⁻¹ • P) = g₁⁻¹ • P := by
      change (g₁⁻¹ * g₂) • (g₂⁻¹ • P) = g₁⁻¹ • P
      rw [mul_smul, smul_inv_smul]
    rw [← hsmul]
    -- `h • Q` has the same `under (𝓞 K)` as `Q` because `h ∈ H` fixes `𝓞 K`!
    ext x
    simp only [Ideal.mem_under]
    constructor
    · intro hx
      have h1 : h⁻¹ • algebraMap (𝓞 K) (𝓞 L) x ∈ h⁻¹ • (h • (g₂⁻¹ • P)) :=
        Ideal.smul_mem_pointwise_smul h⁻¹ _ _ hx
      rw [inv_smul_smul] at h1
      have hfix : h⁻¹ • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x := by
        apply IsIntegralClosure.algebraMap_injective (𝓞 L) ℤ L
        change algebraMap (𝓞 L) L (galRestrict ℤ ℚ L (𝓞 L) h.1⁻¹ (algebraMap (𝓞 K) (𝓞 L) x)) =
          algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x)
        rw [algebraMap_galRestrict_apply ℤ h.1⁻¹ (algebraMap (𝓞 K) (𝓞 L) x)]
        exact (x.1).2 h⁻¹
      rwa [hfix] at h1
    · intro hx
      have h1 : h • algebraMap (𝓞 K) (𝓞 L) x ∈ h • (g₂⁻¹ • P) :=
        Ideal.smul_mem_pointwise_smul h _ _ hx
      have hfix : h • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x := by
        apply IsIntegralClosure.algebraMap_injective (𝓞 L) ℤ L
        change algebraMap (𝓞 L) L (galRestrict ℤ ℚ L (𝓞 L) h.1 (algebraMap (𝓞 K) (𝓞 L) x)) =
          algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x)
        rw [algebraMap_galRestrict_apply ℤ h.1 (algebraMap (𝓞 K) (𝓞 L) x)]
        exact (x.1).2 h
      rwa [hfix] at h1
  -- Quotient map `q ↦ (g⁻¹ • P).under (𝓞 K)`
  let toIdeal : (G ⧸ H) → Ideal (𝓞 K) := Quotient.lift (fun g => (g⁻¹ • P).under (𝓞 K))
    (fun g₁ g₂ h => hwell_def g₁ g₂ (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h)))
  let Φ : {q : G ⧸ H // ∀ τ ∈ stabilizer G P, τ • q = q} →
      {𝔮 : HeightOneSpectrum (𝓞 K) // absNorm 𝔮.asIdeal = p} := fun q =>
    let g := Quotient.out q.1
    have hg : (g : G ⧸ H) = q.1 := Quotient.out_eq q.1
    have hQ_mem : g⁻¹ • P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) := by
      rw [← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 L) G (Ideal.span {(p : ℤ)}) P]
      exact ⟨g⁻¹, rfl⟩
    haveI : (g⁻¹ • P).IsPrime := hQ_mem.1
    haveI : (g⁻¹ • P).LiesOver (Ideal.span {(p : ℤ)}) := hQ_mem.2
    have hq_prime : (toIdeal q.1).IsPrime := by
      change (toIdeal q.1).IsPrime
      rw [← hg]; exact Ideal.IsPrime.under (𝓞 K) (g⁻¹ • P)
    have hq_over : (toIdeal q.1).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [← hg]
      haveI : (g⁻¹ • P).LiesOver ((g⁻¹ • P).under (𝓞 K)) := ⟨rfl⟩
      exact Ideal.LiesOver.tower_bot (g⁻¹ • P) ((g⁻¹ • P).under (𝓞 K)) (Ideal.span {(p : ℤ)})
    have hq_ne_bot : toIdeal q.1 ≠ ⊥ := by
      intro h0
      have h1 := hq_over.over
      rw [h0] at h1
      have h2 : (⊥ : Ideal (𝓞 K)).under ℤ = ⊥ := by ext z; simp [Ideal.under]
      exact hp_ne_bot (h1.trans h2)
    ⟨⟨toIdeal q.1, hq_prime, hq_ne_bot⟩,
      (hdeg1_iff ⟨toIdeal q.1, hq_prime, hq_ne_bot⟩).mpr ⟨hq_over, by
        change (toIdeal q.1).inertiaDeg ℤ = 1
        rw [← hg]; exact (hfix_iff_deg1 g).mp (hg ▸ q.2)⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    intro q₁ q₂ heq
    rcases QuotientGroup.mk_surjective q₁.1 with ⟨g₁, hg₁⟩
    rcases QuotientGroup.mk_surjective q₂.1 with ⟨g₂, hg₂⟩
    have hid : (g₁⁻¹ • P).under (𝓞 K) = (g₂⁻¹ • P).under (𝓞 K) := by
      have := congr_arg (fun x => x.1.asIdeal) heq
      dsimp only [Φ] at this
      rw [← hg₁, ← hg₂] at this
      exact this
    -- Since `H` acts transitively on primes of `𝓞 L` over `𝔮 = (g₁⁻¹ • P).under (𝓞 K)`:
    have hQ1_mem : g₁⁻¹ • P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) := by
      rw [← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 L) G (Ideal.span {(p : ℤ)}) P]
      exact ⟨g₁⁻¹, rfl⟩
    have hQ2_mem : g₂⁻¹ • P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) := by
      rw [← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 L) G (Ideal.span {(p : ℤ)}) P]
      exact ⟨g₂⁻¹, rfl⟩
    haveI : (g₁⁻¹ • P).IsPrime := hQ1_mem.1
    haveI : (g₂⁻¹ • P).IsPrime := hQ2_mem.1
    let 𝔮 := (g₁⁻¹ • P).under (𝓞 K)
    haveI : 𝔮.IsPrime := Ideal.IsPrime.under (𝓞 K) (g₁⁻¹ • P)
    haveI : (g₁⁻¹ • P).LiesOver 𝔮 := ⟨rfl⟩
    haveI : (g₂⁻¹ • P).LiesOver 𝔮 := ⟨hid⟩
    rcases Ideal.exists_smul_eq_of_isGaloisGroup 𝔮 (g₂⁻¹ • P) (g₁⁻¹ • P) H with ⟨h, hh⟩
    -- `h • (g₂⁻¹ • P) = g₁⁻¹ • P`, so `g₁ * h * g₂⁻¹ ∈ stabilizer G P`!
    have hstab : g₁ * h.1 * g₂⁻¹ ∈ stabilizer G P := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul]
      have hh' : h.1 • (g₂⁻¹ • P) = g₁⁻¹ • P := hh
      rw [hh', smul_inv_smul]
    -- Since `stabilizer G P` fixes `q₁.1 = g₁ H`, `(g₁ * h * g₂⁻¹) • (g₁ H) = g₁ H`?
    -- Better: `stabilizer G P` fixes `q₂.1 = g₂ H`, so `(g₁ * h * g₂⁻¹) • (g₂ H) = g₂ H`!
    have hfix2 := q₂.2 (g₁ * h.1 * g₂⁻¹) hstab
    rw [← hg₂] at hfix2
    change QuotientGroup.mk (g₁ * h.1 * g₂⁻¹ * g₂) = QuotientGroup.mk g₂ at hfix2
    have hmul : g₁ * h.1 * g₂⁻¹ * g₂ = g₁ * h.1 := by group
    rw [hmul, QuotientGroup.eq] at hfix2
    have hmem : g₁⁻¹ * g₂ ∈ H := by
      have := H.mul_mem h.2 hfix2
      have heq' : h.1 * ((g₁ * h.1)⁻¹ * g₂) = g₁⁻¹ * g₂ := by group
      rwa [heq'] at this
    exact Subtype.ext (by rw [← hg₁, ← hg₂]; exact QuotientGroup.eq.mpr hmem)
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨𝔮, hnorm⟩
    rcases (hdeg1_iff 𝔮).mp hnorm with ⟨hq_over, hq_deg⟩
    haveI : 𝔮.asIdeal.IsPrime := 𝔮.isPrime
    haveI : 𝔮.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hq_over
    -- Pick a prime `Q` of `𝓞 L` lying over `𝔮.asIdeal`!
    have hne : Nonempty (𝔮.asIdeal.primesOver (𝓞 L)) :=
      Ideal.nonempty_primesOver 𝔮.asIdeal
    obtain ⟨⟨Q, hQ_prime, hQ_over⟩⟩ := hne
    haveI : Q.IsPrime := hQ_prime
    haveI : Q.LiesOver 𝔮.asIdeal := hQ_over
    haveI : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q 𝔮.asIdeal (Ideal.span {(p : ℤ)})
    rcases Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P Q G with ⟨g', hg'⟩
    let g := g'⁻¹
    have hgQ : g⁻¹ • P = Q := by simp [g, hg']
    have hq_eq : (g⁻¹ • P).under (𝓞 K) = 𝔮.asIdeal := by rw [hgQ]; exact hQ_over.over.symm
    have hfix : ∀ τ ∈ stabilizer G P, τ • (g : G ⧸ H) = (g : G ⧸ H) :=
      (hfix_iff_deg1 g).mpr (hq_eq.symm ▸ hq_deg)
    refine ⟨⟨(g : G ⧸ H), hfix⟩, ?_⟩
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    exact hq_eq
  unfold degOneCount
  exact (Nat.card_congr (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)).symm

/-- **Frobenius Realization Theorem over `ℚ`**:
For any finite Galois number field `L / ℚ`, any `σ : L ≃ₐ[ℚ] L`, and any `N : ℕ`, there exist a
rational prime `p > N`, an exponent `k ≥ 1`, and a maximal ideal `P` of `𝓞 L` lying over `(p : ℤ)`
such that `σ` induces the `p ^ k`-th power Frobenius map on `𝓞 L / P`. -/
theorem exists_prime_frobenius_pow_eq (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) (N : ℕ) :
    letI : MulSemiringAction (L ≃ₐ[ℚ] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
    ∃ (p k : ℕ) (P : Ideal (𝓞 L)),
      p.Prime ∧ N < p ∧ 1 ≤ k ∧ P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∀ x : 𝓞 L, Ideal.Quotient.mk P (σ • x) =
        (Ideal.Quotient.mk P x) ^ (p ^ k) := by
  classical
  let G := L ≃ₐ[ℚ] L
  letI : MulSemiringAction G (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  haveI : IsGaloisGroup G ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  let S_bad : Finset ℕ := Finset.range (max N (discr L).natAbs + 1)
  -- For every good prime `p` (`p.Prime ∧ p ∉ S_bad`), `p > N` and `¬ (p : ℤ) ∣ discr L`!
  have hgood_unr : ∀ p : ℕ, p.Prime → p ∉ S_bad → N < p ∧ ¬ (p : ℤ) ∣ discr L := by
    intro p hp hnot
    have hgt : max N (discr L).natAbs < p := by
      by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
    refine ⟨by omega, fun hdvd => ?_⟩
    have hdiscr0 : discr L ≠ 0 := NumberField.discr_ne_zero L
    have hnat_dvd : p ∣ (discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hdiscr0) hnat_dvd
    omega
  -- Pick one prime `P_p` of `𝓞 L` over `(p : ℤ)` for each good prime `p`:
  have hex_P : ∀ p : {p : ℕ // p.Prime ∧ p ∉ S_bad},
      ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver (Ideal.span {(p.1 : ℤ)}) := by
    intro ⟨p, hp, _⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    haveI : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
    have hne : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) :=
      Ideal.nonempty_primesOver (Ideal.span {(p : ℤ)})
    obtain ⟨⟨P, hP_prime, hP_over⟩⟩ := hne
    exact ⟨P, hP_prime, hP_over⟩
  choose P_of hP_prime hP_over using hex_P
  let D_of : {p : ℕ // p.Prime ∧ p ∉ S_bad} → Subgroup G := fun p => stabilizer G (P_of p)
  -- For each good prime `p`, `D_of p` is cyclic!
  have hD_cyclic : ∀ p : {p : ℕ // p.Prime ∧ p ∉ S_bad}, IsCyclic (D_of p) := by
    intro p
    haveI : (P_of p).IsPrime := hP_prime p
    haveI : (P_of p).LiesOver (Ideal.span {(p.1 : ℤ)}) := hP_over p
    rcases exists_frob_of_unramified L p.1 p.2.1 (hgood_unr p.1 p.2.1 p.2.2).2 (P_of p) with
      ⟨φ, hφ_mem, hφ_gen, _⟩
    refine ⟨⟨⟨φ, hφ_mem⟩, fun ⟨τ, hτ⟩ => ?_⟩⟩
    change τ ∈ stabilizer G (P_of p) at hτ
    rw [← hφ_gen] at hτ
    rcases Subgroup.mem_zpowers_iff.mp hτ with ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  -- Define `a H s := ∑' p good with D_of p ~ H, p ^ (-s)`.
  let a : Subgroup G → ℝ → ℝ := fun H s =>
    ∑' p : {p : {p : ℕ // p.Prime ∧ p ∉ S_bad} //
      ∃ g : G, D_of p = Subgroup.map (MulAut.conj g).toMonoidHom H}, (p.1.1 : ℝ) ^ (-s)
  have hconj : ∀ (H : Subgroup G) (g : G) (s : ℝ),
      a (Subgroup.map (MulAut.conj g).toMonoidHom H) s = a H s := by
    intro H g s
    dsimp only [a]
    refine Equiv.tsum_eq (Equiv.subtypeEquivRight fun p => by
      constructor
      · rintro ⟨g', hg'⟩
        refine ⟨g' * g, ?_⟩
        rw [hg', Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc]
      · rintro ⟨g', hg'⟩
        refine ⟨g' * g⁻¹, ?_⟩
        rw [hg', Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc])
      (fun p : {p : {p : ℕ // p.Prime ∧ p ∉ S_bad} //
        ∃ g' : G, D_of p = Subgroup.map (MulAut.conj g').toMonoidHom H} => (p.1.1 : ℝ) ^ (-s))
  -- Verify `hasymp` for every cyclic subgroup `C ≤ G` using `degOnePrimeSum_sub_log_bounded` and `degOneCount_fixedField_eq`!
  have hasymp : ∀ (C : Subgroup G), IsCyclic C →
      ∃ δ > 0, ∃ B : ℝ, ∀ s : ℝ, 1 < s → s < 1 + δ →
        |(∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H),
            (Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} : ℝ) *
              (a H s / (Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ))) -
          Real.log (1 / (s - 1))| ≤ B := by
    intro C _
    let K := IntermediateField.fixedField C
    haveI : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.left ℚ K L }
    rcases degOnePrimeSum_sub_log_bounded K S_bad with ⟨δ, hδ, B, hB⟩
    refine ⟨δ, hδ, B, fun s hs1 hs2 => ?_⟩
    -- Show the weighted sum over cyclic `H` equals `∑' p good, degOneCount K p * p ^ (-s)`!
    have hsum_eq :
        ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H),
          (Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} : ℝ) *
            (a H s / (Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ)) =
        ∑' p : {p : ℕ // p.Prime ∧ p ∉ S_bad}, (degOneCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s) := by
      have hsum_good : Summable fun p : {p : ℕ // p.Prime ∧ p ∉ S_bad} => (p.1 : ℝ) ^ (-s) := by
        have hp_sum : Summable fun n : ℕ => (n : ℝ) ^ (-s) := by
          simpa using Real.summable_nat_rpow_inv.mpr hs1
        exact hp_sum.comp_injective Subtype.val_injective
      -- Rewrite each `a H s` as `∑' p good, indicator (D_of p ~ H) p * p ^ (-s)` and pull the finite sum inside `tsum`!
      have ha_ind : ∀ H : Subgroup G,
          a H s = ∑' p : {p : ℕ // p.Prime ∧ p ∉ S_bad},
            if ∃ g : G, D_of p = Subgroup.map (MulAut.conj g).toMonoidHom H then (p.1 : ℝ) ^ (-s) else 0 := by
        intro H
        dsimp only [a]
        exact (tsum_subtype {p : {p : ℕ // p.Prime ∧ p ∉ S_bad} |
          ∃ g : G, D_of p = Subgroup.map (MulAut.conj g).toMonoidHom H} (fun p => (p.1 : ℝ) ^ (-s))).trans
          (tsum_congr fun p => by simp only [Set.indicator, Set.mem_ofPred_eq])
      simp_rw [ha_ind, div_eq_mul_inv]
      have hmul_pull : ∀ H : Subgroup G,
          (Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} : ℝ) *
            ((∑' p : {p : ℕ // p.Prime ∧ p ∉ S_bad},
              if ∃ g : G, D_of p = Subgroup.map (MulAut.conj g).toMonoidHom H then (p.1 : ℝ) ^ (-s) else 0) *
              (Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ)⁻¹) =
          ∑' p : {p : ℕ // p.Prime ∧ p ∉ S_bad},
            (Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} : ℝ) *
              ((Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ)⁻¹ *
                (if ∃ g : G, D_of p = Subgroup.map (MulAut.conj g).toMonoidHom H then (p.1 : ℝ) ^ (-s) else 0)) := by
        intro H
        rw [mul_comm (∑' _, _), ← mul_assoc, ← tsum_mul_left]
        refine tsum_congr fun p => ?_; ring
      simp_rw [hmul_pull]
      rw [← Summable.tsum_finsetSum (fun H _ => by
        refine (hsum_good.mul_left ((Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} : ℝ) *
          (Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ)⁻¹)).of_nonneg_of_le
          (fun p => by split_ifs <;> positivity)
          (fun p => by
            split_ifs
            · exact le_of_eq (by ring)
            · simp only [mul_zero]; positivity))]
      refine tsum_congr fun p => ?_
      -- At a fixed good prime `p`, the finite sum over cyclic `H` picks out precisely the conjugacy class of `D_of p`!
      haveI : (P_of p).IsPrime := hP_prime p
      haveI : (P_of p).LiesOver (Ideal.span {(p.1 : ℤ)}) := hP_over p
      have hdeg := degOneCount_fixedField_eq L C p.1 p.2.1 (hgood_unr p.1 p.2.1 p.2.2).2 (P_of p)
      rw [hdeg]
      let D := D_of p
      let Dclass := (Finset.univ : Finset (Subgroup G)).filter
        (fun H : Subgroup G => ∃ g : G, D = Subgroup.map (MulAut.conj g).toMonoidHom H)
      have hDclass_sub : Dclass ⊆ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H) := by
        intro H hH
        rcases (Finset.mem_filter.mp hH).2 with ⟨g, hg⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (hD_cyclic p).exists_generator with ⟨⟨d, hd⟩, hgen⟩
        have hH_eq : H = Subgroup.map (MulAut.conj g⁻¹).toMonoidHom D := by
          rw [hg, Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc]
        rw [hH_eq]
        refine ⟨⟨⟨MulAut.conj g⁻¹ d, ⟨d, hd, rfl⟩⟩, fun ⟨x, y, hy, hyx⟩ => ?_⟩⟩
        rcases hgen ⟨y, hy⟩ with ⟨k, hk⟩
        refine ⟨k, Subtype.ext ?_⟩
        have hk' : d ^ k = y := congr_arg Subtype.val hk
        change (MulAut.conj g⁻¹ d) ^ k = x
        rw [← hyx, ← hk']
        exact (map_zpow (MulAut.conj g⁻¹) d k).symm
      rw [← Finset.sum_subset hDclass_sub (fun H _ hnot => by
        have hne : ¬ ∃ g : G, D_of p = Subgroup.map (MulAut.conj g).toMonoidHom H := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [if_neg hne, mul_zero, mul_zero])]
      have hconst : ∀ H ∈ Dclass,
          (Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} : ℝ) *
            ((Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ)⁻¹ *
              (if ∃ g : G, D = Subgroup.map (MulAut.conj g).toMonoidHom H then (p.1 : ℝ) ^ (-s) else 0)) =
          (Nat.card {q : G ⧸ C // ∀ τ ∈ D, τ • q = q} : ℝ) * (Dclass.card : ℝ)⁻¹ * (p.1 : ℝ) ^ (-s) := by
        intro H hH
        have hmem := (Finset.mem_filter.mp hH).2
        simp only [hmem, ↓reduceIte]
        rcases hmem with ⟨g, hg⟩
        have hM : Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} =
            Nat.card {q : G ⧸ C // ∀ τ ∈ D, τ • q = q} := by
          rw [hg]
          refine Nat.card_congr
            { toFun := fun ⟨q, hq⟩ => ⟨g • q, fun τ hτ => by
                rcases hτ with ⟨τ₀, hτ₀, rfl⟩
                simpa [mul_smul, MulAut.conj_apply] using congr_arg (g • ·) (hq τ₀ hτ₀)⟩
              invFun := fun ⟨q, hq⟩ => ⟨g⁻¹ • q, fun τ hτ => by
                have h1 := hq (g * τ * g⁻¹) ⟨τ, hτ, rfl⟩
                simpa [mul_smul] using congr_arg (g⁻¹ • ·) h1⟩
              left_inv := fun ⟨q, _⟩ => by ext; simp
              right_inv := fun ⟨q, _⟩ => by ext; simp }
        have hcs : Nat.card {H' : Subgroup G // ∃ g' : G, H' = Subgroup.map (MulAut.conj g').toMonoidHom H} =
            Dclass.card := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          refine Finset.card_bij (fun H' _ => H'.1) (fun H' _ => ?_) (fun _ _ _ _ h => Subtype.ext h)
            (fun H' hH' => ?_)
          · rcases H'.2 with ⟨g', hg'⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, g * g'⁻¹, ?_⟩
            rw [hg, hg', Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc]
          · rcases (Finset.mem_filter.mp hH').2 with ⟨g', hg'⟩
            refine ⟨⟨H', g'⁻¹ * g, ?_⟩, Finset.mem_univ _, rfl⟩
            ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            have h1 : ∀ y : G, y ∈ H' ↔ g' * y * g'⁻¹ ∈ D := fun y => by
              rw [hg']; simp [Subgroup.mem_map, MulAut.conj_apply]
            constructor
            · intro hx
              have hy := (h1 x).mp hx
              rw [hg] at hy
              rcases hy with ⟨z, hz, hzeq⟩
              refine ⟨z, hz, ?_⟩
              have hzeq' : g * z * g⁻¹ = g' * x * g'⁻¹ := hzeq
              calc g'⁻¹ * g * z * (g'⁻¹ * g)⁻¹ = g'⁻¹ * (g * z * g⁻¹) * g' := by group
                _ = g'⁻¹ * (g' * x * g'⁻¹) * g' := by rw [hzeq']
                _ = x := by group
            · rintro ⟨z, hz, rfl⟩
              rw [h1]
              rw [hg]
              refine ⟨z, hz, ?_⟩
              change g * z * g⁻¹ = g' * (g'⁻¹ * g * z * (g'⁻¹ * g)⁻¹) * g'⁻¹
              group
        rw [hM, hcs]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hDpos : (Dclass.card : ℝ) ≠ 0 := by
        apply Nat.cast_ne_zero.mpr
        have hmem : D ∈ Dclass := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by ext x; simp⟩
        exact (Finset.card_pos.mpr ⟨D, hmem⟩).ne'
      change (Dclass.card : ℝ) * ((Nat.card {q : G ⧸ C // ∀ τ ∈ D, τ • q = q} : ℝ) * (Dclass.card : ℝ)⁻¹ * (p.1 : ℝ) ^ (-s)) =
        (Nat.card {q : G ⧸ C // ∀ τ ∈ D, τ • q = q} : ℝ) * (p.1 : ℝ) ^ (-s)
      field_simp [hDpos]
    rw [hsum_eq]
    exact hB s hs1 hs2
  -- Apply `cyclic_density_nonvanishing` to `C = Subgroup.zpowers σ`!
  let C := Subgroup.zpowers σ
  have hC_cyc : IsCyclic C :=
    ⟨⟨⟨σ, Subgroup.mem_zpowers σ⟩, fun ⟨x, hx⟩ => by
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩; exact ⟨n, rfl⟩⟩⟩
  rcases cyclic_density_nonvanishing a hconj hasymp C hC_cyc with ⟨δ, hδ, B, hB⟩
  -- Since `d C > 0` and `log (1 / (s - 1)) → +∞`, `a C s` cannot be identically `0`!
  have hd_pos : 0 < (Nat.card {τ : G // ∃ g : G, Subgroup.zpowers τ = Subgroup.map (MulAut.conj g).toMonoidHom C} : ℝ) /
      (Fintype.card G : ℝ) := by
    refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
    have hne : Nonempty {τ : G // ∃ g : G, Subgroup.zpowers τ = Subgroup.map (MulAut.conj g).toMonoidHom C} :=
      ⟨⟨σ, 1, by ext x; simp [C]⟩⟩
    exact_mod_cast Nat.card_pos (α := {τ : G // ∃ g : G, Subgroup.zpowers τ = Subgroup.map (MulAut.conj g).toMonoidHom C})
  set dC := (Nat.card {τ : G // ∃ g : G, Subgroup.zpowers τ = Subgroup.map (MulAut.conj g).toMonoidHom C} : ℝ) /
      (Fintype.card G : ℝ)
  have hnonempty : Nonempty {p : {p : ℕ // p.Prime ∧ p ∉ S_bad} //
      ∃ g : G, D_of p = Subgroup.map (MulAut.conj g).toMonoidHom C} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    -- Pick `s > 1` close enough to `1` that `dC * Real.log (1 / (s - 1)) > B + 1`!
    let t : ℝ := max (2 / δ) (Real.exp ((B + 1) / dC))
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    let s : ℝ := 1 + 1 / t
    have hs1 : 1 < s := by dsimp only [s]; linarith [div_pos one_pos ht_pos]
    have hs2 : s < 1 + δ := by
      dsimp only [s]
      have h1 : 2 / δ ≤ t := le_max_left _ _
      have h2 : 1 / t ≤ δ / 2 := by
        rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 2)]
        have := (div_le_iff₀ hδ).mp h1
        linarith
      linarith
    have ha0 : a C s = 0 := tsum_empty
    have hbd := hB s hs1 hs2
    rw [ha0, zero_sub, abs_neg] at hbd
    have hsub : 1 / (s - 1) = t := by dsimp only [s]; field_simp [ht_pos.ne']; ring
    have hlog_ge : (B + 1) / dC ≤ Real.log (1 / (s - 1)) := by
      rw [hsub]
      have h1 := Real.log_le_log (Real.exp_pos _) (le_max_right (2 / δ) (Real.exp ((B + 1) / dC)))
      rwa [Real.log_exp] at h1
    have hpos_log : 0 ≤ dC * Real.log (1 / (s - 1)) := by
      have : 1 ≤ 1 / (s - 1) := by
        rw [hsub]
        have h1 := le_max_right (2 / δ) (Real.exp ((B + 1) / dC))
        -- Wait: `B` might be negative, so just take `max 1`!
        by_cases hB0 : 0 ≤ (B + 1) / dC
        · exact le_trans (Real.one_le_exp hB0) h1
        · -- If `(B + 1) / dC < 0`, then `B < -1`, contradicting `0 ≤ |...| ≤ B`!
          have hBneg : B < -1 := by
            have := (div_neg_iff.mp (lt_of_not_ge hB0))
            rcases this with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> linarith
          linarith [abs_nonneg (dC * Real.log (1 / (s - 1)))]
      exact mul_nonneg hd_pos.le (Real.log_nonneg this)
    rw [abs_of_nonneg hpos_log] at hbd
    have hmul := (div_le_iff₀ hd_pos).mp hlog_ge
    linarith
  rcases hnonempty with ⟨⟨p, g, hg⟩⟩
  have ⟨hgtN, hunr⟩ := hgood_unr p.1 p.2.1 p.2.2
  -- Replace `P_of p` by `Q := g⁻¹ • P_of p` so `stabilizer G Q = C = Subgroup.zpowers σ`!
  let Q := g⁻¹ • P_of p
  haveI : (P_of p).IsPrime := hP_prime p
  haveI : (P_of p).LiesOver (Ideal.span {(p.1 : ℤ)}) := hP_over p
  have hQ_mem : Q ∈ (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 L) := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 L) G (Ideal.span {(p.1 : ℤ)}) (P_of p)]
    exact ⟨g⁻¹, rfl⟩
  have hQ_prime : Q.IsPrime := hQ_mem.1
  haveI : Q.IsPrime := hQ_prime
  have hQ_over : Q.LiesOver (Ideal.span {(p.1 : ℤ)}) := hQ_mem.2
  haveI : Q.LiesOver (Ideal.span {(p.1 : ℤ)}) := hQ_over
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro h0
    have h1 := hQ_over.over
    rw [h0] at h1
    have h2 : (⊥ : Ideal (𝓞 L)).under ℤ = ⊥ := by ext z; simp [Ideal.under]
    have hp_int : Prime (p.1 : ℤ) := Nat.prime_iff_prime_int.mp p.2.1
    exact (Ideal.span_singleton_eq_bot.not.mpr hp_int.ne_zero) (h1.trans h2)
  have hQ_max : Q.IsMaximal := IsPrime.isMaximal hQ_prime hQ_ne_bot
  have hstabQ : stabilizer G Q = C := by
    ext τ
    simp only [mem_stabilizer_iff, Q]
    have h1 : τ • (g⁻¹ • P_of p) = g⁻¹ • P_of p ↔ g * τ * g⁻¹ ∈ D_of p := by
      simp only [D_of, mem_stabilizer_iff]
      constructor
      · intro h; rw [mul_smul, mul_smul, h, smul_inv_smul]
      · intro h; have := congr_arg (g⁻¹ • ·) h; simpa [mul_smul] using this
    rw [h1, hg]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨z, hz, hzeq⟩
      have : z = τ := mul_left_cancel (mul_right_cancel hzeq)
      exact this ▸ hz
    · intro hτ; exact ⟨τ, hτ, rfl⟩
  rcases exists_frob_of_unramified L p.1 p.2.1 hunr Q with ⟨φ, hφ_mem, hφ_gen, hφ_frob⟩
  -- Since `σ ∈ C = stabilizer G Q = Subgroup.zpowers φ`, there exists `k ≥ 1` with `φ ^ k = σ`!
  have hσ_mem : σ ∈ Subgroup.zpowers φ := by
    rw [hφ_gen, hstabQ]; exact Subgroup.mem_zpowers σ
  rcases Subgroup.mem_zpowers_iff.mp hσ_mem with ⟨m, hm⟩
  have hord_pos : 0 < orderOf φ := orderOf_pos φ
  let r : ℕ := (m % (orderOf φ : ℤ)).toNat
  let k : ℕ := if r = 0 then orderOf φ else r
  have hk_pos : 1 ≤ k := by
    dsimp only [k]; split_ifs with hr
    · exact hord_pos
    · omega
  have hφ_pow : φ ^ k = σ := by
    have hmod_nn : 0 ≤ m % (orderOf φ : ℤ) := Int.emod_nonneg m (by omega)
    have hr_pow : φ ^ r = σ := by
      have : φ ^ r = φ ^ (m % (orderOf φ : ℤ)) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn]
      rw [this, zpow_mod_orderOf, hm]
    dsimp only [k]
    split_ifs with hr
    · rw [hr, pow_zero] at hr_pow
      rw [pow_orderOf_eq_one, hr_pow]
    · exact hr_pow
  -- By induction on `n`, `mk Q (φ ^ n • x) = (mk Q x) ^ (p ^ n)`!
  have hpow_frob : ∀ (n : ℕ) (x : 𝓞 L),
      Ideal.Quotient.mk Q ((φ ^ n) • x) = (Ideal.Quotient.mk Q x) ^ (p.1 ^ n) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        rw [pow_succ', mul_smul, hφ_frob, ih, ← pow_mul, ← pow_succ]
  refine ⟨p.1, k, Q, p.2.1, hgtN, hk_pos, hQ_max, hQ_over, fun x => ?_⟩
  rw [← hφ_pow]
  exact hpow_frob k x

end

end FODecide.FinFields
