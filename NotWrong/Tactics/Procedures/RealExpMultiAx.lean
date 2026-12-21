/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpAx

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Multi-Derivation Ax Differential Schanuel Theorem

This module proves **`multi_ax_differential_schanuel`**: given a field `F` of characteristic 0,
a subfield `C : Subfield F`, and `s` derivations `D : Fin s → FieldDeriv C` on `F`, let `K₀` be
their common constant subfield `{ a ∈ F | ∀ α, D α a = 0 }`. If `x, y : Fin r → F` (`r > 0`)
satisfy `y j ≠ 0`, `D α (y j) = y j * D α (x j)` for all `α, j`, and `x 0, …, x (r-1)` are
`ℚ`-linearly independent modulo `K₀`, then `{x 0, …, x (r-1), y 0, …, y (r-1)}` contains a
`K₀`-algebraically independent subset of cardinality at least `r + 1`.
-/

namespace FODecide.RealExp

open Polynomial

section MultiAx

/-- Extend a `FieldDeriv (⊥ : Subfield K)` to `RatFunc K` by differentiating polynomial
coefficients (so `X ↦ 0`). -/
noncomputable def extendDerivRatFunc {K : Type*} [Field K] [CharZero K]
    (δ : FieldDeriv (⊥ : Subfield K)) : FieldDeriv (⊥ : Subfield (RatFunc K)) := by
  classical
  let toRF : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have htoRF_inj : Function.Injective toRF := IsFractionRing.injective K[X] (RatFunc K)
  have hwd : ∀ p₁ q₁ p₂ q₂ : K[X], q₁ ≠ 0 → q₂ ≠ 0 → p₁ * q₂ = p₂ * q₁ →
      (toRF q₁ * toRF (δ.mapPoly p₁) - toRF p₁ * toRF (δ.mapPoly q₁)) / (toRF q₁) ^ 2 =
        (toRF q₂ * toRF (δ.mapPoly p₂) - toRF p₂ * toRF (δ.mapPoly q₂)) / (toRF q₂) ^ 2 := by
    intro p₁ q₁ p₂ q₂ hq1 hq2 heq
    have hd := congr_arg δ.mapPoly heq
    rw [δ.mapPoly_mul, δ.mapPoly_mul] at hd
    have hrf := congr_arg toRF hd
    simp only [map_add, map_mul] at hrf
    have heq_rf : toRF p₁ * toRF q₂ = toRF p₂ * toRF q₁ := by
      rw [← map_mul, ← map_mul, heq]
    have hq1_ne : toRF q₁ ≠ 0 := fun h0 => hq1 (htoRF_inj (h0.trans (map_zero _).symm))
    have hq2_ne : toRF q₂ ≠ 0 := fun h0 => hq2 (htoRF_inj (h0.trans (map_zero _).symm))
    rw [div_eq_div_iff (pow_ne_zero 2 hq1_ne) (pow_ne_zero 2 hq2_ne)]
    linear_combination (toRF q₁ * toRF q₂) * hrf -
      (toRF (δ.mapPoly q₁) * toRF q₂ + toRF q₁ * toRF (δ.mapPoly q₂)) * heq_rf
  let f (z : RatFunc K) : RatFunc K :=
    (toRF z.denom * toRF (δ.mapPoly z.num) - toRF z.num * toRF (δ.mapPoly z.denom)) / (toRF z.denom) ^ 2
  have hnum_denom : ∀ z : RatFunc K, z * toRF z.denom = toRF z.num := fun z => by
    have hd0 : z.denom ≠ 0 := RatFunc.denom_ne_zero z
    have hd_ne : toRF z.denom ≠ 0 := fun h0 => hd0 (htoRF_inj (h0.trans (map_zero _).symm))
    have hdiv : toRF z.num / toRF z.denom = z := RatFunc.num_div_denom z
    calc z * toRF z.denom = (toRF z.num / toRF z.denom) * toRF z.denom := by rw [hdiv]
      _ = toRF z.num := div_mul_cancel₀ _ hd_ne
  have hf_eq : ∀ (z : RatFunc K) (p q : K[X]), q ≠ 0 → z * toRF q = toRF p →
      f z = (toRF q * toRF (δ.mapPoly p) - toRF p * toRF (δ.mapPoly q)) / (toRF q) ^ 2 := by
    intro z p q hq hzq
    have hd0 : z.denom ≠ 0 := RatFunc.denom_ne_zero z
    have hnd : z * toRF z.denom = toRF z.num := hnum_denom z
    have hcross : z.num * q = p * z.denom := by
      apply htoRF_inj
      simp only [map_mul]
      linear_combination -toRF q * hnd + toRF z.denom * hzq
    exact hwd z.num z.denom p q hd0 hq hcross
  refine
    { toFun := f
      map_add' := fun a b => by
        have ha : a.denom ≠ 0 := RatFunc.denom_ne_zero a
        have hb : b.denom ≠ 0 := RatFunc.denom_ne_zero b
        have hab : a.denom * b.denom ≠ 0 := mul_ne_zero ha hb
        have ha_ne : toRF a.denom ≠ 0 := fun h0 => ha (htoRF_inj (h0.trans (map_zero _).symm))
        have hb_ne : toRF b.denom ≠ 0 := fun h0 => hb (htoRF_inj (h0.trans (map_zero _).symm))
        have ha_eq : a * toRF a.denom = toRF a.num := hnum_denom a
        have hb_eq : b * toRF b.denom = toRF b.num := hnum_denom b
        have hsum_eq : (a + b) * toRF (a.denom * b.denom) = toRF (a.num * b.denom + b.num * a.denom) := by
          simp only [map_add, map_mul]; linear_combination toRF b.denom * ha_eq + toRF a.denom * hb_eq
        rw [hf_eq (a + b) _ _ hab hsum_eq]
        simp only [δ.mapPoly_add, δ.mapPoly_mul, map_add, map_mul]
        dsimp only [f]
        field_simp [ha_ne, hb_ne]; ring
      map_mul' := fun a b => by
        have ha : a.denom ≠ 0 := RatFunc.denom_ne_zero a
        have hb : b.denom ≠ 0 := RatFunc.denom_ne_zero b
        have hab : a.denom * b.denom ≠ 0 := mul_ne_zero ha hb
        have ha_ne : toRF a.denom ≠ 0 := fun h0 => ha (htoRF_inj (h0.trans (map_zero _).symm))
        have hb_ne : toRF b.denom ≠ 0 := fun h0 => hb (htoRF_inj (h0.trans (map_zero _).symm))
        have ha_eq : a * toRF a.denom = toRF a.num := hnum_denom a
        have hb_eq : b * toRF b.denom = toRF b.num := hnum_denom b
        have hmul_eq : (a * b) * toRF (a.denom * b.denom) = toRF (a.num * b.num) := by
          simp only [map_mul]; linear_combination (b * toRF b.denom) * ha_eq + toRF a.num * hb_eq
        rw [hf_eq (a * b) _ _ hab hmul_eq, δ.mapPoly_mul, δ.mapPoly_mul]
        have ha_div : a = toRF a.num / toRF a.denom := (RatFunc.num_div_denom a).symm
        have hb_div : b = toRF b.num / toRF b.denom := (RatFunc.num_div_denom b).symm
        have hrhs : a * f b + b * f a =
            (toRF a.num / toRF a.denom) * f b + (toRF b.num / toRF b.denom) * f a := by
          rw [← ha_div, ← hb_div]
        rw [hrhs]
        dsimp only [f]
        simp only [map_add, map_mul]
        field_simp [ha_ne, hb_ne]; ring
      map_const' := fun c hc => by
        have hbot : c ∈ (⊥ : Subfield (RatFunc K)) := hc
        haveI : CharZero (RatFunc K) :=
          charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
        have hrat : ∃ q : ℚ, c = (q : RatFunc K) := by
          have hle : (⊥ : Subfield (RatFunc K)) ≤ (Rat.castHom (RatFunc K)).fieldRange := bot_le
          obtain ⟨q, hq⟩ := hle hbot
          exact ⟨q, hq.symm⟩
        obtain ⟨q, rfl⟩ := hrat
        have hqK : (q : K) ∈ (⊥ : Subfield K) := by
          rw [Rat.cast_def]; exact (⊥ : Subfield K).div_mem (intCast_mem _ _) (natCast_mem _ _)
        have hC : (q : RatFunc K) = toRF (Polynomial.C (q : K)) := by
          change (q : RatFunc K) = RatFunc.C (q : K)
          rw [map_ratCast]
        rw [hf_eq _ (Polynomial.C (q : K)) 1 one_ne_zero (by rw [map_one, mul_one, hC])]
        have h1 : δ.mapPoly (1 : K[X]) = 0 := by
          rw [show (1 : K[X]) = Polynomial.C 1 from Polynomial.C_1.symm, δ.mapPoly_C, δ.map_one, Polynomial.C_0]
        rw [δ.mapPoly_C, δ.map_const hqK, Polynomial.C_0, h1, map_zero, mul_zero, mul_zero, sub_self, zero_div] }

lemma extendDerivRatFunc_C {K : Type*} [Field K] [CharZero K]
    (δ : FieldDeriv (⊥ : Subfield K)) (a : K) :
    extendDerivRatFunc δ (RatFunc.C a) = RatFunc.C (δ a) := by
  classical
  let toRF : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have htoRF_inj : Function.Injective toRF := IsFractionRing.injective K[X] (RatFunc K)
  change (toRF (RatFunc.C a).denom * toRF (δ.mapPoly (RatFunc.C a).num) -
    toRF (RatFunc.C a).num * toRF (δ.mapPoly (RatFunc.C a).denom)) / (toRF (RatFunc.C a).denom) ^ 2 =
    RatFunc.C (δ a)
  have hd_ne : toRF (RatFunc.C a).denom ≠ 0 := fun h0 =>
    RatFunc.denom_ne_zero _ (htoRF_inj (h0.trans (map_zero _).symm))
  have hnd : (RatFunc.C a).num = Polynomial.C a * (RatFunc.C a).denom := by
    apply htoRF_inj
    rw [map_mul]
    have hdiv : toRF (RatFunc.C a).num / toRF (RatFunc.C a).denom = RatFunc.C a :=
      RatFunc.num_div_denom (RatFunc.C a)
    have hmul := congr_arg (· * toRF (RatFunc.C a).denom) hdiv
    rw [div_mul_cancel₀ _ hd_ne] at hmul
    exact hmul
  rw [hnd, δ.mapPoly_mul, δ.mapPoly_C]
  simp only [map_add, map_mul]
  have hC_eq : toRF (Polynomial.C (δ a)) = RatFunc.C (δ a) := rfl
  rw [hC_eq]
  field_simp [hd_ne]; ring

/-- Inductively construct an extension field `L` of `F` with `s` `F`-linearly independent elements
`t : Fin s → L` and a functorial derivation extension `extD` commuting with `emb : F →+* L`. -/
lemma exists_ratFunc_ext {F : Type u} [Field F] [CharZero F] :
    ∀ s : ℕ, ∃ (L : Type u) (_ : Field L) (_ : CharZero L)
      (emb : F →+* L) (t : Fin s → L)
      (extD : FieldDeriv (⊥ : Subfield F) → FieldDeriv (⊥ : Subfield L)),
      (∀ δ a, extD δ (emb a) = emb (δ a)) ∧
      (∀ c : Fin s → F, (∑ α : Fin s, emb (c α) * t α) = 0 → ∀ α : Fin s, c α = 0)
  | 0 => ⟨F, inferInstance, inferInstance, RingHom.id F, Fin.elim0, id,
      fun _ _ => rfl, fun _ _ α => Fin.elim0 α⟩
  | s + 1 => by
      obtain ⟨L, hFL, hCZL, emb, t, extD, hext, hli⟩ := exists_ratFunc_ext (F := F) s
      letI := hFL
      letI := hCZL
      haveI : CharZero (RatFunc L) :=
        charZero_of_injective_algebraMap (algebraMap L (RatFunc L)).injective
      refine ⟨RatFunc L, inferInstance, inferInstance,
        (RatFunc.C : L →+* RatFunc L).comp emb,
        Fin.lastCases (RatFunc.X : RatFunc L) (fun β => RatFunc.C (t β)),
        fun δ => extendDerivRatFunc (extD δ), ?_, ?_⟩
      · intro δ a
        change extendDerivRatFunc (extD δ) (RatFunc.C (emb a)) = RatFunc.C (emb (δ a))
        rw [extendDerivRatFunc_C, hext δ a]
      · intro c hsum α
        rw [Fin.sum_univ_castSucc] at hsum
        let a0 : L := ∑ β : Fin s, emb (c β.castSucc) * t β
        let a1 : L := emb (c (Fin.last s))
        have hlin : RatFunc.C a0 + RatFunc.C a1 * RatFunc.X = 0 := by
          have h1 : ∑ β : Fin s, RatFunc.C (emb (c β.castSucc)) * RatFunc.C (t β) = RatFunc.C a0 := by
            dsimp only [a0]; rw [map_sum]
            refine Finset.sum_congr rfl fun β _ => (map_mul RatFunc.C _ _).symm
          simpa only [RingHom.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last, h1] using hsum
        have ha1_0 : a1 = 0 := by
          have hpoly : (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X : L[X]) = 0 := by
            apply IsFractionRing.injective L[X] (RatFunc L)
            simp only [map_add, map_mul, map_zero]
            exact hlin
          have h1 := congr_arg (fun p : L[X] => p.coeff 1) hpoly
          simpa using h1
        have ha0_0 : a0 = 0 := by
          rw [ha1_0, map_zero, zero_mul, add_zero] at hlin
          exact RatFunc.C_injective (hlin.trans (map_zero RatFunc.C).symm)
        refine Fin.lastCases ?_ (fun β => ?_) α
        · exact emb.injective (ha1_0.trans (map_zero emb).symm)
        · exact hli (fun β => c β.castSucc) ha0_0 β

/-- **Multi-Derivation Ax Differential Schanuel Theorem**:
If `D : Fin s → FieldDeriv C` are derivations on a characteristic-0 field `F` with common
constant subfield `K₀ = { a ∈ F | ∀ α, D α a = 0 }`, and `x, y : Fin r → F` (`r > 0`) satisfy
`y j ≠ 0`, `D α (y j) = y j * D α (x j)`, and `x 0, …, x (r-1)` are `ℚ`-linearly independent
modulo `K₀`, then `{x 0, …, x (r-1), y 0, …, y (r-1)}` contains a `K₀`-algebraically independent
subset of cardinality at least `r + 1`. -/
theorem multi_ax_differential_schanuel {F : Type u} [Field F] [CharZero F]
    {C : Subfield F} {s : ℕ} (D : Fin s → FieldDeriv C)
    {r : ℕ} (hr : 0 < r) (x y : Fin r → F)
    (hy : ∀ j, y j ≠ 0)
    (hdiff : ∀ α j, D α (y j) = y j * D α (x j))
    (hlin : ∀ q : Fin r → ℚ, (∀ α : Fin s, ∑ j : Fin r, (q j : F) * D α (x j) = 0) → q = 0) :
    let K₀ : Subfield F :=
      { carrier := { a : F | ∀ α : Fin s, D α a = 0 }
        zero_mem' := fun α => (D α).map_zero
        one_mem' := fun α => (D α).map_one
        add_mem' := fun ha hb α => by rw [(D α).map_add, ha α, hb α, add_zero]
        neg_mem' := fun ha α => by rw [(D α).map_neg, ha α, neg_zero]
        mul_mem' := fun ha hb α => by rw [(D α).map_mul, ha α, hb α, mul_zero, mul_zero, add_zero]
        inv_mem' := fun {a} ha α => by
          by_cases h0 : a = 0
          · rw [h0, inv_zero, (D α).map_zero]
          · rw [(D α).map_inv h0, ha α, neg_zero, zero_div] }
    ∃ S : Finset (Fin r ⊕ Fin r),
      r + 1 ≤ S.card ∧
      AlgebraicIndependent K₀ (fun p : S => Sum.elim x y p.1) := by
  classical
  intro K₀
  obtain ⟨L, hFL, hCZL, emb, t, extD, hext, hli⟩ := exists_ratFunc_ext (F := F) s
  letI := hFL
  letI := hCZL
  let D_bot : Fin s → FieldDeriv (⊥ : Subfield F) := fun α =>
    { toFun := (D α).toFun
      map_add' := (D α).map_add'
      map_mul' := (D α).map_mul'
      map_const' := fun c hc => (D α).map_const' c ((bot_le : (⊥ : Subfield F) ≤ C) hc) }
  let D_ext : Fin s → FieldDeriv (⊥ : Subfield L) := fun α => extD (D_bot α)
  let D_tot : FieldDeriv (⊥ : Subfield L) :=
    { toFun := fun z => ∑ α : Fin s, t α * D_ext α z
      map_add' := fun a b => by
        simp only [(D_ext _).map_add, mul_add, Finset.sum_add_distrib]
      map_mul' := fun a b => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => by
          rw [(D_ext α).map_mul]; ring
      map_const' := fun c hc => by
        refine Finset.sum_eq_zero fun α _ => by
          rw [(D_ext α).map_const hc, mul_zero] }
  have hD_emb : ∀ a : F, D_tot (emb a) = ∑ α : Fin s, emb (D α a) * t α := fun a => by
    change ∑ α : Fin s, t α * extD (D_bot α) (emb a) = _
    refine Finset.sum_congr rfl fun α _ => by
      rw [hext (D_bot α) a, mul_comm]
  have hyL : ∀ j : Fin r, emb (y j) ≠ 0 := fun j h0 =>
    hy j (emb.injective (h0.trans (map_zero emb).symm))
  have hdiffL : ∀ j : Fin r, D_tot (emb (y j)) = emb (y j) * D_tot (emb (x j)) := fun j => by
    rw [hD_emb (y j), hD_emb (x j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by
      rw [hdiff α j, map_mul]; ring
  have hlinL : LinearIndependent ℚ (fun j : Fin r => D_tot (emb (x j))) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    have hsum0 : ∑ α : Fin s, emb (∑ j : Fin r, (q j : F) * D α (x j)) * t α = 0 := by
      rw [← hq]
      have h1 : ∀ j : Fin r, q j • D_tot (emb (x j)) =
          ∑ α : Fin s, (emb ((q j : F) * D α (x j))) * t α := fun j => by
        rw [hD_emb (x j), Algebra.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by
          rw [map_mul, map_ratCast]; simp [mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => by
        rw [map_sum, Finset.sum_mul]
    have hcoeff0 : ∀ α : Fin s, ∑ j : Fin r, (q j : F) * D α (x j) = 0 :=
      hli _ hsum0
    exact congr_fun (hlin q hcoeff0)
  obtain ⟨S, hScard, hSind⟩ := ax_differential_schanuel D_tot hr (emb ∘ x) (emb ∘ y) hyL hdiffL hlinL
  refine ⟨S, hScard, ?_⟩
  rw [algebraicIndependent_iff] at hSind ⊢
  intro P hP0
  let Ctot : Subfield L :=
    { carrier := { c : L | D_tot c = 0 }
      zero_mem' := D_tot.map_zero
      one_mem' := D_tot.map_one
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [D_tot.map_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq] at ha ⊢; rw [D_tot.map_neg, ha, neg_zero]
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [D_tot.map_mul, ha, hb, mul_zero, mul_zero, add_zero]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        by_cases h0 : a = 0
        · rw [h0, inv_zero, D_tot.map_zero]
        · rw [D_tot.map_inv h0, ha, neg_zero, zero_div] }
  let toCtot : K₀ →+* Ctot :=
    { toFun := fun a => ⟨emb a.1, by
        change D_tot (emb a.1) = 0
        rw [hD_emb a.1]
        refine Finset.sum_eq_zero fun α _ => by rw [a.2 α, map_zero, zero_mul]⟩
      map_one' := Subtype.ext (map_one emb)
      map_mul' := fun a b => Subtype.ext (map_mul emb a.1 b.1)
      map_zero' := Subtype.ext (map_zero emb)
      map_add' := fun a b => Subtype.ext (map_add emb a.1 b.1) }
  have hmap0 : MvPolynomial.aeval (fun p : S => Sum.elim (emb ∘ x) (emb ∘ y) p.1)
      (MvPolynomial.map toCtot P) = 0 := by
    have hcomp : ∀ Q : MvPolynomial S K₀,
        MvPolynomial.aeval (fun p : S => Sum.elim (emb ∘ x) (emb ∘ y) p.1)
          (MvPolynomial.map toCtot Q) = emb (MvPolynomial.aeval (fun p : S => Sum.elim x y p.1) Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp; rfl
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p₁ i ih₁ =>
          rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X,
            map_mul, MvPolynomial.aeval_X, map_mul, ih₁]
          congr 1; rcases i.1 with j | j <;> rfl
    rw [hcomp P, hP0, map_zero]
  have hPmap := hSind (MvPolynomial.map toCtot P) hmap0
  exact MvPolynomial.map_injective toCtot (RingHom.injective toCtot) (hPmap.trans (map_zero _).symm)

end MultiAx

end FODecide.RealExp
