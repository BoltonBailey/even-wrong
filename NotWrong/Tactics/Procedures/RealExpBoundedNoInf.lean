/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpAbhyankar
public import NotWrong.Tactics.Procedures.RealExpLinearAlign

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# General-Dimension Transcendence Degree Bound and No-Infinitesimal Boundedness

This module proves two key results combining our algebraic, differential, and valuation-theoretic
machinery (`RealExpAx`, `RealExpTrdeg`, `RealExpResTrdeg`, `RealExpAbhyankar`):
1. **`khovanskii_trdeg_le_subfield`**: If `b* : Fin n → N` is a Khovanskii point over `M`, then
   no `n + 1` elements `w : Fin (n + 1) → N` lying in `F = C(b*, e^{b*})` can be algebraically
   independent over `C = (embRingHom hM hN ι).fieldRange`.
2. **`khovanskii_no_unbounded_with_res_indep`**: Assuming no bounded Khovanskii point of dimension
   `1 ≤ j ≤ p` over `M` has `ℚ`-linearly independent residues modulo `resEmb(M)`, no Khovanskii
   point `b* = (v, u) : Fin (m + p) → N` (`m ≥ 1`) can have `v` `ℚ`-linearly independent modulo
   `V` and `u ∈ V^p` with residues `ℚ`-linearly independent modulo `resEmb(M)`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section BoundedNoInf

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Helper: in any char-0 field `K`, if `E = C(z_0, …, z_{t-1})` (`t ≤ n`), `F` is a subfield
between `E` and `K` that is finitely generated and algebraic over `E`, then no `n + 1` elements
`w : Fin (n + 1) → K` lying in `F` can be `C`-algebraically independent. -/
lemma not_algIndep_of_alg_over_fin_gen {K : Type*} [Field K] [CharZero K]
    (C : Subfield K) {t n : ℕ} (htn : t ≤ n)
    (z : Fin t → K)
    (F : Subfield K) (hCF : C ≤ F) (hzF : ∀ i : Fin t, z i ∈ F)
    (gensF : Finset K) (hF_eq : F = Subfield.closure ((C : Set K) ∪ (gensF : Set K)))
    (halg : ∀ g ∈ gensF, IsAlgebraic (Subfield.closure ((C : Set K) ∪ Set.range z)) g)
    (w : Fin (n + 1) → K) (hwF : ∀ k : Fin (n + 1), w k ∈ F) :
    ¬ AlgebraicIndependent C w := by
  classical
  intro hw_ind
  let E : Subfield K := Subfield.closure ((C : Set K) ∪ Set.range z)
  haveI : CharZero C := subfield_charZero C
  haveI : CharZero E := subfield_charZero E
  haveI : CharZero F := subfield_charZero F
  have hCE : C ≤ E := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hEF : E ≤ F := Subfield.closure_le.mpr fun a ha => by
    rcases ha with haC | ⟨i, rfl⟩
    · exact hCF haC
    · exact hzF i
  -- Extend `w` to a maximal `C`-algebraically independent set `B = w ∪ s_ext` inside `w ∪ gensF`
  let validS : Finset (Finset K) :=
    gensF.powerset.filter fun s =>
      AlgebraicIndependent C (Sum.elim w (fun x : s => x.1))
  have hempty_mem : (∅ : Finset K) ∈ validS := by
    refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩
    let eqv : Fin (n + 1) ⊕ (∅ : Finset K) ≃ Fin (n + 1) :=
      { toFun := Sum.elim id (fun x => absurd x.2 (Finset.notMem_empty _))
        invFun := Sum.inl
        left_inv := fun s => by cases s with | inl _ => rfl | inr x => exact absurd x.2 (Finset.notMem_empty _)
        right_inv := fun _ => rfl }
    have hcomp : Sum.elim w (fun x : (∅ : Finset K) => x.1) = w ∘ eqv := by
      ext s; cases s with | inl _ => rfl | inr x => exact absurd x.2 (Finset.notMem_empty _)
    rw [hcomp]
    exact hw_ind.comp eqv eqv.injective
  obtain ⟨s_ext, hs_mem, hs_max⟩ := validS.exists_max_image Finset.card ⟨∅, hempty_mem⟩
  have hs_sub : s_ext ⊆ gensF := Finset.mem_powerset.mp (Finset.mem_filter.mp hs_mem).1
  have hs_ind : AlgebraicIndependent C (Sum.elim w (fun x : s_ext => x.1)) :=
    (Finset.mem_filter.mp hs_mem).2
  let m : ℕ := s_ext.card
  let es : Fin m ≃ s_ext := (Fintype.equivFinOfCardEq (Fintype.card_coe s_ext)).symm
  let B : Fin (n + 1) ⊕ Fin m → K := Sum.elim w (fun j => (es j).1)
  have hB_ind : AlgebraicIndependent C B := by
    let eqv : Fin (n + 1) ⊕ Fin m ≃ Fin (n + 1) ⊕ s_ext := Equiv.sumCongr (Equiv.refl _) es
    have hcomp : B = Sum.elim w (fun x : s_ext => x.1) ∘ eqv := by
      ext s; rcases s with i | j <;> rfl
    rw [hcomp]; exact hs_ind.comp eqv eqv.injective
  let EB : Subfield K := Subfield.closure ((C : Set K) ∪ Set.range B)
  haveI : CharZero EB := subfield_charZero EB
  have hCEB : C ≤ EB := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hEBF : EB ≤ F := Subfield.closure_le.mpr fun a ha => by
    rcases ha with haC | ⟨p, rfl⟩
    · exact hCF haC
    · rcases p with k | j
      · exact hwF k
      · rw [hF_eq]; exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (hs_sub (es j).2)))
  -- Every `g ∈ gensF` is algebraic over `EB`!
  have hgens_alg : ∀ g ∈ gensF, IsAlgebraic EB g := by
    intro g hg
    by_cases hgs : g ∈ s_ext
    · have hgEB : g ∈ EB := Subfield.subset_closure (Or.inr ⟨Sum.inr (es.symm ⟨g, hgs⟩), by simp [B]⟩)
      exact ⟨Polynomial.X - Polynomial.C ⟨g, hgEB⟩, Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self g⟩
    · have hnot : ¬ AlgebraicIndependent C (Option.elim' g B) := by
        intro hind
        let s' : Finset K := insert g s_ext
        have hs'_sub : s' ⊆ gensF := Finset.insert_subset hg hs_sub
        have hs'_ind : AlgebraicIndependent C (Sum.elim w (fun x : s' => x.1)) := by
          let emb : Fin (n + 1) ⊕ s' ↪ Option (Fin (n + 1) ⊕ Fin m) :=
            { toFun := fun p => match p with
                | Sum.inl k => some (Sum.inl k)
                | Sum.inr ⟨x, hx⟩ =>
                    if hgx : x = g then none
                    else some (Sum.inr (es.symm ⟨x, (Finset.mem_insert.mp hx).resolve_left hgx⟩))
              inj' := fun p₁ p₂ h => by
                rcases p₁ with k₁ | ⟨x₁, hx₁⟩ <;> rcases p₂ with k₂ | ⟨x₂, hx₂⟩
                · simpa using h
                · dsimp only at h
                  by_cases h2 : x₂ = g
                  · simp [h2] at h
                  · simp [h2] at h
                · dsimp only at h
                  by_cases h1 : x₁ = g
                  · simp [h1] at h
                  · simp [h1] at h
                · dsimp only at h
                  by_cases h1 : x₁ = g <;> by_cases h2 : x₂ = g
                  · subst h1; subst h2; rfl
                  · simp [h1, h2] at h
                  · simp [h1, h2] at h
                  · simp only [dif_neg h1, dif_neg h2, Option.some.injEq, Sum.inr.injEq] at h
                    have h3 := congr_arg Subtype.val (es.symm.injective h)
                    exact congr_arg Sum.inr (Subtype.ext h3) }
          have hcomp : Sum.elim w (fun x : s' => x.1) = Option.elim' g B ∘ emb := by
            ext p; rcases p with k | ⟨x, hx⟩
            · rfl
            · change x = Option.elim' g B (if h : x = g then none else
                some (Sum.inr (es.symm ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩)))
              by_cases hgx : x = g
              · simp [hgx]
              · simp [hgx, B]
          rw [hcomp]; exact hind.comp emb emb.injective
        have hs'_mem : s' ∈ validS := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs'_sub, hs'_ind⟩
        have hle := hs_max s' hs'_mem
        rw [Finset.card_insert_of_notMem hgs] at hle
        omega
      exact isAlgebraic_of_not_algebraicIndependent_option C B hB_ind g hnot
  -- For each `k : Fin (n + 1)`, build a `C`-derivation `D_k` on `F` with `D_k(w_l) = δ_{kl}`!
  have hF_eq_EB : Subfield.closure ((EB : Set K) ∪ (gensF : Set K)) = F := by
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro a (haEB | hag)
      · exact hEBF haEB
      · rw [hF_eq]; exact Subfield.subset_closure (Or.inr hag)
    · rw [hF_eq, Subfield.closure_le]
      rintro a (haC | hag)
      · exact Subfield.subset_closure (Or.inl (hCEB haC))
      · exact Subfield.subset_closure (Or.inr hag)
  have hD_ex : ∀ k : Fin (n + 1), ∃ D : FieldDeriv (C.comap F.subtype),
      ∀ l : Fin (n + 1), D ⟨w l, hwF l⟩ = if l = k then 1 else 0 := fun k => by
    let p₀ : Fin (n + 1) ⊕ Fin m := Sum.inl k
    let K_k : Subfield K :=
      Subfield.closure ((C : Set K) ∪ (B '' { p : Fin (n + 1) ⊕ Fin m | p ≠ p₀ }))
    haveI : CharZero K_k := subfield_charZero K_k
    have hCK : C ≤ K_k := fun a ha => Subfield.subset_closure (Or.inl ha)
    have htr : ¬ IsAlgebraic K_k (B p₀) :=
      not_isAlgebraic_of_algebraicIndependent C B hB_ind p₀
    let E_k : Subfield K := Subfield.closure ((K_k : Set K) ∪ {B p₀})
    have hEk_eq : E_k = EB := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        rintro a (haK | haB)
        · exact (Subfield.closure_le.mpr (by
            rintro b (hbC | ⟨p, _, rfl⟩)
            · exact hCEB hbC
            · exact Subfield.subset_closure (Or.inr ⟨p, rfl⟩))) haK
        · rw [Set.mem_singleton_iff] at haB; rw [haB]
          exact Subfield.subset_closure (Or.inr ⟨p₀, rfl⟩)
      · rw [Subfield.closure_le]
        rintro a (haC | ⟨p, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (hCK haC))
        · by_cases hpp : p = p₀
          · subst hpp; exact Subfield.subset_closure (Or.inr rfl)
          · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨p, hpp, rfl⟩)))
    obtain ⟨_, d_Ek_raw, _, _, hd_p0⟩ := ratFuncEquivOfTranscendental K_k (B p₀) htr
    let d_Ek : FieldDeriv (C.comap E_k.subtype) :=
      { toFun := d_Ek_raw.toFun
        map_add' := d_Ek_raw.map_add'
        map_mul' := d_Ek_raw.map_mul'
        map_const' := fun a ha => d_Ek_raw.map_const' a (hCK ha) }
    let d_EB : FieldDeriv (C.comap EB.subtype) := congrSubfield hEk_eq d_Ek
    obtain ⟨d_ext, hd_ext⟩ := exists_extend_finset C gensF EB hCEB hgens_alg d_EB
    let d_F : FieldDeriv (C.comap F.subtype) := congrSubfield hF_eq_EB d_ext
    refine ⟨d_F, fun l => ?_⟩
    have hl_EB : w l ∈ EB := Subfield.subset_closure (Or.inr ⟨Sum.inl l, rfl⟩)
    have hl_Ek : w l ∈ E_k := hEk_eq.symm ▸ hl_EB
    have hl_F' : w l ∈ Subfield.closure ((EB : Set K) ∪ (gensF : Set K)) := hF_eq_EB.symm ▸ hwF l
    have hval1 : (d_F ⟨w l, hwF l⟩).1 = (d_ext ⟨w l, hl_F'⟩).1 :=
      congrSubfield_apply hF_eq_EB d_ext ⟨w l, hl_F'⟩
    have hval2 : (d_ext ⟨w l, hl_F'⟩).1 = (d_EB ⟨w l, hl_EB⟩).1 :=
      hd_ext ⟨w l, hl_EB⟩
    have hval3 : (d_EB ⟨w l, hl_EB⟩).1 = (d_Ek ⟨w l, hl_Ek⟩).1 :=
      congrSubfield_apply hEk_eq d_Ek ⟨w l, hl_Ek⟩
    apply Subtype.ext
    rw [hval1, hval2, hval3]
    by_cases hlk : l = k
    · subst hlk
      rw [if_pos rfl]
      exact hd_p0
    · rw [if_neg hlk]
      have hne : (Sum.inl l : Fin (n + 1) ⊕ Fin m) ≠ p₀ := fun h => hlk (Sum.inl.inj h)
      have hmemK : w l ∈ K_k := Subfield.subset_closure (Or.inr ⟨Sum.inl l, hne, rfl⟩)
      have hzero : d_Ek_raw ⟨w l, hl_Ek⟩ = 0 := d_Ek_raw.map_const hmemK
      exact congr_arg Subtype.val hzero
  choose D hD using hD_ex
  -- The `n + 1` vectors `v k := fun i : Fin t => D k ⟨z i, hzF i⟩` in `Fin t → F` are linearly
  -- dependent over `F` since `t ≤ n < n + 1`!
  have hnot_li : ¬ LinearIndependent F (fun k : Fin (n + 1) => fun i : Fin t => D k ⟨z i, hzF i⟩) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hsum0, k₀, hk₀_ne⟩ := hnot_li
  -- Form the combined `C`-derivation `D_tot := ∑ k, c k • D k` on `F`!
  let D_tot : FieldDeriv (C.comap F.subtype) :=
    { toFun := fun a => ∑ k : Fin (n + 1), c k * D k a
      map_add' := fun a b => by
        simp only [(D _).map_add, mul_add, Finset.sum_add_distrib]
      map_mul' := fun a b => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [(D k).map_mul]; ring
      map_const' := fun a ha => Finset.sum_eq_zero fun k _ => by rw [(D k).map_const ha, mul_zero] }
  -- Kernel of `D_tot` as a subfield of `F`!
  let kerF : Subfield F :=
    { carrier := { x : F | D_tot x = 0 }
      zero_mem' := D_tot.map_zero
      one_mem' := D_tot.map_one
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢; rw [D_tot.map_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by
        simp only [Set.mem_setOf_eq] at hx ⊢; rw [D_tot.map_neg, hx, neg_zero]
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢; rw [D_tot.map_mul, hx, hy, mul_zero, mul_zero, add_zero]
      inv_mem' := fun {x} hx => by
        simp only [Set.mem_setOf_eq] at hx ⊢
        by_cases h0 : x = 0
        · rw [h0, _root_.inv_zero, D_tot.map_zero]
        · rw [D_tot.map_inv h0, hx, neg_zero, zero_div] }
  -- `E` embeds into `kerF`, so `D_tot` vanishes on `E_F = E.comap F.subtype`!
  let E_F : Subfield F := E.comap F.subtype
  have hEF_le_ker : E_F ≤ kerF := by
    intro x hx
    have hE_le : E ≤ kerF.map F.subtype := Subfield.closure_le.mpr fun a ha => by
      rcases ha with haC | ⟨i, rfl⟩
      · exact ⟨⟨a, hCF haC⟩, D_tot.map_const haC, rfl⟩
      · refine ⟨⟨z i, hzF i⟩, ?_, rfl⟩
        have hi := congr_fun hsum0 i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        exact hi
    obtain ⟨y, hy_ker, hy_eq⟩ := hE_le hx
    have hxy : y = x := Subtype.ext hy_eq
    rwa [← hxy]
  -- Upgrade `D_tot` to a `FieldDeriv E_F`!
  let D_E : FieldDeriv E_F :=
    { toFun := D_tot.toFun
      map_add' := D_tot.map_add'
      map_mul' := D_tot.map_mul'
      map_const' := fun a ha => hEF_le_ker ha }
  -- Every `g ∈ gensF` is algebraic over `E_F` in `F`, hence `D_tot g = 0`!
  have hDtot_gens : ∀ g (hg : g ∈ gensF), D_tot ⟨g, hF_eq ▸ Subfield.subset_closure (Or.inr hg)⟩ = 0 := by
    intro g hg
    obtain ⟨P, hP_ne, hP0⟩ := halg g hg
    let toEF : E →+* E_F :=
      { toFun := fun e => ⟨⟨e.1, hEF e.2⟩, e.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have htoEF_inj : Function.Injective toEF := fun a b h =>
      Subtype.ext (congr_arg (fun x => x.1.1) h)
    let P_F : Polynomial E_F := Polynomial.map toEF P
    have hPF_ne : P_F ≠ 0 := fun h0 =>
      hP_ne (Polynomial.map_injective toEF htoEF_inj (h0.trans (Polynomial.map_zero _).symm))
    have hPF0 : Polynomial.aeval (⟨g, hF_eq ▸ Subfield.subset_closure (Or.inr hg)⟩ : F) P_F = 0 := by
      apply Subtype.ext
      have hgen : ∀ Q : Polynomial E,
          (Polynomial.aeval (⟨g, hF_eq ▸ Subfield.subset_closure (Or.inr hg)⟩ : F)
            (Polynomial.map toEF Q)).1 = Polynomial.aeval g Q := fun Q => by
        induction Q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
            rw [Polynomial.map_add, map_add, map_add, Subfield.coe_add, ih₁, ih₂]
        | monomial k e =>
            rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
            change (e.1 * g ^ k) = e.1 * g ^ k; rfl
      rw [hgen P, hP0]; rfl
    exact D_E.map_eq_zero_of_isAlgebraic ⟨P_F, hPF_ne, hPF0⟩
  -- Therefore `kerF = ⊤`, so `D_tot ⟨w k₀, hwF k₀⟩ = 0`!
  have hF_le_ker' : Subfield.closure ((C : Set K) ∪ (gensF : Set K)) ≤ kerF.map F.subtype := by
    rw [Subfield.closure_le]
    rintro a (haC | hag)
    · exact ⟨⟨a, hCF haC⟩, D_tot.map_const haC, rfl⟩
    · exact ⟨⟨a, hF_eq ▸ Subfield.subset_closure (Or.inr hag)⟩, hDtot_gens a hag, rfl⟩
  have hDtot_wk0 : D_tot ⟨w k₀, hwF k₀⟩ = 0 := by
    obtain ⟨y, hy_ker, hy_eq⟩ := hF_le_ker' (hF_eq ▸ hwF k₀)
    have hy : y = ⟨w k₀, hwF k₀⟩ := Subtype.ext hy_eq
    rwa [← hy]
  -- On the other hand, `D_tot ⟨w k₀, hwF k₀⟩ = c k₀ ≠ 0`!
  have hDtot_eval : D_tot ⟨w k₀, hwF k₀⟩ = c k₀ := by
    change ∑ k : Fin (n + 1), c k * D k ⟨w k₀, hwF k₀⟩ = c k₀
    rw [Finset.sum_eq_single k₀]
    · rw [hD k₀ k₀, if_pos rfl, mul_one]
    · intro k _ hkne
      rw [hD k k₀, if_neg (Ne.symm hkne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hDtot_eval] at hDtot_wk0
  exact hk₀_ne hDtot_wk0

/-- **General-Dimension Subfield Transcendence Degree Bound**:
If `b* : Fin n → N` is a Khovanskii point over `M`, then NO `n + 1` elements `w : Fin (n + 1) → N`
in the subfield `F = C(b*, e^{b*})` can be algebraically independent over `C = emb(M)`. -/
theorem khovanskii_trdeg_le_subfield (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {n : ℕ} (bstar : Fin n → N)
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) n
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    let C : Subfield N := (embRingHom hM hN ι).fieldRange
    let xy : Fin n ⊕ Fin n → N := Sum.elim bstar (mExp (M := N) ∘ bstar)
    let F : Subfield N := Subfield.closure ((C : Set N) ∪ Set.range xy)
    ∀ w : Fin (n + 1) → N, (∀ k : Fin (n + 1), w k ∈ F) → ¬ AlgebraicIndependent C w := by
  classical
  letI := mwField hM; letI := mwField hN
  letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  haveI : CharZero N := inferInstance
  intro hQ0 hJdet C xy F w hwF
  -- Pick a maximal `C`-algebraically independent subset `s_max ⊆ Fin n ⊕ Fin n`!
  let validS : Finset (Finset (Fin n ⊕ Fin n)) :=
    Finset.univ.filter fun u => AlgebraicIndependent C (fun p : u => xy p.1)
  have hempty : (∅ : Finset (Fin n ⊕ Fin n)) ∈ validS := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [algebraicIndependent_iff]
    intro P hP0
    have hP_C : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
      ext d
      by_cases hd : d = 0
      · subst hd; rw [MvPolynomial.coeff_C, if_pos rfl]; rfl
      · exfalso
        obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hd
        exact Finset.notMem_empty x.1 x.2
    rw [hP_C, MvPolynomial.aeval_C] at hP0
    have hc0 : MvPolynomial.constantCoeff P = 0 := Subtype.ext hP0
    rw [hP_C, hc0, map_zero]
  obtain ⟨s_max, hs_mem, hs_max⟩ := validS.exists_max_image Finset.card ⟨∅, hempty⟩
  have hs_ind : AlgebraicIndependent C (fun p : s_max => xy p.1) := (Finset.mem_filter.mp hs_mem).2
  have ht_le : s_max.card ≤ n := khovanskii_trdeg_le hM hN ι bstar Q hQ0 hJdet s_max hs_ind
  let t : ℕ := s_max.card
  let e_s : Fin t ≃ s_max := (Fintype.equivFinOfCardEq (Fintype.card_coe s_max)).symm
  let z : Fin t → N := fun i => xy (e_s i).1
  let gensF : Finset N := Finset.univ.image xy
  have hF_eq : F = Subfield.closure ((C : Set N) ∪ (gensF : Set N)) := by
    change Subfield.closure _ = _
    congr 1; congr 1; ext a; simp [gensF]
  have halg : ∀ g ∈ gensF, IsAlgebraic (Subfield.closure ((C : Set N) ∪ Set.range z)) g := by
    intro g hg
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hg
    by_cases hp : p ∈ s_max
    · have hpE : xy p ∈ Subfield.closure ((C : Set N) ∪ Set.range z) :=
        Subfield.subset_closure (Or.inr ⟨e_s.symm ⟨p, hp⟩, by simp [z]⟩)
      exact ⟨Polynomial.X - Polynomial.C ⟨xy p, hpE⟩, Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self (xy p)⟩
    · have hnot : ¬ AlgebraicIndependent C (Option.elim' (xy p) (fun q : s_max => xy q.1)) := by
        intro hind
        let s' : Finset (Fin n ⊕ Fin n) := insert p s_max
        have hs'_ind : AlgebraicIndependent C (fun q : s' => xy q.1) := by
          let eqv : s' ≃ Option s_max :=
            { toFun := fun q => if h : q.1 = p then none else some ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left h⟩
              invFun := fun o => match o with
                | none => ⟨p, Finset.mem_insert_self p s_max⟩
                | some q => ⟨q.1, Finset.mem_insert_of_mem q.2⟩
              left_inv := fun ⟨q, hq⟩ => by
                dsimp only; split_ifs with h
                · subst h; rfl
                · rfl
              right_inv := fun o => by
                cases o with
                | none => simp
                | some q =>
                    have hne : q.1 ≠ p := fun h => hp (h ▸ q.2)
                    simp [hne] }
          have hcomp : (fun q : s' => xy q.1) = (Option.elim' (xy p) (fun q : s_max => xy q.1)) ∘ eqv := by
            funext ⟨q, hq⟩
            change xy q = Option.elim' (xy p) (fun q : s_max => xy q.1)
              (if h : q = p then none else some ⟨q, _⟩)
            by_cases h : q = p
            · subst h; simp
            · simp only [dif_neg h, Option.elim'_some]
          rw [hcomp]; exact hind.comp eqv eqv.injective
        have hs'_mem : s' ∈ validS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_ind⟩
        have hle := hs_max s' hs'_mem
        rw [Finset.card_insert_of_notMem hp] at hle
        omega
      have halg' := isAlgebraic_of_not_algebraicIndependent_option C (fun q : s_max => xy q.1)
        hs_ind (xy p) hnot
      have hsub_eq : Subfield.closure ((C : Set N) ∪ Set.range (fun q : s_max => xy q.1)) =
          Subfield.closure ((C : Set N) ∪ Set.range z) := by
        congr 1; congr 1; ext a
        simp only [Set.mem_range, z]
        exact ⟨fun ⟨q, hq⟩ => ⟨e_s.symm q, by simpa using hq⟩, fun ⟨k, hk⟩ => ⟨e_s k, hk⟩⟩
      rwa [hsub_eq] at halg'
  exact not_algIndep_of_alg_over_fin_gen C ht_le z F
    (fun a ha => Subfield.subset_closure (Or.inl ha))
    (fun i => Subfield.subset_closure (Or.inr ⟨(e_s i).1, rfl⟩))
    gensF hF_eq halg w hwF

/-- Helper: `mExp` of `ℚ`-linearly independent unbounded elements `v : Fin m → N` are
valuation-independent over `V^×`. -/
lemma mExp_val_indep_of_unbounded_indep (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {m : ℕ} (v : Fin m → N) :
    letI := mwField hM; letI := mwField hN; letI := mwLinearOrder hN
    (∀ q : Fin m → ℚ, (∑ i : Fin m, (q i : N) * v i) ∈ convexHullSubring hM hN ι → q = 0) →
    ∀ a : Fin m → ℤ, a ≠ 0 →
      ¬ (∃ c₁ c₂ : M, (letI := mwLinearOrder hM; 0 < c₁) ∧ (letI := mwLinearOrder hM; 0 < c₂) ∧
          ι c₁ ≤ |∏ j : Fin m, (mExp (v j)) ^ (a j)| ∧
          |∏ j : Fin m, (mExp (v j)) ^ (a j)| ≤ ι c₂) := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro hv_ind a ha_ne ⟨c₁, c₂, hc₁_pos, _, hc₁_le, hc₂_le⟩
  let V := convexHullSubring hM hN ι
  let y : N := ∑ j : Fin m, (a j : N) * v j
  have hy_notV : y ∉ V := by
    intro hyV
    have hq0 := hv_ind (fun j => (a j : ℚ)) (by
      convert hyV using 1; refine Finset.sum_congr rfl fun j _ => by push_cast; rfl)
    apply ha_ne; funext j
    exact Int.cast_eq_zero.mp (congr_fun hq0 j)
  -- `∏ j, (mExp (v j)) ^ (a j) = mExp y`
  have hprod_eq : ∏ j : Fin m, (mExp (v j)) ^ (a j) = mExp y := by
    have hexp_nat : ∀ (k : ℕ) (t : N), (mExp t) ^ k = mExp ((k : N) * t) := fun k t => by
      induction k with
      | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact (m_exp_zero hN).symm
      | succ k ih =>
          rw [pow_succ, ih]
          have ha := m_exp_add hN ((k : N) * t) t
          change mExp ((k : N) * t + t) = mExp ((k : N) * t) * mExp t at ha
          rw [← ha]; congr 1; push_cast; ring
    have hexp_zpow : ∀ (x : N) (k : ℤ), (mExp x) ^ k = mExp ((k : N) * x) := fun x k => by
      cases k with
      | ofNat k => simpa using hexp_nat k x
      | negSucc k =>
          rw [zpow_negSucc, hexp_nat (k + 1) x, ← mw_exp_neg hN]
          congr 1; push_cast; ring
    have hexp_sum : ∀ (s : Finset (Fin m)) (f : Fin m → N),
        ∏ j ∈ s, mExp (f j) = mExp (∑ j ∈ s, f j) := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact (m_exp_zero hN).symm
      | insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih]
          exact (m_exp_add hN (f j) (∑ k ∈ s, f k)).symm
    rw [← hexp_sum Finset.univ (fun j => (a j : N) * v j)]
    exact Finset.prod_congr rfl fun j _ => hexp_zpow (v j) (a j)
  rw [hprod_eq, abs_of_pos (mw_exp_pos hN y)] at hc₁_le hc₂_le
  -- Either `0 ≤ y` (so `y < 1 + y ≤ mExp y ≤ ι c₂`, hence `y ∈ V`) or `y < 0` (so `-y < mExp (-y) = (mExp y)⁻¹ ≤ ι (c₁⁻¹)`, hence `y ∈ V`)!
  rcases le_or_gt (0 : N) y with hy_nn | hy_neg
  · have h1 : y ≤ mExp y := le_trans (by linarith) (mw_exp_ge hN y)
    exact hy_notV ⟨c₂, by rw [abs_of_nonneg hy_nn]; exact le_trans h1 hc₂_le⟩
  · have h1 : -y ≤ mExp (-y) := le_trans (by linarith) (mw_exp_ge hN (-y))
    have h2 : mExp (-y) = (mExp y)⁻¹ := mw_exp_neg hN y
    have hc₁_N_pos : (0 : N) < ι c₁ := by
      rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc₁_pos
    have hinv_le : (mExp y)⁻¹ ≤ ι (c₁⁻¹) := by
      have h3 : (mExp y)⁻¹ ≤ (ι c₁)⁻¹ := inv_anti₀ hc₁_N_pos hc₁_le
      have h4 : (ι c₁)⁻¹ = ι (c₁⁻¹) := by
        change (embRingHom hM hN ι c₁)⁻¹ = embRingHom hM hN ι (c₁⁻¹)
        exact (map_inv₀ (embRingHom hM hN ι) c₁).symm
      rwa [← h4]
    exact hy_notV ⟨c₁⁻¹, by rw [abs_of_neg hy_neg]; exact le_trans (h2 ▸ h1) hinv_le⟩

/-- **No-Infinitesimal General-Dimension Boundedness Theorem**:
If no bounded Khovanskii point `u' : Fin j → V` (`1 ≤ j ≤ p`) over `M` has residues `ℚ`-linearly
independent modulo `resEmb(M)`, then NO Khovanskii point `b* : Fin (m + p) → N` (`m ≥ 1`) over `M`
can have its first `m` coordinates `v` `ℚ`-linearly independent modulo `V` and its last `p`
coordinates `u ∈ V^p` with residues `ℚ`-linearly independent modulo `resEmb(M)`. -/
theorem khovanskii_no_unbounded_with_res_indep (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {m p : ℕ} (hm : 0 < m)
    (bstar : Fin (m + p) → N)
    (Q : letI := mwField hM; Fin (m + p) → MvPolynomial (Fin ((m + p) + (m + p))) M) :
    letI := mwField hM; letI := mwField hN
    let V := convexHullSubring hM hN ι
    (∀ i : Fin (m + p), aeval (expLiftRing (mExp (M := N)) (m + p) bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) (m + p)
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    (∀ q : Fin m → ℚ,
      (∑ i : Fin m, (q i : N) * bstar (finSumFinEquiv (Sum.inl i))) ∈ V → q = 0) →
    (hu : ∀ j : Fin p, bstar (finSumFinEquiv (Sum.inr j)) ∈ V) →
    (∀ q : Fin p → ℚ,
      (∑ j : Fin p, (q j : ResField hM hN ι) *
        Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
          ⟨bstar (finSumFinEquiv (Sum.inr j)), hu j⟩) ∈ (resEmb hM hN ι).fieldRange →
      q = 0) →
    (∀ (j : ℕ), 0 < j → j ≤ p →
      ∀ (u' : Fin j → V),
        (∀ q : Fin j → ℚ,
          (∑ i : Fin j, (q i : ResField hM hN ι) *
            Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) (u' i)) ∈ (resEmb hM hN ι).fieldRange →
          q = 0) →
        ∀ (Q' : Fin j → MvPolynomial (Fin (j + j)) M),
          (∀ i : Fin j, aeval (expLiftRing (mExp (M := N)) j (fun k => (u' k).1))
            (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) →
          (expSysJacRing (mExp (M := N)) j
            (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) (fun k => (u' k).1)).det = 0) →
    False := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro V hQ0 hJdet hv_ind hu hu_res_ind hno_bdd
  let C : Subfield N := (embRingHom hM hN ι).fieldRange
  let xy : Fin (m + p) ⊕ Fin (m + p) → N := Sum.elim bstar (mExp (M := N) ∘ bstar)
  let F : Subfield N := Subfield.closure ((C : Set N) ∪ Set.range xy)
  let v : Fin m → N := fun i => bstar (finSumFinEquiv (Sum.inl i))
  by_cases hp0 : p = 0
  · subst hp0
    -- `p = 0`: `unbounded_val_indep` gives `m + 1` `C`-alg indep elements in `F`!
    obtain ⟨w₀, ⟨q₀, hq₀⟩, _, hw₀_ind⟩ := unbounded_val_indep hM hN ι hm v hv_ind
    let w : Fin (m + 1) → N := Fin.cons w₀ (fun i : Fin m => mExp (v i))
    have hwF : ∀ k : Fin (m + 1), w k ∈ F := fun k =>
      Fin.cases (by
        simp only [w, Fin.cons_zero, hq₀]
        refine F.sum_mem fun i _ => F.mul_mem ?_ ?_
        · exact Subfield.subset_closure (Or.inl ⟨(q₀ i : M), map_ratCast (embRingHom hM hN ι) _⟩)
        · exact Subfield.subset_closure (Or.inr ⟨Sum.inl (finSumFinEquiv (Sum.inl i)), rfl⟩))
        (fun i => by
          simp only [w, Fin.cons_succ]
          exact Subfield.subset_closure (Or.inr ⟨Sum.inr (finSumFinEquiv (Sum.inl i)), rfl⟩)) k
    exact khovanskii_trdeg_le_subfield hM hN ι bstar Q hQ0 hJdet w hwF hw₀_ind
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    let u : Fin p → V := fun j => ⟨bstar (finSumFinEquiv (Sum.inr j)), hu j⟩
    let mkV := Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
    let ū : Fin p → ResField hM hN ι := fun j => mkV (u j)
    let C_res : Subfield (ResField hM hN ι) := (resEmb hM hN ι).fieldRange
    -- Step 1: `res_trdeg_of_no_bounded_khovanskii` gives `p + 1` `C_res`-alg indep elements in `F_res`!
    obtain ⟨ā, hā_ind⟩ := res_trdeg_of_no_bounded_khovanskii hM hN ι p hp_pos
      (fun j hj1 hjp u' hu'_lin ⟨Q', hQ'0, hQ'det⟩ => hQ'det (hno_bdd j hj1 hjp u' hu'_lin Q' hQ'0))
      u hu_res_ind
    -- Step 2: Every element of `F_res = C_res(ū, resExp ∘ ū)` is the residue of some element in `V ∩ F`!
    let imgVF : Subfield (ResField hM hN ι) :=
      { carrier := { r : ResField hM hN ι | ∃ x : V, x.1 ∈ F ∧ mkV x = r }
        zero_mem' := ⟨0, F.zero_mem, map_zero mkV⟩
        one_mem' := ⟨1, F.one_mem, map_one mkV⟩
        add_mem' := fun ⟨x, hxF, hxr⟩ ⟨y, hyF, hyr⟩ =>
          ⟨x + y, F.add_mem hxF hyF, by rw [map_add, hxr, hyr]⟩
        neg_mem' := fun ⟨x, hxF, hxr⟩ =>
          ⟨-x, F.neg_mem hxF, by rw [map_neg, hxr]⟩
        mul_mem' := fun ⟨x, hxF, hxr⟩ ⟨y, hyF, hyr⟩ =>
          ⟨x * y, F.mul_mem hxF hyF, by rw [map_mul, hxr, hyr]⟩
        inv_mem' := fun {r} ⟨x, hxF, hxr⟩ => by
          by_cases hr0 : r = 0
          · subst hr0; exact ⟨0, F.zero_mem, by rw [_root_.inv_zero, map_zero]⟩
          · have hmk_ne : mkV x ≠ 0 := hxr.symm ▸ hr0
            have hinvV : x.1⁻¹ ∈ V := (inv_mem_convexHull_of_res_ne_zero hM hN ι x hmk_ne).2
            have hx_ne : x.1 ≠ 0 := fun h0 => hmk_ne (by rw [show x = 0 from Subtype.ext h0, map_zero])
            refine ⟨⟨x.1⁻¹, hinvV⟩, F.inv_mem hxF, ?_⟩
            have hmul : mkV x * mkV ⟨x.1⁻¹, hinvV⟩ = 1 := by
              rw [← map_mul]
              have h1 : x * ⟨x.1⁻¹, hinvV⟩ = (1 : V) := Subtype.ext (mul_inv_cancel₀ hx_ne)
              rw [h1, map_one]
            rw [hxr] at hmul
            exact eq_inv_of_mul_eq_one_right hmul }
    have hFres_le : Subfield.closure ((C_res : Set (ResField hM hN ι)) ∪
        Set.range ū ∪ Set.range (resExp hM hN ι ∘ ū)) ≤ imgVF := by
      rw [Subfield.closure_le]
      rintro r ((hrC | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · obtain ⟨c, rfl⟩ := hrC
        exact ⟨⟨embRingHom hM hN ι c, ⟨|c|, by
          change |ι c| ≤ ι |c|
          rw [emb_abs hM hN ι]⟩⟩, Subfield.subset_closure (Or.inl ⟨c, rfl⟩), rfl⟩
      · exact ⟨u j, Subfield.subset_closure (Or.inr ⟨Sum.inl (finSumFinEquiv (Sum.inr j)), rfl⟩), rfl⟩
      · have hexpV : mExp (u j).1 ∈ V := by
          obtain ⟨B, hB⟩ := (u j).2
          refine ⟨mExp B, ?_⟩
          rw [abs_of_pos (mw_exp_pos hN _)]
          have hle : (u j).1 ≤ ι B := le_trans (le_abs_self _) hB
          have hexp_le : mExp (u j).1 ≤ mExp (ι B) := by
            have h1 : (1 : N) ≤ mExp (ι B - (u j).1) := by linarith [mw_exp_ge hN (ι B - (u j).1)]
            have hmul : mExp (ι B) = mExp (u j).1 * mExp (ι B - (u j).1) := by
              have ha := m_exp_add hN (u j).1 (ι B - (u j).1)
              change mExp ((u j).1 + (ι B - (u j).1)) = mExp (u j).1 * mExp (ι B - (u j).1) at ha
              rw [← ha]; congr 1; ring
            rw [hmul]
            exact le_mul_of_one_le_right (le_of_lt (mw_exp_pos hN _)) h1
          rwa [← emb_exp ι B] at hexp_le
        refine ⟨⟨mExp (u j).1, hexpV⟩,
          Subfield.subset_closure (Or.inr ⟨Sum.inr (finSumFinEquiv (Sum.inr j)), rfl⟩), rfl⟩
    have ha_ex : ∀ k : Fin (p + 1), ∃ x : V, x.1 ∈ F ∧ mkV x = (ā k).1 :=
      fun k => hFres_le (ā k).2
    choose a haF ha_mk using ha_ex
    -- Step 3: `ā'` as `Fin (p + 1) → ResField` is `C_res`-algebraically independent!
    have ha_res_ind : AlgebraicIndependent C_res (fun k : Fin (p + 1) => mkV (a k)) := by
      rw [algebraicIndependent_iff] at hā_ind ⊢
      intro P hP0
      let F_res := Subfield.closure ((C_res : Set (ResField hM hN ι)) ∪
        Set.range ū ∪ Set.range (resExp hM hN ι ∘ ū))
      let toCF : C_res →+* C_res.comap F_res.subtype :=
        { toFun := fun c => ⟨⟨c.1, Subfield.subset_closure (Or.inl (Or.inl c.2))⟩, c.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have htoCF_inj : Function.Injective toCF := fun c₁ c₂ h =>
        Subtype.ext (congr_arg (fun x => x.1.1) h)
      have haeval_eq : ∀ Q : MvPolynomial (Fin (p + 1)) C_res,
          (MvPolynomial.aeval ā (MvPolynomial.map toCF Q)).1 =
            MvPolynomial.aeval (fun k => mkV (a k)) Q := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C c => simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]; rfl
        | add q₁ q₂ ih₁ ih₂ =>
            rw [map_add, map_add, map_add]
            change (aeval ā _).1 + (aeval ā _).1 = _
            rw [ih₁, ih₂]
        | mul_X q₁ k ih =>
            rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
            change (aeval ā _).1 * (ā k).1 = _
            rw [ih, ha_mk k]
      have hP_Fres0 : MvPolynomial.aeval ā (MvPolynomial.map toCF P) = 0 :=
        Subtype.ext ((haeval_eq P).trans hP0)
      have hmap0 := hā_ind (MvPolynomial.map toCF P) hP_Fres0
      exact MvPolynomial.map_injective toCF htoCF_inj (hmap0.trans (map_zero _).symm)
    -- Step 4: Combine `a : Fin (p + 1) → V` and `mExp ∘ v : Fin m → N` via `abhyankar_res_val_algIndep`!
    have hab_ind : AlgebraicIndependent C
        (Sum.elim (fun k : Fin (p + 1) => (a k).1) (fun i : Fin m => mExp (v i))) :=
      abhyankar_res_val_algIndep hM hN ι a ha_res_ind (fun i => mExp (v i))
        (fun i => ne_of_gt (mw_exp_pos hN (v i)))
        (mExp_val_indep_of_unbounded_indep hM hN ι v hv_ind)
    -- Step 5: Reindex to `Fin ((m + p) + 1) → N` lying in `F`, contradicting `khovanskii_trdeg_le_subfield`!
    let eqv : Fin ((m + p) + 1) ≃ Fin (p + 1) ⊕ Fin m :=
      (finCongr (by omega : (m + p) + 1 = (p + 1) + m)).trans finSumFinEquiv.symm
    let w : Fin ((m + p) + 1) → N :=
      Sum.elim (fun k : Fin (p + 1) => (a k).1) (fun i : Fin m => mExp (v i)) ∘ eqv
    have hwF : ∀ k : Fin ((m + p) + 1), w k ∈ F := fun k => by
      dsimp only [w, Function.comp_apply]
      cases h : eqv k with
      | inl j => exact haF j
      | inr i => exact Subfield.subset_closure (Or.inr ⟨Sum.inr (finSumFinEquiv (Sum.inl i)), rfl⟩)
    exact khovanskii_trdeg_le_subfield hM hN ι bstar Q hQ0 hJdet w hwF
      (hab_ind.comp eqv eqv.injective)

end BoundedNoInf

end FODecide.RealExp
