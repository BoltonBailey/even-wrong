/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpResTrdeg
public import NotWrong.Tactics.Procedures.RealExpTrdeg

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Abhyankar's Valuation–Residue Transcendence Inequality (`abhyankar_res_val_algIndep`)

For any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms` with convex valuation ring
`V = convexHullSubring hM hN ι`, maximal ideal `m_V = infinitesimalIdeal hM hN ι`, and residue
field `ResField hM hN ι = V ⧸ m_V`:

If:
1. `a : Fin p → V` has residues `ā : Fin p → ResField hM hN ι` that are algebraically independent
   over `C_res = (resEmb hM hN ι).fieldRange`, and
2. `w : Fin q → N` are nonzero elements that are valuation-independent over `V^×` (every nontrivial
   integer Laurent monomial `∏ j, (w j) ^ (e j)` (`e ≠ 0`) does not lie in `V \ m_V`),

then `Sum.elim (fun i => (a i).1) w : Fin p ⊕ Fin q → N` is algebraically independent over
`C = (embRingHom hM hN ι).fieldRange`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section Abhyankar

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Lift a polynomial over `(embRingHom hM hN ι).fieldRange` to a polynomial over `M`. -/
private lemma lift_mvPoly_from_embRange (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {k : ℕ}
    (P : letI := mwField hM; letI := mwField hN;
      MvPolynomial (Fin k) (embRingHom hM hN ι).fieldRange) :
    letI := mwField hM; letI := mwField hN
    ∃ PM : MvPolynomial (Fin k) M,
      MvPolynomial.map (embRingHom hM hN ι) PM =
        MvPolynomial.map (embRingHom hM hN ι).fieldRange.subtype P := by
  classical
  letI := mwField hM; letI := mwField hN
  choose coeffM hcoeffM using fun α : Fin k →₀ ℕ => (P.coeff α).2
  let PM : MvPolynomial (Fin k) M := ∑ α ∈ P.support, MvPolynomial.monomial α (coeffM α)
  refine ⟨PM, ?_⟩
  ext α
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  dsimp only [PM]
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]; exact hcoeffM α
    · intro β _ hβα; rw [MvPolynomial.coeff_monomial, if_neg hβα]
    · intro h; exact absurd hα h
  · rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
    have h0 : ∑ x ∈ P.support, (MvPolynomial.monomial x (coeffM x)).coeff α = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        rw [MvPolynomial.coeff_monomial, if_neg (show β ≠ α from fun h => hα (h ▸ hβ))]
    rw [h0, map_zero]

/-- Ring homomorphism embedding `M` into `convexHullSubring hM hN ι`. -/
private noncomputable def embToV' (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwField hN
    M →+* convexHullSubring hM hN ι :=
  letI := mwField hM; letI := mwField hN
  { toFun := fun a => ⟨ι a, emb_mem_convexHull hM hN ι a⟩
    map_one' := Subtype.ext (emb_one hM hN ι)
    map_mul' := fun a b => Subtype.ext (emb_mul hM hN ι a b)
    map_zero' := Subtype.ext (emb_zero hM hN ι)
    map_add' := fun a b => Subtype.ext (emb_add hM hN ι a b) }

/-- **Abhyankar's Valuation–Residue Transcendence Inequality**:
Combining `p` elements in `V` with `C_res`-algebraically independent residues and `q` nonzero
elements in `N` that are valuation-independent over `V^×` yields `p + q` elements in `N` that are
algebraically independent over `C = (embRingHom hM hN ι).fieldRange`. -/
theorem abhyankar_res_val_algIndep (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {p q : ℕ}
    (a : Fin p → convexHullSubring hM hN ι)
    (ha_ind :
      letI := mwField hM; letI := mwField hN
      let mkV : convexHullSubring hM hN ι →+* ResField hM hN ι :=
        Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
      AlgebraicIndependent (resEmb hM hN ι).fieldRange (fun i => mkV (a i)))
    (w : Fin q → N)
    (hw_ne : letI := mwField hN; ∀ j : Fin q, w j ≠ 0)
    (hw_val :
      letI := mwField hM; letI := mwLinearOrder hM
      letI := mwField hN; letI := mwLinearOrder hN
      ∀ e : Fin q → ℤ, e ≠ 0 →
        ¬ (∃ c₀ c₁ : M, 0 < c₀ ∧ 0 < c₁ ∧
            ι c₀ ≤ |∏ j : Fin q, (w j) ^ (e j)| ∧ |∏ j : Fin q, (w j) ^ (e j)| ≤ ι c₁)) :
    letI := mwField hM; letI := mwField hN
    AlgebraicIndependent (embRingHom hM hN ι).fieldRange
      (Sum.elim (fun i : Fin p => (a i).1) w) := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  let V := convexHullSubring hM hN ι
  let mId := infinitesimalIdeal hM hN ι
  let mkV : V →+* ResField hM hN ι := Ideal.Quotient.mk mId
  let C : Subfield N := (embRingHom hM hN ι).fieldRange
  let C_res : Subfield (ResField hM hN ι) := (resEmb hM hN ι).fieldRange
  let aN : Fin p → N := fun i => (a i).1
  let ā : Fin p → ResField hM hN ι := fun i => mkV (a i)
  rw [algebraicIndependent_iff]
  intro P hP0
  by_contra hP_ne
  -- Rewrite `P : MvPolynomial (Fin p ⊕ Fin q) C` as `Q : MvPolynomial (Fin q) (MvPolynomial (Fin p) C)`!
  let swap := MvPolynomial.renameEquiv C (Equiv.sumComm (Fin p) (Fin q))
  let e := MvPolynomial.sumAlgEquiv C (Fin q) (Fin p)
  let Q : MvPolynomial (Fin q) (MvPolynomial (Fin p) C) := e (swap P)
  have hQ_ne : Q ≠ 0 := fun h0 =>
    hP_ne (swap.injective ((e.injective (h0.trans (map_zero e).symm)).trans (map_zero swap).symm))
  have hS_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
  -- Evaluation of `Q` at `aN` and `w` equals `aeval (Sum.elim aN w) P = 0`!
  let monVal (β : Fin q →₀ ℕ) : N := ∏ j : Fin q, (w j) ^ (β j)
  have hmon_ne : ∀ β : Fin q →₀ ℕ, monVal β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hw_ne j)
  have hsum_eq : ∑ β ∈ Q.support, MvPolynomial.aeval aN (Q.coeff β) * monVal β = 0 := by
    have hgen : ∀ R : MvPolynomial (Fin p ⊕ Fin q) C,
        ∑ β ∈ (e (swap R)).support, MvPolynomial.aeval aN ((e (swap R)).coeff β) * monVal β =
          MvPolynomial.aeval (Sum.elim aN w) R := by
      intro R
      -- Use `Finsupp.sum` / `aeval_def` via `MvPolynomial.aeval w (MvPolynomial.map (aeval aN) (e (swap R)))`!
      let evA : MvPolynomial (Fin p) C →+* N := (MvPolynomial.aeval aN).toRingHom
      have hlhs : ∑ β ∈ (e (swap R)).support, MvPolynomial.aeval aN ((e (swap R)).coeff β) * monVal β =
          MvPolynomial.aeval w (MvPolynomial.map evA (e (swap R))) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq']
        refine Finset.sum_congr rfl fun β _ => by
          dsimp only [monVal, evA]; rfl
      rw [hlhs]
      clear hlhs
      induction R using MvPolynomial.induction_on with
      | C c => simp [e, swap, evA, MvPolynomial.algebraMap_eq]
      | add r₁ r₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
      | mul_X r₁ s ih =>
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, ih]
          congr 1
          rcases s with i | j
          · simp [e, swap, evA]
          · simp [e, swap]
    exact (hgen P).trans hP0
  -- Helper: `aeval aN (map C.subtype R) = aeval aN R` and `(aeval a (map embToV' PM)).1 = aeval aN (map embRingHom PM)`
  have haeval_sub : ∀ R : MvPolynomial (Fin p) C,
      MvPolynomial.aeval aN (MvPolynomial.map C.subtype R) = MvPolynomial.aeval aN R := fun R => by
    induction R using MvPolynomial.induction_on with
    | C c => simp; rfl
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p₁ i ih => rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ih]
  have haeval_V : ∀ PM : MvPolynomial (Fin p) M,
      (MvPolynomial.aeval a (MvPolynomial.map (embToV' hM hN ι) PM)).1 =
        MvPolynomial.aeval aN (MvPolynomial.map (embRingHom hM hN ι) PM) := fun PM => by
    induction PM using MvPolynomial.induction_on with
    | C m => simp [embToV']; rfl
    | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add]
        change (aeval a _).1 + (aeval a _).1 = _
        rw [ih₁, ih₂]
    | mul_X p₁ i ih =>
        rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        change (aeval a _).1 * (a i).1 = _
        rw [ih]
  -- For every `β ∈ Q.support`, `c_β(aN) ∈ V \ m_V` (since `c_β ≠ 0` and `ā` is `C_res`-alg indep)!
  have hcoeff_V : ∀ β : Fin q →₀ ℕ, MvPolynomial.aeval aN (Q.coeff β) ∈ V := fun β => by
    obtain ⟨PM, hPM⟩ := lift_mvPoly_from_embRange hM hN ι (Q.coeff β)
    have heq : MvPolynomial.aeval aN (Q.coeff β) =
        (MvPolynomial.aeval a (MvPolynomial.map (embToV' hM hN ι) PM)).1 := by
      rw [haeval_V PM, hPM, haeval_sub]
    rw [heq]
    exact (MvPolynomial.aeval a (MvPolynomial.map (embToV' hM hN ι) PM)).2
  have hcoeff_not_m : ∀ β ∈ Q.support,
      (⟨MvPolynomial.aeval aN (Q.coeff β), hcoeff_V β⟩ : V) ∉ mId := by
    intro β hβ hmem
    have hcoeff_ne : Q.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    obtain ⟨PM, hPM⟩ := lift_mvPoly_from_embRange hM hN ι (Q.coeff β)
    have hPM_ne : PM ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hPM
      exact hcoeff_ne (MvPolynomial.map_injective C.subtype (RingHom.injective C.subtype)
        (hPM.symm.trans (map_zero _).symm))
    have hmk0 : mkV ⟨MvPolynomial.aeval aN (Q.coeff β), hcoeff_V β⟩ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hval_V : (⟨MvPolynomial.aeval aN (Q.coeff β), hcoeff_V β⟩ : V) =
        MvPolynomial.aeval a (MvPolynomial.map (embToV' hM hN ι) PM) :=
      Subtype.ext (by change MvPolynomial.aeval aN (Q.coeff β) = _; rw [haeval_V PM, hPM, haeval_sub])
    rw [hval_V] at hmk0
    have hmk_aeval : ∀ R : MvPolynomial (Fin p) M,
        mkV (MvPolynomial.aeval a (MvPolynomial.map (embToV' hM hN ι) R)) =
          MvPolynomial.aeval ā (MvPolynomial.map (resEmb hM hN ι) R) := fun R => by
      induction R using MvPolynomial.induction_on with
      | C m => simp [embToV']; rfl
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p₁ i ih =>
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
            MvPolynomial.aeval_X, MvPolynomial.aeval_X, ih]
    have haeval_res : MvPolynomial.aeval ā (MvPolynomial.map (resEmb hM hN ι) PM) = 0 := by
      rw [← hmk_aeval PM, hmk0]
    let toCres : M →+* C_res :=
      { toFun := fun m => ⟨resEmb hM hN ι m, ⟨m, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun m₁ m₂ => Subtype.ext (map_mul _ m₁ m₂)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun m₁ m₂ => Subtype.ext (map_add _ m₁ m₂) }
    have htoCres_aeval : ∀ R : MvPolynomial (Fin p) M,
        MvPolynomial.aeval ā (MvPolynomial.map toCres R) =
          MvPolynomial.aeval ā (MvPolynomial.map (resEmb hM hN ι) R) := fun R => by
      induction R using MvPolynomial.induction_on with
      | C m => simp [toCres]; rfl
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p₁ i ih =>
          rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
            MvPolynomial.aeval_X, MvPolynomial.aeval_X, ih]
    have hP_res0 : MvPolynomial.aeval ā (MvPolynomial.map toCres PM) = 0 :=
      (htoCres_aeval PM).trans haeval_res
    have hmap0 : MvPolynomial.map toCres PM = 0 := (algebraicIndependent_iff.mp ha_ind) _ hP_res0
    have htoCres_inj : Function.Injective toCres := fun m₁ m₂ hm =>
      (resEmb hM hN ι).injective (congr_arg Subtype.val hm)
    exact hPM_ne (MvPolynomial.map_injective toCres htoCres_inj (hmap0.trans (map_zero _).symm))
  -- Pick `β₀ ∈ Q.support` maximizing `|monVal β|`!
  obtain ⟨β₀, hβ₀_mem, hβ₀_max⟩ :=
    Finset.exists_max_image Q.support (fun β => |monVal β|) hS_ne
  -- Divide `hsum_eq` by `monVal β₀`: `c_{β₀}(aN) + ∑_{β ∈ S \ {β₀}} c_β(aN) * (monVal β / monVal β₀) = 0`!
  have hdiv : ∑ β ∈ Q.support, MvPolynomial.aeval aN (Q.coeff β) * (monVal β / monVal β₀) = 0 := by
    have h1 : (∑ β ∈ Q.support, MvPolynomial.aeval aN (Q.coeff β) * monVal β) / monVal β₀ = 0 := by
      rw [hsum_eq, zero_div]
    rw [Finset.sum_div] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun β _ => by ring
  -- For every `β ∈ Q.support` with `β ≠ β₀`, `monVal β / monVal β₀ ∈ m_V`!
  have hratio_V : ∀ β ∈ Q.support, monVal β / monVal β₀ ∈ V := fun β hβ => by
    refine ⟨1, ?_⟩
    rw [emb_one hM hN ι, abs_div]
    exact (div_le_one (abs_pos.mpr (hmon_ne β₀))).mpr (hβ₀_max β hβ)
  have hratio_m : ∀ (β : Fin q →₀ ℕ) (hβ : β ∈ Q.support), β ≠ β₀ →
      (⟨monVal β / monVal β₀, hratio_V β hβ⟩ : V) ∈ mId := by
    intro β hβ hne
    by_contra hnot_m
    change ¬(∀ m : M, 0 < m → |monVal β / monVal β₀| < ι m) at hnot_m
    push Not at hnot_m
    obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hnot_m
    let e_diff : Fin q → ℤ := fun j => (β j : ℤ) - (β₀ j : ℤ)
    have he_ne : e_diff ≠ 0 := by
      intro h0; apply hne; ext j
      have hj := congr_fun h0 j
      dsimp only [e_diff, Pi.zero_apply] at hj
      omega
    have hprod_eq : ∏ j : Fin q, (w j) ^ (e_diff j) = monVal β / monVal β₀ := by
      dsimp only [monVal, e_diff]
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [zpow_sub₀ (hw_ne j), zpow_natCast, zpow_natCast]
    have hle1 : |monVal β / monVal β₀| ≤ ι (1 : M) := by
      rw [emb_one hM hN ι, abs_div]
      exact (div_le_one (abs_pos.mpr (hmon_ne β₀))).mpr (hβ₀_max β hβ)
    exact hw_val e_diff he_ne ⟨c₀, 1, hc₀_pos, zero_lt_one, hprod_eq.symm ▸ hc₀_le, hprod_eq.symm ▸ hle1⟩
  -- Therefore `c_{β₀}(aN) = - ∑_{β ∈ (Q.support.erase β₀).attach} c_β(aN) * (monVal β / monVal β₀) ∈ m_V`, contradiction!
  let sumV : V := ∑ β ∈ (Q.support.erase β₀).attach,
    (⟨MvPolynomial.aeval aN (Q.coeff β.1), hcoeff_V β.1⟩ : V) *
      ⟨monVal β.1 / monVal β₀, hratio_V β.1 (Finset.mem_of_mem_erase β.2)⟩
  have hsum_V : sumV ∈ mId :=
    mId.sum_mem fun β _ =>
      mId.mul_mem_left _ (hratio_m β.1 (Finset.mem_of_mem_erase β.2) (Finset.ne_of_mem_erase β.2))
  have hc0_eq : (⟨MvPolynomial.aeval aN (Q.coeff β₀), hcoeff_V β₀⟩ : V) = -sumV := by
    apply Subtype.ext
    change MvPolynomial.aeval aN (Q.coeff β₀) = -sumV.1
    have hsumV_val : sumV.1 =
        ∑ β ∈ Q.support.erase β₀, MvPolynomial.aeval aN (Q.coeff β) * (monVal β / monVal β₀) := by
      change V.subtype sumV = _
      dsimp only [sumV]
      rw [map_sum]
      exact Finset.sum_attach (Q.support.erase β₀)
        (fun β => MvPolynomial.aeval aN (Q.coeff β) * (monVal β / monVal β₀))
    rw [hsumV_val]
    have hsplit := Finset.add_sum_erase _ (fun β => MvPolynomial.aeval aN (Q.coeff β) * (monVal β / monVal β₀)) hβ₀_mem
    rw [div_self (hmon_ne β₀), mul_one, hdiv] at hsplit
    linarith
  exact hcoeff_not_m β₀ hβ₀_mem (hc0_eq ▸ mId.neg_mem hsum_V)

end Abhyankar

end FODecide.RealExp
