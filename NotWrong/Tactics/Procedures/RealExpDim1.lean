module

public import NotWrong.Tactics.Procedures.RealExpTrdeg

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# 1-Dimensional Existential Closedness for All Models of `mwAxioms`

This module proves that for **any** embedding `ι : M ↪[ringUnaryLang] N` between models of
`mwAxioms` (including non-archimedean models) and **any** nonzero 1-variable exponential
polynomial `P : MvPolynomial (Fin (1 + 1)) M`, every zero `x ∈ N` of `P(x, mExp x) = 0`
lies in `Set.range ι` (and there are finitely many zeros in `N`).

As immediate corollaries:
1. `polySysEC_dim1`: `IsPolySysEC` holds in dimension `n = 1` for arbitrary `M ↪ N ⊨ mwAxioms`.
2. `algIndep_pair_of_not_mem_range`: For every `x ∈ N \ Set.range ι`, `{x, mExp x}` is
   algebraically independent over `M`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

/-! ## Section 1: 1D Definable Calculus (IVT, Rolle, Strict Injectivity) -/

section Dim1Calculus

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Helper: evaluate a 1-variable exponential polynomial `P : MvPolynomial (Fin 2) M` at `x : M`. -/
noncomputable def ev1 (hM : ModelsMW M) (P : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (x : M) : M :=
  letI := mwField hM
  aeval (expLiftRing (mExp (M := M)) 1 (fun _ => x)) P

lemma ev1_add (hM : ModelsMW M) (P Q : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (x : M) :
    letI := mwField hM
    ev1 hM (P + Q) x = ev1 hM P x + ev1 hM Q x := by
  letI := mwField hM; simp [ev1]

lemma ev1_sub (hM : ModelsMW M) (P Q : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (x : M) :
    letI := mwField hM
    ev1 hM (P - Q) x = ev1 hM P x - ev1 hM Q x := by
  letI := mwField hM; simp [ev1]

lemma ev1_mul (hM : ModelsMW M) (P Q : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (x : M) :
    letI := mwField hM
    ev1 hM (P * Q) x = ev1 hM P x * ev1 hM Q x := by
  letI := mwField hM; simp [ev1]

lemma ev1_neg (hM : ModelsMW M) (P : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (x : M) :
    letI := mwField hM
    ev1 hM (-P) x = -ev1 hM P x := by
  letI := mwField hM; simp [ev1]

lemma ev1_C (hM : ModelsMW M) (c x : M) :
    letI := mwField hM
    ev1 hM (C c) x = c := by
  letI := mwField hM; simp [ev1]

lemma ev1_X0 (hM : ModelsMW M) (x : M) :
    letI := mwField hM
    ev1 hM (X (0 : Fin (1 + 1))) x = x := by
  letI := mwField hM; simp [ev1, expLiftRing]

lemma ev1_X1 (hM : ModelsMW M) (x : M) :
    letI := mwField hM
    ev1 hM (X (1 : Fin (1 + 1))) x = mExp x := by
  letI := mwField hM; simp [ev1, expLiftRing]

/-- 1D Taylor bound for `ev1 hM P` on `[a, b]` directly from `expPoly_taylor_bound`. -/
lemma ev1_taylor_bound (hM : ModelsMW M)
    (P : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a ≤ b →
    ∃ C : M, 0 ≤ C ∧ ∀ x y : M, a ≤ x → x ≤ b → a ≤ y → y ≤ b → |y - x| ≤ (2 : M)⁻¹ →
      |ev1 hM P y - ev1 hM P x - ev1 hM (expPDerivRing 1 0 P) x * (y - x)| ≤ C * (y - x) ^ 2 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hab
  let B : M := max |a| |b| + 1
  have hB : 0 ≤ B := by linarith [abs_nonneg a, le_max_left |a| |b|]
  obtain ⟨_, C, _, hC_nn, _, hC⟩ := expPoly_taylor_bound hM P B hB
  refine ⟨C, hC_nn, fun x y hax hxb hay hyb hdx => ?_⟩
  have hxB : ∀ j : Fin 1, |(fun _ : Fin 1 => x) j| ≤ B := fun _ => by
    have : |x| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    linarith
  have hyB : ∀ j : Fin 1, |(fun _ : Fin 1 => y) j| ≤ B := fun _ => by
    have : |y| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    linarith
  have hd : ∀ j : Fin 1, |(fun _ : Fin 1 => y) j - (fun _ : Fin 1 => x) j| ≤ (2 : M)⁻¹ := fun _ => hdx
  have h1 := hC (fun _ => x) (fun _ => y) hxB hyB hd
  simp only [Fin.sum_univ_one] at h1
  simpa only [ev1, sq_abs] using h1

/-- 1D Lipschitz continuity of `ev1 hM P` on `[a, b]`. -/
lemma ev1_lipschitz (hM : ModelsMW M)
    (P : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a ≤ b →
    ∃ L : M, 0 < L ∧ ∀ x y : M, a ≤ x → x ≤ b → a ≤ y → y ≤ b → |y - x| ≤ (2 : M)⁻¹ →
      |ev1 hM P y - ev1 hM P x| ≤ L * |y - x| := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hab
  let B : M := max |a| |b| + 1
  have hB : 0 ≤ B := by linarith [abs_nonneg a, le_max_left |a| |b|]
  obtain ⟨L, _, hL_nn, _, hL, _⟩ := expPoly_taylor_bound hM P B hB
  refine ⟨L + 1, by linarith, fun x y hax hxb hay hyb hdx => ?_⟩
  have hxB : ∀ j : Fin 1, |(fun _ : Fin 1 => x) j| ≤ B := fun _ => by
    have : |x| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    linarith
  have hyB : ∀ j : Fin 1, |(fun _ : Fin 1 => y) j| ≤ B := fun _ => by
    have : |y| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    linarith
  have hd : ∀ j : Fin 1, |(fun _ : Fin 1 => y) j - (fun _ : Fin 1 => x) j| ≤ (2 : M)⁻¹ := fun _ => hdx
  have h1 := hL (fun _ => x) (fun _ => y) hxB hyB hd
  simp only [Fin.sum_univ_one] at h1
  have hnn : 0 ≤ |y - x| := abs_nonneg _
  change |ev1 hM P y - ev1 hM P x| ≤ L * |y - x| at h1
  linarith

/-- **1D Definable IVT** for `ev1 hM P` on `[a, b]` in any `M ⊨ mwAxioms`. -/
theorem mw_ivt_expPoly (hM : ModelsMW M)
    (P : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a ≤ b → ev1 hM P a ≤ 0 → 0 ≤ ev1 hM P b →
    ∃ c : M, a ≤ c ∧ c ≤ b ∧ ev1 hM P c = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hab ha hb
  -- Define `S = { x ∈ [a, b] | ev1 hM P x ≤ 0 }` as a definable set in `M`!
  obtain ⟨d, cP, hcP⟩ := poly_family_to_reTerms hM (n := 1) (r := 1) (fun _ => P)
  let Mon := (monomialsList (1 + 1) d).length
  let m := 2 + 1 * Mon
  let zs : Fin m → M := fun i =>
    if h0 : i.1 = 0 then a
    else if h1 : i.1 = 1 then b
    else cP ⟨i.1 - 2, by dsimp [m, Mon] at i ⊢; omega⟩
  -- In `benv = x :: List.ofFn zs`: bvar 0 = x, bvar 1 = a, bvar 2 = b, bvar (3 + j) = cP j
  let pTerm : RETerm := genericExpPolyTerm 1 d 3 0 0
  let φ : REForm := REForm.and (REForm.leForm (.bvar 1) (.bvar 0))
    (REForm.and (REForm.leForm (.bvar 0) (.bvar 2)) (REForm.leForm pTerm .zero))
  have hlc_p : pTerm.lcAt (m + 1) = true := by
    unfold pTerm genericExpPolyTerm
    apply lcAt_sumTerms
    intro t ht; rw [List.mem_ofFn] at ht; obtain ⟨j, rfl⟩ := ht
    simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by dsimp [m, Mon]; omega, lcAt_monomialExpTerm (by omega) _⟩
  have hlc_φ : φ.lcAt (m + 1) = true := by
    apply REForm.lcAt_and
    · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]; dsimp [m]; omega) (by simp [RETerm.lcAt])
    · apply REForm.lcAt_and
      · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]; dsimp [m]; omega)
      · exact REForm.lcAt_leForm hlc_p rfl
  have hfv_p : pTerm.maxFVar = 0 := by
    unfold pTerm genericExpPolyTerm
    apply maxFVar_sumTerms
    intro t ht; rw [List.mem_ofFn] at ht; obtain ⟨j, rfl⟩ := ht
    simp [RETerm.maxFVar, maxFVar_monomialExpTerm]
  have hfv_φ : φ.maxFVar = 0 := by
    unfold φ
    simp only [REForm.and, REForm.not, REForm.leForm, REForm.ex, REForm.maxFVar,
      RETerm.maxFVar, RETerm.maxFVar_shift, hfv_p, Nat.max_zero]
  have hzs_eq : List.ofFn zs = [a, b] ++ List.ofFn cP := by
    apply List.ext_getElem
    · simp [m, Mon]; omega
    · intro i h1 h2
      rw [List.getElem_ofFn]
      by_cases hi0 : i = 0
      · subst hi0; simp [zs]
      · by_cases hi1 : i = 1
        · subst hi1; simp [zs]
        · simp only [zs, dif_neg hi0, dif_neg hi1]
          rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          rfl
  have hφ_iff : ∀ x : M, φ.eval (fun _ => 0) (x :: List.ofFn zs) ↔ a ≤ x ∧ x ≤ b ∧ ev1 hM P x ≤ 0 := by
    intro x
    let benv := x :: List.ofFn zs
    have hp_ev : pTerm.eval (fun _ => 0) benv = ev1 hM P x := by
      have h1 := hcP 0 (fun _ => x) [a, b]
      simp only [List.length_cons, List.length_nil, List.ofFn_succ,
        List.ofFn_zero, List.cons_append, List.nil_append, Fin.val_zero] at h1
      dsimp only [benv]
      rw [hzs_eq]
      exact h1
    simp only [φ, REForm.eval_and, eval_leForm_mw hM]
    have h0 : (RETerm.bvar 0).eval (fun _ => 0) benv = x := rfl
    have h1 : (RETerm.bvar 1).eval (fun _ => 0) benv = a := by simp [benv, hzs_eq, RETerm.eval]
    have h2 : (RETerm.bvar 2).eval (fun _ => 0) benv = b := by simp [benv, hzs_eq, RETerm.eval]
    have hz : RETerm.zero.eval (fun _ => 0) benv = 0 := rfl
    rw [h0, h1, h2, hp_ev, hz]
  let S : Set M := { x : M | φ.eval (fun _ => 0) (x :: List.ofFn zs) }
  have hS_ne : S.Nonempty := ⟨a, (hφ_iff a).mpr ⟨le_refl a, hab, ha⟩⟩
  have hS_bdd : BddAbove S := ⟨b, fun x hx => ((hφ_iff x).mp hx).2.1⟩
  obtain ⟨c, hc_ub, hc_lub⟩ := mw_dedekind hM m φ hlc_φ hfv_φ zs hS_ne hS_bdd
  have hac : a ≤ c := hc_ub ((hφ_iff a).mpr ⟨le_refl a, hab, ha⟩)
  have hcb : c ≤ b := hc_lub fun x hx => ((hφ_iff x).mp hx).2.1
  refine ⟨c, hac, hcb, ?_⟩
  obtain ⟨L, hL_pos, hL⟩ := ev1_lipschitz hM P a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `ev1 hM P c < 0`: then `c < b` (since `0 ≤ ev1 hM P b`), so `c + δ ∈ S`, contradicting `hc_ub`!
    have hcltb : c < b := lt_of_le_of_ne hcb fun heq => by subst heq; linarith
    let δ : M := min (b - c) (min (2 : M)⁻¹ ((-ev1 hM P c) / (2 * L)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (div_pos (by linarith) (by linarith)))
    have hδ_le_bc : δ ≤ b - c := min_le_left _ _
    have hdiff : |(c + δ) - c| ≤ (2 : M)⁻¹ := by
      rw [add_sub_cancel_left, abs_of_pos hδ_pos]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hlip := hL c (c + δ) hac hcb (by linarith) (by linarith) hdiff
    rw [add_sub_cancel_left, abs_of_pos hδ_pos] at hlip
    have hLδ : L * δ ≤ (-ev1 hM P c) / 2 := by
      have h1 : δ ≤ (-ev1 hM P c) / (2 * L) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos)
      have h3 : L * ((-ev1 hM P c) / (2 * L)) = (-ev1 hM P c) / 2 := by field_simp [ne_of_gt hL_pos]
      linarith
    have hneg : ev1 hM P (c + δ) ≤ 0 := by linarith [(abs_le.mp hlip).2]
    have hmem : c + δ ∈ S := (hφ_iff (c + δ)).mpr ⟨by linarith, by linarith, hneg⟩
    linarith [hc_ub hmem]
  · -- `ev1 hM P c > 0`: then `a < c`, and `ev1 hM P x > 0` on `[c - δ, c]`, contradicting `hc_lub`!
    have haltc : a < c := lt_of_le_of_ne hac fun heq => by subst heq; linarith
    let δ : M := min (c - a) (min (2 : M)⁻¹ (ev1 hM P c / (2 * L)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (div_pos hgt (by linarith)))
    have hub' : c - δ ∈ upperBounds S := by
      intro x hx
      obtain ⟨hax, hxb, hpx⟩ := (hφ_iff x).mp hx
      have hxc : x ≤ c := hc_ub hx
      by_contra hgt'
      push Not at hgt'
      have hdx : |x - c| ≤ δ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxc)]; linarith
      have hdiff : |x - c| ≤ (2 : M)⁻¹ := le_trans hdx (le_trans (min_le_right _ _) (min_le_left _ _))
      have hlip := hL c x hac hcb hax hxb hdiff
      have hLδ : L * |x - c| ≤ ev1 hM P c / 2 := by
        have h1 : |x - c| ≤ ev1 hM P c / (2 * L) := le_trans hdx (le_trans (min_le_right _ _) (min_le_right _ _))
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos)
        have h3 : L * (ev1 hM P c / (2 * L)) = ev1 hM P c / 2 := by field_simp [ne_of_gt hL_pos]
        linarith
      linarith [(abs_le.mp hlip).1]
    linarith [hc_lub hub']

/-- **1D Definable Rolle's Theorem** for `ev1 hM P` on `[a, b]` in any `M ⊨ mwAxioms`. -/
theorem mw_rolle_expPoly (hM : ModelsMW M)
    (P : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a < b → ev1 hM P a = ev1 hM P b →
    ∃ c : M, a < c ∧ c < b ∧ ev1 hM (expPDerivRing 1 0 P) c = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hab heq
  -- Replace `P` by `Q := P - C (ev1 hM P a)` so `ev1 hM Q a = 0 = ev1 hM Q b`!
  let Q : MvPolynomial (Fin (1 + 1)) M := P - C (ev1 hM P a)
  have hQ_deriv : expPDerivRing 1 0 Q = expPDerivRing 1 0 P := by
    simp [Q, expPDerivRing]
  have hQa : ev1 hM Q a = 0 := by rw [ev1_sub, ev1_C, sub_self]
  have hQb : ev1 hM Q b = 0 := by rw [ev1_sub, ev1_C, ← heq, sub_self]
  -- Helper: any definable `ev1 hM R` attains its minimum on `[a, b]`!
  have hattain_min : ∀ R : MvPolynomial (Fin (1 + 1)) M,
      ∃ c : M, a ≤ c ∧ c ≤ b ∧ ∀ x : M, a ≤ x → x ≤ b → ev1 hM R c ≤ ev1 hM R x := by
    intro R
    -- Use `mw_definable_min_attained` from `RealExpCalculus.lean`!
    -- Wait: even simpler, shift `R` up by a constant `K` so `ev1 hM R x + K ≥ 0`, then `(ev1 hM R x + K)^2` has the same minimizer!
    let B : M := max |a| |b| + mExp (max |a| |b|) + 1
    have hB : 0 ≤ B := by linarith [abs_nonneg a, le_max_left |a| |b|, mw_exp_pos hM (max |a| |b|)]
    obtain ⟨MR, _, _, hMR_nn, _, _, hMR, _, _⟩ := mvPoly_bounds R B hB
    let R' : MvPolynomial (Fin (1 + 1)) M := R + C (MR + 1)
    obtain ⟨c, hc_box, hc_min⟩ := mw_min_sum_sq_on_box hM (n := 1) (k := 1) (fun _ => R')
      (fun _ => a) (fun _ => b) (fun _ => le_of_lt hab)
    have hac : a ≤ c 0 := (hc_box 0).1
    have hcb : c 0 ≤ b := (hc_box 0).2
    refine ⟨c 0, hac, hcb, fun x hax hxb => ?_⟩
    have hsq := hc_min (fun _ => x) (fun _ => ⟨hax, hxb⟩)
    simp only [Fin.sum_univ_one] at hsq
    have hR'_pos : ∀ y : M, a ≤ y → y ≤ b → 0 ≤ ev1 hM R' y := fun y hay hyb => by
      have hy_b : ∀ k : Fin (1 + 1), |expLiftRing (mExp (M := M)) 1 (fun _ => y) k| ≤ B := by
        intro k; simp only [expLiftRing]; split_ifs with hk
        · have : |y| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
            by linarith [le_abs_self b, le_max_right |a| |b|]⟩
          linarith [mw_exp_pos hM (max |a| |b|)]
        · rw [abs_of_pos (mw_exp_pos hM y)]
          have hm := mExp_mono hM (le_trans hyb (le_trans (le_abs_self b) (le_max_right |a| |b|)))
          linarith [abs_nonneg a, le_max_left |a| |b|]
      have h1 : |ev1 hM R y| ≤ MR := hMR _ hy_b
      rw [ev1_add, ev1_C]; linarith [(abs_le.mp h1).1]
    have hfc : (fun _ : Fin 1 => c 0) = c := funext fun i => by fin_cases i; rfl
    change (aeval (expLiftRing (mExp (M := M)) 1 c) R') ^ 2 ≤
      (aeval (expLiftRing (mExp (M := M)) 1 (fun _ => x)) R') ^ 2 at hsq
    rw [← hfc] at hsq
    change (ev1 hM R' (c 0)) ^ 2 ≤ (ev1 hM R' x) ^ 2 at hsq
    have h1 : 0 ≤ ev1 hM R' (c 0) := hR'_pos (c 0) hac hcb
    have h2 : 0 ≤ ev1 hM R' x := hR'_pos x hax hxb
    have hle : ev1 hM R' (c 0) ≤ ev1 hM R' x := by nlinarith
    rw [ev1_add, ev1_C, ev1_add, ev1_C] at hle
    linarith
  -- Helper: interior local extremum has derivative 0!
  have hcrit_min : ∀ (R : MvPolynomial (Fin (1 + 1)) M) (c : M),
      a < c → c < b → (∀ x, a ≤ x → x ≤ b → ev1 hM R c ≤ ev1 hM R x) →
      ev1 hM (expPDerivRing 1 0 R) c = 0 := by
    intro R c hac hcb hmin
    obtain ⟨C, hC_nn, hC⟩ := ev1_taylor_bound hM R a b (le_of_lt hab)
    set s := ev1 hM (expPDerivRing 1 0 R) c
    by_contra hsne
    let δ : M := min (min (c - a) (b - c)) (min (2 : M)⁻¹ (|s| / (2 * (C + 1))))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min (by linarith) (by linarith))
        (lt_min (by norm_num) (div_pos (abs_pos.mpr hsne) (by linarith)))
    let h : M := if 0 < s then -δ else δ
    have hh_abs : |h| = δ := by
      dsimp only [h]; split_ifs
      · rw [abs_neg, abs_of_pos hδ_pos]
      · rw [abs_of_pos hδ_pos]
    have hsh : s * h = -(|s| * δ) := by
      dsimp only [h]; split_ifs with hsp
      · rw [abs_of_pos hsp]; ring
      · push Not at hsp; rw [abs_of_neg (lt_of_le_of_ne hsp hsne)]; ring
    have hca : a ≤ c + h := by
      have h1 : δ ≤ c - a := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : -δ ≤ h := by dsimp [h]; split_ifs <;> linarith
      linarith
    have hcb' : c + h ≤ b := by
      have h1 : δ ≤ b - c := le_trans (min_le_left _ _) (min_le_right _ _)
      have h2 : h ≤ δ := by dsimp [h]; split_ifs <;> linarith
      linarith
    have hdiff : |(c + h) - c| ≤ (2 : M)⁻¹ := by
      rw [add_sub_cancel_left, hh_abs]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have htay := hC c (c + h) (le_of_lt hac) (le_of_lt hcb) hca hcb' hdiff
    rw [add_sub_cancel_left] at htay
    have hge : 0 ≤ ev1 hM R (c + h) - ev1 hM R c := sub_nonneg.mpr (hmin (c + h) hca hcb')
    have hCh : C * h ^ 2 ≤ (|s| / 2) * δ := by
      have h1 : h ^ 2 = δ ^ 2 := by rw [← sq_abs, hh_abs]
      have h2 : δ ≤ |s| / (2 * (C + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h3 : (C + 1) * δ ≤ |s| / 2 := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C + 1 by linarith)
        have heq1 : (C + 1) * (|s| / (2 * (C + 1))) = |s| / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
        linarith
      have h4 : C * δ ^ 2 ≤ (C + 1) * δ * δ := by nlinarith
      have h5 : (C + 1) * δ * δ ≤ (|s| / 2) * δ := mul_le_mul_of_nonneg_right h3 (le_of_lt hδ_pos)
      rw [h1]; linarith
    have hupper := (abs_le.mp htay).2
    have hpos_sδ : 0 < |s| * δ := mul_pos (abs_pos.mpr hsne) hδ_pos
    linarith
  obtain ⟨c1, hc1_a, hc1_b, hc1_min⟩ := hattain_min Q
  obtain ⟨c2, hc2_a, hc2_b, hc2_min⟩ := hattain_min (-Q)
  rw [← hQ_deriv]
  by_cases h1 : ev1 hM Q c1 < 0
  · have hc1_gt : a < c1 := lt_of_le_of_ne hc1_a fun h => by subst h; linarith
    have hc1_lt : c1 < b := lt_of_le_of_ne hc1_b fun h => by subst h; linarith
    exact ⟨c1, hc1_gt, hc1_lt, hcrit_min Q c1 hc1_gt hc1_lt hc1_min⟩
  · by_cases h2 : 0 < ev1 hM Q c2
    · have hc2_gt : a < c2 := lt_of_le_of_ne hc2_a fun h => by subst h; linarith
      have hc2_lt : c2 < b := lt_of_le_of_ne hc2_b fun h => by subst h; linarith
      have hder := hcrit_min (-Q) c2 hc2_gt hc2_lt hc2_min
      have hneg : ev1 hM (expPDerivRing 1 0 (-Q)) c2 = -ev1 hM (expPDerivRing 1 0 Q) c2 := by
        simp [ev1, expPDerivRing]; ring
      rw [hneg, neg_eq_zero] at hder
      exact ⟨c2, hc2_gt, hc2_lt, hder⟩
    · -- `ev1 hM Q x = 0` for all `x ∈ [a, b]`! Pick midpoint `c = (a + b) / 2`!
      push Not at h1 h2
      let cm : M := (a + b) / 2
      have hca : a < cm := by dsimp [cm]; linarith
      have hcb : cm < b := by dsimp [cm]; linarith
      refine ⟨cm, hca, hcb, hcrit_min Q cm hca hcb fun x hax hxb => ?_⟩
      have hge0 : 0 ≤ ev1 hM Q x := le_trans h1 (hc1_min x hax hxb)
      have hle0 : ev1 hM Q cm ≤ 0 := by
        have h := hc2_min cm (le_of_lt hca) (le_of_lt hcb)
        have he1 : ev1 hM (-Q) c2 = -ev1 hM Q c2 := by simp [ev1]
        have he2 : ev1 hM (-Q) cm = -ev1 hM Q cm := by simp [ev1]
        linarith
      linarith

end Dim1Calculus

/-! ## Section 2: 1D Exponential Polynomial Structure & Boundedness of All Zeros -/

section Dim1Zeros

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Coefficient of `Y^j` in `P : MvPolynomial (Fin 2) R` as a univariate polynomial in `X`. -/
noncomputable def yCoeff {R : Type*} [CommRing R] (P : MvPolynomial (Fin (1 + 1)) R) (j : ℕ) :
    Polynomial R :=
  ∑ α ∈ P.support.filter (fun α => α 1 = j), Polynomial.monomial (α 0) (P.coeff α)

/-- The set of `Y`-degrees `j` occurring in `P` (with `yCoeff P j ≠ 0`). -/
noncomputable def yDegrees {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin (1 + 1)) R) : Finset ℕ := by
  classical
  exact (P.support.image (fun α => α 1)).filter fun j => yCoeff P j ≠ 0

lemma eval_yCoeff_sum (hM : ModelsMW M) (P : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (x : M) :
    letI := mwField hM
    ev1 hM P x = ∑ j ∈ yDegrees P, (yCoeff P j).eval x * (mExp x) ^ j := by
  classical
  letI := mwField hM
  -- First show `ev1 hM P x = ∑ j ∈ P.support.image (· 1), (yCoeff P j).eval x * (mExp x)^j`
  have h1 : ev1 hM P x = ∑ α ∈ P.support, P.coeff α * x ^ (α 0) * (mExp x) ^ (α 1) := by
    simp only [ev1, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hprod : ∏ i ∈ α.support, expLiftRing (mExp (M := M)) 1 (fun _ => x) i ^ α i =
        x ^ (α 0) * (mExp x) ^ (α 1) := by
      rw [Finset.prod_subset (Finset.subset_univ α.support) (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
      rw [Fin.prod_univ_two]
      simp [expLiftRing]
    rw [hprod, mul_assoc]
  rw [h1]
  have h2 : ∑ α ∈ P.support, P.coeff α * x ^ (α 0) * (mExp x) ^ (α 1) =
      ∑ j ∈ P.support.image (fun α => α 1),
        ∑ α ∈ P.support.filter (fun α => α 1 = j), P.coeff α * x ^ (α 0) * (mExp x) ^ (α 1) := by
    exact (Finset.sum_fiberwise_of_maps_to (fun α hα => Finset.mem_image_of_mem _ hα) _).symm
  rw [h2]
  have h3 : ∀ j : ℕ,
      ∑ α ∈ P.support.filter (fun α => α 1 = j), P.coeff α * x ^ (α 0) * (mExp x) ^ (α 1) =
      (yCoeff P j).eval x * (mExp x) ^ j := by
    intro j
    rw [yCoeff, FieldDeriv.eval_finset_sum', Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hα1 : α 1 = j := (Finset.mem_filter.mp hα).2
    rw [Polynomial.eval_monomial, hα1]
  simp_rw [h3]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjnot => ?_
  have h0 : yCoeff P j = 0 := by
    by_contra hne; exact hjnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
  rw [h0, Polynomial.eval_zero, zero_mul]

lemma coeff_yCoeff {R : Type*} [CommRing R] (P : MvPolynomial (Fin (1 + 1)) R) (j d : ℕ) :
    (yCoeff P j).coeff d = P.coeff (Finsupp.equivFunOnFinite.symm ![d, j]) := by
  let α₀ : Fin (1 + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d, j]
  have hα₀0 : α₀ 0 = d := rfl
  have hα₀1 : α₀ 1 = j := rfl
  rw [yCoeff, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hmem : α₀ ∈ P.support
  · rw [Finset.sum_eq_single α₀]
    · simp [Polynomial.coeff_monomial, hα₀0, α₀]
    · intro β hβ hne
      have hβ1 : β 1 = j := (Finset.mem_filter.mp hβ).2
      have hβ0 : β 0 ≠ d := fun heq => hne (by ext i; fin_cases i <;> simp [hα₀0, hα₀1, heq, hβ1])
      simp [Polynomial.coeff_monomial, hβ0]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hα₀1⟩) h
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hβ1 : β 1 = j := (Finset.mem_filter.mp hβ).2
    have hβ0 : β 0 ≠ d := fun heq => hmem (by
      have hEq : β = α₀ := by ext i; fin_cases i <;> simp [hα₀0, hα₀1, heq, hβ1]
      exact hEq ▸ (Finset.mem_filter.mp hβ).1)
    simp [Polynomial.coeff_monomial, hβ0]

lemma mem_yDegrees {R : Type*} [CommRing R] {P : MvPolynomial (Fin (1 + 1)) R} {j : ℕ} :
    j ∈ yDegrees P ↔ yCoeff P j ≠ 0 := by
  classical
  constructor
  · intro hj; exact (Finset.mem_filter.mp hj).2
  · intro hne
    refine Finset.mem_filter.mpr ⟨?_, hne⟩
    by_contra hnot
    apply hne
    rw [yCoeff, Finset.filter_eq_empty_iff.mpr fun α hα h1 => hnot (Finset.mem_image.mpr ⟨α, hα, h1⟩)]
    simp

lemma yCoeff_eq_zero_of_notMem {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin (1 + 1)) R) {j : ℕ} (hj : j ∉ yDegrees P) : yCoeff P j = 0 := by
  by_contra hne; exact hj (mem_yDegrees.mpr hne)

lemma yDegrees_nonempty_of_ne_zero {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin (1 + 1)) R} (hP : P ≠ 0) : (yDegrees P).Nonempty := by
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hP
  refine ⟨α 1, mem_yDegrees.mpr fun h0 => ?_⟩
  have hc := congr_arg (fun p : Polynomial R => p.coeff (α 0)) h0
  rw [Polynomial.coeff_zero, coeff_yCoeff] at hc
  have hαeq : Finsupp.equivFunOnFinite.symm ![α 0, α 1] = α := by
    ext i; fin_cases i <;> rfl
  rw [hαeq] at hc
  exact MvPolynomial.mem_support_iff.mp hα hc

lemma yCoeff_expPDeriv {R : Type*} [CommRing R] (P : MvPolynomial (Fin (1 + 1)) R) (j : ℕ) :
    yCoeff (expPDerivRing 1 0 P) j = (yCoeff P j).derivative + Polynomial.C (j : R) * yCoeff P j := by
  ext d
  simp only [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
  rw [coeff_yCoeff, coeff_yCoeff, coeff_yCoeff]
  simp only [expPDerivRing, MvPolynomial.coeff_add]
  have h1 : (pderiv (0 : Fin (1 + 1)) P).coeff (Finsupp.equivFunOnFinite.symm ![d, j]) =
      P.coeff (Finsupp.equivFunOnFinite.symm ![d + 1, j]) * ((d + 1 : ℕ) : R) := by
    rw [MvPolynomial.coeff_pderiv]
    congr 1
    · congr 1; ext i; fin_cases i <;> simp [Finsupp.single_apply]
    · simp
  have h2 : (X (1 : Fin (1 + 1)) * pderiv (1 : Fin (1 + 1)) P).coeff (Finsupp.equivFunOnFinite.symm ![d, j]) =
      (j : R) * P.coeff (Finsupp.equivFunOnFinite.symm ![d, j]) := by
    cases j with
    | zero =>
        rw [Nat.cast_zero, zero_mul]
        rw [MvPolynomial.coeff_X_mul']
        simp
    | succ j' =>
        rw [MvPolynomial.coeff_X_mul']
        have hpos : (1 : Fin (1 + 1)) ∈
            (Finsupp.equivFunOnFinite.symm ![d, j' + 1] : Fin (1 + 1) →₀ ℕ).support := by
          rw [Finsupp.mem_support_iff]
          change (![d, j' + 1] : Fin 2 → ℕ) 1 ≠ 0
          simp
        rw [if_pos hpos, MvPolynomial.coeff_pderiv]
        have hsub : (Finsupp.equivFunOnFinite.symm ![d, j' + 1] : Fin (1 + 1) →₀ ℕ) -
            Finsupp.single (1 : Fin (1 + 1)) 1 + Finsupp.single (1 : Fin (1 + 1)) 1 =
            Finsupp.equivFunOnFinite.symm ![d, j' + 1] := by
          ext i; fin_cases i
          · change d - (Finsupp.single (1 : Fin (1 + 1)) 1) 0 + (Finsupp.single (1 : Fin (1 + 1)) 1) 0 = d
            simp [Finsupp.single_apply]
          · change (j' + 1) - (Finsupp.single (1 : Fin (1 + 1)) 1) 1 +
              (Finsupp.single (1 : Fin (1 + 1)) 1) 1 = j' + 1
            simp [Finsupp.single_apply]
        rw [hsub]
        have hval : ((Finsupp.equivFunOnFinite.symm ![d, j' + 1] -
            Finsupp.single (1 : Fin (1 + 1)) 1 : Fin (1 + 1) →₀ ℕ) (1 : Fin (1 + 1))) = j' := by
          change (j' + 1) - (Finsupp.single (1 : Fin (1 + 1)) 1) 1 = j'
          simp [Finsupp.single_apply]
        rw [hval, Nat.cast_succ, mul_comm]
  change (pderiv (0 : Fin (1 + 1)) P).coeff _ + (X (1 : Fin (1 + 1)) * pderiv (1 : Fin (1 + 1)) P).coeff _ = _
  rw [h1, h2, Nat.cast_succ]

lemma yCoeff_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin (1 + 1)) R) (j : ℕ) :
    yCoeff (MvPolynomial.map f P) j = (yCoeff P j).map f := by
  ext d
  rw [Polynomial.coeff_map, coeff_yCoeff, coeff_yCoeff, MvPolynomial.coeff_map]

/-- For a nonzero polynomial `p ∈ M[X]` and an infinite element `x ∈ N \ V`,
`ι (|lc p| / 2) * |x|^d ≤ |p(x)| ≤ ι (∑ |c_i| + 1) * |x|^d` where `d = p.natDegree`. -/
lemma infinite_poly_bounds (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    ∀ (p : Polynomial M) (_hp : p ≠ 0) (x : N) (_hx : x ∉ convexHullSubring hM hN ι),
      let d := p.natDegree
      let emb := embRingHom hM hN ι
      ι (|p.leadingCoeff| / 2) * |x| ^ d ≤ |(p.map emb).eval x| ∧
      |(p.map emb).eval x| ≤ ι ((∑ i ∈ Finset.range (d + 1), |p.coeff i|) + 1) * |x| ^ d := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro p hp x hx d emb
  have hx_gt1 : (1 : N) < |x| := by
    by_contra hle; push Not at hle; exact hx ⟨1, by rwa [emb_one hM hN ι]⟩
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_pos : (0 : M) < |p.leadingCoeff| := abs_pos.mpr hlc_ne
  have heval : (p.map emb).eval x =
      emb p.leadingCoeff * x ^ d + ∑ i ∈ Finset.range d, emb (p.coeff i) * x ^ i := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Polynomial.natDegree_map_le (f := emb) (p := p)) (Nat.lt_succ_self d))]
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Polynomial.coeff_map, Polynomial.leadingCoeff]
    · refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]
  have habs_emb : ∀ a : M, ι |a| = |emb a| := fun a => by
    by_cases h0 : 0 ≤ a
    · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h0)]; rfl
    · push Not at h0
      rw [abs_of_neg h0, abs_of_neg (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι h0),
        emb_neg hM hN ι]; rfl
  let Ssum : M := ∑ i ∈ Finset.range d, |p.coeff i|
  have hSsum_nn : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htail_le : |∑ i ∈ Finset.range d, emb (p.coeff i) * x ^ i| ≤ ι Ssum * |x| ^ (d - 1) := by
    calc |∑ i ∈ Finset.range d, emb (p.coeff i) * x ^ i|
        ≤ ∑ i ∈ Finset.range d, |emb (p.coeff i) * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, ι |p.coeff i| * |x| ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow, habs_emb]
          have hi_le : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hx_gt1) hi_le) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range d, ι |p.coeff i|) * |x| ^ (d - 1) := (Finset.sum_mul _ _ _).symm
      _ = ι Ssum * |x| ^ (d - 1) := by
          congr 1; dsimp only [Ssum]; change _ = embRingHom hM hN ι _; rw [map_sum]; rfl
  constructor
  · cases hd : d with
    | zero =>
        rw [hd] at heval
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one] at heval ⊢
        rw [heval, ← habs_emb]
        exact emb_le hM hN ι (by linarith)
    | succ d' =>
        rw [hd] at heval htail_le
        simp only [Nat.add_sub_cancel] at htail_le
        have hB_lt : ι (2 * Ssum / |p.leadingCoeff| + 1) < |x| := by
          by_contra hle; push Not at hle; exact hx ⟨_, hle⟩
        have htail_half : ι Ssum * |x| ^ d' ≤ ι (|p.leadingCoeff| / 2) * |x| ^ (d' + 1) := by
          rw [pow_succ', ← mul_assoc]
          have h1 : ι Ssum ≤ ι (|p.leadingCoeff| / 2) * |x| := by
            have h2 : ι (2 * Ssum / |p.leadingCoeff|) < |x| :=
              lt_trans (emb_lt hM hN ι (lt_add_one _)) hB_lt
            have h3 : 0 < ι (|p.leadingCoeff| / 2) := by
              rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι (by linarith)
            have h4 := mul_lt_mul_of_pos_left h2 h3
            have h5 : ι (|p.leadingCoeff| / 2) * ι (2 * Ssum / |p.leadingCoeff|) = ι Ssum := by
              rw [← emb_mul hM hN ι]; congr 1; field_simp [ne_of_gt hlc_pos]
            linarith
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg x) d')
        have htri : |emb p.leadingCoeff * x ^ (d' + 1)| -
            |∑ i ∈ Finset.range (d' + 1), emb (p.coeff i) * x ^ i| ≤ |(p.map emb).eval x| := by
          rw [heval]
          have := abs_sub_abs_le_abs_sub (emb p.leadingCoeff * x ^ (d' + 1))
            (-(∑ i ∈ Finset.range (d' + 1), emb (p.coeff i) * x ^ i))
          simpa [sub_neg_eq_add, abs_neg] using this
        rw [abs_mul, abs_pow, ← habs_emb] at htri
        have hhalf : ι |p.leadingCoeff| = ι (|p.leadingCoeff| / 2) + ι (|p.leadingCoeff| / 2) := by
          rw [← emb_add hM hN ι]; congr 1; ring
        have h1 : ι (|p.leadingCoeff| / 2) * |x| ^ (d' + 1) + ι (|p.leadingCoeff| / 2) * |x| ^ (d' + 1) =
            ι |p.leadingCoeff| * |x| ^ (d' + 1) := by rw [hhalf]; ring
        linarith
  · rw [heval]
    have htri := abs_add_le (emb p.leadingCoeff * x ^ d) (∑ i ∈ Finset.range d, emb (p.coeff i) * x ^ i)
    rw [abs_mul, abs_pow, ← habs_emb] at htri
    have hpow_le : |x| ^ (d - 1) ≤ |x| ^ d := pow_le_pow_right₀ (le_of_lt hx_gt1) (Nat.sub_le d 1)
    have hSsum_nn_N : (0 : N) ≤ ι Ssum := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hSsum_nn
    have htail2 : ι Ssum * |x| ^ (d - 1) ≤ ι Ssum * |x| ^ d :=
      mul_le_mul_of_nonneg_left hpow_le hSsum_nn_N
    have hsum_eq : (∑ i ∈ Finset.range (d + 1), |p.coeff i|) = Ssum + |p.leadingCoeff| := by
      rw [Finset.sum_range_succ, Polynomial.leadingCoeff]
    have hle_c : ι |p.leadingCoeff| + ι Ssum ≤ ι ((∑ i ∈ Finset.range (d + 1), |p.coeff i|) + 1) := by
      rw [hsum_eq, ← emb_add hM hN ι]
      exact emb_le hM hN ι (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hle_c (pow_nonneg (abs_nonneg x) d)
    linarith

/-- **1D Boundedness of ALL zeros**: For any `M ↪ N` models of `mwAxioms` and any nonzero
`P : MvPolynomial (Fin 2) M`, every zero `x ∈ N` of `P(x, mExp x) = 0` lies in
`convexHullSubring hM hN ι`. -/
theorem expPoly1D_zeros_bounded (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwField hN
    ∀ (P : MvPolynomial (Fin (1 + 1)) M) (_hP : P ≠ 0) (x : N),
      ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) x = 0 →
      x ∈ convexHullSubring hM hN ι := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro P hP x hx0
  by_contra hnotV
  let emb := embRingHom hM hN ι
  let S := yDegrees P
  have hS_ne : S.Nonempty := yDegrees_nonempty_of_ne_zero hP
  -- Rewrite `ev1 hN (map emb P) x = ∑ j ∈ S, ((yCoeff P j).map emb).eval x * (mExp x)^j = 0`
  have hsum0 : ∑ j ∈ S, ((yCoeff P j).map emb).eval x * (mExp x) ^ j = 0 := by
    rw [eval_yCoeff_sum hN] at hx0
    have hsub : yDegrees (MvPolynomial.map emb P) ⊆ S := by
      intro j hj
      have hne : yCoeff (MvPolynomial.map emb P) j ≠ 0 := mem_yDegrees.mp hj
      rw [yCoeff_map] at hne
      have hneM : yCoeff P j ≠ 0 := fun h0 => hne (by rw [h0, Polynomial.map_zero])
      exact mem_yDegrees.mpr hneM
    simp_rw [yCoeff_map] at hx0
    rw [← hx0]
    symm
    refine Finset.sum_subset hsub (fun j _ hjnot => ?_)
    have h0 := yCoeff_eq_zero_of_notMem (MvPolynomial.map emb P) hjnot
    rw [yCoeff_map] at h0
    rw [h0, Polynomial.eval_zero, zero_mul]
  have hx_gt1 : (1 : N) < |x| := by
    by_contra hle; push Not at hle; exact hnotV ⟨1, by rwa [emb_one hM hN ι]⟩
  have hdom : ∀ (j₀ : ℕ) (hj₀ : j₀ ∈ S)
      (hdom_exp : ∀ j ∈ S.erase j₀, ∃ k : ℕ, 1 ≤ k ∧ (mExp x) ^ j / (mExp x) ^ j₀ = (mExp |x|)⁻¹ ^ k),
      False := by
    intro j₀ hj₀ hdom_exp
    have hp₀_ne : yCoeff P j₀ ≠ 0 := mem_yDegrees.mp hj₀
    obtain ⟨hlo₀, _⟩ := infinite_poly_bounds hM hN ι (yCoeff P j₀) hp₀_ne x hnotV
    have hlc₀_pos : (0 : M) < |((yCoeff P j₀).leadingCoeff)| / 2 :=
      div_pos (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne)) (by norm_num)
    have hlo₀_pos : (0 : N) < |((yCoeff P j₀).map emb).eval x| :=
      lt_of_lt_of_le (mul_pos (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hlc₀_pos)
        (pow_pos (lt_trans zero_lt_one hx_gt1) _)) hlo₀
    have hT₀_ne : ((yCoeff P j₀).map emb).eval x * (mExp x) ^ j₀ ≠ 0 :=
      mul_ne_zero (abs_pos.mp hlo₀_pos) (pow_ne_zero _ (ne_of_gt (mw_exp_pos hN x)))
    -- Divide `hsum0` by `T₀`: `1 + ∑_{j ≠ j₀} ratio j = 0`
    have hdiv0 : 1 + ∑ j ∈ S.erase j₀,
        (((yCoeff P j).map emb).eval x * (mExp x) ^ j) /
        (((yCoeff P j₀).map emb).eval x * (mExp x) ^ j₀) = 0 := by
      have h1 := congr_arg (· / (((yCoeff P j₀).map emb).eval x * (mExp x) ^ j₀)) hsum0
      rw [zero_div, Finset.sum_div, ← Finset.add_sum_erase _ _ hj₀, div_self hT₀_ne] at h1
      exact h1
    -- Show each `|ratio j| < 1 / (S.card + 1)`!
    have hsmall : ∀ j ∈ S.erase j₀,
        |(((yCoeff P j).map emb).eval x * (mExp x) ^ j) /
         (((yCoeff P j₀).map emb).eval x * (mExp x) ^ j₀)| < (1 : N) / ((S.card + 1 : ℕ) : N) := by
      intro j hj
      have hj_S : j ∈ S := (Finset.mem_erase.mp hj).2
      have hpj_ne : yCoeff P j ≠ 0 := mem_yDegrees.mp hj_S
      obtain ⟨_, hhi_j⟩ := infinite_poly_bounds hM hN ι (yCoeff P j) hpj_ne x hnotV
      obtain ⟨k, hk_ge1, hexp_ratio⟩ := hdom_exp j hj
      have hrew : (((yCoeff P j).map emb).eval x * (mExp x) ^ j) /
          (((yCoeff P j₀).map emb).eval x * (mExp x) ^ j₀) =
          (((yCoeff P j).map emb).eval x / ((yCoeff P j₀).map emb).eval x) * (mExp |x|)⁻¹ ^ k := by
        rw [← hexp_ratio]; ring
      rw [hrew, abs_mul, abs_div, abs_pow, abs_inv, abs_of_pos (mw_exp_pos hN |x|)]
      set sumj : M := (∑ i ∈ Finset.range ((yCoeff P j).natDegree + 1), |(yCoeff P j).coeff i|) + 1
      set lc0 : M := |(yCoeff P j₀).leadingCoeff| / 2
      set ratio_M : M := sumj / lc0
      let Cj : M := ratio_M * ((S.card + 1 : ℕ) : M)
      have hlt_exp := infinite_pow_lt_mExp hM hN ι hnotV Cj (yCoeff P j).natDegree
      have hpow_exp : mExp |x| ≤ mExp |x| ^ k := by
        have hge1 : (1 : N) ≤ mExp |x| := by linarith [mw_exp_ge hN |x|, abs_nonneg x]
        exact le_self_pow₀ hge1 (by omega)
      have hlt_expk : ι Cj * |x| ^ (yCoeff P j).natDegree < mExp |x| ^ k := lt_of_lt_of_le hlt_exp hpow_exp
      have hdiv_le : |((yCoeff P j).map emb).eval x| / |((yCoeff P j₀).map emb).eval x| ≤
          ι ratio_M * |x| ^ (yCoeff P j).natDegree := by
        have hden_ge : ι lc0 ≤ |((yCoeff P j₀).map emb).eval x| := by
          have hpow1 : (1 : N) ≤ |x| ^ (yCoeff P j₀).natDegree := one_le_pow₀ (le_of_lt hx_gt1)
          have hpos_c : (0 : N) ≤ ι lc0 := by
            rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt hlc₀_pos)
          have hmul := mul_le_mul_of_nonneg_left hpow1 hpos_c
          rw [mul_one] at hmul; exact le_trans hmul hlo₀
        have hpos_c : (0 : N) < ι lc0 := by
          rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hlc₀_pos
        have hsumj_nn : (0 : M) ≤ sumj := by
          have h0 : 0 ≤ ∑ i ∈ Finset.range ((yCoeff P j).natDegree + 1), |(yCoeff P j).coeff i| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          dsimp only [sumj]; linarith
        have h1 : |((yCoeff P j).map emb).eval x| / |((yCoeff P j₀).map emb).eval x| ≤
            (ι sumj * |x| ^ (yCoeff P j).natDegree) / ι lc0 :=
          div_le_div₀ (mul_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hsumj_nn)
            (pow_nonneg (abs_nonneg x) _)) hhi_j hpos_c hden_ge
        have h2 : (ι sumj * |x| ^ (yCoeff P j).natDegree) / ι lc0 =
            ι ratio_M * |x| ^ (yCoeff P j).natDegree := by
          have hdiv : emb ratio_M = emb sumj / emb lc0 := map_div₀ emb sumj lc0
          change (emb sumj * |x| ^ (yCoeff P j).natDegree) / emb lc0 = emb ratio_M * |x| ^ (yCoeff P j).natDegree
          rw [hdiv]; ring
        exact h1.trans_eq h2
      have hS1_pos : (0 : N) < ((S.card + 1 : ℕ) : N) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hexpk_pos : (0 : N) < mExp |x| ^ k := pow_pos (mw_exp_pos hN |x|) k
      have hCj_eq : ι Cj = ι ratio_M * ((S.card + 1 : ℕ) : N) := by
        dsimp only [Cj]; change emb _ = emb _ * _; rw [map_mul, map_natCast]
      rw [hCj_eq] at hlt_expk
      rw [inv_pow, ← div_eq_mul_inv, div_lt_div_iff₀ hexpk_pos hS1_pos, one_mul]
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hS1_pos)
      have hassoc : ι ratio_M * |x| ^ (yCoeff P j).natDegree * ((S.card + 1 : ℕ) : N) =
          ι ratio_M * ((S.card + 1 : ℕ) : N) * |x| ^ (yCoeff P j).natDegree := by ring
      exact lt_of_le_of_lt (hmul.trans_eq hassoc) hlt_expk
    have hsum_lt1 : |∑ j ∈ S.erase j₀,
        (((yCoeff P j).map emb).eval x * (mExp x) ^ j) /
        (((yCoeff P j₀).map emb).eval x * (mExp x) ^ j₀)| < 1 := by
      have hS1_ne : ((S.card + 1 : ℕ) : N) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.succ_pos S.card))
      calc |∑ j ∈ S.erase j₀, _|
          ≤ ∑ j ∈ S.erase j₀, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ S.erase j₀, ((1 : N) / ((S.card + 1 : ℕ) : N)) :=
            Finset.sum_le_sum fun j hj => le_of_lt (hsmall j hj)
        _ = ((S.erase j₀).card : N) * ((1 : N) / ((S.card + 1 : ℕ) : N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < ((S.card + 1 : ℕ) : N) * ((1 : N) / ((S.card + 1 : ℕ) : N)) := by
            have hcard : (S.erase j₀).card < S.card + 1 := by
              have := Finset.card_erase_le (s := S) (a := j₀); omega
            exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hcard)
              (div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos _)))
        _ = 1 := by field_simp [hS1_ne]
    have hneg1 : ∑ j ∈ S.erase j₀,
        (((yCoeff P j).map emb).eval x * (mExp x) ^ j) /
        (((yCoeff P j₀).map emb).eval x * (mExp x) ^ j₀) = -1 := eq_neg_of_add_eq_zero_right hdiv0
    rw [hneg1, abs_neg, abs_one] at hsum_lt1
    exact lt_irrefl 1 hsum_lt1
  by_cases hx0_sign : 0 ≤ x
  · -- `x ≥ 0`: `j₀ = S.max' hS_ne` dominates!
    refine hdom (S.max' hS_ne) (Finset.max'_mem S hS_ne) fun j hj => ?_
    have hj_lt : j < S.max' hS_ne :=
      lt_of_le_of_ne (Finset.le_max' S j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
    refine ⟨S.max' hS_ne - j, by omega, ?_⟩
    rw [abs_of_nonneg hx0_sign, inv_pow]
    have hadd : j + (S.max' hS_ne - j) = S.max' hS_ne := by omega
    have hpos : mExp x ^ j ≠ 0 := pow_ne_zero _ (ne_of_gt (mw_exp_pos hN x))
    have hpos2 : mExp x ^ (S.max' hS_ne - j) ≠ 0 := pow_ne_zero _ (ne_of_gt (mw_exp_pos hN x))
    rw [show S.max' hS_ne = j + (S.max' hS_ne - j) from hadd.symm, pow_add]
    field_simp [hpos, hpos2]
    have hsub : j + (S.max' hS_ne - j) - j = S.max' hS_ne - j := by omega
    rw [hsub]
  · -- `x < 0`: `j₀ = S.min' hS_ne` dominates!
    push Not at hx0_sign
    refine hdom (S.min' hS_ne) (Finset.min'_mem S hS_ne) fun j hj => ?_
    have hj_gt : S.min' hS_ne < j :=
      lt_of_le_of_ne (Finset.min'_le S j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1.symm
    refine ⟨j - S.min' hS_ne, by omega, ?_⟩
    rw [abs_of_neg hx0_sign, mw_exp_neg hN x, inv_inv]
    have hadd : S.min' hS_ne + (j - S.min' hS_ne) = j := by omega
    have hpos : mExp x ^ S.min' hS_ne ≠ 0 := pow_ne_zero _ (ne_of_gt (mw_exp_pos hN x))
    rw [show j = S.min' hS_ne + (j - S.min' hS_ne) from hadd.symm, pow_add]
    field_simp [hpos]
    have hsub : S.min' hS_ne + (j - S.min' hS_ne) - S.min' hS_ne = j - S.min' hS_ne := by omega
    rw [hsub]

/-! ## Section 3: Every Zero of a Nonzero 1D Exponential Polynomial Lies in `M` -/

/-- Helper: stepping back down one derivative (`h' → h`).
If `h' = expPDerivRing 1 0 h` has finitely many zeros in `N`, all in `Set.range ι`, and `h ≠ 0`,
then `h` ALSO has finitely many zeros in `N`, all in `Set.range ι`! -/
lemma expPoly1D_zeros_in_M_step (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwField hN
    ∀ (h : MvPolynomial (Fin (1 + 1)) M) (_hh : h ≠ 0)
      (Z' : Finset M)
      (_hZ' : ∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing 1 0 h)) x = 0 →
        ∃ r ∈ Z', ι r = x),
      ∃ Z : Finset M, ∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) h) x = 0 →
        ∃ r ∈ Z, ι r = x := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro h hh Z' hZ'
  let emb := embRingHom hM hN ι
  let hN_p := MvPolynomial.map emb h
  have hderiv_map : expPDerivRing 1 0 hN_p = MvPolynomial.map emb (expPDerivRing 1 0 h) :=
    (map_expPDerivRing emb 1 0 h).symm
  -- Helper: `ev1 hN hN_p (ι a) = ι (ev1 hM h a)`
  have hev_emb : ∀ a : M, ev1 hN hN_p (ι a) = ι (ev1 hM h a) := fun a => by
    simp only [ev1, hN_p, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    symm
    change emb (eval₂ (RingHom.id M) _ h) = _
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · funext k; simp only [Function.comp_apply, expLiftRing]
      split_ifs with hk
      · rfl
      · exact emb_exp ι a
  -- Helper: on any open interval `(lo, hi)` in `N` disjoint from `ι '' Z'`, `ev1 hN hN_p` is strictly injective on `[lo, hi]`!
  have hinj_on_interval : ∀ (lo hi : N) (_hdisj : ∀ z ∈ Z', ¬ (lo < ι z ∧ ι z < hi)),
      ∀ x y : N, lo ≤ x → x < y → y ≤ hi → ev1 hN hN_p x ≠ ev1 hN hN_p y := by
    intro lo hi hdisj x y hlx hxy hyh heq
    obtain ⟨c, hxc, hcy, hc0⟩ := mw_rolle_expPoly hN hN_p x y hxy heq
    rw [hderiv_map] at hc0
    obtain ⟨r, hrZ', hrc⟩ := hZ' c hc0
    exact hdisj r hrZ' ⟨lt_of_le_of_lt hlx (hrc ▸ hxc), lt_of_lt_of_le (hrc ▸ hcy) hyh⟩
  -- Helper: for any `x ∈ N` with `ev1 hN hN_p x = 0`, we get `x ∈ Set.range ι`!
  have hall_in_M : ∀ x : N, ev1 hN hN_p x = 0 → ∃ c : M, ι c = x := by
    intro x hx0
    by_cases hxZ' : ∃ r ∈ Z', ι r = x
    · obtain ⟨r, _, hr⟩ := hxZ'; exact ⟨r, hr⟩
    -- Since `x ∈ convexHullSubring`, find `B ∈ M` with `-ι B < x < ι B`!
    have hxV : x ∈ convexHullSubring hM hN ι := expPoly1D_zeros_bounded hM hN ι h hh x hx0
    obtain ⟨B0, hB0⟩ := hxV
    let B : M := |B0| + 1
    have hx_lo : ι (-B) < x := by
      rw [emb_neg hM hN ι]
      have h1 : |B0| < B := lt_add_one _
      have h2 : ι |B0| < ι B := emb_lt hM hN ι h1
      have h3 : B0 ≤ |B0| := le_abs_self B0
      have h4 : ι B0 ≤ ι |B0| := emb_le hM hN ι h3
      linarith [(abs_le.mp hB0).1]
    have hx_hi : x < ι B := by
      have h1 : |B0| < B := lt_add_one _
      have h2 : ι |B0| < ι B := emb_lt hM hN ι h1
      have h3 : B0 ≤ |B0| := le_abs_self B0
      have h4 : ι B0 ≤ ι |B0| := emb_le hM hN ι h3
      linarith [(abs_le.mp hB0).2]
    -- Find largest `a ∈ {-B} ∪ Z'` with `ι a < x`, and smallest `b ∈ {B} ∪ Z'` with `x < ι b`!
    let below : Finset M := (insert (-B) Z').filter fun r => ι r < x
    let above : Finset M := (insert B Z').filter fun r => x < ι r
    have hbelow_ne : below.Nonempty := ⟨-B, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx_lo⟩⟩
    have habove_ne : above.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx_hi⟩⟩
    let a : M := below.max' hbelow_ne
    let b : M := above.min' habove_ne
    have ha_lt : ι a < x := (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).2
    have hb_gt : x < ι b := (Finset.mem_filter.mp (Finset.min'_mem above habove_ne)).2
    have hab : a < b := by
      by_contra hle; push Not at hle
      have := emb_le hM hN ι hle; linarith
    -- No `z ∈ Z'` lies strictly between `ι a` and `ι b`!
    have hdisj : ∀ z ∈ Z', ¬ (ι a < ι z ∧ ι z < ι b) := by
      intro z hz ⟨haz, hzb⟩
      have hzx_ne : ι z ≠ x := fun heq => hxZ' ⟨z, hz, heq⟩
      rcases lt_or_gt_of_ne hzx_ne with hlt | hgt
      · have hmem : z ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz, hlt⟩
        have hle := Finset.le_max' below z hmem
        have := emb_le hM hN ι hle; linarith
      · have hmem : z ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz, hgt⟩
        have hle := Finset.min'_le above z hmem
        have := emb_le hM hN ι hle; linarith
    -- On `[ι a, ι b]`, `ev1 hN hN_p` is strictly injective, so `ev1 hN hN_p (ι a)` and `ev1 hN hN_p (ι b)` have opposite signs!
    have ha_ne0 : ev1 hM h a ≠ 0 := fun h0 =>
      hinj_on_interval (ι a) (ι b) hdisj (ι a) x (le_refl _) ha_lt (le_of_lt hb_gt)
        (by rw [hev_emb, h0, emb_zero hM hN ι, hx0])
    have hb_ne0 : ev1 hM h b ≠ 0 := fun h0 =>
      hinj_on_interval (ι a) (ι b) hdisj x (ι b) (le_of_lt ha_lt) hb_gt (le_refl _)
        (by rw [hev_emb, h0, emb_zero hM hN ι, hx0])
    -- Check that `ev1 hM h a` and `ev1 hM h b` cannot have the same sign!
    have hopp : (ev1 hM h a ≤ 0 ∧ 0 ≤ ev1 hM h b) ∨ (ev1 hM h b ≤ 0 ∧ 0 ≤ ev1 hM h a) := by
      rcases lt_or_gt_of_ne ha_ne0 with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne hb_ne0 with hb_neg | hb_pos
      · -- Both `< 0`: `ev1 hN hN_p` has `ev1 (ι a) < 0 = ev1 x > ev1 (ι b)`, so by IVT it hits `max (ev1 (ι a)) (ev1 (ι b))` twice!
        exfalso
        let v0 : N := max (ev1 hN hN_p (ι a)) (ev1 hN hN_p (ι b))
        have hv0_neg : v0 < 0 := max_lt (by rw [hev_emb, ← emb_zero hM hN ι]; exact emb_lt hM hN ι ha_neg)
          (by rw [hev_emb, ← emb_zero hM hN ι]; exact emb_lt hM hN ι hb_neg)
        obtain ⟨c1, hac1, hc1x, hc1⟩ := mw_ivt_expPoly hN (hN_p - C v0) (ι a) x (le_of_lt ha_lt)
          (by rw [ev1_sub, ev1_C]; dsimp only [v0]; linarith [le_max_left (ev1 hN hN_p (ι a)) (ev1 hN hN_p (ι b))])
          (by rw [ev1_sub, ev1_C, hx0]; linarith)
        obtain ⟨c2, hxc2, hc2b, hc2⟩ := mw_ivt_expPoly hN (C v0 - hN_p) x (ι b) (le_of_lt hb_gt)
          (by rw [ev1_sub, ev1_C, hx0]; linarith)
          (by rw [ev1_sub, ev1_C]; dsimp only [v0]; linarith [le_max_right (ev1 hN hN_p (ι a)) (ev1 hN hN_p (ι b))])
        rw [ev1_sub, ev1_C, sub_eq_zero] at hc1 hc2
        have hc1_lt : c1 < x := lt_of_le_of_ne hc1x fun heq => by subst heq; linarith
        have hx_lt : x < c2 := lt_of_le_of_ne hxc2 fun heq => by subst heq; linarith
        exact hinj_on_interval (ι a) (ι b) hdisj c1 c2 hac1 (lt_trans hc1_lt hx_lt) hc2b (hc1.trans hc2)
      · exact Or.inl ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
      · exact Or.inr ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
      · -- Both `> 0`: symmetric!
        exfalso
        let v0 : N := min (ev1 hN hN_p (ι a)) (ev1 hN hN_p (ι b))
        have hv0_pos : 0 < v0 := lt_min (by rw [hev_emb, ← emb_zero hM hN ι]; exact emb_lt hM hN ι ha_pos)
          (by rw [hev_emb, ← emb_zero hM hN ι]; exact emb_lt hM hN ι hb_pos)
        obtain ⟨c1, hac1, hc1x, hc1⟩ := mw_ivt_expPoly hN (C v0 - hN_p) (ι a) x (le_of_lt ha_lt)
          (by rw [ev1_sub, ev1_C]; dsimp only [v0]; linarith [min_le_left (ev1 hN hN_p (ι a)) (ev1 hN hN_p (ι b))])
          (by rw [ev1_sub, ev1_C, hx0]; linarith)
        obtain ⟨c2, hxc2, hc2b, hc2⟩ := mw_ivt_expPoly hN (hN_p - C v0) x (ι b) (le_of_lt hb_gt)
          (by rw [ev1_sub, ev1_C, hx0]; linarith)
          (by rw [ev1_sub, ev1_C]; dsimp only [v0]; linarith [min_le_right (ev1 hN hN_p (ι a)) (ev1 hN hN_p (ι b))])
        rw [ev1_sub, ev1_C, sub_eq_zero] at hc1 hc2
        have hc1_lt : c1 < x := lt_of_le_of_ne hc1x fun heq => by subst heq; linarith
        have hx_lt : x < c2 := lt_of_le_of_ne hxc2 fun heq => by subst heq; linarith
        exact hinj_on_interval (ι a) (ι b) hdisj c1 c2 hac1 (lt_trans hc1_lt hx_lt) hc2b (hc1.symm.trans hc2.symm)
    -- Apply `mw_ivt_expPoly` in `M` on `[a, b]`!
    have hex_c : ∃ c : M, a ≤ c ∧ c ≤ b ∧ ev1 hM h c = 0 := by
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mw_ivt_expPoly hM h a b (le_of_lt hab) h1 h2
      · obtain ⟨c, hca, hcb, hc0⟩ := mw_ivt_expPoly hM (-h) a b (le_of_lt hab)
          (by rw [ev1_neg]; linarith) (by rw [ev1_neg]; linarith)
        exact ⟨c, hca, hcb, by rw [ev1_neg] at hc0; linarith⟩
    obtain ⟨c, hca, hcb, hc0⟩ := hex_c
    refine ⟨c, ?_⟩
    by_contra hne
    have hιc_0 : ev1 hN hN_p (ι c) = 0 := by rw [hev_emb, hc0, emb_zero hM hN ι]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hinj_on_interval (ι a) (ι b) hdisj (ι c) x (emb_le hM hN ι hca) hlt (le_of_lt hb_gt)
        (hιc_0.trans hx0.symm)
    · exact hinj_on_interval (ι a) (ι b) hdisj x (ι c) (le_of_lt ha_lt) hgt (emb_le hM hN ι hcb)
        (hx0.trans hιc_0.symm)
  -- Finally, collect the finitely many zeros of `h` in `M` into a `Finset M` (at most `Z'.card + (Z'.card + 1)`)!
  -- Each open interval between consecutive elements of `rs` (plus `(-∞, rs[0])` and `(rs[last], +∞)`) contains at most 1 zero of `h`!
  -- Even simpler: map each zero `c ∈ M` to the `Fin (rs.length + 1)` bucket `{ r ∈ Z' | r < c }.card`!
  -- If two zeros `c₁ < c₂` not in `Z'` have the same bucket, no `z ∈ Z'` lies in `(c₁, c₂)`, contradicting `hinj_on_interval`!
  let bucket : M → Fin (Z'.card + 1) := fun c =>
    ⟨(Z'.filter (· < c)).card, Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
  have hzero_inj : ∀ c₁ c₂ : M, c₁ ∉ Z' → c₂ ∉ Z' →
      ev1 hM h c₁ = 0 → ev1 hM h c₂ = 0 → bucket c₁ = bucket c₂ → c₁ = c₂ := by
    intro c₁ c₂ hc₁Z hc₂Z h1 h2 hbeq
    by_contra hne
    wlog hlt : c₁ < c₂ generalizing c₁ c₂
    · exact this c₂ c₁ hc₂Z hc₁Z h2 h1 hbeq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hsub : Z'.filter (· < c₁) ⊆ Z'.filter (· < c₂) :=
      fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩
    have heq_set : Z'.filter (· < c₁) = Z'.filter (· < c₂) :=
      Finset.eq_of_subset_of_card_le hsub (by have := congr_arg Fin.val hbeq; dsimp only [bucket] at this; omega)
    have hdisj : ∀ z ∈ Z', ¬ (ι c₁ < ι z ∧ ι z < ι c₂) := by
      intro z hz ⟨h1z, h2z⟩
      have hz2 : z < c₂ := by by_contra hge; push Not at hge; linarith [emb_le hM hN ι hge]
      have hz1 : z ∈ Z'.filter (· < c₁) := heq_set.symm ▸ Finset.mem_filter.mpr ⟨hz, hz2⟩
      have hz_lt : z < c₁ := (Finset.mem_filter.mp hz1).2
      linarith [emb_lt hM hN ι hz_lt]
    exact hinj_on_interval (ι c₁) (ι c₂) hdisj (ι c₁) (ι c₂) (le_refl _) (emb_lt hM hN ι hlt) (le_refl _)
      (by rw [hev_emb, hev_emb, h1, h2])
  let Z_extra : Finset M :=
    (Finset.univ : Finset (Fin (Z'.card + 1))).biUnion fun k =>
      if hex : ∃ c : M, c ∉ Z' ∧ ev1 hM h c = 0 ∧ bucket c = k then {hex.choose} else ∅
  refine ⟨Z' ∪ Z_extra, fun x hx0 => ?_⟩
  obtain ⟨c, rfl⟩ := hall_in_M x hx0
  have hc0 : ev1 hM h c = 0 := by
    rw [hev_emb] at hx0
    exact ι.injective (hx0.trans (emb_zero hM hN ι).symm)
  by_cases hcZ : c ∈ Z'
  · exact ⟨c, Finset.mem_union_left _ hcZ, rfl⟩
  · refine ⟨c, Finset.mem_union_right _ ?_, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨bucket c, Finset.mem_univ _, ?_⟩
    have hex : ∃ c' : M, c' ∉ Z' ∧ ev1 hM h c' = 0 ∧ bucket c' = bucket c := ⟨c, hcZ, hc0, rfl⟩
    rw [dif_pos hex, Finset.mem_singleton]
    exact hzero_inj c hex.choose hcZ hex.choose_spec.1 hc0 hex.choose_spec.2.1 hex.choose_spec.2.2.symm

/-- **Main 1D Theorem**: For any `M ↪ N` models of `mwAxioms` and any nonzero
`P : MvPolynomial (Fin 2) M`, the zero set of `P(x, mExp x) = 0` in `N` is finite and
contained in `Set.range ι`. -/
theorem expPoly1D_zeros_in_M (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwField hN
    ∀ (P : MvPolynomial (Fin (1 + 1)) M) (_hP : P ≠ 0),
      ∃ Z : Finset M, ∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) x = 0 →
        ∃ r ∈ Z, ι r = x := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  -- Strong induction on `k = (yDegrees P).card`!
  suffices hmain : ∀ k : ℕ, ∀ P : MvPolynomial (Fin (1 + 1)) M, P ≠ 0 → (yDegrees P).card ≤ k →
      ∃ Z : Finset M, ∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) x = 0 →
        ∃ r ∈ Z, ι r = x by
    intro P hP; exact hmain (yDegrees P).card P hP (le_refl _)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P hP hk
    have hS_ne : (yDegrees P).Nonempty := yDegrees_nonempty_of_ne_zero hP
    let j₀ := (yDegrees P).min' hS_ne
    -- Build shifted polynomial `P₀` with `yCoeff P₀ j = yCoeff P (j + j₀)` (so `ev1 P x = (mExp x)^j₀ * ev1 P₀ x`)!
    let P₀ : MvPolynomial (Fin (1 + 1)) M :=
      ∑ j ∈ yDegrees P,
        ∑ d ∈ (yCoeff P j).support,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d, j - j₀]) ((yCoeff P j).coeff d)
    have hP₀_yCoeff : ∀ m : ℕ, yCoeff P₀ m = yCoeff P (m + j₀) := by
      intro m
      ext d
      rw [coeff_yCoeff]
      simp only [P₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hm : m + j₀ ∈ yDegrees P
      · rw [Finset.sum_eq_single (m + j₀)]
        · by_cases hd : d ∈ (yCoeff P (m + j₀)).support
          · rw [Finset.sum_eq_single d]
            · rw [if_pos (by ext i; fin_cases i <;> simp)]
            · intro d' _ hdne
              rw [if_neg (fun heq => hdne (by
                have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa using this))]
            · intro h; exact absurd hd h
          · rw [Polynomial.notMem_support_iff.mp hd]
            refine Finset.sum_eq_zero fun d' hd' => ?_
            rw [if_neg (fun heq => hd (by
              have hEq : d' = d := by have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa using this
              exact hEq ▸ hd'))]
        · intro j hj hne
          refine Finset.sum_eq_zero fun d' _ => ?_
          rw [if_neg (fun heq => hne (by
            have h1 : j - j₀ = m := by have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq; simpa using this
            have hge : j₀ ≤ j := Finset.min'_le (yDegrees P) j hj
            omega))]
        · intro h; exact absurd hm h
      · rw [yCoeff_eq_zero_of_notMem P hm, Polynomial.coeff_zero]
        refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun d' _ => ?_
        rw [if_neg (fun heq => hm (by
          have h1 : j - j₀ = m := by have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq; simpa using this
          have hge : j₀ ≤ j := Finset.min'_le (yDegrees P) j hj
          have hEq : m + j₀ = j := by omega
          exact hEq ▸ hj))]
    -- `ev1 hN (map emb P) x = (mExp x)^j₀ * ev1 hN (map emb P₀) x`
    have hP_eq_P₀ : ∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) x =
        (mExp x) ^ j₀ * ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P₀) x := by
      intro x
      let emb := embRingHom hM hN ι
      have hev : ∀ Q : MvPolynomial (Fin (1 + 1)) M,
          ev1 hN (MvPolynomial.map emb Q) x =
          ∑ j ∈ yDegrees Q, ((yCoeff Q j).map emb).eval x * (mExp x) ^ j := fun Q => by
        rw [eval_yCoeff_sum hN]
        simp_rw [yCoeff_map]
        have hsub : yDegrees (MvPolynomial.map emb Q) ⊆ yDegrees Q := by
          intro j hj
          have hne := mem_yDegrees.mp hj
          rw [yCoeff_map] at hne
          exact mem_yDegrees.mpr fun h0 => hne (by rw [h0, Polynomial.map_zero])
        refine Finset.sum_subset hsub fun j _ hjnot => ?_
        have h0 := yCoeff_eq_zero_of_notMem (MvPolynomial.map emb Q) hjnot
        rw [yCoeff_map] at h0; rw [h0, Polynomial.eval_zero, zero_mul]
      rw [hev P, hev P₀, Finset.mul_sum]
      have hdeg_P₀ : yDegrees P₀ = (yDegrees P).image (· - j₀) := by
        ext m; simp only [Finset.mem_image]
        constructor
        · intro hm
          have hne : yCoeff P₀ m ≠ 0 := mem_yDegrees.mp hm
          rw [hP₀_yCoeff] at hne
          exact ⟨m + j₀, mem_yDegrees.mpr hne, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          have hge : j₀ ≤ j := Finset.min'_le (yDegrees P) j hj
          have hne : yCoeff P₀ (j - j₀) ≠ 0 := by
            rw [hP₀_yCoeff, Nat.sub_add_cancel hge]; exact mem_yDegrees.mp hj
          exact mem_yDegrees.mpr hne
      rw [hdeg_P₀, Finset.sum_image (fun a ha b hb hab => by
        have h1 : j₀ ≤ a := Finset.min'_le (yDegrees P) a ha
        have h2 : j₀ ≤ b := Finset.min'_le (yDegrees P) b hb
        omega)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hge : j₀ ≤ j := Finset.min'_le (yDegrees P) j hj
      rw [hP₀_yCoeff, Nat.sub_add_cancel hge]
      have hpow : (mExp x) ^ j₀ * (mExp x) ^ (j - j₀) = (mExp x) ^ j := by
        rw [← pow_add, Nat.add_sub_of_le hge]
      linarith [show ((yCoeff P j).map emb).eval x * (mExp x) ^ j =
        (mExp x) ^ j₀ * (((yCoeff P j).map emb).eval x * (mExp x) ^ (j - j₀)) by rw [← hpow]; ring]
    -- Reduce to finding `Z` for `P₀`!
    suffices hP₀_res : ∃ Z : Finset M, ∀ x : N,
        ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P₀) x = 0 → ∃ r ∈ Z, ι r = x by
      obtain ⟨Z, hZ⟩ := hP₀_res
      refine ⟨Z, fun x hx0 => hZ x ?_⟩
      rw [hP_eq_P₀ x] at hx0
      exact (mul_eq_zero.mp hx0).resolve_left (pow_ne_zero _ (ne_of_gt (mw_exp_pos hN x)))
    -- Iterate `D := expPDerivRing 1 0` on `P₀` `d₀ + 1` times where `d₀ = (yCoeff P₀ 0).natDegree`!
    let D : MvPolynomial (Fin (1 + 1)) M → MvPolynomial (Fin (1 + 1)) M := expPDerivRing 1 0
    have hD_iter_yCoeff : ∀ (t : ℕ) (Q : MvPolynomial (Fin (1 + 1)) M),
        yCoeff (D^[t] Q) 0 = (Polynomial.derivative^[t]) (yCoeff Q 0) := by
      intro t; induction t with
      | zero => intro Q; rfl
      | succ t ih =>
          intro Q
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', yCoeff_expPDeriv, ih Q]
          simp
    -- Also for `m > 0`, `yCoeff (D^[t] Q) m` has the SAME `natDegree` and nonzero leading coeff if `yCoeff Q m ≠ 0`!
    have hD_pos_ne : ∀ (t : ℕ) (Q : MvPolynomial (Fin (1 + 1)) M) (m : ℕ),
        0 < m → yCoeff Q m ≠ 0 →
        yCoeff (D^[t] Q) m ≠ 0 ∧ (yCoeff (D^[t] Q) m).natDegree = (yCoeff Q m).natDegree := by
      intro t; induction t with
      | zero => intro Q m _ hne; exact ⟨hne, rfl⟩
      | succ t ih =>
          intro Q m hm hne
          obtain ⟨hnt, hdeg⟩ := ih Q m hm hne
          rw [Function.iterate_succ_apply', yCoeff_expPDeriv]
          set q := yCoeff (D^[t] Q) m
          have hcm_ne : (m : M) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hdeg_cm : (Polynomial.C (m : M) * q).natDegree = q.natDegree :=
            Polynomial.natDegree_C_mul hcm_ne
          have hdeg_der_lt : q.derivative.natDegree < (Polynomial.C (m : M) * q).natDegree ∨ q.natDegree = 0 := by
            by_cases h0 : q.natDegree = 0
            · exact Or.inr h0
            · exact Or.inl (by rw [hdeg_cm]; exact Polynomial.natDegree_derivative_lt h0)
          rcases hdeg_der_lt with hlt | h0
          · have hdeg_add : (q.derivative + Polynomial.C (m : M) * q).natDegree = q.natDegree := by
              rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hdeg_cm]
            refine ⟨fun hzero => ?_, hdeg_add.trans hdeg⟩
            have hlc := congr_arg (fun p : Polynomial M => p.coeff q.natDegree) hzero
            rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [hdeg_cm] at hlt), zero_add] at hlc
            exact mul_ne_zero hcm_ne (Polynomial.leadingCoeff_ne_zero.mpr hnt) hlc
          · have hder0 : q.derivative = 0 := Polynomial.derivative_eq_zero.mpr h0
            rw [hder0, zero_add]
            exact ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr hcm_ne) hnt, hdeg_cm.trans hdeg⟩
    have hD_zero_of_zero : ∀ (t : ℕ) (Q : MvPolynomial (Fin (1 + 1)) M) (m : ℕ),
        yCoeff Q m = 0 → yCoeff (D^[t] Q) m = 0 := by
      intro t; induction t with
      | zero => intro Q m h; exact h
      | succ t ih =>
          intro Q m h
          rw [Function.iterate_succ_apply', yCoeff_expPDeriv, ih Q m h, Polynomial.derivative_zero,
            mul_zero, add_zero]
    -- Helper: step down `t` times from `D^[t] P₀` to `P₀` using `expPoly1D_zeros_in_M_step`!
    have hstep_down : ∀ (t : ℕ),
        (∀ l < t, D^[l] P₀ ≠ 0) →
        (∃ Z : Finset M, ∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) (D^[t] P₀)) x = 0 →
          ∃ r ∈ Z, ι r = x) →
        ∃ Z : Finset M, ∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P₀) x = 0 →
          ∃ r ∈ Z, ι r = x := by
      intro t; induction t with
      | zero => intro _ hZ; exact hZ
      | succ t ih_t =>
          intro hne hZt
          obtain ⟨Z', hZ'⟩ := hZt
          have hstep1 := expPoly1D_zeros_in_M_step hM hN ι (D^[t] P₀) (hne t (Nat.lt_succ_self t)) Z'
            (by simpa only [Function.iterate_succ_apply'] using hZ')
          exact ih_t (fun l hl => hne l (Nat.lt_succ_of_lt hl)) hstep1
    have hP₀_0_ne : yCoeff P₀ 0 ≠ 0 := by
      rw [hP₀_yCoeff, zero_add]; exact mem_yDegrees.mp (Finset.min'_mem (yDegrees P) hS_ne)
    set d₀ := (yCoeff P₀ 0).natDegree
    -- Notice `D^[l] P₀ ≠ 0` for all `l ≤ d₀` (since `(Polynomial.derivative^[l]) (yCoeff P₀ 0)` has degree `d₀ - l` and nonzero leading coeff)!
    have hder_ne : ∀ l ≤ d₀, (Polynomial.derivative^[l]) (yCoeff P₀ 0) ≠ 0 := by
      intro l hl
      have hdeg_iter : ∀ r ≤ d₀, ((Polynomial.derivative^[r]) (yCoeff P₀ 0)).natDegree = d₀ - r ∧
          (Polynomial.derivative^[r]) (yCoeff P₀ 0) ≠ 0 := by
        intro r; induction r with
        | zero => intro _; exact ⟨rfl, hP₀_0_ne⟩
        | succ r ih_r =>
            intro hr
            obtain ⟨hd, hne⟩ := ih_r (by omega)
            rw [Function.iterate_succ_apply']
            have hpos : 0 < ((Polynomial.derivative^[r]) (yCoeff P₀ 0)).natDegree := by omega
            have hne' : ((Polynomial.derivative^[r]) (yCoeff P₀ 0)).derivative ≠ 0 :=
              fun h0 => by have := Polynomial.derivative_eq_zero.mp h0; omega
            refine ⟨?_, hne'⟩
            have h1 := Polynomial.natDegree_derivative (p := (Polynomial.derivative^[r]) (yCoeff P₀ 0))
            omega
      exact (hdeg_iter l hl).2
    have hD_ne_le : ∀ l ≤ d₀, D^[l] P₀ ≠ 0 := fun l hl h0 => by
      have hy0 : yCoeff (D^[l] P₀) 0 = 0 := by rw [h0]; simp [yCoeff]
      rw [hD_iter_yCoeff] at hy0
      exact hder_ne l hl hy0
    -- Now split on whether `(yDegrees P).card = 1` or `≥ 2`!
    by_cases hcard1 : (yDegrees P).card = 1
    · -- Base case: `yCoeff P₀ m = 0` for all `m > 0`, so `D^[d₀] P₀ = C (const ≠ 0)` has NO zeros!
      apply hstep_down d₀ (fun l hl => hD_ne_le l (le_of_lt hl))
      refine ⟨∅, fun x hx0 => ?_⟩
      exfalso
      -- `yCoeff (D^[d₀] P₀) m = 0` for all `m > 0`, and `yCoeff (D^[d₀] P₀) 0` is a nonzero constant!
      have hpos0 : ∀ m > 0, yCoeff (D^[d₀] P₀) m = 0 := by
        intro m hm
        apply hD_zero_of_zero
        rw [hP₀_yCoeff]
        apply yCoeff_eq_zero_of_notMem P
        intro hmem
        have hsing : yDegrees P = {j₀} := Finset.card_eq_one.mp hcard1 |>.elim fun a ha => by
          have hj0a : j₀ = a := Finset.mem_singleton.mp (ha ▸ Finset.min'_mem (yDegrees P) hS_ne)
          subst hj0a; exact ha
        rw [hsing, Finset.mem_singleton] at hmem; omega
      have hdeg0 : (yCoeff (D^[d₀] P₀) 0).natDegree = 0 := by
        rw [hD_iter_yCoeff]
        have hdeg_iter : ∀ r ≤ d₀, ((Polynomial.derivative^[r]) (yCoeff P₀ 0)).natDegree = d₀ - r := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r ih_r =>
              intro hr; rw [Function.iterate_succ_apply']
              have h1 := ih_r (by omega)
              have h2 := Polynomial.natDegree_derivative (p := (Polynomial.derivative^[r]) (yCoeff P₀ 0))
              omega
        rw [hdeg_iter d₀ (le_refl d₀), Nat.sub_self]
      have hne0 : yCoeff (D^[d₀] P₀) 0 ≠ 0 := by rw [hD_iter_yCoeff]; exact hder_ne d₀ (le_refl d₀)
      -- Evaluate `ev1 hN (map emb (D^[d₀] P₀)) x = emb ((yCoeff (D^[d₀] P₀) 0).coeff 0) ≠ 0`!
      rw [eval_yCoeff_sum hN] at hx0
      have hsub : yDegrees (MvPolynomial.map (embRingHom hM hN ι) (D^[d₀] P₀)) ⊆ {0} := by
        intro m hm
        rw [Finset.mem_singleton]
        by_contra hne
        have h0 := hpos0 m (Nat.pos_of_ne_zero hne)
        have hm_ne := mem_yDegrees.mp hm
        rw [yCoeff_map, h0, Polynomial.map_zero] at hm_ne
        exact hm_ne rfl
      have hsum_eq : ∑ j ∈ yDegrees (MvPolynomial.map (embRingHom hM hN ι) (D^[d₀] P₀)),
          (yCoeff (MvPolynomial.map (embRingHom hM hN ι) (D^[d₀] P₀)) j).eval x * (mExp x) ^ j =
          ((yCoeff (D^[d₀] P₀) 0).map (embRingHom hM hN ι)).eval x := by
        rw [Finset.sum_subset hsub (fun j _ hjnot => by
          rw [yCoeff_eq_zero_of_notMem _ hjnot, Polynomial.eval_zero, zero_mul])]
        simp [yCoeff_map]
      rw [hsum_eq, Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.map_C, Polynomial.eval_C] at hx0
      have hc0_ne : (yCoeff (D^[d₀] P₀) 0).coeff 0 ≠ 0 := by
        intro hc0; apply hne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero]
      exact hc0_ne (ι.injective (hx0.trans (emb_zero hM hN ι).symm))
    · -- Inductive step: `(yDegrees P).card ≥ 2`, so `D^[d₀ + 1] P₀` is nonzero with strictly fewer `Y`-degrees!
      have hcard_ge2 : 2 ≤ (yDegrees P).card := by
        have h1 : 1 ≤ (yDegrees P).card := Finset.Nonempty.card_pos hS_ne; omega
      obtain ⟨j₁, hj₁_S, hj₁_ne⟩ : ∃ j₁ ∈ yDegrees P, j₁ ≠ j₀ := by
        have hne : (yDegrees P).erase j₀ |>.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have := Finset.card_erase_of_mem (Finset.min'_mem (yDegrees P) hS_ne)
          rw [hempty, Finset.card_empty] at this; omega
        obtain ⟨j₁, hj₁⟩ := hne
        exact ⟨j₁, (Finset.mem_erase.mp hj₁).2, (Finset.mem_erase.mp hj₁).1⟩
      have hj₁_gt : j₀ < j₁ := lt_of_le_of_ne (Finset.min'_le (yDegrees P) j₁ hj₁_S) hj₁_ne.symm
      let Q₁ := D^[d₀ + 1] P₀
      have hQ₁_0 : yCoeff Q₁ 0 = 0 := by
        dsimp only [Q₁]; rw [hD_iter_yCoeff]
        have hdeg0 : ((Polynomial.derivative^[d₀]) (yCoeff P₀ 0)).natDegree = 0 := by
          have hdeg_iter : ∀ r ≤ d₀, ((Polynomial.derivative^[r]) (yCoeff P₀ 0)).natDegree = d₀ - r := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r ih_r =>
                intro hr; rw [Function.iterate_succ_apply']
                have h1 := ih_r (by omega)
                have h2 := Polynomial.natDegree_derivative (p := (Polynomial.derivative^[r]) (yCoeff P₀ 0))
                omega
          rw [hdeg_iter d₀ (le_refl d₀), Nat.sub_self]
        rw [Function.iterate_succ_apply', Polynomial.derivative_eq_zero.mpr hdeg0]
      have hQ₁_ne : Q₁ ≠ 0 := by
        intro h0
        have h1 : yCoeff Q₁ (j₁ - j₀) = 0 := by rw [h0]; simp [yCoeff]
        have h2 : yCoeff P₀ (j₁ - j₀) ≠ 0 := by
          rw [hP₀_yCoeff, Nat.sub_add_cancel (le_of_lt hj₁_gt)]
          exact mem_yDegrees.mp hj₁_S
        exact (hD_pos_ne (d₀ + 1) P₀ (j₁ - j₀) (by omega) h2).1 h1
      have hQ₁_card : (yDegrees Q₁).card < (yDegrees P).card := by
        have hsub : yDegrees Q₁ ⊆ ((yDegrees P).erase j₀).image (· - j₀) := by
          intro m hm
          have hne : yCoeff Q₁ m ≠ 0 := mem_yDegrees.mp hm
          have hm_ne0 : m ≠ 0 := fun h0 => hne (h0 ▸ hQ₁_0)
          have hP₀_ne : yCoeff P₀ m ≠ 0 := fun h0 => hne (hD_zero_of_zero (d₀ + 1) P₀ m h0)
          rw [hP₀_yCoeff] at hP₀_ne
          have hmemP : m + j₀ ∈ yDegrees P := by
            by_contra hnot; exact hP₀_ne (yCoeff_eq_zero_of_notMem P hnot)
          exact Finset.mem_image.mpr ⟨m + j₀, Finset.mem_erase.mpr ⟨by omega, hmemP⟩, by omega⟩
        calc (yDegrees Q₁).card
            ≤ (((yDegrees P).erase j₀).image (· - j₀)).card := Finset.card_le_card hsub
          _ ≤ ((yDegrees P).erase j₀).card := Finset.card_image_le
          _ < (yDegrees P).card := Finset.card_erase_lt_of_mem (Finset.min'_mem (yDegrees P) hS_ne)
      have hQ₁_res := ih (yDegrees Q₁).card (lt_of_lt_of_le hQ₁_card hk) Q₁ hQ₁_ne (le_refl _)
      exact hstep_down (d₀ + 1) (fun l hl => hD_ne_le l (Nat.lt_succ_iff.mp hl)) hQ₁_res

/-- **1D Existential Closedness** for arbitrary (including non-archimedean) `M ↪ N ⊨ mwAxioms`. -/
theorem polySysEC_dim1 (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {r : ℕ} (P : letI := mwField hM; Fin r → MvPolynomial (Fin (1 + 1)) M) :
    letI := mwField hM; letI := mwField hN
    (∃ b : Fin 1 → N, ∀ i : Fin r,
      aeval (expLiftRing (mExp (M := N)) 1 b) (MvPolynomial.map (embRingHom hM hN ι) (P i)) = 0) →
    (∃ c : Fin 1 → M, ∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) 1 c) (P i) = 0) := by
  letI := mwField hM; letI := mwField hN
  intro hsol
  by_cases hall0 : ∀ i : Fin r, P i = 0
  · exact ⟨fun _ => 0, fun i => by rw [hall0 i, map_zero]⟩
  · push Not at hall0
    obtain ⟨i₀, hi₀⟩ := hall0
    obtain ⟨b, hb⟩ := hsol
    obtain ⟨Z, hZ⟩ := expPoly1D_zeros_in_M hM hN ι (P i₀) hi₀
    have hbi₀ : ev1 hN (MvPolynomial.map (embRingHom hM hN ι) (P i₀)) (b 0) = 0 := by
      have hbf : (fun _ : Fin 1 => b 0) = b := funext fun j => by fin_cases j; rfl
      simpa only [ev1, hbf] using hb i₀
    obtain ⟨c, _, hc⟩ := hZ (b 0) hbi₀
    refine ⟨fun _ => c, fun i => ?_⟩
    have hbi := hb i
    have hbf : b = fun _ : Fin 1 => ι c := funext fun j => by fin_cases j; exact hc.symm
    rw [hbf] at hbi
    have hcomp : embRingHom hM hN ι (aeval (expLiftRing (mExp (M := M)) 1 (fun _ => c)) (P i)) =
        aeval (expLiftRing (mExp (M := N)) 1 (fun _ => ι c)) (MvPolynomial.map (embRingHom hM hN ι) (P i)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
      congr 1; funext k; simp only [Function.comp_apply, expLiftRing]
      split_ifs <;> [rfl; exact emb_exp ι c]
    exact ι.injective ((hcomp.trans hbi).trans (emb_zero hM hN ι).symm)

/-- **Transcendence of `(x, mExp x)` over `M`** for any `x ∈ N \ Set.range ι`. -/
theorem algIndep_pair_of_not_mem_range (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {x : N} (hx : x ∉ Set.range ι) :
    letI := mwField hM; letI := mwField hN
    AlgebraicIndependent (embRingHom hM hN ι).fieldRange ![x, mExp x] := by
  letI := mwField hM; letI := mwField hN
  rw [algebraicIndependent_iff]
  intro P hP
  -- Lift `P : MvPolynomial (Fin 2) C` to `PM : MvPolynomial (Fin 2) M`
  let emb := embRingHom hM hN ι
  let C : Subfield N := emb.fieldRange
  have hpre : ∀ a : C, ∃ m : M, emb m = a.1 := fun a => a.2
  choose toM htoM using hpre
  let toMRing : C →+* M :=
    { toFun := toM
      map_one' := ι.injective ((htoM 1).trans (map_one emb).symm)
      map_mul' := fun a b => ι.injective (by
        change emb (toM (a * b)) = emb (toM a * toM b)
        rw [htoM, map_mul, htoM, htoM]; rfl)
      map_zero' := ι.injective ((htoM 0).trans (map_zero emb).symm)
      map_add' := fun a b => ι.injective (by
        change emb (toM (a + b)) = emb (toM a + toM b)
        rw [htoM, map_add, htoM, htoM]; rfl) }
  let PM : MvPolynomial (Fin (1 + 1)) M := MvPolynomial.map toMRing P
  by_contra hPne
  have hPM_ne : PM ≠ 0 := by
    intro h0; apply hPne
    have hcomp : MvPolynomial.map (RingHom.comp emb toMRing) P = 0 := by
      rw [← MvPolynomial.map_map]
      change MvPolynomial.map emb PM = 0
      rw [h0, map_zero]
    have hcoeff : ∀ α, P.coeff α = 0 := fun α => by
      have hc := congr_arg (fun q => q.coeff α) hcomp
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc
      exact Subtype.ext ((htoM (P.coeff α)).symm.trans hc)
    ext α
    rw [hcoeff α]; rfl
  have hPM_ev : ev1 hN (MvPolynomial.map emb PM) x = 0 := by
    rw [ev1, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    dsimp only [PM]
    rw [MvPolynomial.eval₂_map]
    rw [MvPolynomial.aeval_def] at hP
    rw [← hP]
    congr 1
    · ext a; exact htoM a
    · funext k; fin_cases k <;> simp [expLiftRing]
  obtain ⟨Z, hZ⟩ := expPoly1D_zeros_in_M hM hN ι PM hPM_ne
  obtain ⟨r, _, hr⟩ := hZ x hPM_ev
  exact hx ⟨r, hr⟩

end Dim1Zeros

end FODecide.RealExp
