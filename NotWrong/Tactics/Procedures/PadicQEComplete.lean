module

public import NotWrong.Tactics.Procedures.PadicQEProof

/-!
# Completeness of Cohen–Denef–Macintyre QE for `ℚ_[p]`

This file proves:
1. `cohen_ball_classify` and `cohen_rem_const`: Cohen dichotomy classification on `B(u0, p^{-R0})`.
2. `offCenterCond_complete`: completeness of `offCenterCond` at a closest center `c`.
3. `elimExK_iff`: full soundness and completeness of `elimExK` by induction on `d`.
4. `elimAll_iff` and `decidePas_iff`: full correctness of the computable decision procedure
   `decidePas` for all closed `PasForm` sentences over `ℚ_[p]`.
-/

@[expose] public section

namespace FODecide.Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Section 1: Combinatorial, Polynomial & Valuation Helpers -/

theorem evalPPoly_ppolyShift {R : Type*} [CommRing R] (f : PPoly) (c : R) (ρ : ℕ → R) :
    evalPPoly (ppolyShift f) (PasForm.consEnv c ρ) = evalPPoly f ρ := by
  have hfun : PasForm.consEnv c ρ = (fun i => match i with | 0 => c | j + 1 => ρ j) := by
    funext i; cases i <;> rfl
  rw [hfun]; exact evalPPoly_shift f c ρ

theorem padic_norm_add_eq_left {a b : ℚ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  have hne : ‖a‖ ≠ ‖b‖ := ne_of_gt h
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_left (le_of_lt h)]

theorem trimPrefixes_length_le (u h' : PUPoly) (hh' : h' ∈ trimPrefixes u) :
    h'.length ≤ u.length :=
  (trimPrefixesAux_len_le u.length u h' hh').2

theorem uPrem_rem_length_lt (f g : PUPoly) (hg : 1 ≤ g.length) :
    (uPrem f g).2.length < g.length := by
  have hne : g ≠ [] := by intro h0; simp [h0] at hg
  exact (uPrem_spec (R := ℤ) f g hne 0 (fun _ => 0)).1

theorem PasForm.length_toUPoly_le_maxPolyLen {φ : PasForm} {f : PPoly} (hf : f ∈ φ.polys) :
    (toUPoly f).length ≤ φ.maxPolyLen :=
  maxPolyLenList_mem hf

theorem toUPoly_ppolyShift_length_le (c : PPoly) : (toUPoly (ppolyShift c)).length ≤ 1 := by
  induction c with
  | nil => simp [ppolyShift, toUPoly]
  | cons m tl ih =>
    simp only [ppolyShift, List.map_cons, toUPoly, uAdd_length]
    change max (monToUPoly (m.1, 0 :: m.2)).length (toUPoly (ppolyShift tl)).length ≤ 1
    have hm : (monToUPoly (m.1, 0 :: m.2)).length = 1 := by simp [monToUPoly, uShift]
    omega

theorem exists_modes_product {α β : Type} (Fs : List α) (F : α → List β)
    (P : α → β → Prop) (h : ∀ a ∈ Fs, ∃ b ∈ F a, P a b) :
    ∃ pairs ∈ listProduct (Fs.map fun a => (F a).map fun b => (a, b)),
      pairs.map Prod.fst = Fs ∧ ∀ a b, (a, b) ∈ pairs → P a b := by
  induction Fs with
  | nil =>
    exact ⟨[], by simp [listProduct], rfl, fun _ _ h0 => by simp at h0⟩
  | cons a tl ih =>
    obtain ⟨b, hb_mem, hb_P⟩ := h a List.mem_cons_self
    obtain ⟨rest, hrest_mem, hrest_fst, hrest_P⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    refine ⟨(a, b) :: rest, ?_, by simp [hrest_fst], ?_⟩
    · simp only [List.map_cons, mem_listProduct] at hrest_mem ⊢
      exact List.Forall₂.cons (List.mem_map.2 ⟨b, hb_mem, rfl⟩) hrest_mem
    · intro x y hmem
      rcases List.mem_cons.1 hmem with heq | htl
      · cases heq; exact hb_P
      · exact hrest_P x y htl

theorem exists_listProduct_of_forall {α β : Type} (ls : List α) (F : α → List β)
    (P : α → β → Prop) (h : ∀ a ∈ ls, ∃ b ∈ F a, P a b) :
    ∃ bs ∈ listProduct (ls.map F),
      bs.length = ls.length ∧ ∀ a b, (a, b) ∈ ls.zip bs → P a b := by
  induction ls with
  | nil => exact ⟨[], by simp [listProduct], rfl, fun _ _ h0 => by simp at h0⟩
  | cons a tl ih =>
    obtain ⟨b, hb_mem, hb_P⟩ := h a List.mem_cons_self
    obtain ⟨rest, hrest_mem, hrest_len, hrest_P⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    refine ⟨b :: rest, ?_, by simp [hrest_len], ?_⟩
    · simp only [List.map_cons, mem_listProduct] at hrest_mem ⊢
      exact List.Forall₂.cons hb_mem hrest_mem
    · intro x y hmem
      simp only [List.zip_cons_cons, List.mem_cons] at hmem
      rcases hmem with heq | htl
      · cases heq; exact hb_P
      · exact hrest_P x y htl

/-- Convert a `PUPoly` (with parameter environment `ρ`) to a univariate `Polynomial ℚ_[p]`. -/
noncomputable def uPolyOf (u : PUPoly) (ρ : ℕ → ℚ_[p]) : Polynomial ℚ_[p] :=
  ∑ k ∈ Finset.range u.length, Polynomial.C (evalPPoly (u.getD k []) ρ) * Polynomial.X ^ k

theorem uPolyOf_eval (u : PUPoly) (x : ℚ_[p]) (ρ : ℕ → ℚ_[p]) :
    (uPolyOf u ρ).eval x = uEval u x ρ := by
  unfold uPolyOf
  change (Polynomial.evalRingHom x) (∑ k ∈ Finset.range u.length,
    Polynomial.C (evalPPoly (u.getD k []) ρ) * Polynomial.X ^ k) = uEval u x ρ
  rw [map_sum]
  have haux : ∀ (v : PUPoly),
      ∑ k ∈ Finset.range v.length,
        (Polynomial.evalRingHom x) (Polynomial.C (evalPPoly (v.getD k []) ρ) * Polynomial.X ^ k) =
      uEval v x ρ := by
    intro v; induction v with
    | nil => simp [uEval]
    | cons a tl ih =>
      simp only [List.length_cons, Finset.sum_range_succ', uEval, List.getD_cons_zero,
        List.getD_cons_succ, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_zero, mul_one] at ih ⊢
      rw [add_comm]
      congr 1
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']; ring
  exact haux u

theorem uPolyOf_ne_zero_of_lc (u : PUPoly) (ρ : ℕ → ℚ_[p])
    (hlc : evalPPoly (uLeadCoeff u) ρ ≠ 0) : uPolyOf u ρ ≠ 0 := by
  intro h0
  have hlen : 0 < u.length := by
    cases u with
    | nil => simp [uLeadCoeff, ppolyZero, evalPPoly] at hlc
    | cons _ _ => simp
  have hcoeff : (uPolyOf u ρ).coeff (u.length - 1) = evalPPoly (uLeadCoeff u) ρ := by
    unfold uPolyOf
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single (u.length - 1)]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp only [↓reduceIte]
      have hget : u.getD (u.length - 1) [] = uLeadCoeff u := by
        cases u with
        | nil => simp at hlen
        | cons a tl =>
          have haux : ∀ (x : PPoly) (l : PUPoly),
              (x :: l).getD l.length [] = uLeadCoeff (x :: l) := by
            intro x l; induction l generalizing x with
            | nil => rfl
            | cons b l2 ihl => exact ihl b
          simpa only [List.length_cons, Nat.add_sub_cancel] using haux a tl
      rw [hget]
    · intro k _ hne
      rw [Polynomial.coeff_C_mul_X_pow]; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_range.2 (by omega)) hmem
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact hlc hcoeff.symm

theorem toZModPow_val_mem_unitsMod (R : ℕ) (hR : 1 ≤ R) (u : ℤ_[p]) (hu : ‖(u : ℚ_[p])‖ = 1) :
    (PadicInt.toZModPow R u).val ∈ unitsMod p R := by
  have hR0 : R ≠ 0 := by omega
  simp only [unitsMod, hR0, beq_iff_eq, ↓reduceIte, List.mem_filter, List.mem_range,
    bne_iff_ne, ne_eq]
  refine ⟨ZMod.val_lt _, ?_⟩
  intro hmod
  have hdvd : p ∣ (PadicInt.toZModPow R u).val := Nat.dvd_of_mod_eq_zero hmod
  have h1 : ((PadicInt.toZModPow R u).val : ZMod (p ^ 1)) = 0 := by
    rw [pow_one, ZMod.natCast_eq_zero_iff]; exact hdvd
  have hcast : PadicInt.toZModPow 1 u = 0 := by
    have hc := PadicInt.cast_toZModPow 1 R hR u
    rw [← hc]
    have hval : ((PadicInt.toZModPow R u).val : ZMod (p ^ R)) = PadicInt.toZModPow R u :=
      ZMod.natCast_zmod_val _
    rw [← hval, ZMod.cast_natCast (pow_dvd_pow p hR)]
    exact h1
  have hnorm := (padic_toZModPow_eq_zero_iff (p := p) 1 u).1 hcast
  rcases hnorm with hu0 | hval1
  · rw [hu0, norm_zero] at hu; norm_num at hu
  · have hu_ne : (u : ℚ_[p]) ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
    rw [Padic.norm_eq_zpow_neg_valuation hu_ne] at hu
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hlt : (p : ℝ) ^ (-((u : ℚ_[p])).valuation) < (p : ℝ) ^ (0 : ℤ) := by
      rw [zpow_lt_zpow_iff_right₀ hp1]; omega
    simp only [zpow_zero] at hlt
    linarith

theorem padic_poly_eval_sub_norm_le (g : Polynomial ℤ_[p]) (u1 u0 : ℤ_[p]) :
    ‖((g.eval u1 : ℤ_[p]) : ℚ_[p]) - ((g.eval u0 : ℤ_[p]) : ℚ_[p])‖ ≤
      ‖((u1 : ℚ_[p]) - (u0 : ℚ_[p]))‖ := by
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub u1 u0 g
  have hq' : ((g.eval u1 : ℤ_[p]) : ℚ_[p]) - ((g.eval u0 : ℤ_[p]) : ℚ_[p]) =
      ((u1 : ℚ_[p]) - (u0 : ℚ_[p])) * (q : ℚ_[p]) := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hq
    simpa using this
  rw [hq', norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) q.2

theorem valMod_lt_of_toZModPow_val_lt {R : ℕ} (a : ℤ_[p]) (n : ℕ)
    (hmod : PadicInt.toZModPow R a = (n : ZMod (p ^ R)))
    (ha_ne : (a : ℚ_[p]) ≠ 0) (hlt : (a : ℚ_[p]).valuation < (R : ℤ)) :
    (valMod p R n : ℤ) = (a : ℚ_[p]).valuation := by
  have hspec := padic_val_ac_of_toZModPow (p := p) R 1 n (le_refl 1) a hmod
  have hne0 : n % p ^ R ≠ 0 := by
    intro h0
    rcases hspec.1 h0 with ha0 | hge
    · exact ha_ne ha0
    · omega
  exact (hspec.2 hne0).2.1.symm

theorem padic_ball_shift_close {c x : ℚ_[p]} (hxc : x ≠ c) {R0 : ℕ} (hR0 : 1 ≤ R0)
    (u1 : ℤ_[p]) (hdist : ‖u1 - padicUnit (x - c)‖ ≤ (p : ℝ) ^ (-(R0 : ℤ))) :
    let γ := (x - c).valuation
    let x1 := c + (p : ℚ_[p]) ^ γ * (u1 : ℚ_[p])
    x1 ≠ c ∧ (x1 - c).valuation = γ ∧ ‖x1 - c‖ = ‖x - c‖ ∧
      (∀ α : ℚ_[p], ‖x - c‖ ≤ ‖x - α‖ → ‖x1 - c‖ ≤ ‖x1 - α‖) := by
  intro γ x1
  set u := padicUnit (x - c)
  have hu_norm : ‖(u : ℚ_[p])‖ = 1 := padicUnit_norm (sub_ne_zero.2 hxc)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlt1 : ‖(u1 : ℚ_[p]) - (u : ℚ_[p])‖ < 1 := by
    have h1 : ‖(u1 : ℚ_[p]) - (u : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := hdist
    refine lt_of_le_of_lt h1 ?_
    simpa using (zpow_lt_zpow_right₀ hp1 (show (-(R0 : ℤ)) < 0 by omega))
  have hu1_norm : ‖(u1 : ℚ_[p])‖ = 1 := by
    have hsplit : (u1 : ℚ_[p]) = (u : ℚ_[p]) + ((u1 : ℚ_[p]) - (u : ℚ_[p])) := by ring
    rw [hsplit, padic_norm_add_eq_left (by rw [hu_norm]; exact hlt1), hu_norm]
  have hu1_ne : (u1 : ℚ_[p]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu1_norm; norm_num at hu1_norm
  have hx1_sub : x1 - c = (p : ℚ_[p]) ^ γ * (u1 : ℚ_[p]) := by simp [x1]
  have hx1_ne : x1 ≠ c := by
    intro h0; rw [sub_eq_zero.2 h0] at hx1_sub
    exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hu1_ne hx1_sub.symm
  have hu1_val : ((u1 : ℚ_[p])).valuation = 0 := by
    have h1 := Padic.norm_eq_zpow_neg_valuation hu1_ne
    rw [hu1_norm] at h1
    have h2 : (p : ℝ) ^ (0 : ℤ) = (p : ℝ) ^ (-((u1 : ℚ_[p])).valuation) := by simpa using h1
    have h3 : (0 : ℤ) = -((u1 : ℚ_[p])).valuation :=
      (zpow_right_injective₀ (by positivity) (ne_of_gt hp1)) h2
    omega
  have hx1_val : (x1 - c).valuation = γ := by
    rw [hx1_sub, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hu1_ne,
      padic_valuation_p_zpow, hu1_val, add_zero]
  have hx1_norm : ‖x1 - c‖ = ‖x - c‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.2 hx1_ne),
      Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.2 hxc), hx1_val]
  refine ⟨hx1_ne, hx1_val, hx1_norm, ?_⟩
  intro α hα
  have hx1x_lt : ‖x1 - x‖ < ‖x - c‖ := by
    have hdiff : x1 - x = (p : ℚ_[p]) ^ γ * ((u1 : ℚ_[p]) - (u : ℚ_[p])) := by
      have hxc_eq := eq_p_zpow_mul_padicUnit (sub_ne_zero.2 hxc)
      calc x1 - x = (x1 - c) - (x - c) := by ring
        _ = (p : ℚ_[p]) ^ γ * (u1 : ℚ_[p]) - (p : ℚ_[p]) ^ γ * (u : ℚ_[p]) := by
            rw [hx1_sub]; conv_lhs => rw [hxc_eq]
        _ = (p : ℚ_[p]) ^ γ * ((u1 : ℚ_[p]) - (u : ℚ_[p])) := by ring
    rw [hdiff, norm_mul]
    have hpγ : ‖(p : ℚ_[p]) ^ γ‖ = ‖x - c‖ := by
      rw [Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.2 hxc), norm_zpow, Padic.norm_p,
        inv_zpow, ← zpow_neg]
    rw [hpγ]
    have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    nlinarith
  have hsplit : x1 - α = (x - α) + (x1 - x) := by ring
  rw [hx1_norm, hsplit, padic_norm_add_eq_left (lt_of_lt_of_le hx1x_lt hα)]
  exact hα

/-! ### Section 2: Cohen Dichotomy Classification on `B(u0, p^{-R0})` -/

/-- Under the closest-center hypothesis for `f` (length ≤ `d + 2`), every nonzero rescaled
    polynomial `g` at `u0 = (toZModPow R0 u).val` satisfies either `hasHenselRootInBall`
    or `isConstInBall`. -/
theorem cohen_ball_classify {d m : ℕ} (hm : 1 ≤ m) (f : PUPoly) (hdeg : f.length ≤ d + 2)
    (c x : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (hxc : x ≠ c)
    (hclose : ∀ k, 1 ≤ k → k ≤ d + 1 →
      (∃ y : ℚ_[p], uEval (uIterDeriv k f) y ρ ≠ 0) →
      ∀ α : ℚ_[p], uEval (uIterDeriv k f) α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖)
    {M : ℤ}
    (hge : ∀ k < f.length, uEval (uHasseDeriv k f) c ρ = 0 ∨
      M ≤ (uEval (uHasseDeriv k f) c ρ).valuation + k * (x - c).valuation)
    (hmin : ∃ k0 < f.length, uEval (uHasseDeriv k0 f) c ρ ≠ 0 ∧
      (uEval (uHasseDeriv k0 f) c ρ).valuation + k0 * (x - c).valuation = M)
    (cs : List ℕ)
    (hcoeff : ∀ k, PadicInt.toZModPow (3 * D_bound p (d + 1) + 3 * m)
      ((rescaledPoly f c ρ (x - c).valuation M hge).coeff k) = (cs.getD k 0 : ZMod _)) :
    let C := D_bound p (d + 1)
    let R0 := C + m
    let R := 3 * C + 3 * m
    let u0 := (PadicInt.toZModPow R0 (padicUnit (x - c))).val
    hasHenselRootInBall p C m R0 R cs u0 = true ∨
      isConstInBall p C m R0 R cs u0 = true := by
  intro C R0 R u0
  by_cases hconst : isConstInBall p C m R0 R cs u0 = true
  · exact Or.inr hconst
  · left
    have hnot : ¬ (∀ u1 ∈ List.range (p ^ (2 * C + m)),
        (u1 % p ^ R0 != u0 % p ^ R0 ||
          decide (valMod p R (modPolyEval (p ^ R) cs u1) < 2 * C + m)) = true) := by
      intro hall; exact hconst (List.all_eq_true.2 hall)
    push_neg at hnot
    obtain ⟨u1, hu1_mem, hu1_bad⟩ := hnot
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not, not_lt] at hu1_bad
    obtain ⟨hu1_mod, hu1_val⟩ := hu1_bad
    set u := padicUnit (x - c)
    set g := rescaledPoly f c ρ (x - c).valuation M hge
    have hR0_pos : 1 ≤ R0 := by omega
    have hu1_dist_u0 : ‖(u1 : ℤ_[p]) - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
      apply norm_sub_le_of_toZModPow_eq
      rw [map_natCast, map_natCast]
      have h1 : ((u1 % p ^ R0 : ℕ) : ZMod (p ^ R0)) = (u1 : ZMod (p ^ R0)) := by rw [ZMod.natCast_mod]
      have h2 : ((u0 % p ^ R0 : ℕ) : ZMod (p ^ R0)) = (u0 : ZMod (p ^ R0)) := by rw [ZMod.natCast_mod]
      rw [← h1, ← h2, hu1_mod]
    have hu0_dist_u : ‖(u0 : ℤ_[p]) - u‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
      apply norm_sub_le_of_toZModPow_eq
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hu1_dist_u : ‖(u1 : ℤ_[p]) - u‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
      have hsplit : (u1 : ℤ_[p]) - u = ((u1 : ℤ_[p]) - (u0 : ℤ_[p])) + ((u0 : ℤ_[p]) - u) := by ring
      rw [hsplit]
      exact le_trans (PadicInt.nonarchimedean _ _) (max_le hu1_dist_u0 hu0_dist_u)
    obtain ⟨hx1_ne, hx1_val, _, hclose1⟩ := padic_ball_shift_close hxc hR0_pos (u1 : ℤ_[p]) hu1_dist_u
    set x1 := c + (p : ℚ_[p]) ^ (x - c).valuation * ((u1 : ℤ_[p]) : ℚ_[p])
    have hge1 : ∀ k < f.length, uEval (uHasseDeriv k f) c ρ = 0 ∨
        M ≤ (uEval (uHasseDeriv k f) c ρ).valuation + k * (x1 - c).valuation := by
      rw [hx1_val]; exact hge
    have hmin1 : ∃ k0 < f.length, uEval (uHasseDeriv k0 f) c ρ ≠ 0 ∧
        (uEval (uHasseDeriv k0 f) c ρ).valuation + k0 * (x1 - c).valuation = M := by
      rw [hx1_val]; exact hmin
    have hclose_x1 : ∀ k, 1 ≤ k → k ≤ d + 1 →
        (∃ y : ℚ_[p], uEval (uIterDeriv k f) y ρ ≠ 0) →
        ∀ α : ℚ_[p], uEval (uIterDeriv k f) α ρ = 0 → ‖x1 - c‖ ≤ ‖x1 - α‖ := by
      intro k hk1 hkd hne α hα; exact hclose1 α (hclose k hk1 hkd hne α hα)
    have hgx1_eq : rescaledPoly f c ρ (x1 - c).valuation M hge1 = g := by
      ext k; simp only [g, rescaledPoly_coeff]; congr 1; simp only [hx1_val]
    have hdich := cohen_dichotomy (p := p) (d + 1) f hdeg ρ c x1 (sub_ne_zero.2 hx1_ne)
      (u1 : ℤ_[p]) (by rw [hx1_val]; simp [x1]) M hge1 hmin1 hclose_x1 m hm
    rw [hgx1_eq] at hdich
    have hB_eq : B_bound p (d + 1) m = 2 * C + m := rfl
    have hgd_le : ((g.derivative.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
        ((g.derivative.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation ≤ (C : ℤ) := by
      rcases hdich with ⟨hgu1_ne, hgu1_lt⟩ | hgd
      · exfalso
        have hmod := toZModPow_poly_eval (p := p) R g cs u1 hcoeff
        have hveq := valMod_lt_of_toZModPow_val_lt (g.eval (u1 : ℤ_[p])) (modPolyEval (p ^ R) cs u1)
          hmod hgu1_ne (by rw [hB_eq] at hgu1_lt; omega)
        rw [hB_eq] at hgu1_lt; omega
      · exact hgd
    -- Transfer `v(g'(u1)) ≤ C` to `v(g'(u0)) = v(g'(u1)) ≤ C`:
    have hdiff_gd : ‖((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) -
        ((g.derivative.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ <
        ‖((g.derivative.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ := by
      have h1 := padic_poly_eval_sub_norm_le g.derivative (u0 : ℤ_[p]) (u1 : ℤ_[p])
      have h2 : ‖((u0 : ℤ_[p]) : ℚ_[p]) - ((u1 : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
        rw [norm_sub_rev]; exact hu1_dist_u0
      refine lt_of_le_of_lt (le_trans h1 h2) ?_
      rw [Padic.norm_eq_zpow_neg_valuation hgd_le.1]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      rw [zpow_lt_zpow_iff_right₀ hp1]; omega
    have hgd0_ne : ((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      intro h0
      rw [h0, zero_sub, norm_neg] at hdiff_gd
      exact lt_irrefl _ hdiff_gd
    have hgd0_val : ((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation =
        ((g.derivative.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation := by
      have hsplit : ((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
          ((g.derivative.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) +
          (((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) -
            ((g.derivative.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) := by ring
      have hnorm : ‖((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ =
          ‖((g.derivative.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ := by
        conv_lhs => rw [hsplit]
        exact padic_norm_add_eq_left hdiff_gd
      rw [Padic.norm_eq_zpow_neg_valuation hgd0_ne,
        Padic.norm_eq_zpow_neg_valuation hgd_le.1] at hnorm
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      have heq := zpow_right_injective₀ (by positivity) (ne_of_gt hp1) hnorm
      omega
    have hmod_d := toZModPow_poly_deriv_eval (p := p) R g cs u0 hcoeff
    have hvd_eq := valMod_lt_of_toZModPow_val_lt (g.derivative.eval (u0 : ℤ_[p]))
      (modPolyDeriv (p ^ R) cs u0) hmod_d hgd0_ne (by omega)
    unfold hasHenselRootInBall
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    exact ⟨by omega, u1, hu1_mem, hu1_mod, hu1_val⟩

/-- For any remainder `rU` of length `≤ d + 1` whose roots and iterated derivative roots
    satisfy the closest-center hypothesis `hclose`, its nonzero rescaling at `u0` satisfies
    `valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0`. -/
theorem cohen_rem_const {d m : ℕ} (hm : 1 ≤ m) (rU : PUPoly) (hdeg : rU.length ≤ d + 1)
    (c x : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (hxc : x ≠ c)
    (hclose : ∀ k, k ≤ d →
      (∃ y : ℚ_[p], uEval (uIterDeriv k rU) y ρ ≠ 0) →
      ∀ α : ℚ_[p], uEval (uIterDeriv k rU) α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖)
    {Mr : ℤ}
    (hge : ∀ k < rU.length, uEval (uHasseDeriv k rU) c ρ = 0 ∨
      Mr ≤ (uEval (uHasseDeriv k rU) c ρ).valuation + k * (x - c).valuation)
    (hmin : ∃ k0 < rU.length, uEval (uHasseDeriv k0 rU) c ρ ≠ 0 ∧
      (uEval (uHasseDeriv k0 rU) c ρ).valuation + k0 * (x - c).valuation = Mr)
    (csr : List ℕ)
    (hcoeff : ∀ k, PadicInt.toZModPow (D_bound p (d + 1) + m)
      ((rescaledPoly rU c ρ (x - c).valuation Mr hge).coeff k) = (csr.getD k 0 : ZMod _)) :
    let C := D_bound p (d + 1)
    let R0 := C + m
    let u0 := (PadicInt.toZModPow R0 (padicUnit (x - c))).val
    valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0 := by
  intro C R0 u0
  set u := padicUnit (x - c)
  set gr := rescaledPoly rU c ρ (x - c).valuation Mr hge
  have hclose' : ∀ k, 1 ≤ k → k ≤ d →
      (∃ y : ℚ_[p], uEval (uIterDeriv k rU) y ρ ≠ 0) →
      ∀ α : ℚ_[p], uEval (uIterDeriv k rU) α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖ :=
    fun k _ hkd => hclose k hkd
  have hdich := cohen_dichotomy (p := p) d rU hdeg ρ c x (sub_ne_zero.2 hxc)
    u (eq_p_zpow_mul_padicUnit (sub_ne_zero.2 hxc)).symm Mr hge hmin hclose' 1 (le_refl 1)
  have hB_le_C : B_bound p d 1 - 1 ≤ C := by
    have hD := D_bound_succ p d
    change B_bound p d 1 - 1 ≤ D_bound p (d + 1)
    omega
  have hB_pos : 1 ≤ B_bound p d 1 := B_bound_pos p d 1 (le_refl 1)
  have hgru_le : ((gr.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
      ((gr.eval u : ℤ_[p]) : ℚ_[p]).valuation ≤ (C : ℤ) := by
    rcases hdich with ⟨hne, hlt⟩ | ⟨hdne, hdle⟩
    · exact ⟨hne, by change ((gr.eval u : ℤ_[p]) : ℚ_[p]).valuation < (B_bound p d 1 : ℤ) at hlt; omega⟩
    · -- If `v(gr(u)) ≥ B_bound p d 1`, Hensel's lemma gives a root `β_u` with `‖β_u - u‖ < 1`,
      -- so `β = c + p^γ * β_u` is a root of `rU` strictly closer to `x` than `c`, contradicting `hclose 0`!
      by_cases hlt : ((gr.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
          ((gr.eval u : ℤ_[p]) : ℚ_[p]).valuation < (B_bound p d 1 : ℤ)
      · exact ⟨hlt.1, by omega⟩
      · exfalso
        have hgeB : ((gr.eval u : ℤ_[p]) : ℚ_[p]) = 0 ∨
            (2 * D_bound p d + 1 : ℤ) ≤ ((gr.eval u : ℤ_[p]) : ℚ_[p]).valuation := by
          by_cases h0 : ((gr.eval u : ℤ_[p]) : ℚ_[p]) = 0
          · exact Or.inl h0
          · right; by_contra hlt2; exact hlt ⟨h0, by change ((gr.eval u : ℤ_[p]) : ℚ_[p]).valuation < ((2 * D_bound p d + 1 : ℕ) : ℤ); omega⟩
        obtain ⟨βu, hβu_root, hβu_dist, _⟩ := padic_hensel_ball (p := p) gr u (C := D_bound p d) (m := 1)
          (le_refl 1) hdne hdle hgeB
        set β := c + (p : ℚ_[p]) ^ (x - c).valuation * (βu : ℚ_[p])
        have hβ_root : uEval rU β ρ = 0 := by
          have h1 := rescaledPoly_eval rU c ρ (x - c).valuation Mr hge βu
          have h2 : ((gr.eval βu : ℤ_[p]) : ℚ_[p]) = 0 := by rw [hβu_root]; rfl
          rw [h2] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left (zpow_ne_zero _ padic_p_ne_zero)
        -- Also `rU` is not identically zero (since `gr'(u) ≠ 0`, `rU` has a nonzero Hasse deriv):
        have hrU_ne : ∃ y : ℚ_[p], uEval rU y ρ ≠ 0 := by
          by_contra hall0; push_neg at hall0
          -- If `rU` vanishes identically, then `gr` vanishes identically, contradicting `hdne`!
          have hgr0 : gr = 0 := by
            apply Polynomial.funext
            intro z
            simp only [Polynomial.eval_zero]
            apply Subtype.ext
            change ((gr.eval z : ℤ_[p]) : ℚ_[p]) = 0
            have h1 := rescaledPoly_eval rU c ρ (x - c).valuation Mr hge z
            rw [hall0, mul_zero] at h1
            exact h1
          have hdne' : ((gr.derivative.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 := hdne
          rw [hgr0, Polynomial.derivative_zero, Polynomial.eval_zero] at hdne'
          exact hdne' rfl
        have hle_c := hclose 0 (Nat.zero_le d) hrU_ne β hβ_root
        -- But `‖x - β‖ = ‖p^γ * (u - βu)‖ ≤ ‖x - c‖ * p^{-(D_bound p d + 1)} < ‖x - c‖`!
        have hlt_c : ‖x - β‖ < ‖x - c‖ := by
          have hdiff : x - β = (p : ℚ_[p]) ^ (x - c).valuation * ((u : ℚ_[p]) - (βu : ℚ_[p])) := by
            have hxc_eq := eq_p_zpow_mul_padicUnit (sub_ne_zero.2 hxc)
            calc x - β = (x - c) - (p : ℚ_[p]) ^ (x - c).valuation * (βu : ℚ_[p]) := by simp [β]; ring
              _ = (p : ℚ_[p]) ^ (x - c).valuation * (u : ℚ_[p]) -
                    (p : ℚ_[p]) ^ (x - c).valuation * (βu : ℚ_[p]) := by
                    rw [sub_left_inj]; exact hxc_eq
              _ = (p : ℚ_[p]) ^ (x - c).valuation * ((u : ℚ_[p]) - (βu : ℚ_[p])) := by ring
          rw [hdiff, norm_mul]
          have hpγ : ‖(p : ℚ_[p]) ^ (x - c).valuation‖ = ‖x - c‖ := by
            rw [Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.2 hxc), norm_zpow, Padic.norm_p,
              inv_zpow, ← zpow_neg]
          rw [hpγ]
          have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
          have hlt1 : ‖(u : ℚ_[p]) - (βu : ℚ_[p])‖ < 1 := by
            rw [norm_sub_rev]
            refine lt_of_le_of_lt hβu_dist ?_
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
            simpa using (zpow_lt_zpow_right₀ hp1 (show (-((D_bound p d + 1 : ℕ) : ℤ)) < 0 by omega))
          nlinarith
        linarith
  -- Transfer `v(gr(u)) ≤ C` to `v(gr(u0)) = v(gr(u)) ≤ C`:
  have hu0_dist : ‖(u0 : ℤ_[p]) - u‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
    apply norm_sub_le_of_toZModPow_eq
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdiff : ‖((gr.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) - ((gr.eval u : ℤ_[p]) : ℚ_[p])‖ <
      ‖((gr.eval u : ℤ_[p]) : ℚ_[p])‖ := by
    refine lt_of_le_of_lt (le_trans (padic_poly_eval_sub_norm_le gr (u0 : ℤ_[p]) u) hu0_dist) ?_
    rw [Padic.norm_eq_zpow_neg_valuation hgru_le.1]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    rw [zpow_lt_zpow_iff_right₀ hp1]; omega
  have hgr0_ne : ((gr.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg] at hdiff; exact lt_irrefl _ hdiff
  have hgr0_val : ((gr.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation =
      ((gr.eval u : ℤ_[p]) : ℚ_[p]).valuation := by
    have hsplit : ((gr.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
        ((gr.eval u : ℤ_[p]) : ℚ_[p]) +
        (((gr.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) - ((gr.eval u : ℤ_[p]) : ℚ_[p])) := by ring
    have hnorm : ‖((gr.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ = ‖((gr.eval u : ℤ_[p]) : ℚ_[p])‖ := by
      conv_lhs => rw [hsplit]; exact padic_norm_add_eq_left hdiff
    rw [Padic.norm_eq_zpow_neg_valuation hgr0_ne,
      Padic.norm_eq_zpow_neg_valuation hgru_le.1] at hnorm
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have heq := zpow_right_injective₀ (by positivity) (ne_of_gt hp1) hnorm
    omega
  have hmod_r := toZModPow_poly_eval (p := p) R0 gr csr u0 hcoeff
  have hvr_eq := valMod_lt_of_toZModPow_val_lt (gr.eval (u0 : ℤ_[p]))
    (modPolyEval (p ^ R0) csr u0) hmod_r hgr0_ne (by omega)
  omega

/-! ### Section 3: Completeness of `offCenterCond` -/

theorem uIterDeriv_length_le (n : ℕ) (v : PUPoly) : (uIterDeriv n v).length ≤ v.length - n := by
  induction n generalizing v with
  | zero => simp [uIterDeriv]
  | succ n ihn =>
    calc (uIterDeriv (n + 1) v).length = (uIterDeriv n (uDeriv v)).length := rfl
      _ ≤ (uDeriv v).length - n := ihn (uDeriv v)
      _ ≤ (v.length - 1) - n := Nat.sub_le_sub_right (uDeriv_length_le v) n
      _ = v.length - (n + 1) := by omega

theorem mem_lowPolys_of_deriv {d : ℕ} {Fs : List PPoly} {f : PPoly} (hf : f ∈ Fs)
    (hdeg : (toUPoly f).length ≤ d + 2) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d + 1)
    {h' : PUPoly} (hh' : h' ∈ trimPrefixes (uIterDeriv k (toUPoly f))) (hlen : 2 ≤ h'.length) :
    h' ∈ lowPolys d Fs := by
  have hiter_len : (uIterDeriv k (toUPoly f)).length ≤ (toUPoly f).length - k :=
    uIterDeriv_length_le k (toUPoly f)
  have hh'_le : h'.length ≤ (uIterDeriv k (toUPoly f)).length :=
    trimPrefixes_length_le _ _ hh'
  have hk_le_d : k ≤ d := by omega
  unfold lowPolys
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.mem_flatMap,
    List.mem_append, List.mem_map, List.mem_range]
  refine ⟨⟨uIterDeriv k (toUPoly f), Or.inl ⟨toUPoly f, ⟨f, hf, rfl⟩, k - 1, by omega, ?_⟩, hh'⟩,
    hlen, by omega⟩
  have : k - 1 + 1 = k := by omega
  rw [this]

theorem mem_lowPolys_of_rem {d : ℕ} {Fs : List PPoly} {fi fj : PPoly}
    (hfi : fi ∈ Fs) (hfj : fj ∈ Fs)
    {fj' : PUPoly} (hfj'_mem : fj' ∈ trimPrefixes (toUPoly fj)) (hfj'_len : 2 ≤ fj'.length)
    (hfj'_le : fj'.length ≤ d + 2)
    {k : ℕ} (hkd : k ≤ d)
    {h' : PUPoly} (hh' : h' ∈ trimPrefixes (uIterDeriv k (uPrem (toUPoly fi) fj').2))
    (hlen : 2 ≤ h'.length) :
    h' ∈ lowPolys d Fs := by
  unfold lowPolys
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.mem_flatMap,
    List.mem_append, List.mem_map, List.mem_range]
  have hr_len : (uPrem (toUPoly fi) fj').2.length < fj'.length :=
    uPrem_rem_length_lt (toUPoly fi) fj' (by omega)
  have hiter_len : (uIterDeriv k (uPrem (toUPoly fi) fj').2).length ≤ d + 1 := by
    have := uIterDeriv_length_le k (uPrem (toUPoly fi) fj').2; omega
  have hh'_le : h'.length ≤ (uIterDeriv k (uPrem (toUPoly fi) fj').2).length :=
    trimPrefixes_length_le _ _ hh'
  refine ⟨⟨uIterDeriv k (uPrem (toUPoly fi) fj').2,
    Or.inr ⟨toUPoly fi, ⟨fi, hfi, rfl⟩, toUPoly fj, ⟨fj, hfj, rfl⟩,
      fj', ⟨hfj'_mem, hfj'_len⟩, k, by omega, rfl⟩, hh'⟩,
    hlen, by omega⟩

theorem close_of_lowPolys {d : ℕ} {Fs : List PPoly} {c x : ℚ_[p]} {ρ : ℕ → ℚ_[p]}
    (hclose : ∀ h ∈ lowPolys d Fs, evalPPoly (uLeadCoeff h) ρ ≠ 0 →
      ∀ α : ℚ_[p], uEval h α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖)
    {u : PUPoly} (hmem : ∀ h' ∈ trimPrefixes u, 2 ≤ h'.length → h' ∈ lowPolys d Fs)
    (hne : ∃ y : ℚ_[p], uEval u y ρ ≠ 0) :
    ∀ α : ℚ_[p], uEval u α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖ := by
  intro α hα
  obtain ⟨h', hh'_mem, _, hh'_lc, hh'_eval⟩ := exists_trimPrefix_lc_ne_zero u ρ hne
  have hh'_len : 2 ≤ h'.length := by
    by_contra hlt
    cases h' with
    | nil => simp [uLeadCoeff, ppolyZero, evalPPoly] at hh'_lc
    | cons a tl =>
      cases tl with
      | nil =>
        have h0 := hh'_eval α
        rw [hα] at h0
        simp [uEval, uLeadCoeff] at h0 hh'_lc
        exact hh'_lc h0
      | cons _ _ => simp at hlt
  have hα' : uEval h' α ρ = 0 := by rw [hh'_eval α, hα]
  exact hclose h' (hmem h' hh'_mem hh'_len) hh'_lc α hα'

/-- Completeness of `offCenterCond`: if `φ(x)` holds, `x ≠ c`, and `c` is at least as close to `x`
    as all roots of all nonzero polynomials in `lowPolys (d + 1) φ.polys.dedup`, then
    `(offCenterCond p d φ)` holds at `(c, (x - c).valuation)`. -/
theorem offCenterCond_complete (d : ℕ) (φ : PasForm) (hqf : φ.isQF)
    (hdeg : φ.maxPolyLen ≤ d + 2)
    (c x : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) (hxc : x ≠ c)
    (hφ : φ.eval (PasForm.consEnv x ρ) ν)
    (hclose : ∀ h ∈ lowPolys d φ.polys.dedup, evalPPoly (uLeadCoeff h) ρ ≠ 0 →
      ∀ α : ℚ_[p], uEval h α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖) :
    (offCenterCond p d φ).eval (PasForm.consEnv c ρ) (PasForm.consEnv (x - c).valuation ν) := by
  classical
  unfold offCenterCond
  set Fs := φ.polys.dedup
  set m := φ.maxAcMod
  have hm : 1 ≤ m := PasForm.maxAcMod_pos φ
  set C := D_bound p (d + 1)
  set R0 := C + m
  set R1 := 2 * C + 2 * m
  set R := 3 * C + 3 * m
  set γ := (x - c).valuation
  set u := padicUnit (x - c)
  have hu_norm : ‖(u : ℚ_[p])‖ = 1 := padicUnit_norm (sub_ne_zero.2 hxc)
  have hx_eq : x = c + (p : ℚ_[p]) ^ γ * (u : ℚ_[p]) := by
    have := eq_p_zpow_mul_padicUnit (sub_ne_zero.2 hxc); linear_combination this
  have hmod_eq : ∀ n : ℕ, ((n % p ^ m : ℕ) : ZMod (p ^ m)) = (n : ZMod (p ^ m)) :=
    fun n => ZMod.natCast_mod n (p ^ m)
  -- Step 1: Choose `fModes` via `exists_modeCond`!
  obtain ⟨fModes, hfModes_mem, hfModes_fst, hfModes_ok⟩ :=
    exists_modes_product Fs (fun f => candModesFor p R (toUPoly f))
      (fun f md => (modeCond p R (toUPoly f) md).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν))
      (fun f _ => exists_modeCond (p := p) R (by omega) (toUPoly f) c ρ γ ν)
  have hnodup : (fModes.map Prod.fst).Nodup := by rw [hfModes_fst]; exact List.nodup_dedup _
  have hcov : ∀ f ∈ φ.polys, ∃ md, (f, md) ∈ fModes := by
    intro f hf
    have hmem : f ∈ fModes.map Prod.fst := by rw [hfModes_fst, List.mem_dedup]; exact hf
    rcases List.mem_map.1 hmem with ⟨⟨f', md⟩, hm', rfl⟩
    exact ⟨md, hm'⟩
  have hcs_len : ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fModes →
      k0 < (toUPoly f).length ∧ cs.length = (toUPoly f).length := by
    intro f k0 cs hmem
    have hfor := (mem_listProduct _ _).1 hfModes_mem
    have hpair : ∃ l ∈ Fs.map (fun f => (candModesFor p R (toUPoly f)).map fun md => (f, md)),
        (f, RescaleMode.nonzero k0 cs) ∈ l := by
      have haux : ∀ {α : Type} {xs : List α} {ls : List (List α)},
          List.Forall₂ (· ∈ ·) xs ls → ∀ x ∈ xs, ∃ l ∈ ls, x ∈ l := by
        intro α xs ls hfa; induction hfa with
        | nil => intro _ h0; simp at h0
        | cons hx _ ih =>
          intro y hy; rcases List.mem_cons.1 hy with rfl | htl
          · exact ⟨_, List.mem_cons_self, hx⟩
          · obtain ⟨l, hl, hyl⟩ := ih y htl; exact ⟨l, List.mem_cons_of_mem _ hl, hyl⟩
      exact haux hfor _ hmem
    rcases hpair with ⟨_, hl, hmeml⟩
    rcases List.mem_map.1 hl with ⟨f', _, rfl⟩
    rcases List.mem_map.1 hmeml with ⟨md', hmd', heq⟩
    cases heq
    exact candModesFor_cs_len p R (toUPoly f) (.nonzero k0 cs) hmd'
  -- Step 2: Enter `offCenterCond` at `fModes`:
  rw [eval_simpBigOr]
  refine ⟨_, List.mem_map.2 ⟨fModes, hfModes_mem, rfl⟩, ?_⟩
  rw [eval_simpAnd]
  refine ⟨?_, ?_⟩
  · rw [eval_simpBigAnd]
    rintro _ hmem
    rcases List.mem_map.1 hmem with ⟨⟨f, md⟩, hm', rfl⟩
    exact hfModes_ok f md hm'
  -- Step 3: Classify every nonzero `(f, .nonzero k0 cs) ∈ fModes` at `u0`:
  set u0 := (PadicInt.toZModPow R0 u).val
  have hu0_mem : u0 ∈ unitsMod p R0 := toZModPow_val_mem_unitsMod R0 (by omega) u hu_norm
  have hu0_dist : ‖u - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
    apply norm_sub_le_of_toZModPow_eq
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hclass : ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fModes →
      hasHenselRootInBall p C m R0 R cs u0 = true ∨ isConstInBall p C m R0 R cs u0 = true := by
    intro f k0 cs hmem
    have hf_Fs : f ∈ Fs := by rw [← hfModes_fst]; exact List.mem_map.2 ⟨(f, _), hmem, rfl⟩
    have hf_polys : f ∈ φ.polys := List.mem_dedup.1 hf_Fs
    have hf_deg : (toUPoly f).length ≤ d + 2 :=
      le_trans (PasForm.length_toUPoly_le_maxPolyLen hf_polys) hdeg
    have hms := modeCond_sound R (toUPoly f) (.nonzero k0 cs) c ρ γ ν
      (hfModes_ok f (.nonzero k0 cs) hmem) (hcs_len f k0 cs hmem).2
    obtain ⟨hk0_ne, hge, hcoeff⟩ := hms
    have hmin : ∃ k1 < (toUPoly f).length, uEval (uHasseDeriv k1 (toUPoly f)) c ρ ≠ 0 ∧
        (uEval (uHasseDeriv k1 (toUPoly f)) c ρ).valuation + k1 * γ =
          evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly f) k0) :=
      ⟨k0, (hcs_len f k0 cs hmem).1, hk0_ne, by simp [minValTerm, evalVTerm, evalPPoly_ofUPoly, PasForm.consEnv]⟩
    have hclose_f : ∀ k, 1 ≤ k → k ≤ d + 1 →
        (∃ y : ℚ_[p], uEval (uIterDeriv k (toUPoly f)) y ρ ≠ 0) →
        ∀ α : ℚ_[p], uEval (uIterDeriv k (toUPoly f)) α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖ := by
      intro k hk1 hkd hne
      exact close_of_lowPolys hclose (fun h' hh' hlen => mem_lowPolys_of_deriv hf_Fs hf_deg hk1 hkd hh' hlen) hne
    exact cohen_ball_classify hm (toUPoly f) hf_deg c x ρ hxc hclose_f hge hmin cs hcoeff
  -- Collect Hensel roots for every `(f, .nonzero k0 cs) ∈ fModes` with `hasHenselRootInBall = true`:
  have hhensel_ex : ∀ f k0 cs (hmem : (f, RescaleMode.nonzero k0 cs) ∈ fModes),
      hasHenselRootInBall p C m R0 R cs u0 = true →
      ∃ α : ℤ_[p], ‖α - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) ∧
        evalPPoly f (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (α : ℚ_[p])) ρ) = 0 ∧
        (∀ u' : ℤ_[p], ‖u' - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) →
          u' ≠ α →
          evalPPoly f (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (u' : ℚ_[p])) ρ) ≠ 0 ∧
          (evalPPoly f (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (u' : ℚ_[p])) ρ)).valuation =
            evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly f) k0) +
              (valMod p R (modPolyDeriv (p ^ R) cs u0) : ℤ) + ((u' - α : ℤ_[p]) : ℚ_[p]).valuation) := by
    intro f k0 cs hmem hhi
    obtain ⟨_, hge, hcoeff⟩ := modeCond_sound R (toUPoly f) (.nonzero k0 cs) c ρ γ ν
      (hfModes_ok f (.nonzero k0 cs) hmem) (hcs_len f k0 cs hmem).2
    set Mf := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly f) k0)
    set gf := rescaledPoly (toUPoly f) c ρ γ Mf hge
    obtain ⟨_, _, _, α, hα_root, hα_dist, hα_lin⟩ :=
      hasHenselRootInBall_spec hm (by omega) (by omega) gf cs u0 hcoeff hhi
    refine ⟨α, hα_dist, ?_, ?_⟩
    · have h1 := rescaledPoly_eval (toUPoly f) c ρ γ Mf hge α
      rw [hα_root] at h1
      have h2 : (p : ℚ_[p]) ^ (-Mf) * uEval (toUPoly f) (c + (p : ℚ_[p]) ^ γ * (α : ℚ_[p])) ρ = 0 := h1.symm
      rw [← uEval_toUPoly]
      exact (mul_eq_zero.1 h2).resolve_left (zpow_ne_zero _ padic_p_ne_zero)
    · intro u' hu'_dist hu'_ne
      obtain ⟨hg_ne, hg_val, _⟩ := (hα_lin u' hu'_dist).2 hu'_ne
      have hfeq : evalPPoly f (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (u' : ℚ_[p])) ρ) =
          (p : ℚ_[p]) ^ Mf * ((gf.eval u' : ℤ_[p]) : ℚ_[p]) := by
        have h1 := rescaledPoly_eval (toUPoly f) c ρ γ Mf hge u'
        rw [← uEval_toUPoly, h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel, zpow_zero, one_mul]
      refine ⟨by rw [hfeq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hg_ne, ?_⟩
      rw [hfeq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hg_ne,
        padic_valuation_p_zpow, hg_val]; ring
  -- Step 4: Case split on whether `u` is within `p^{-R1}` of SOME Hensel root!
  rw [eval_simpOr]
  by_cases hnear : ∃ (fj : PPoly) (k0j : ℕ) (csj : List ℕ)
      (hmem : (fj, RescaleMode.nonzero k0j csj) ∈ fModes)
      (hhj : hasHenselRootInBall p C m R0 R csj u0 = true),
      ∃ αj : ℤ_[p], ‖αj - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) ∧
        evalPPoly fj (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (αj : ℚ_[p])) ρ) = 0 ∧
        ‖u - αj‖ ≤ (p : ℝ) ^ (-(R1 : ℤ))
  · -- ========================================================================
    -- CASE 2B: `u` is within `p^{-R1}` of some Hensel root!
    -- ========================================================================
    right
    -- Pick the Hensel-root `(fj, .nonzero k0j csj) ∈ fModes` minimizing `‖u - α_j‖`!
    set Hlist := fModes.filter fun q =>
      match q.2 with
      | .nonzero _ cs => hasHenselRootInBall p C m R0 R cs u0
      | .zero => false
    have hHne : Hlist.toFinset.Nonempty := by
      obtain ⟨fj, k0j, csj, hmem, hhj, _⟩ := hnear
      exact ⟨(fj, .nonzero k0j csj), List.mem_toFinset.2 (List.mem_filter.2 ⟨hmem, hhj⟩)⟩
    -- Define `rootOf q : ℤ_[p]` for `q ∈ Hlist`:
    let rootOf (q : PPoly × RescaleMode) : ℤ_[p] :=
      match q.2 with
      | .zero => 0
      | .nonzero k0 cs =>
        if h : (q.1, RescaleMode.nonzero k0 cs) ∈ fModes ∧
            hasHenselRootInBall p C m R0 R cs u0 = true then
          Classical.choose (hhensel_ex q.1 k0 cs h.1 h.2)
        else 0
    have hrootOf_spec : ∀ f k0 cs (hmem : (f, RescaleMode.nonzero k0 cs) ∈ fModes)
        (hh : hasHenselRootInBall p C m R0 R cs u0 = true),
        let α := rootOf (f, .nonzero k0 cs)
        ‖α - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) ∧
        evalPPoly f (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (α : ℚ_[p])) ρ) = 0 ∧
        (∀ u' : ℤ_[p], ‖u' - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) → u' ≠ α →
          evalPPoly f (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (u' : ℚ_[p])) ρ) ≠ 0 ∧
          (evalPPoly f (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (u' : ℚ_[p])) ρ)).valuation =
            evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly f) k0) +
              (valMod p R (modPolyDeriv (p ^ R) cs u0) : ℤ) + ((u' - α : ℤ_[p]) : ℚ_[p]).valuation) := by
      intro f k0 cs hmem hh
      dsimp only [rootOf]
      rw [dif_pos ⟨hmem, hh⟩]
      exact Classical.choose_spec (hhensel_ex f k0 cs hmem hh)
    -- Pick `qj ∈ Hlist` minimizing `‖u - rootOf qj‖`:
    obtain ⟨qj, hqj_fin, hqj_min⟩ := Hlist.toFinset.exists_min_image (fun q => ‖u - rootOf q‖) hHne
    have hqj_mem : qj ∈ Hlist := List.mem_toFinset.1 hqj_fin
    obtain ⟨hqj_fModes, hqj_hh⟩ := List.mem_filter.1 hqj_mem
    rcases qj with ⟨fj, mdj⟩
    cases mdj with
    | zero => simp at hqj_hh
    | nonzero k0j csj =>
    dsimp only at hqj_hh
    set αj := rootOf (fj, .nonzero k0j csj)
    have hαj_sp := hrootOf_spec fj k0j csj hqj_fModes hqj_hh
    have hαj_dist : ‖αj - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := hαj_sp.1
    have hαj_root : evalPPoly fj (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (αj : ℚ_[p])) ρ) = 0 := hαj_sp.2.1
    -- Show `‖u - αj‖ ≤ p^{-R1}` (using `hnear` and minimality of `qj`!):
    have hu_dist_αj : ‖u - αj‖ ≤ (p : ℝ) ^ (-(R1 : ℤ)) := by
      obtain ⟨f0, k00, cs0, hm0, hh0, α0, hα0_d, hα0_r, hα0_u⟩ := hnear
      have h0_mem : (f0, .nonzero k00 cs0) ∈ Hlist.toFinset :=
        List.mem_toFinset.2 (List.mem_filter.2 ⟨hm0, hh0⟩)
      have hle := hqj_min (f0, .nonzero k00 cs0) h0_mem
      have hα0_eq : α0 = rootOf (f0, .nonzero k00 cs0) := by
        by_contra hne
        have hne_ev := ((hrootOf_spec f0 k00 cs0 hm0 hh0).2.2 α0 hα0_d hne).1
        exact hne_ev hα0_r
      rw [← hα0_eq] at hle
      exact le_trans hle hα0_u
    -- Choose `fj' ∈ (trimPrefixes (toUPoly fj)).filter (fun u => 2 ≤ u.length)` with `lc(fj') ≠ 0`:
    have hfj_ms := modeCond_sound R (toUPoly fj) (.nonzero k0j csj) c ρ γ ν
      (hfModes_ok fj (.nonzero k0j csj) hqj_fModes) (hcs_len fj k0j csj hqj_fModes).2
    obtain ⟨hk0j_ne, hgej, hcoeffj⟩ := hfj_ms
    set Mj := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly fj) k0j)
    set gj := rescaledPoly (toUPoly fj) c ρ γ Mj hgej
    have hfj_ne_ev : ∃ y : ℚ_[p], uEval (toUPoly fj) y ρ ≠ 0 := by
      by_contra hall0; push_neg at hall0
      have hgj0 : gj = 0 := by
        apply Polynomial.funext; intro z; simp only [Polynomial.eval_zero]; apply Subtype.ext
        change ((gj.eval z : ℤ_[p]) : ℚ_[p]) = 0
        have h1 := rescaledPoly_eval (toUPoly fj) c ρ γ Mj hgej z
        rw [hall0, mul_zero] at h1; exact h1
      have hd := (hasHenselRootInBall_spec hm (by omega) (by omega) gj csj u0 hcoeffj hqj_hh).1
      rw [hgj0, Polynomial.derivative_zero, Polynomial.eval_zero] at hd; exact hd rfl
    obtain ⟨fj', hfj'_mem, hfj'_ne, hfj'_lc, hfj'_eval⟩ := exists_trimPrefix_lc_ne_zero (toUPoly fj) ρ hfj_ne_ev
    have hfj'_len : 2 ≤ fj'.length := by
      by_contra hlt
      cases fj' with
      | nil => simp [uLeadCoeff, ppolyZero, evalPPoly] at hfj'_lc
      | cons a tl =>
        cases tl with
        | nil =>
          have h0 := hfj'_eval (c + (p : ℚ_[p]) ^ γ * (αj : ℚ_[p]))
          rw [uEval_toUPoly, hαj_root] at h0
          simp [uEval, uLeadCoeff] at h0 hfj'_lc
          exact hfj'_lc h0
        | cons _ _ => simp at hlt
    have hfj'_filt : fj' ∈ (trimPrefixes (toUPoly fj)).filter (fun u => 2 ≤ u.length) :=
      List.mem_filter.2 ⟨hfj'_mem, decide_eq_true hfj'_len⟩
    have hfj'_le : fj'.length ≤ d + 2 := by
      have hf_Fs : fj ∈ Fs := by rw [← hfModes_fst]; exact List.mem_map.2 ⟨(fj, _), hqj_fModes, rfl⟩
      exact le_trans (trimPrefixes_length_le _ _ hfj'_mem)
        (le_trans (PasForm.length_toUPoly_le_maxPolyLen (List.mem_dedup.1 hf_Fs)) hdeg)
    -- Choose `bLc = (padicAC p m (evalPPoly (uLeadCoeff fj') ρ)).val ∈ unitsMod p m`:
    set bLc := (padicAC p m (evalPPoly (uLeadCoeff fj') ρ)).val
    have hbLc_mem : bLc ∈ unitsMod p m := by
      have hm0 : m ≠ 0 := by omega
      have hnot := padicAC_not_dvd_p (p := p) (m := m) hm hfj'_lc
      simp only [unitsMod, hm0, beq_iff_eq, ↓reduceIte, List.mem_filter, List.mem_range,
        bne_iff_ne, ne_eq]
      exact ⟨ZMod.val_lt _, fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)⟩
    -- Choose `remModes`:
    let remF (q : PPoly × RescaleMode) : List (PPoly × RescaleMode) :=
      if q.1 = fj then [(q.1, RescaleMode.zero)]
      else match q.2 with
      | .zero => [(q.1, RescaleMode.zero)]
      | .nonzero _ _ =>
        let rU := (uPrem (toUPoly q.1) fj').2
        (candModesFor p R0 rU).map fun rmd => (q.1, rmd)
    have hrem_ex : ∀ q ∈ fModes, ∃ rq ∈ remF q,
        rq.1 = q.1 ∧
        (q.1 ≠ fj → ∀ k0i csi, q.2 = .nonzero k0i csi →
          (modeCond p R0 (uPrem (toUPoly q.1) fj').2 rq.2).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) ∧
          (match rq.2 with
            | .zero => True
            | .nonzero _ csr => valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0)) := by
      rintro ⟨fi, mdi⟩ hmem
      dsimp only [remF]
      by_cases heq : fi = fj
      · subst heq; exact ⟨(fi, .zero), by simp, rfl, fun h => absurd rfl h⟩
      · simp only [heq, ↓reduceIte]
        cases mdi with
        | zero => exact ⟨(fi, .zero), by simp, rfl, fun _ _ _ h => by cases h⟩
        | nonzero k0i csi =>
          set rU := (uPrem (toUPoly fi) fj').2
          obtain ⟨rmd, hrmd_mem, hrmd_ok⟩ := exists_modeCond (p := p) R0 (by omega) rU c ρ γ ν
          refine ⟨(fi, rmd), List.mem_map.2 ⟨rmd, hrmd_mem, rfl⟩, rfl, ?_⟩
          intro _ _ _ _
          refine ⟨hrmd_ok, ?_⟩
          cases rmd with
          | zero => trivial
          | nonzero k0r csr =>
            have hr_len_lt : rU.length < fj'.length := uPrem_rem_length_lt (toUPoly fi) fj' (by omega)
            have hr_deg : rU.length ≤ d + 1 := by omega
            have hrc_len := candModesFor_cs_len p R0 rU (.nonzero k0r csr) hrmd_mem
            obtain ⟨hk0r_ne, hger, hcoeffr⟩ := modeCond_sound R0 rU (.nonzero k0r csr) c ρ γ ν
              hrmd_ok hrc_len.2
            have hminr : ∃ k1 < rU.length, uEval (uHasseDeriv k1 rU) c ρ ≠ 0 ∧
                (uEval (uHasseDeriv k1 rU) c ρ).valuation + k1 * γ =
                  evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm rU k0r) :=
              ⟨k0r, hrc_len.1, hk0r_ne, by simp [minValTerm, evalVTerm, evalPPoly_ofUPoly, PasForm.consEnv]⟩
            have hfi_Fs : fi ∈ Fs := by rw [← hfModes_fst]; exact List.mem_map.2 ⟨(fi, _), hmem, rfl⟩
            have hfj_Fs : fj ∈ Fs := by rw [← hfModes_fst]; exact List.mem_map.2 ⟨(fj, _), hqj_fModes, rfl⟩
            have hclose_r : ∀ k, k ≤ d →
                (∃ y : ℚ_[p], uEval (uIterDeriv k rU) y ρ ≠ 0) →
                ∀ α : ℚ_[p], uEval (uIterDeriv k rU) α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖ := by
              intro k hkd hne
              exact close_of_lowPolys hclose
                (fun h' hh' hlen => mem_lowPolys_of_rem hfi_Fs hfj_Fs hfj'_mem hfj'_len hfj'_le hkd hh' hlen)
                hne
            exact cohen_rem_const hm rU hr_deg c x ρ hxc hclose_r hger hminr csr hcoeffr
    obtain ⟨remModes, hrem_mem, hrem_len, hrem_zip⟩ :=
      exists_listProduct_of_forall fModes remF
        (fun q rq => rq.1 = q.1 ∧
          (q.1 ≠ fj → ∀ k0i csi, q.2 = .nonzero k0i csi →
            (modeCond p R0 (uPrem (toUPoly q.1) fj').2 rq.2).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) ∧
            (match rq.2 with
              | .zero => True
              | .nonzero _ csr => valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0)))
        hrem_ex
    -- Establish `remModes.map Prod.fst = fModes.map Prod.fst` (so `find?` finds the exact entry!):
    have hrem_fst : remModes.map Prod.fst = fModes.map Prod.fst := by
      apply List.ext_getElem (by simp [hrem_len])
      intro idx h1 h2
      have hzip_mem : (fModes[idx]'(by simp at h2; exact h2), remModes[idx]'(by simp at h1; exact h1)) ∈
          fModes.zip remModes := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simp [hrem_len]; simp at h2; exact h2, by simp⟩
      simpa using (hrem_zip _ _ hzip_mem).1
    have hrem_nodup : (remModes.map Prod.fst).Nodup := by rw [hrem_fst]; exact hnodup
    have hrem_find : ∀ fi mdi, (fi, mdi) ∈ fModes →
        ∃ rmd, remModes.find? (fun q => q.1 == fi) = some (fi, rmd) ∧
          (fi ≠ fj → ∀ k0i csi, mdi = .nonzero k0i csi →
            (modeCond p R0 (uPrem (toUPoly fi) fj').2 rmd).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) ∧
            (match rmd with
              | .zero => True
              | .nonzero _ csr => valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0)) := by
      intro fi mdi hmem
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
      have hzip_mem : (fModes[idx], remModes[idx]'(by omega)) ∈ fModes.zip remModes := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simp [hrem_len]; exact hidx, by simp⟩
      have hsp := hrem_zip _ _ hzip_mem
      rw [hget] at hsp
      have hrm_mem : (fi, (remModes[idx]'(by omega)).2) ∈ remModes := by
        have : (fi, (remModes[idx]'(by omega)).2) = remModes[idx]'(by omega) :=
          Prod.ext hsp.1.symm rfl
        rw [this]; exact List.getElem_mem _
      exact ⟨(remModes[idx]'(by omega)).2, by
        have haux : ∀ (l : List (PPoly × RescaleMode)),
            (l.map Prod.fst).Nodup → (fi, (remModes[idx]'(by omega)).2) ∈ l →
            l.find? (fun q => q.1 == fi) = some (fi, (remModes[idx]'(by omega)).2) := by
          intro l; induction l with
          | nil => intro _ h0; simp at h0
          | cons q tl ihl =>
            intro hnd hm'; simp only [List.map_cons, List.nodup_cons] at hnd
            simp only [List.find?]
            rcases List.mem_cons.1 hm' with rfl | htl
            · simp
            · have hne' : q.1 ≠ fi := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨_, htl, rfl⟩)
              have hf : (q.1 == fi) = false := by simp [hne']
              simp only [hf]; exact ihl hnd.2 htl
        exact haux _ hrem_nodup hrm_mem, hsp.2⟩
    -- Enter `branchB` at `(u0, (fj, .nonzero k0j csj), fj', bLc, remModes)`!
    rw [eval_simpBigOr]
    refine ⟨_, List.mem_map.2 ⟨u0, hu0_mem, rfl⟩, ?_⟩
    rw [eval_simpBigOr]
    refine ⟨_, List.mem_map.2 ⟨(fj, .nonzero k0j csj), hqj_fModes, rfl⟩, ?_⟩
    dsimp only
    have hnot_hhj : (!hasHenselRootInBall p C m R0 R csj u0) = false := by simp [hqj_hh]
    have hallClass : (fModes.all fun (x : PPoly × RescaleMode) => match x.2 with
        | .zero => true
        | .nonzero _ csi => hasHenselRootInBall p C m R0 R csi u0 || isConstInBall p C m R0 R csi u0) = true := by
      rw [List.all_eq_true]
      rintro ⟨fi, mdi⟩ hmem
      cases mdi with
      | zero => rfl
      | nonzero k0i csi =>
        simp only [Bool.or_eq_true]
        exact hclass fi k0i csi hmem
    rw [hnot_hhj, if_neg Bool.false_ne_true]
    change (if (!fModes.all fun (x : PPoly × RescaleMode) => match x.2 with
        | .zero => true
        | .nonzero _ csi => hasHenselRootInBall p C m R0 R csi u0 || isConstInBall p C m R0 R csi u0) = true
      then PasForm.falsum else _).eval _ _
    rw [hallClass]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [eval_simpBigOr]
    refine ⟨_, List.mem_map.2 ⟨fj', hfj'_filt, rfl⟩, ?_⟩
    rw [eval_simpBigOr]
    refine ⟨_, List.mem_map.2 ⟨bLc, hbLc_mem, rfl⟩, ?_⟩
    rw [eval_simpBigOr]
    refine ⟨_, List.mem_map.2 ⟨remModes, hrem_mem, rfl⟩, ?_⟩
    -- Now prove `(henselNearBranch ...).eval (consEnv c ρ) (consEnv γ ν)`!
    unfold henselNearBranch
    dsimp only
    have hremOk : (fModes.all fun (fi, mdi) =>
        if fi = fj then true
        else match mdi with
        | .zero => true
        | .nonzero _ _ =>
          match remModes.find? (fun q => q.1 == fi) with
          | some (_, .zero) => true
          | some (_, .nonzero _ csr) => decide (valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0)
          | none => false) = true := by
      rw [List.all_eq_true]
      rintro ⟨fi, mdi⟩ hmem
      dsimp only
      by_cases heq : fi = fj
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        cases mdi with
        | zero => rfl
        | nonzero k0i csi =>
          obtain ⟨rmd, hfind, hsp⟩ := hrem_find fi (.nonzero k0i csi) hmem
          rw [hfind]
          cases rmd with
          | zero => rfl
          | nonzero k0r csr =>
            exact decide_eq_true ((hsp heq k0i csi rfl).2)
    change (if (!fModes.all fun (fi, mdi) =>
        if fi = fj then true
        else match mdi with
        | .zero => true
        | .nonzero _ _ =>
          match remModes.find? (fun q => q.1 == fi) with
          | some (_, .zero) => true
          | some (_, .nonzero _ csr) => decide (valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0)
          | none => false) = true
      then PasForm.falsum else _).eval _ _
    rw [hremOk]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [eval_simpBigAnd]
    -- Helper: verify `atRootSpec` at `xj = c + p^γ * αj`:
    set xj := c + (p : ℚ_[p]) ^ γ * (αj : ℚ_[p])
    have htrim_drop : ∀ idx ∈ List.range ((toUPoly fj).length - fj'.length),
        evalPPoly (ppolyShift ((toUPoly fj).getD (fj'.length + idx) [])) (PasForm.consEnv c ρ) = 0 := by
      intro idx hidx
      rw [List.mem_range] at hidx
      rw [evalPPoly_ppolyShift]
      -- Since `fj' ∈ trimPrefixes (toUPoly fj)` and `∀ z, uEval fj' z ρ = uEval (toUPoly fj) z ρ`,
      -- the difference `uPolyOf (toUPoly fj) ρ - uPolyOf fj' ρ` vanishes on all `ℚ_[p]` (infinite),
      -- so all coefficients at indices `≥ fj'.length` are 0!
      have hpoly_eq : uPolyOf fj' ρ = uPolyOf (toUPoly fj) ρ := by
        haveI : Infinite ℚ_[p] := Infinite.of_injective Nat.cast Nat.cast_injective
        apply Polynomial.funext; intro z
        rw [uPolyOf_eval, uPolyOf_eval, hfj'_eval]
      have hcoeff_eq := congrArg (fun P : Polynomial ℚ_[p] => P.coeff (fj'.length + idx)) hpoly_eq
      have h1 : (uPolyOf fj' ρ).coeff (fj'.length + idx) = 0 := by
        unfold uPolyOf
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [show fj'.length + idx ≠ k by omega]
      have h2 : (uPolyOf (toUPoly fj) ρ).coeff (fj'.length + idx) =
          evalPPoly ((toUPoly fj).getD (fj'.length + idx) []) ρ := by
        unfold uPolyOf
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single (fj'.length + idx)]
        · rw [Polynomial.coeff_C_mul_X_pow]; simp
        · intro k _ hne; rw [Polynomial.coeff_C_mul_X_pow]; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_range.2 (by omega)) hmem
      rw [h1, h2] at hcoeff_eq
      exact hcoeff_eq.symm
    -- Prove `hatRoot_ok` for `xj` (exact same calculation as in `henselNearBranch_sound`!):
    have hatRoot_ok : ∀ fi mdi, (fi, mdi) ∈ fModes →
        match (if fi = fj then none
          else match mdi with
          | .zero => none
          | .nonzero _ _ =>
            match remModes.find? (fun q => q.1 == fi) with
            | some (_, .nonzero k0r csr) =>
              some (VTerm.add (.add (minValTerm (uPrem (toUPoly fi) fj').2 k0r)
                  (.const (valMod p R0 (modPolyEval (p ^ R0) csr u0) : ℤ)))
                (.smul (-((uPrem (toUPoly fi) fj').1 : ℤ)) (.valOf (ppolyShift (uLeadCoeff fj')))),
                (acMod p R0 m (modPolyEval (p ^ R0) csr u0) * (modInv p m bLc) ^ (uPrem (toUPoly fi) fj').1) % p ^ m)
            | _ => none) with
        | none => evalPPoly fi (PasForm.consEnv xj ρ) = 0
        | some (vt, ac) =>
          evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 ∧
          (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
            evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vt ∧
          padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) = (ac : ZMod (p ^ m)) := by
      intro fi mdi hmem
      by_cases heq : fi = fj
      · subst heq; simp only [↓reduceIte]; exact hαj_root
      · simp only [heq, ↓reduceIte]
        cases mdi with
        | zero =>
          have h0 := modeCond_sound R (toUPoly fi) .zero c ρ γ ν (hfModes_ok fi .zero hmem)
          rw [← uEval_toUPoly]; exact h0 ((p : ℚ_[p]) ^ γ * (αj : ℚ_[p]))
        | nonzero k0i csi =>
          obtain ⟨rmd, hfind, hsp⟩ := hrem_find fi (.nonzero k0i csi) hmem
          rw [hfind]
          obtain ⟨hrm_cond, hrm_ok⟩ := hsp heq k0i csi rfl
          set kPrem := (uPrem (toUPoly fi) fj').1
          set rU := (uPrem (toUPoly fi) fj').2
          have hprem_eq : evalPPoly (uLeadCoeff fj') ρ ^ kPrem * evalPPoly fi (PasForm.consEnv xj ρ) =
              uEval rU xj ρ := by
            obtain ⟨_, q, h1⟩ := uPrem_spec (toUPoly fi) fj' hfj'_ne xj ρ
            have hfj'_xj : uEval fj' xj ρ = 0 := by rw [hfj'_eval, uEval_toUPoly]; exact hαj_root
            rw [hfj'_xj, mul_zero, zero_add, uEval_toUPoly] at h1
            exact h1
          cases rmd with
          | zero =>
            have hr0 := modeCond_sound R0 rU .zero c ρ γ ν hrm_cond ((p : ℚ_[p]) ^ γ * (αj : ℚ_[p]))
            rw [hr0] at hprem_eq
            exact (mul_eq_zero.1 hprem_eq).resolve_left (pow_ne_zero _ hfj'_lc)
          | nonzero k0r csr =>
            have hrc_len : k0r < rU.length ∧ csr.length = rU.length := by
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
              have hfor := (mem_listProduct _ _).1 hrem_mem
              have hmem_idx : remModes[idx]'(by omega) ∈ (fModes.map remF)[idx]'(by simp; exact hidx) :=
                (List.forall₂_iff_get.1 hfor).2 idx (by omega) (by simp; exact hidx)
              simp only [List.getElem_map, hget, remF, heq, ↓reduceIte] at hmem_idx
              rcases List.mem_map.1 hmem_idx with ⟨rmd', hrmd'_mem, hrmd'_eq⟩
              have hfind2 : remModes.find? (fun q => q.1 == fi) = some (remModes[idx]'(by omega)) := by
                have hfst_i : (remModes[idx]'(by omega)).1 = fi := by
                  have h1 : (remModes.map Prod.fst)[idx]'(by simp; omega) =
                      (fModes.map Prod.fst)[idx]'(by simp; exact hidx) := by simp [hrem_fst]
                  simpa [hget] using h1
                have hpair_eq : remModes[idx]'(by omega) = (fi, (remModes[idx]'(by omega)).2) :=
                  Prod.ext hfst_i rfl
                rw [hpair_eq]
                have haux : ∀ (l : List (PPoly × RescaleMode)),
                    (l.map Prod.fst).Nodup → (fi, (remModes[idx]'(by omega)).2) ∈ l →
                    l.find? (fun q => q.1 == fi) = some (fi, (remModes[idx]'(by omega)).2) := by
                  intro l; induction l with
                  | nil => intro _ h0; simp at h0
                  | cons q tl ihl =>
                    intro hnd hm'; simp only [List.map_cons, List.nodup_cons] at hnd
                    simp only [List.find?]
                    rcases List.mem_cons.1 hm' with rfl | htl
                    · simp
                    · have hne' : q.1 ≠ fi := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨_, htl, rfl⟩)
                      have hf : (q.1 == fi) = false := by simp [hne']
                      simp only [hf]; exact ihl hnd.2 htl
                exact haux _ hrem_nodup (hpair_eq ▸ List.getElem_mem _)
              rw [hfind] at hfind2
              have hrmd_eq : rmd' = .nonzero k0r csr := by
                have h1 := Option.some.inj hfind2
                rw [← hrmd'_eq] at h1
                cases h1; rfl
              rw [hrmd_eq] at hrmd'_mem
              exact candModesFor_cs_len p R0 rU (.nonzero k0r csr) hrmd'_mem
            obtain ⟨_, hger, hcoeffr⟩ := modeCond_sound R0 rU (.nonzero k0r csr) c ρ γ ν hrm_cond hrc_len.2
            set Mr := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm rU k0r)
            set gr := rescaledPoly rU c ρ γ Mr hger
            have hr_mod := toZModPow_poly_eval (p := p) R0 gr csr u0 hcoeffr
            have hr_ne0 : modPolyEval (p ^ R0) csr u0 % p ^ R0 ≠ 0 := by
              intro h0; have : valMod p R0 (modPolyEval (p ^ R0) csr u0) = R0 := by
                simp [valMod, h0]
              omega
            have hgr0 := (padic_val_ac_of_toZModPow (p := p) R0 m (modPolyEval (p ^ R0) csr u0)
              hm (gr.eval (u0 : ℤ_[p])) hr_mod).2 hr_ne0
            have hgr_const := padic_const_ball (p := p) gr (u0 : ℤ_[p]) αj (k := R0) hm hαj_dist
              hgr0.1 (by rw [hgr0.2.1]; omega)
            have hr_eq : uEval rU xj ρ = (p : ℚ_[p]) ^ Mr * ((gr.eval αj : ℤ_[p]) : ℚ_[p]) := by
              have h1 := rescaledPoly_eval rU c ρ γ Mr hger αj
              rw [h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel, zpow_zero, one_mul]
            have hr_ne : uEval rU xj ρ ≠ 0 := by
              rw [hr_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hgr_const.1
            have hfi_ne : evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hprem_eq; exact hr_ne hprem_eq.symm
            refine ⟨hfi_ne, ?_, ?_⟩
            · have hpow_val : ∀ n : ℕ, (evalPPoly (uLeadCoeff fj') ρ ^ n).valuation =
                  (n : ℤ) * (evalPPoly (uLeadCoeff fj') ρ).valuation := by
                intro n; induction n with
                | zero => simp
                | succ n ihn =>
                  rw [pow_succ, Padic.valuation_mul (pow_ne_zero n hfj'_lc) hfj'_lc, ihn]
                  push_cast; ring
              have hv := congrArg Padic.valuation hprem_eq
              rw [Padic.valuation_mul (pow_ne_zero _ hfj'_lc) hfi_ne,
                hpow_val kPrem, hr_eq,
                Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hgr_const.1,
                padic_valuation_p_zpow, hgr_const.2.1, hgr0.2.1] at hv
              simp only [evalVTerm, evalPPoly_ppolyShift, Mr]
              linarith
            · have hpow_ac : ∀ n : ℕ, padicAC p m (evalPPoly (uLeadCoeff fj') ρ ^ n) =
                  padicAC p m (evalPPoly (uLeadCoeff fj') ρ) ^ n := by
                intro n; induction n with
                | zero =>
                  simp only [pow_zero, padicAC, one_ne_zero, ↓reduceDIte, padicUnit,
                    Padic.valuation_one, neg_zero, zpow_zero, one_mul]
                  exact map_one _
                | succ n ihn =>
                  rw [pow_succ, padicAC_mul m (pow_ne_zero n hfj'_lc) hfj'_lc, ihn, pow_succ]
              have hac := congrArg (padicAC p m) hprem_eq
              rw [padicAC_mul m (pow_ne_zero _ hfj'_lc) hfi_ne,
                hpow_ac kPrem, hr_eq, padicAC_p_zpow_mul m Mr hgr_const.1,
                hgr_const.2.2, hgr0.2.2 hrm_ok] at hac
              have hbLc_ac : padicAC p m (evalPPoly (uLeadCoeff fj') ρ) = (bLc : ZMod (p ^ m)) :=
                (ZMod.natCast_zmod_val _).symm
              rw [hbLc_ac] at hac
              have hinv := modInv_spec (p := p) m bLc hbLc_mem
              rw [hmod_eq]; push_cast
              calc padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ))
                  = 1 ^ kPrem * padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) := by simp
                _ = ((bLc : ZMod (p ^ m)) * (modInv p m bLc : ZMod (p ^ m))) ^ kPrem *
                      padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) := by rw [hinv]
                _ = ((bLc : ZMod (p ^ m)) ^ kPrem *
                      padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ))) *
                      (modInv p m bLc : ZMod (p ^ m)) ^ kPrem := by ring
                _ = (acMod p R0 m (modPolyEval (p ^ R0) csr u0) : ZMod (p ^ m)) *
                      (modInv p m bLc : ZMod (p ^ m)) ^ kPrem := by rw [hac]
    -- Now prove each conjunct in `simpBigAnd ([lcCond, trimDropCond] ++ remConds ++ [simpOr part0 partNonzero])`:
    intro ψ hψ
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hψ
    rcases hψ with ((rfl | rfl) | ⟨⟨fi, mdi⟩, hmem, rfl⟩) | rfl
    · -- `lcCond`:
      simp only [PasForm.eval, evalPasAtom, evalPPoly_ppolyShift]
      exact ⟨hfj'_lc, (ZMod.natCast_zmod_val _).symm⟩
    · -- `trimDropCond`:
      rw [eval_simpBigAnd]
      rintro _ hmem
      rcases List.mem_map.1 hmem with ⟨idx, hidx, rfl⟩
      exact htrim_drop idx hidx
    · -- `remConds`:
      dsimp only
      by_cases heq : fi = fj
      · simp [heq, PasForm.tru, PasForm.eval]
      · simp only [heq, ↓reduceIte]
        cases mdi with
        | zero => simp [PasForm.tru, PasForm.eval]
        | nonzero k0i csi =>
          obtain ⟨rmd, hfind, hsp⟩ := hrem_find fi (.nonzero k0i csi) hmem
          rw [hfind]
          exact (hsp heq k0i csi rfl).1
    · -- `simpOr part0 partNonzero`:
      rw [eval_simpOr]
      by_cases hu_eq : u = αj
      · -- Subcase 2B.1: `u = αj`, so `x = xj`, witness `part0`!
        left
        have hxxj : x = xj := by rw [hx_eq, hu_eq]
        rw [hxxj] at hφ
        refine (substForm_iff 1 m _ φ hqf (le_refl m) xj ρ (PasForm.consEnv c ρ) ν
          (PasForm.consEnv γ ν) (fun _ => rfl) ?_).2 hφ
        intro fi hfi
        obtain ⟨mdi, hmem⟩ := hcov fi hfi
        rw [lookupSpec_map_of_mem hnodup _ (fun q _ => by
          rcases q with ⟨q1, q2⟩
          dsimp only
          split <;> rfl) hmem]
        have hr := hatRoot_ok fi mdi hmem
        have hopt_elim : ∀ (o : Option (VTerm × ℕ)),
            (match o with
              | none => evalPPoly fi (PasForm.consEnv xj ρ) = 0
              | some (vt, ac) =>
                evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 ∧
                (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
                  evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vt ∧
                padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) = (ac : ZMod (p ^ m))) →
            (match (match o with
              | none => (fi, PolySpec.zero)
              | some (vt, ac) => (fi, PolySpec.valAc vt ac)).2 with
              | PolySpec.zero => evalPPoly fi (PasForm.consEnv xj ρ) = 0
              | PolySpec.valAc vt ac =>
                evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 ∧
                (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
                  evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vt ∧
                padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) = (ac : ZMod (p ^ m))) := by
          rintro (_ | ⟨vt, ac⟩) h <;> exact h
        exact hopt_elim _ hr
      · -- Subcase 2B.2: `u ≠ αj`, witness `partNonzero` with `γ' = v(u - αj) ≥ R1`, `w = ac_m(u - αj)`!
        right
        set t'Q : ℚ_[p] := ((u - αj : ℤ_[p]) : ℚ_[p])
        have ht'_ne : t'Q ≠ 0 := by
          intro h0; exact hu_eq (sub_eq_zero.1 (Subtype.ext h0))
        set γ' := t'Q.valuation
        have hγ'_ge : (R1 : ℤ) ≤ γ' := by
          have h1 : ‖t'Q‖ ≤ (p : ℝ) ^ (-(R1 : ℤ)) := hu_dist_αj
          rw [Padic.norm_eq_zpow_neg_valuation ht'_ne] at h1
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
          have := (zpow_le_zpow_iff_right₀ hp1).1 h1
          omega
        set w := (padicAC p m t'Q).val
        have hw_mem : w ∈ unitsMod p m := by
          have hm0 : m ≠ 0 := by omega
          have hnot := padicAC_not_dvd_p (p := p) (m := m) hm ht'_ne
          simp only [unitsMod, hm0, beq_iff_eq, ↓reduceIte, List.mem_filter, List.mem_range,
            bne_iff_ne, ne_eq]
          exact ⟨ZMod.val_lt _, fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)⟩
        have hw_ac : padicAC p m t'Q = (w : ZMod (p ^ m)) := (ZMod.natCast_zmod_val _).symm
        set otherHensels := fModes.filter fun (fi, mdi) =>
          fi != fj && match mdi with
          | .nonzero _ csi => hasHenselRootInBall p C m R0 R csi u0
          | .zero => false
        -- Helper: for each `(fi, .nonzero k0i csi) ∈ otherHensels`, choose `ch ∈ List.range (2 * m + 1)`:
        set ν2 := PasForm.consEnv γ' (PasForm.consEnv γ ν)
        have hch_ex : ∀ q ∈ otherHensels, ∃ ch ∈ List.range (2 * m + 1),
            (match q.2, (if q.1 = fj then none else match q.2 with
              | .zero => none
              | .nonzero _ _ =>
                match remModes.find? (fun (r : PPoly × RescaleMode) => r.1 == q.1) with
                | some (_, .nonzero k0r csr) =>
                  some (VTerm.add (.add (minValTerm (uPrem (toUPoly q.1) fj').2 k0r)
                      (.const (valMod p R0 (modPolyEval (p ^ R0) csr u0) : ℤ)))
                    (.smul (-((uPrem (toUPoly q.1) fj').1 : ℤ)) (.valOf (ppolyShift (uLeadCoeff fj')))),
                    (acMod p R0 m (modPolyEval (p ^ R0) csr u0) * (modInv p m bLc) ^ (uPrem (toUPoly q.1) fj').1) % p ^ m)
                | _ => none) with
            | .nonzero k0i csi, some (vtRoot, acRoot) =>
              let diEv := modPolyDeriv (p ^ R) csi u0
              let diV := valMod p R diEv
              let diAc := acMod p R m diEv
              let Mi := (minValTerm (toUPoly q.1) k0i).shiftZ 1
              let v_ij := VTerm.add (vtRoot.shiftZ 1) (.neg (.add Mi (.const (diV : ℤ))))
              let ac_ij := (acRoot * modInv p m diAc) % p ^ m
              if ch == 0 then
                PasForm.atom (.vle (.add v_ij (.const (m : ℤ))) (.vvar 0))
              else if ch < m then
                let rhs := VTerm.add v_ij (.const (ch : ℤ))
                simpAnd (PasForm.atom (.vle rhs (.vvar 0))) (PasForm.atom (.vle (.vvar 0) rhs))
              else if ch == m then
                if (ac_ij + w) % p == 0 then PasForm.falsum
                else simpAnd (PasForm.atom (.vle v_ij (.vvar 0))) (PasForm.atom (.vle (.vvar 0) v_ij))
              else if ch < 2 * m then
                let rhs := VTerm.add (.vvar 0) (.const ((ch - m : ℕ) : ℤ))
                simpAnd (PasForm.atom (.vle rhs v_ij)) (PasForm.atom (.vle v_ij rhs))
              else
                PasForm.atom (.vle (.add (.vvar 0) (.const (m : ℤ))) v_ij)
            | _, _ => PasForm.tru).eval (PasForm.consEnv c ρ) ν2 := by
          rintro ⟨fi, mdi⟩ hq_mem
          obtain ⟨hmem_f, hfilt⟩ := List.mem_filter.1 hq_mem
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hfilt
          obtain ⟨heq, hhi⟩ := hfilt
          cases mdi with
          | zero => simp at hhi
          | nonzero k0i csi =>
          dsimp only at hhi ⊢
          simp only [heq, ↓reduceIte]
          set opt := match remModes.find? (fun p => p.1 == fi) with
            | some (_, .nonzero k0r csr) =>
              some (VTerm.add (.add (minValTerm (uPrem (toUPoly fi) fj').2 k0r)
                  (.const (valMod p R0 (modPolyEval (p ^ R0) csr u0) : ℤ)))
                (.smul (-((uPrem (toUPoly fi) fj').1 : ℤ)) (.valOf (ppolyShift (uLeadCoeff fj')))),
                (acMod p R0 m (modPolyEval (p ^ R0) csr u0) * (modInv p m bLc) ^ (uPrem (toUPoly fi) fj').1) % p ^ m)
            | _ => none
          cases hopt : opt with
          | none =>
            refine ⟨0, List.mem_range.2 (by omega), ?_⟩
            simp [PasForm.tru, PasForm.eval]
          | some vt_ac =>
            rcases vt_ac with ⟨vtRoot, acRoot⟩
            have hroot_i0 := hatRoot_ok fi (.nonzero k0i csi) hmem_f
            simp only [heq, ↓reduceIte] at hroot_i0
            have hopt_some : ∀ (o : Option (VTerm × ℕ)), o = some (vtRoot, acRoot) →
                (match o with
                  | none => evalPPoly fi (PasForm.consEnv xj ρ) = 0
                  | some (vt, ac) =>
                    evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 ∧
                    (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
                      evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vt ∧
                    padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) = (ac : ZMod (p ^ m))) →
                evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 ∧
                (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
                  evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vtRoot ∧
                padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) = (acRoot : ZMod (p ^ m)) := by
              rintro _ rfl h; exact h
            obtain ⟨hfi_xj_ne, hfi_xj_val, hfi_xj_ac⟩ := hopt_some opt hopt hroot_i0
            -- Compare `γ' = v(u - αj)` with `v_ij = v(αj - αi)`:
            obtain ⟨_, hgei, hcoeffi⟩ := modeCond_sound R (toUPoly fi) (.nonzero k0i csi) c ρ γ ν
              (hfModes_ok fi (.nonzero k0i csi) hmem_f) (hcs_len fi k0i csi hmem_f).2
            set Mi_val := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly fi) k0i)
            set gi := rescaledPoly (toUPoly fi) c ρ γ Mi_val hgei
            have hd_sp := hasHenselRootInBall_spec hm (by omega) (by omega) gi csi u0 hcoeffi hhi
            set αi := rootOf (fi, .nonzero k0i csi)
            have hαi_sp := hrootOf_spec fi k0i csi hmem_f hhi
            have hαj_ne_αi : αj ≠ αi := by
              intro h0
              have : xj = c + (p : ℚ_[p]) ^ γ * (αi : ℚ_[p]) := by simp [xj, h0]
              rw [this] at hfi_xj_ne; exact hfi_xj_ne hαi_sp.2.1
            have hαdiff_ne : ((αj - αi : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
              intro h0; exact hαj_ne_αi (sub_eq_zero.1 (Subtype.ext h0))
            have hαi_eq_lin := hd_sp.2.2.2
            obtain ⟨αi', hαi'_r, hαi'_d, hαi'_lin⟩ := hαi_eq_lin
            have hαi_eq : αi = αi' := by
              have hgi_αi : gi.eval αi = 0 := by
                apply Subtype.ext; change ((gi.eval αi : ℤ_[p]) : ℚ_[p]) = 0
                rw [rescaledPoly_eval, uEval_toUPoly, hαi_sp.2.1, mul_zero]
              exact (hαi'_lin αi hαi_sp.1).1.1 hgi_αi
            rw [← hαi_eq] at hαi'_lin
            obtain ⟨_, hgi_αj_val, hgi_αj_ac⟩ := (hαi'_lin αj hαj_dist).2 hαj_ne_αi
            have hgi_αj_eq : ((gi.eval αj : ℤ_[p]) : ℚ_[p]) =
                (p : ℚ_[p]) ^ (-Mi_val) * evalPPoly fi (PasForm.consEnv xj ρ) := by
              have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mi_val hgei αj
              rwa [uEval_toUPoly] at h1
            set diEv := modPolyDeriv (p ^ R) csi u0
            set diV := valMod p R diEv
            set diAc := acMod p R m diEv
            have hdiAc_unit : diAc ∈ unitsMod p m := by
              have hnot := padicAC_not_dvd_p (p := p) (m := m) hm hd_sp.1
              rw [hd_sp.2.2.1] at hnot
              have hlt : diAc < p ^ m := Nat.mod_lt _ (pow_pos hp.out.pos m)
              rw [ZMod.val_natCast_of_lt hlt] at hnot
              have hm0 : m ≠ 0 := by omega
              simp only [unitsMod, beq_iff_eq, hm0, ↓reduceIte, List.mem_filter, List.mem_range,
                bne_iff_ne, ne_eq]
              exact ⟨hlt, fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)⟩
            have hv_ij_eq : evalVTerm (PasForm.consEnv c ρ) ν2
                (VTerm.add (vtRoot.shiftZ 1) (.neg (.add ((minValTerm (toUPoly fi) k0i).shiftZ 1) (.const (diV : ℤ))))) =
                ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation := by
              have hv1 := congrArg Padic.valuation hgi_αj_eq
              rw [hgi_αj_val, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hfi_xj_ne,
                padic_valuation_p_zpow, hfi_xj_val] at hv1
              simp only [evalVTerm, evalVTerm_shiftZ1, ν2]
              change evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vtRoot + -(Mi_val + (diV : ℤ)) = _
              omega
            have hac_ij_eq : padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p]) =
                (((acRoot * modInv p m diAc) % p ^ m : ℕ) : ZMod (p ^ m)) := by
              have hac1 := congrArg (padicAC p m) hgi_αj_eq
              rw [hgi_αj_ac, padicAC_p_zpow_mul m (-Mi_val) hfi_xj_ne, hfi_xj_ac] at hac1
              rw [hmod_eq]; push_cast
              have hinv := modInv_spec (p := p) m diAc hdiAc_unit
              calc padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p])
                  = 1 * padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p]) := (one_mul _).symm
                _ = ((diAc : ZMod (p ^ m)) * (modInv p m diAc : ZMod (p ^ m))) *
                      padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p]) := by rw [hinv]
                _ = ((diAc : ZMod (p ^ m)) * padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p])) *
                      (modInv p m diAc : ZMod (p ^ m)) := by ring
                _ = (acRoot : ZMod (p ^ m)) * (modInv p m diAc : ZMod (p ^ m)) := by rw [hac1]
            set v_ij_val := ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation
            -- Case split on `γ'` vs `v_ij_val`!
            by_cases hc1 : v_ij_val + (m : ℤ) ≤ γ'
            · refine ⟨0, List.mem_range.2 (by omega), ?_⟩
              simp only [beq_self_eq_true, ↓reduceIte, PasForm.eval, evalPasAtom, evalVTerm, ν2, PasForm.consEnv]
              have hv' : evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν)) (vtRoot.shiftZ 1) +
                  -(evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν))
                      ((minValTerm (toUPoly fi) k0i).shiftZ 1) + (diV : ℤ)) = v_ij_val := by
                simpa only [evalVTerm, ν2] using hv_ij_eq
              rw [hv']; exact hc1
            · by_cases hc2 : v_ij_val < γ'
              · set δ := (γ' - v_ij_val).toNat
                have hδ_pos : 0 < δ := by omega
                have hδ_lt : δ < m := by omega
                have hδ_eq : v_ij_val + (δ : ℤ) = γ' := by omega
                refine ⟨δ, List.mem_range.2 (by omega), ?_⟩
                have hδ0 : (δ == 0) = false := by simp [show δ ≠ 0 by omega]
                simp only [hδ0, Bool.false_eq_true, ↓reduceIte, hδ_lt, eval_simpAnd,
                  PasForm.eval, evalPasAtom, evalVTerm, ν2, PasForm.consEnv]
                have hv' : evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν)) (vtRoot.shiftZ 1) +
                    -(evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν))
                        ((minValTerm (toUPoly fi) k0i).shiftZ 1) + (diV : ℤ)) = v_ij_val := by
                  simpa only [evalVTerm, ν2] using hv_ij_eq
                rw [hv']; exact ⟨le_of_eq hδ_eq, le_of_eq hδ_eq.symm⟩
              · by_cases hc3 : v_ij_val = γ'
                · -- Non-cancellation holds by minimality of `‖u - αj‖`!
                  have hnc : ((acRoot * modInv p m diAc) % p ^ m + w) % p ≠ 0 := by
                    intro h0
                    have hdvd : p ∣ (acRoot * modInv p m diAc) % p ^ m + w := Nat.dvd_of_mod_eq_zero h0
                    -- Then `‖u - αi‖ < ‖u - αj‖`, contradicting `hqj_min`!
                    have hle_min : ‖u - αj‖ ≤ ‖u - αi‖ :=
                      hqj_min (fi, .nonzero k0i csi) (List.mem_toFinset.2 (List.mem_filter.2 ⟨hmem_f, hhi⟩))
                    have huαi_eq : ((u - αi : ℤ_[p]) : ℚ_[p]) = ((αj - αi : ℤ_[p]) : ℚ_[p]) + t'Q := by
                      simp [t'Q]
                    have hsum_mod : (padicUnit ((αj - αi : ℤ_[p]) : ℚ_[p]) + padicUnit t'Q : ℤ_[p]) ∈
                        RingHom.ker (PadicInt.toZModPow 1) := by
                      rw [RingHom.mem_ker, map_add]
                      have h1 : PadicInt.toZModPow 1 (padicUnit ((αj - αi : ℤ_[p]) : ℚ_[p])) =
                          (((acRoot * modInv p m diAc) % p ^ m : ℕ) : ZMod (p ^ 1)) := by
                        rw [← PadicInt.cast_toZModPow 1 m hm]
                        have hac1 : PadicInt.toZModPow m (padicUnit ((αj - αi : ℤ_[p]) : ℚ_[p])) =
                            (((acRoot * modInv p m diAc) % p ^ m : ℕ) : ZMod (p ^ m)) := by
                          simpa only [padicAC, hαdiff_ne, ↓reduceDIte] using hac_ij_eq
                        rw [hac1, ZMod.cast_natCast (pow_dvd_pow p hm)]
                      have h2 : PadicInt.toZModPow 1 (padicUnit t'Q) = (w : ZMod (p ^ 1)) := by
                        rw [← PadicInt.cast_toZModPow 1 m hm]
                        have hac2 : PadicInt.toZModPow m (padicUnit t'Q) = (w : ZMod (p ^ m)) := by
                          simpa only [padicAC, ht'_ne, ↓reduceDIte] using hw_ac
                        rw [hac2, ZMod.cast_natCast (pow_dvd_pow p hm)]
                      rw [h1, h2, ← Nat.cast_add, pow_one, ZMod.natCast_eq_zero_iff]
                      exact hdvd
                    have hlt_norm : ‖((u - αi : ℤ_[p]) : ℚ_[p])‖ < ‖t'Q‖ := by
                      have hfac : ((u - αi : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ γ' *
                          ((padicUnit ((αj - αi : ℤ_[p]) : ℚ_[p]) + padicUnit t'Q : ℤ_[p]) : ℚ_[p]) := by
                        rw [huαi_eq]
                        have h1 := eq_p_zpow_mul_padicUnit hαdiff_ne
                        have h2 := eq_p_zpow_mul_padicUnit ht'_ne
                        change _ = (p : ℚ_[p]) ^ γ' * ((padicUnit ((αj - αi : ℤ_[p]) : ℚ_[p]) : ℚ_[p]) +
                          (padicUnit t'Q : ℚ_[p]))
                        rw [mul_add, ← h2, ← hc3]; conv_rhs => rw [← h1]
                      rw [hfac, norm_mul]
                      have hpγ' : ‖(p : ℚ_[p]) ^ γ'‖ = ‖t'Q‖ := by
                        rw [Padic.norm_eq_zpow_neg_valuation ht'_ne, norm_zpow, Padic.norm_p,
                          inv_zpow, ← zpow_neg]
                      rw [hpγ']
                      have hpos : 0 < ‖t'Q‖ := norm_pos_iff.2 ht'_ne
                      have hlt1 : ‖((padicUnit ((αj - αi : ℤ_[p]) : ℚ_[p]) + padicUnit t'Q : ℤ_[p]) : ℚ_[p])‖ < 1 := by
                        have hn := (padic_toZModPow_eq_zero_iff 1 _).1 (RingHom.mem_ker.1 hsum_mod)
                        rcases hn with hz0 | hval1
                        · rw [hz0, norm_zero]; norm_num
                        · by_cases hz0 : ((padicUnit ((αj - αi : ℤ_[p]) : ℚ_[p]) + padicUnit t'Q : ℤ_[p]) : ℚ_[p]) = 0
                          · rw [hz0, norm_zero]; norm_num
                          · rw [Padic.norm_eq_zpow_neg_valuation hz0]
                            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
                            have hlt' : (p : ℝ) ^ (-((padicUnit ((αj - αi : ℤ_[p]) : ℚ_[p]) + padicUnit t'Q : ℤ_[p]) : ℚ_[p]).valuation) <
                                (p : ℝ) ^ (0 : ℤ) := by
                              rw [zpow_lt_zpow_iff_right₀ hp1]; omega
                            simpa using hlt'
                      nlinarith
                    have : ‖u - αi‖ < ‖u - αj‖ := hlt_norm
                    linarith
                  refine ⟨m, List.mem_range.2 (by omega), ?_⟩
                  dsimp only
                  have hm0 : (m == 0) = false := beq_eq_false_iff_ne.2 (by omega)
                  have hncf : (((acRoot * modInv p m (acMod p R m (modPolyDeriv (p ^ R) csi u0))) % p ^ m + w) % p == 0) = false :=
                    beq_eq_false_iff_ne.2 hnc
                  simp only [hm0, Bool.false_eq_true, ↓reduceIte, lt_irrefl, beq_self_eq_true,
                    hncf, eval_simpAnd, PasForm.eval, evalPasAtom, evalVTerm, ν2, PasForm.consEnv]
                  have hv' : evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν)) (vtRoot.shiftZ 1) +
                      -(evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν))
                          ((minValTerm (toUPoly fi) k0i).shiftZ 1) + (diV : ℤ)) = v_ij_val := by
                    simpa only [evalVTerm, ν2] using hv_ij_eq
                  rw [hv']; exact ⟨le_of_eq hc3, le_of_eq hc3.symm⟩
                · by_cases hc4 : v_ij_val < γ' + (m : ℤ)
                  · set δ := (v_ij_val - γ').toNat
                    have hδ_pos : 0 < δ := by omega
                    have hδ_lt : δ < m := by omega
                    have hδ_eq : γ' + (δ : ℤ) = v_ij_val := by omega
                    refine ⟨m + δ, List.mem_range.2 (by omega), ?_⟩
                    dsimp only
                    have h0f : (m + δ == 0) = false := beq_eq_false_iff_ne.2 (by omega)
                    have hmf : (m + δ == m) = false := beq_eq_false_iff_ne.2 (by omega)
                    have hnl : ¬ (m + δ < m) := by omega
                    have hl2 : m + δ < 2 * m := by omega
                    simp only [h0f, hmf, hnl, hl2, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left,
                      eval_simpAnd, PasForm.eval, evalPasAtom, evalVTerm, ν2, PasForm.consEnv]
                    have hv' : evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν)) (vtRoot.shiftZ 1) +
                        -(evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν))
                            ((minValTerm (toUPoly fi) k0i).shiftZ 1) + (diV : ℤ)) = v_ij_val := by
                      simpa only [evalVTerm, ν2] using hv_ij_eq
                    rw [hv']; exact ⟨le_of_eq hδ_eq, le_of_eq hδ_eq.symm⟩
                  · refine ⟨2 * m, List.mem_range.2 (by omega), ?_⟩
                    have h0f : (2 * m == 0) = false := by simp [show 2 * m ≠ 0 by omega]
                    have hmf : (2 * m == m) = false := by simp [show 2 * m ≠ m by omega]
                    have hnl1 : ¬ (2 * m < m) := by omega
                    have hnl2 : ¬ (2 * m < 2 * m) := by omega
                    simp only [h0f, hmf, hnl1, hnl2, Bool.false_eq_true, ↓reduceIte,
                      PasForm.eval, evalPasAtom, evalVTerm, ν2, PasForm.consEnv]
                    have hv' : evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν)) (vtRoot.shiftZ 1) +
                        -(evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν))
                            ((minValTerm (toUPoly fi) k0i).shiftZ 1) + (diV : ℤ)) = v_ij_val := by
                      simpa only [evalVTerm, ν2] using hv_ij_eq
                    rw [hv']; omega
        obtain ⟨choices, hch_mem, hch_len, hch_ok⟩ :=
          exists_listProduct_of_forall otherHensels (fun _ => List.range (2 * m + 1)) _ hch_ex
        -- Witness `(w, choices, γ')` in `partNonzero`!
        rw [eval_simpBigOr]
        refine ⟨_, List.mem_map.2 ⟨w, hw_mem, rfl⟩, ?_⟩
        rw [eval_simpBigOr]
        refine ⟨_, List.mem_map.2 ⟨choices, hch_mem, rfl⟩, ?_⟩
        rw [elimExZ_iff _ (by
          apply simpAnd_isQF _ (substForm_isQF _ _ _ _)
          apply simpBigAnd_isQF
          intro ψ hψ
          rcases List.mem_cons.1 hψ with rfl | htl
          · simp [PasForm.isQF]
          · rcases List.mem_map.1 htl with ⟨⟨⟨fi, mdi⟩, ch⟩, _, rfl⟩
            dsimp only
            split <;> try (simp [PasForm.tru, PasForm.isQF]; done)
            split_ifs
            · simp [PasForm.isQF]
            · apply simpAnd_isQF <;> simp [PasForm.isQF]
            · simp [PasForm.isQF]
            · apply simpAnd_isQF <;> simp [PasForm.isQF]
            · apply simpAnd_isQF <;> simp [PasForm.isQF]
            · simp [PasForm.isQF])]
        refine ⟨γ', ?_⟩
        rw [eval_simpAnd, eval_simpBigAnd]
        have hgamConds : ∀ ψ ∈ (PasForm.atom (.vle (.const (R1 : ℤ)) (.vvar 0))) ::
            (otherHensels.zip choices).map (fun ((fi, mdi), ch) =>
              match mdi, (if fi = fj then none else match mdi with
                | .zero => none
                | .nonzero _ _ =>
                  match remModes.find? (fun p => p.1 == fi) with
                  | some (_, .nonzero k0r csr) =>
                    some (VTerm.add (.add (minValTerm (uPrem (toUPoly fi) fj').2 k0r)
                        (.const (valMod p R0 (modPolyEval (p ^ R0) csr u0) : ℤ)))
                      (.smul (-((uPrem (toUPoly fi) fj').1 : ℤ)) (.valOf (ppolyShift (uLeadCoeff fj')))),
                      (acMod p R0 m (modPolyEval (p ^ R0) csr u0) * (modInv p m bLc) ^ (uPrem (toUPoly fi) fj').1) % p ^ m)
                  | _ => none) with
              | .nonzero k0i csi, some (vtRoot, acRoot) =>
                let diEv := modPolyDeriv (p ^ R) csi u0
                let diV := valMod p R diEv
                let diAc := acMod p R m diEv
                let Mi := (minValTerm (toUPoly fi) k0i).shiftZ 1
                let v_ij := VTerm.add (vtRoot.shiftZ 1) (.neg (.add Mi (.const (diV : ℤ))))
                let ac_ij := (acRoot * modInv p m diAc) % p ^ m
                if ch == 0 then
                  PasForm.atom (.vle (.add v_ij (.const (m : ℤ))) (.vvar 0))
                else if ch < m then
                  let rhs := VTerm.add v_ij (.const (ch : ℤ))
                  simpAnd (PasForm.atom (.vle rhs (.vvar 0))) (PasForm.atom (.vle (.vvar 0) rhs))
                else if ch == m then
                  if (ac_ij + w) % p == 0 then PasForm.falsum
                  else simpAnd (PasForm.atom (.vle v_ij (.vvar 0))) (PasForm.atom (.vle (.vvar 0) v_ij))
                else if ch < 2 * m then
                  let rhs := VTerm.add (.vvar 0) (.const ((ch - m : ℕ) : ℤ))
                  simpAnd (PasForm.atom (.vle rhs v_ij)) (PasForm.atom (.vle v_ij rhs))
                else
                  PasForm.atom (.vle (.add (.vvar 0) (.const (m : ℤ))) v_ij)
              | _, _ => PasForm.tru),
            ψ.eval (PasForm.consEnv c ρ) ν2 := by
          intro ψ hψ
          rcases List.mem_cons.1 hψ with rfl | htl
          · simpa [PasForm.eval, evalPasAtom, evalVTerm, ν2, PasForm.consEnv] using hγ'_ge
          · rcases List.mem_map.1 htl with ⟨⟨q, ch⟩, hq_zip, rfl⟩
            exact hch_ok q ch hq_zip
        refine ⟨hgamConds, ?_⟩
        -- Finally verify `substForm_iff` for `x = c + p^γ * u` (where `u = αj + t'`):
        refine (substForm_iff 2 m _ φ hqf (le_refl m) x ρ (PasForm.consEnv c ρ) ν ν2
          (fun _ => rfl) ?_).2 hφ
        -- Exact same per-polynomial verification as in `henselNearBranch_sound`!
        intro fi hfi
        obtain ⟨mdi, hmem⟩ := hcov fi hfi
        rw [lookupSpec_map_of_mem hnodup _ (fun q _ => by
          rcases q with ⟨q1, q2⟩
          dsimp only
          by_cases h1 : q1 = fj
          · simp [h1]
          · simp only [h1, ↓reduceIte]
            cases q2 with
            | zero => rfl
            | nonzero k0i csi =>
              have hpair1 : ∀ (o : Option (VTerm × ℕ)) (f0 : PolySpec) (f1 : VTerm → ℕ → PolySpec),
                  (match o with | none => (q1, f0) | some (vt, ac) => (q1, f1 vt ac)).1 = q1 := by
                rintro (_ | ⟨vt, ac⟩) _ _ <;> rfl
              by_cases h2 : hasHenselRootInBall p C m (C + m) (3 * C + 3 * m) csi u0 = true
              · simp only [h2, ↓reduceIte]
                exact hpair1 _ _ _
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                exact hpair1 _ _ _) hmem]
        dsimp only
        by_cases heq : fi = fj
        · subst heq
          simp only [↓reduceIte]
          obtain ⟨_, _, _, αj', hαj'_r, hαj'_d, hαj'_lin⟩ :=
            hasHenselRootInBall_spec hm (by omega) (by omega) gj csj u0 hcoeffj hqj_hh
          have hαj_eq : αj = αj' := by
            have hgj_αj : gj.eval αj = 0 := by
              apply Subtype.ext; change ((gj.eval αj : ℤ_[p]) : ℚ_[p]) = 0
              rw [rescaledPoly_eval, uEval_toUPoly, hαj_root, mul_zero]
            exact (hαj'_lin αj hαj_dist).1.1 hgj_αj
          rw [← hαj_eq] at hαj'_lin
          obtain ⟨hg_ne, hg_val, hg_ac⟩ := (hαj'_lin u hu0_dist).2 hu_eq
          have hfx_eq : evalPPoly fi (PasForm.consEnv x ρ) =
              (p : ℚ_[p]) ^ Mj * ((gj.eval u : ℤ_[p]) : ℚ_[p]) := by
            have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mj hgej u
            rw [← hx_eq, uEval_toUPoly] at h1
            rw [h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel, zpow_zero, one_mul]
          refine ⟨by rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hg_ne, ?_, ?_⟩
          · rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hg_ne,
              padic_valuation_p_zpow, hg_val]
            simp only [Mj, evalVTerm, evalVTerm_shiftZ1, ν2, PasForm.consEnv, γ', t'Q]; ring
          · rw [hfx_eq, padicAC_p_zpow_mul m Mj hg_ne, hg_ac, hw_ac, hmod_eq, Nat.cast_mul]
        · simp only [heq, ↓reduceIte]
          cases mdi with
          | zero =>
            have h0 := modeCond_sound R (toUPoly fi) .zero c ρ γ ν (hfModes_ok fi .zero hmem)
            rw [← uEval_toUPoly, hx_eq]; exact h0 ((p : ℚ_[p]) ^ γ * (u : ℚ_[p]))
          | nonzero k0i csi =>
            obtain ⟨_, hgei, hcoeffi⟩ := modeCond_sound R (toUPoly fi) (.nonzero k0i csi) c ρ γ ν
              (hfModes_ok fi (.nonzero k0i csi) hmem) (hcs_len fi k0i csi hmem).2
            set Mi_val := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly fi) k0i)
            set gi := rescaledPoly (toUPoly fi) c ρ γ Mi_val hgei
            have hfx_eq : evalPPoly fi (PasForm.consEnv x ρ) =
                (p : ℚ_[p]) ^ Mi_val * ((gi.eval u : ℤ_[p]) : ℚ_[p]) := by
              have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mi_val hgei u
              rw [← hx_eq, uEval_toUPoly] at h1
              rw [h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel, zpow_zero, one_mul]
            have hroot_i := hatRoot_ok fi (.nonzero k0i csi) hmem
            simp only [heq, ↓reduceIte] at hroot_i
            set opt := match remModes.find? (fun p => p.1 == fi) with
              | some (_, .nonzero k0r csr) =>
                some (VTerm.add (.add (minValTerm (uPrem (toUPoly fi) fj').2 k0r)
                    (.const (valMod p R0 (modPolyEval (p ^ R0) csr u0) : ℤ)))
                  (.smul (-((uPrem (toUPoly fi) fj').1 : ℤ)) (.valOf (ppolyShift (uLeadCoeff fj')))),
                  (acMod p R0 m (modPolyEval (p ^ R0) csr u0) * (modInv p m bLc) ^ (uPrem (toUPoly fi) fj').1) % p ^ m)
              | _ => none
            by_cases hhi : hasHenselRootInBall p C m (C + m) (3 * C + 3 * m) csi u0 = true
            · simp only [hhi, ↓reduceIte]
              obtain ⟨hd_ne, _, hd_ac, αi, hαi_r, hαi_d, hαi_lin⟩ :=
                hasHenselRootInBall_spec hm (by omega) (by omega) gi csi u0 hcoeffi hhi
              cases hopt : opt with
              | none =>
                rw [hopt] at hroot_i
                change match (match opt with
                  | none => (fi, PolySpec.valAc
                      (VTerm.add (VTerm.add (VTerm.shiftZ 1 (minValTerm (toUPoly fi) k0i))
                        (VTerm.const (valMod p R (modPolyDeriv (p ^ R) csi u0) : ℤ))) (VTerm.vvar 0))
                      ((acMod p R m (modPolyDeriv (p ^ R) csi u0) * w) % p ^ m))
                  | some (vtRoot, acRoot) =>
                    let ch := match ((fModes.filter fun (x : PPoly × RescaleMode) =>
                      x.1 != fj && match x.2 with
                      | RescaleMode.nonzero _ csi => hasHenselRootInBall p C m R0 R csi u0
                      | RescaleMode.zero => false).zip choices).find?
                      (fun (q : (PPoly × RescaleMode) × ℕ) => q.1.1 == fi) with
                      | some (_, c) => c | none => 0
                    let diEv := modPolyDeriv (p ^ R) csi u0
                    let diV := valMod p R diEv
                    let diAc := acMod p R m diEv
                    let Mi := (minValTerm (toUPoly fi) k0i).shiftZ 1
                    let ac_ij := (acRoot * modInv p m diAc) % p ^ m
                    let v_ij := VTerm.add (vtRoot.shiftZ 1) (.neg (.add Mi (.const (diV : ℤ))))
                    let (vDiff, acDiff) :=
                      if ch == 0 then (v_ij, ac_ij)
                      else if ch < m then (v_ij, (ac_ij + p ^ ch * w) % p ^ m)
                      else if ch == m then (.vvar 0, (ac_ij + w) % p ^ m)
                      else if ch < 2 * m then (.vvar 0, (w + p ^ (ch - m) * ac_ij) % p ^ m)
                      else (.vvar 0, w)
                    (fi, PolySpec.valAc (.add (.add Mi (.const (diV : ℤ))) vDiff)
                      ((diAc * acDiff) % p ^ m))).2 with
                  | PolySpec.zero => evalPPoly fi (PasForm.consEnv x ρ) = 0
                  | PolySpec.valAc vt ac =>
                    evalPPoly fi (PasForm.consEnv x ρ) ≠ 0 ∧
                      (evalPPoly fi (PasForm.consEnv x ρ)).valuation = evalVTerm (PasForm.consEnv c ρ) ν2 vt ∧
                        padicAC p m (evalPPoly fi (PasForm.consEnv x ρ)) = (ac : ZMod (p ^ m))
                rw [hopt]; dsimp only
                have hgi_αj : gi.eval αj = 0 := by
                  apply Subtype.ext; change ((gi.eval αj : ℤ_[p]) : ℚ_[p]) = 0
                  rw [rescaledPoly_eval, uEval_toUPoly, hroot_i, mul_zero]
                have hαeq : αj = αi := (hαi_lin αj hαj_dist).1.1 hgi_αj
                obtain ⟨hg_ne, hg_val, hg_ac⟩ := (hαi_lin u hu0_dist).2 (hαeq ▸ hu_eq)
                refine ⟨by rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hg_ne, ?_, ?_⟩
                · rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hg_ne,
                    padic_valuation_p_zpow, hg_val, ← hαeq]
                  simp only [Mi_val, evalVTerm, evalVTerm_shiftZ1, ν2, PasForm.consEnv, γ', t'Q]; ring
                · rw [hfx_eq, padicAC_p_zpow_mul m Mi_val hg_ne, hg_ac, ← hαeq, hw_ac, hmod_eq, Nat.cast_mul]
              | some vt_ac =>
                rcases vt_ac with ⟨vtRoot, acRoot⟩
                rw [hopt] at hroot_i
                change match (match opt with
                  | none => (fi, PolySpec.valAc
                      (VTerm.add (VTerm.add (VTerm.shiftZ 1 (minValTerm (toUPoly fi) k0i))
                        (VTerm.const (valMod p R (modPolyDeriv (p ^ R) csi u0) : ℤ))) (VTerm.vvar 0))
                      ((acMod p R m (modPolyDeriv (p ^ R) csi u0) * w) % p ^ m))
                  | some (vtRoot, acRoot) =>
                    let ch := match ((fModes.filter fun (x : PPoly × RescaleMode) =>
                      x.1 != fj && match x.2 with
                      | RescaleMode.nonzero _ csi => hasHenselRootInBall p C m R0 R csi u0
                      | RescaleMode.zero => false).zip choices).find?
                      (fun (q : (PPoly × RescaleMode) × ℕ) => q.1.1 == fi) with
                      | some (_, c) => c | none => 0
                    let diEv := modPolyDeriv (p ^ R) csi u0
                    let diV := valMod p R diEv
                    let diAc := acMod p R m diEv
                    let Mi := (minValTerm (toUPoly fi) k0i).shiftZ 1
                    let ac_ij := (acRoot * modInv p m diAc) % p ^ m
                    let v_ij := VTerm.add (vtRoot.shiftZ 1) (.neg (.add Mi (.const (diV : ℤ))))
                    let (vDiff, acDiff) :=
                      if ch == 0 then (v_ij, ac_ij)
                      else if ch < m then (v_ij, (ac_ij + p ^ ch * w) % p ^ m)
                      else if ch == m then (.vvar 0, (ac_ij + w) % p ^ m)
                      else if ch < 2 * m then (.vvar 0, (w + p ^ (ch - m) * ac_ij) % p ^ m)
                      else (.vvar 0, w)
                    (fi, PolySpec.valAc (.add (.add Mi (.const (diV : ℤ))) vDiff)
                      ((diAc * acDiff) % p ^ m))).2 with
                  | PolySpec.zero => evalPPoly fi (PasForm.consEnv x ρ) = 0
                  | PolySpec.valAc vt ac =>
                    evalPPoly fi (PasForm.consEnv x ρ) ≠ 0 ∧
                      (evalPPoly fi (PasForm.consEnv x ρ)).valuation = evalVTerm (PasForm.consEnv c ρ) ν2 vt ∧
                        padicAC p m (evalPPoly fi (PasForm.consEnv x ρ)) = (ac : ZMod (p ^ m))
                rw [hopt]; dsimp only
                obtain ⟨hfi_xj_ne, hfi_xj_val, hfi_xj_ac⟩ := hroot_i
                have hαj_ne_αi : αj ≠ αi := by
                  intro h0
                  have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mi_val hgei αj
                  have hgi0 : ((gi.eval αj : ℤ_[p]) : ℚ_[p]) = 0 := by rw [h0, hαi_r]; rfl
                  rw [hgi0, uEval_toUPoly] at h1
                  exact hfi_xj_ne ((mul_eq_zero.1 h1.symm).resolve_left (zpow_ne_zero _ padic_p_ne_zero))
                obtain ⟨_, hgi_αj_val, hgi_αj_ac⟩ := (hαi_lin αj hαj_dist).2 hαj_ne_αi
                have hgi_αj_eq : ((gi.eval αj : ℤ_[p]) : ℚ_[p]) =
                    (p : ℚ_[p]) ^ (-Mi_val) * evalPPoly fi (PasForm.consEnv xj ρ) := by
                  have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mi_val hgei αj
                  rwa [uEval_toUPoly] at h1
                set dEv_i := modPolyDeriv (p ^ R) csi u0
                set diV := valMod p R dEv_i
                set diAc := acMod p R m dEv_i
                have hdiAc_unit : diAc ∈ unitsMod p m := by
                  have hnot := padicAC_not_dvd_p (p := p) (m := m) hm hd_ne
                  rw [hd_ac] at hnot
                  have hlt : diAc < p ^ m := Nat.mod_lt _ (pow_pos hp.out.pos m)
                  rw [ZMod.val_natCast_of_lt hlt] at hnot
                  have hm0 : m ≠ 0 := by omega
                  simp only [unitsMod, beq_iff_eq, hm0, ↓reduceIte, List.mem_filter, List.mem_range,
                    bne_iff_ne, ne_eq]
                  exact ⟨hlt, fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)⟩
                have hαdiff_ne : ((αj - αi : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
                  intro h0; exact hαj_ne_αi (sub_eq_zero.1 (Subtype.ext h0))
                have hαdiff_val' : ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation =
                    evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν)) (VTerm.shiftZ 1 vtRoot) +
                      -(evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν))
                          (VTerm.shiftZ 1 (minValTerm (toUPoly fi) k0i)) + (diV : ℤ)) := by
                  have hv1 := congrArg Padic.valuation hgi_αj_eq
                  rw [hgi_αj_val, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hfi_xj_ne,
                    padic_valuation_p_zpow, hfi_xj_val] at hv1
                  simp only [evalVTerm_shiftZ1]
                  change _ = evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vtRoot + -(Mi_val + (diV : ℤ))
                  omega
                have hαdiff_ac : padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p]) =
                    (((acRoot * modInv p m diAc) % p ^ m : ℕ) : ZMod (p ^ m)) := by
                  have hac1 := congrArg (padicAC p m) hgi_αj_eq
                  rw [hgi_αj_ac, padicAC_p_zpow_mul m (-Mi_val) hfi_xj_ne, hfi_xj_ac] at hac1
                  rw [hmod_eq]; push_cast
                  have hinv := modInv_spec (p := p) m diAc hdiAc_unit
                  calc padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p])
                      = 1 * padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p]) := (one_mul _).symm
                    _ = ((diAc : ZMod (p ^ m)) * (modInv p m diAc : ZMod (p ^ m))) *
                          padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p]) := by rw [hinv]
                    _ = ((diAc : ZMod (p ^ m)) * padicAC p m ((αj - αi : ℤ_[p]) : ℚ_[p])) *
                          (modInv p m diAc : ZMod (p ^ m)) := by ring
                    _ = (acRoot : ZMod (p ^ m)) * (modInv p m diAc : ZMod (p ^ m)) := by rw [hac1]
                have hhi' : hasHenselRootInBall p C m R0 R csi u0 = true := hhi
                have hfi_other : (fi, .nonzero k0i csi) ∈ otherHensels := by
                  simp [otherHensels, List.mem_filter, hmem, heq, hhi']
                have hpair_ex : ∃ ch, ((fi, .nonzero k0i csi), ch) ∈ otherHensels.zip choices := by
                  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hfi_other
                  refine ⟨choices[idx]'(by omega), ?_⟩
                  rw [List.mem_iff_getElem]
                  exact ⟨idx, by simp [hch_len]; exact hidx, by simp [hget]⟩
                obtain ⟨ch, hpair_mem⟩ := hpair_ex
                have hother_nodup : ((otherHensels.zip choices).map (fun q => q.1.1)).Nodup := by
                  have hmap : (otherHensels.zip choices).map (fun q => q.1.1) = otherHensels.map Prod.fst := by
                    calc (otherHensels.zip choices).map (fun q => q.1.1)
                        = ((otherHensels.zip choices).map Prod.fst).map Prod.fst := by rw [List.map_map]; rfl
                      _ = otherHensels.map Prod.fst := by rw [List.map_fst_zip (by omega)]
                  rw [hmap]; exact hnodup.sublist (List.Sublist.map _ List.filter_sublist)
                have hfind_pair : (otherHensels.zip choices).find? (fun q => q.1.1 == fi) =
                    some ((fi, .nonzero k0i csi), ch) := by
                  have haux : ∀ (l : List ((PPoly × RescaleMode) × ℕ)),
                      (l.map (fun q => q.1.1)).Nodup → ((fi, .nonzero k0i csi), ch) ∈ l →
                      l.find? (fun q => q.1.1 == fi) = some ((fi, .nonzero k0i csi), ch) := by
                    intro l; induction l with
                    | nil => intro _ h0; simp at h0
                    | cons q tl ihl =>
                      intro hnd hm'; simp only [List.map_cons, List.nodup_cons] at hnd
                      simp only [List.find?]
                      rcases List.mem_cons.1 hm' with rfl | htl
                      · simp
                      · have hne' : q.1.1 ≠ fi := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨_, htl, rfl⟩)
                        have hf : (q.1.1 == fi) = false := by simp [hne']
                        simp only [hf]; exact ihl hnd.2 htl
                  exact haux _ hother_nodup hpair_mem
                have hch_cond := hch_ok (fi, .nonzero k0i csi) ch hpair_mem
                simp only [heq, ↓reduceIte] at hch_cond
                change (match RescaleMode.nonzero k0i csi, opt with
                  | RescaleMode.nonzero k0i csi, some (vtRoot, acRoot) =>
                    let diEv := modPolyDeriv (p ^ R) csi u0
                    let diV := valMod p R diEv
                    let diAc := acMod p R m diEv
                    let Mi := (minValTerm (toUPoly fi) k0i).shiftZ 1
                    let v_ij := VTerm.add (vtRoot.shiftZ 1) (.neg (.add Mi (.const (diV : ℤ))))
                    let ac_ij := (acRoot * modInv p m diAc) % p ^ m
                    if ch == 0 then
                      PasForm.atom (.vle (.add v_ij (.const (m : ℤ))) (.vvar 0))
                    else if ch < m then
                      let rhs := VTerm.add v_ij (.const (ch : ℤ))
                      simpAnd (PasForm.atom (.vle rhs (.vvar 0))) (PasForm.atom (.vle (.vvar 0) rhs))
                    else if ch == m then
                      if (ac_ij + w) % p == 0 then PasForm.falsum
                      else simpAnd (PasForm.atom (.vle v_ij (.vvar 0))) (PasForm.atom (.vle (.vvar 0) v_ij))
                    else if ch < 2 * m then
                      let rhs := VTerm.add (.vvar 0) (.const ((ch - m : ℕ) : ℤ))
                      simpAnd (PasForm.atom (.vle rhs v_ij)) (PasForm.atom (.vle v_ij rhs))
                    else
                      PasForm.atom (.vle (.add (.vvar 0) (.const (m : ℤ))) v_ij)
                  | _, _ => PasForm.tru).eval (PasForm.consEnv c ρ) ν2 at hch_cond
                rw [hopt] at hch_cond; dsimp only at hch_cond
                have huαi_split : ((u - αi : ℤ_[p]) : ℚ_[p]) = ((αj - αi : ℤ_[p]) : ℚ_[p]) + t'Q := by
                  simp [t'Q]
                have huαi_ok : ((u - αi : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
                    ((u - αi : ℤ_[p]) : ℚ_[p]).valuation =
                      evalVTerm (PasForm.consEnv c ρ) ν2
                        (if ch == 0 then VTerm.add (vtRoot.shiftZ 1)
                            (.neg (.add ((minValTerm (toUPoly fi) k0i).shiftZ 1) (.const (diV : ℤ))))
                          else if ch < m then VTerm.add (vtRoot.shiftZ 1)
                            (.neg (.add ((minValTerm (toUPoly fi) k0i).shiftZ 1) (.const (diV : ℤ))))
                          else .vvar 0) ∧
                    padicAC p m ((u - αi : ℤ_[p]) : ℚ_[p]) =
                      ((if ch == 0 then (acRoot * modInv p m diAc) % p ^ m
                        else if ch < m then ((acRoot * modInv p m diAc) % p ^ m + p ^ ch * w) % p ^ m
                        else if ch == m then ((acRoot * modInv p m diAc) % p ^ m + w) % p ^ m
                        else if ch < 2 * m then (w + p ^ (ch - m) * ((acRoot * modInv p m diAc) % p ^ m)) % p ^ m
                        else w : ℕ) : ZMod (p ^ m)) := by
                  by_cases hch0 : ch = 0
                  · subst hch0
                    simp only [beq_self_eq_true, ↓reduceIte, PasForm.eval, evalPasAtom, evalVTerm,
                      ν2, PasForm.consEnv] at hch_cond ⊢
                    rw [← hαdiff_val'] at hch_cond
                    have hlt : ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation < t'Q.valuation := by omega
                    rw [huαi_split]
                    exact ⟨padic_add_ne_zero_of_val_lt hαdiff_ne ht'_ne hlt,
                      (padic_valuation_add_of_val_lt hαdiff_ne ht'_ne hlt).trans hαdiff_val',
                      (padicAC_add_of_val_ge hm hαdiff_ne ht'_ne (by omega)).trans hαdiff_ac⟩
                  · have hchf : (ch == 0) = false := by simp [hch0]
                    simp only [hchf, Bool.false_eq_true, ↓reduceIte] at hch_cond ⊢
                    by_cases hchm : ch < m
                    · simp only [hchm, ↓reduceIte, eval_simpAnd, PasForm.eval, evalPasAtom, evalVTerm,
                        ν2, PasForm.consEnv] at hch_cond ⊢
                      rw [← hαdiff_val'] at hch_cond
                      have hveq : t'Q.valuation = ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation + ch := by omega
                      have hadd := padic_add_val_ac_of_delta hm hαdiff_ne ht'_ne hαdiff_ac hw_ac hveq
                        (fun h => absurd h hch0)
                      rw [huαi_split]
                      exact ⟨hadd.1, hadd.2.1.trans hαdiff_val', hadd.2.2⟩
                    · simp only [hchm, ↓reduceIte] at hch_cond ⊢
                      by_cases hcheqm : ch = m
                      · rw [hcheqm] at hch_cond ⊢
                        simp only [beq_self_eq_true, ↓reduceIte] at hch_cond ⊢
                        split_ifs at hch_cond with hcancel
                        · exact False.elim hch_cond
                        · simp only [eval_simpAnd, PasForm.eval, evalPasAtom, evalVTerm, ν2,
                            PasForm.consEnv] at hch_cond
                          rw [← hαdiff_val'] at hch_cond
                          have hveq : t'Q.valuation = ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation + (0 : ℕ) := by omega
                          have hnc : (0 : ℕ) = 0 → ((acRoot * modInv p m diAc) % p ^ m + w) % p ≠ 0 :=
                            fun _ h0 => hcancel (beq_iff_eq.2 h0)
                          have hadd := padic_add_val_ac_of_delta hm hαdiff_ne ht'_ne hαdiff_ac hw_ac hveq hnc
                          rw [huαi_split]
                          refine ⟨hadd.1, ?_, ?_⟩
                          · rw [hadd.2.1]; simp only [evalVTerm, ν2, PasForm.consEnv, γ']; omega
                          · simpa using hadd.2.2
                      · have hchmf : (ch == m) = false := by simp [hcheqm]
                        simp only [hchmf, Bool.false_eq_true, ↓reduceIte] at hch_cond ⊢
                        by_cases hch2m : ch < 2 * m
                        · simp only [hch2m, ↓reduceIte, eval_simpAnd, PasForm.eval, evalPasAtom,
                            evalVTerm, ν2, PasForm.consEnv] at hch_cond ⊢
                          rw [← hαdiff_val'] at hch_cond
                          have hveq : ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation =
                              t'Q.valuation + ((ch - m : ℕ) : ℤ) := by omega
                          have hadd := padic_add_val_ac_of_delta hm ht'_ne hαdiff_ne hw_ac hαdiff_ac hveq
                            (fun h => by omega)
                          rw [huαi_split, add_comm]
                          exact ⟨hadd.1, by rw [hadd.2.1], hadd.2.2⟩
                        · simp only [hch2m, ↓reduceIte, PasForm.eval, evalPasAtom, evalVTerm,
                            ν2, PasForm.consEnv] at hch_cond ⊢
                          rw [← hαdiff_val'] at hch_cond
                          have hlt : t'Q.valuation < ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation := by omega
                          rw [huαi_split, add_comm]
                          exact ⟨padic_add_ne_zero_of_val_lt ht'_ne hαdiff_ne hlt,
                            padic_valuation_add_of_val_lt ht'_ne hαdiff_ne hlt,
                            (padicAC_add_of_val_ge hm ht'_ne hαdiff_ne (by omega)).trans hw_ac⟩
                have hu_ne_αi : u ≠ αi := fun h0 => huαi_ok.1 (by simp [h0])
                obtain ⟨hg_ne, hg_val, hg_ac⟩ := (hαi_lin u hu0_dist).2 hu_ne_αi
                have hfind_pair' : ((fModes.filter fun (x : PPoly × RescaleMode) =>
                    x.1 != fj && match x.2 with
                    | RescaleMode.nonzero _ csi => hasHenselRootInBall p C m R0 R csi u0
                    | RescaleMode.zero => false).zip choices).find?
                    (fun (q : (PPoly × RescaleMode) × ℕ) => q.1.1 == fi) =
                    some ((fi, .nonzero k0i csi), ch) := hfind_pair
                simp only [hfind_pair']
                refine ⟨by rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hg_ne, ?_, ?_⟩
                · rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hg_ne,
                    padic_valuation_p_zpow, hg_val, huαi_ok.2.1]
                  simp only [evalVTerm, evalVTerm_shiftZ1, ν2, Mi_val]
                  split_ifs <;> ring
                · rw [hfx_eq, padicAC_p_zpow_mul m Mi_val hg_ne, hg_ac, huαi_ok.2.2, hmod_eq]
                  split_ifs <;> simp only [Nat.cast_mul]
            · -- `f_i` is `isConstInBall`:
              simp only [hhi, Bool.false_eq_true, ↓reduceIte]
              have hci : isConstInBall p C m R0 R csi u0 = true :=
                (hclass fi k0i csi hmem).resolve_left hhi
              have hconst := isConstInBall_spec hm (by omega) (by omega) (by omega) gi csi u0 hcoeffi hci
                αj u hαj_dist hu_dist_αj
              have hfx_ne : evalPPoly fi (PasForm.consEnv x ρ) ≠ 0 := by
                rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hconst.2.1
              have hfxj_eq : evalPPoly fi (PasForm.consEnv xj ρ) =
                  (p : ℚ_[p]) ^ Mi_val * ((gi.eval αj : ℤ_[p]) : ℚ_[p]) := by
                have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mi_val hgei αj
                rw [← uEval_toUPoly, h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel,
                  zpow_zero, one_mul]
              have hfxj_ne : evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 := by
                rw [hfxj_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hconst.1
              cases hopt : opt with
              | none => rw [hopt] at hroot_i; exact absurd hroot_i hfxj_ne
              | some vt_ac =>
                rcases vt_ac with ⟨vtRoot, acRoot⟩
                rw [hopt] at hroot_i
                change match (match opt with
                  | none => (fi, PolySpec.zero)
                  | some (vt, ac) => (fi, PolySpec.valAc (VTerm.shiftZ 1 vt) ac)).2 with
                  | PolySpec.zero => evalPPoly fi (PasForm.consEnv x ρ) = 0
                  | PolySpec.valAc vt ac =>
                    evalPPoly fi (PasForm.consEnv x ρ) ≠ 0 ∧
                      (evalPPoly fi (PasForm.consEnv x ρ)).valuation = evalVTerm (PasForm.consEnv c ρ) ν2 vt ∧
                        padicAC p m (evalPPoly fi (PasForm.consEnv x ρ)) = (ac : ZMod (p ^ m))
                rw [hopt]; dsimp only
                refine ⟨hfx_ne, ?_, ?_⟩
                · have hval_xj : (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
                      Mi_val + ((gi.eval αj : ℤ_[p]) : ℚ_[p]).valuation := by
                    rw [hfxj_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hconst.1,
                      padic_valuation_p_zpow]
                  rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hconst.2.1,
                    padic_valuation_p_zpow, hconst.2.2.1, ← hval_xj, hroot_i.2.1, evalVTerm_shiftZ1]
                · rw [hfx_eq, padicAC_p_zpow_mul m Mi_val hconst.2.1, hconst.2.2.2,
                    ← padicAC_p_zpow_mul m Mi_val hconst.1, ← hfxj_eq, hroot_i.2.2]
  · -- ========================================================================
    -- CASE 2A: `u` is NOT within `p^{-R1}` of ANY Hensel root!
    -- Witness `u3 = (toZModPow R u).val ∈ unitsMod p R` in `branchA`!
    -- ========================================================================
    left
    set u3 := (PadicInt.toZModPow R u).val
    have hu3_mem : u3 ∈ unitsMod p R := toZModPow_val_mem_unitsMod R (by omega) u hu_norm
    have hu3_dist : ‖u - (u3 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R : ℤ)) := by
      apply norm_sub_le_of_toZModPow_eq
      rw [map_natCast, ZMod.natCast_zmod_val]
    rw [eval_simpBigOr]
    refine ⟨_, List.mem_map.2 ⟨u3, hu3_mem, rfl⟩, ?_⟩
    unfold concreteUnitBranch
    dsimp only
    -- Show `∀ (f, .nonzero k0 cs) ∈ fModes, valMod p R (modPolyEval (p ^ R) cs u3) + m ≤ R`!
    have hallOk_spec : ∀ f k0 cs (hmem : (f, RescaleMode.nonzero k0 cs) ∈ fModes),
        valMod p R (modPolyEval (p ^ R) cs u3) + m ≤ R := by
      intro f k0 cs hmem
      obtain ⟨_, hge, hcoeff⟩ := modeCond_sound R (toUPoly f) (.nonzero k0 cs) c ρ γ ν
        (hfModes_ok f (.nonzero k0 cs) hmem) (hcs_len f k0 cs hmem).2
      set Mf := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly f) k0)
      set gf := rescaledPoly (toUPoly f) c ρ γ Mf hge
      have hgfu_lt : ((gf.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
          ((gf.eval u : ℤ_[p]) : ℚ_[p]).valuation < (C + R1 : ℤ) := by
        rcases hclass f k0 cs hmem with hhi | hci
        · obtain ⟨hd_ne, hd_val, _, α, hα_r, hα_d, hα_lin⟩ :=
            hasHenselRootInBall_spec hm (by omega) (by omega) gf cs u0 hcoeff hhi
          have hu_far : (p : ℝ) ^ (-(R1 : ℤ)) < ‖u - α‖ := by
            by_contra hle; push_neg at hle
            have hα_froot : evalPPoly f (PasForm.consEnv (c + (p : ℚ_[p]) ^ γ * (α : ℚ_[p])) ρ) = 0 := by
              have h1 := rescaledPoly_eval (toUPoly f) c ρ γ Mf hge α
              rw [hα_r] at h1
              rw [← uEval_toUPoly]
              exact (mul_eq_zero.1 h1.symm).resolve_left (zpow_ne_zero _ padic_p_ne_zero)
            exact hnear ⟨f, k0, cs, hmem, hhi, α, hα_d, hα_froot, hle⟩
          have hu_ne : u ≠ α := by
            intro h0; rw [h0, sub_self, norm_zero] at hu_far
            exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (-(R1 : ℤ))) hu_far
          obtain ⟨hg_ne, hg_val, _⟩ := (hα_lin u hu0_dist).2 hu_ne
          have hval_lt : ((u - α : ℤ_[p]) : ℚ_[p]).valuation < (R1 : ℤ) := by
            have hne0 : ((u - α : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h0 => hu_ne (sub_eq_zero.1 (Subtype.ext h0))
            change (p : ℝ) ^ (-(R1 : ℤ)) < ‖((u - α : ℤ_[p]) : ℚ_[p])‖ at hu_far
            rw [Padic.norm_eq_zpow_neg_valuation hne0] at hu_far
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
            have := (zpow_lt_zpow_iff_right₀ hp1).1 hu_far; omega
          have hd_le : valMod p R (modPolyDeriv (p ^ R) cs u0) ≤ C := by
            unfold hasHenselRootInBall at hhi
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hhi
            exact hhi.1
          exact ⟨hg_ne, by omega⟩
        · -- `isConstInBall`: `v(gf(u)) < 2 * C + m < C + R1`!
          have hconst := isConstInBall_spec hm rfl rfl (by omega : 2 * C + 2 * m ≤ R)
            gf cs u0 hcoeff hci u u hu0_dist (by simp; positivity)
          -- Also `v(gf(u)) < 2 * C + m` from `isConstInBall` at `u1 = (toZModPow (2*C+m) u).val`!
          set N1 := 2 * C + m
          set u1 := (PadicInt.toZModPow N1 u).val
          have hu1_lt : u1 < p ^ N1 := ZMod.val_lt _
          have hu1_mod : u1 % p ^ R0 = u0 % p ^ R0 := by
            have h1 : PadicInt.toZModPow R0 u = (u1 : ZMod (p ^ R0)) := by
              rw [← PadicInt.cast_toZModPow R0 N1 (by omega) u]
              have hv : ((u1 : ZMod (p ^ N1))) = PadicInt.toZModPow N1 u := ZMod.natCast_zmod_val _
              rw [← hv, ZMod.cast_natCast (pow_dvd_pow p (by omega))]
            have h2 : PadicInt.toZModPow R0 u = (u0 : ZMod (p ^ R0)) := (ZMod.natCast_zmod_val _).symm
            have h3 : (u1 : ZMod (p ^ R0)) = (u0 : ZMod (p ^ R0)) := h1.symm.trans h2
            rw [ZMod.natCast_eq_natCast_iff] at h3
            exact h3
          have hci_u1 := List.all_eq_true.1 hci u1 (List.mem_range.2 hu1_lt)
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, hu1_mod, not_true_eq_false,
            false_or] at hci_u1
          have hmod_u1 := toZModPow_poly_eval (p := p) R gf cs u1 hcoeff
          have hu1_ne0 : modPolyEval (p ^ R) cs u1 % p ^ R ≠ 0 := by
            intro h0; have : valMod p R (modPolyEval (p ^ R) cs u1) = R := by simp [valMod, h0]
            omega
          have hgu1 := (padic_val_ac_of_toZModPow (p := p) R m (modPolyEval (p ^ R) cs u1)
            hm (gf.eval (u1 : ℤ_[p])) hmod_u1).2 hu1_ne0
          have hu1_dist_u : ‖u - (u1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(N1 : ℤ)) := by
            apply norm_sub_le_of_toZModPow_eq
            rw [map_natCast, ZMod.natCast_zmod_val]
          have hdiff : ‖((gf.eval u : ℤ_[p]) : ℚ_[p]) - ((gf.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ <
              ‖((gf.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ := by
            refine lt_of_le_of_lt (le_trans (padic_poly_eval_sub_norm_le gf u (u1 : ℤ_[p])) hu1_dist_u) ?_
            rw [Padic.norm_eq_zpow_neg_valuation hgu1.1, hgu1.2.1]
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
            rw [zpow_lt_zpow_iff_right₀ hp1]; omega
          have hnorm : ‖((gf.eval u : ℤ_[p]) : ℚ_[p])‖ = ‖((gf.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ := by
            have hsp : ((gf.eval u : ℤ_[p]) : ℚ_[p]) = ((gf.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) +
                (((gf.eval u : ℤ_[p]) : ℚ_[p]) - ((gf.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) := by ring
            conv_lhs => rw [hsp]; exact padic_norm_add_eq_left hdiff
          rw [Padic.norm_eq_zpow_neg_valuation hconst.1,
            Padic.norm_eq_zpow_neg_valuation hgu1.1] at hnorm
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
          have hveq := zpow_right_injective₀ (by positivity) (ne_of_gt hp1) hnorm
          exact ⟨hconst.1, by omega⟩
      -- Transfer `v(gf(u)) < C + R1 = 3C + 2m = R - m` to `v(gf(u3)) = v(gf(u)) ≤ R - m`:
      have hdiff3 : ‖((gf.eval (u3 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) - ((gf.eval u : ℤ_[p]) : ℚ_[p])‖ <
          ‖((gf.eval u : ℤ_[p]) : ℚ_[p])‖ := by
        have h1 := padic_poly_eval_sub_norm_le gf (u3 : ℤ_[p]) u
        have h2 : ‖((u3 : ℤ_[p]) : ℚ_[p]) - (u : ℚ_[p])‖ = ‖u - (u3 : ℤ_[p])‖ := norm_sub_rev _ _
        rw [h2] at h1
        refine lt_of_le_of_lt (le_trans h1 hu3_dist) ?_
        rw [Padic.norm_eq_zpow_neg_valuation hgfu_lt.1]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
        rw [zpow_lt_zpow_iff_right₀ hp1]; omega
      have hgf3_ne : ((gf.eval (u3 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg] at hdiff3; exact lt_irrefl _ hdiff3
      have hgf3_val : ((gf.eval (u3 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation =
          ((gf.eval u : ℤ_[p]) : ℚ_[p]).valuation := by
        have hsp : ((gf.eval (u3 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = ((gf.eval u : ℤ_[p]) : ℚ_[p]) +
            (((gf.eval (u3 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) - ((gf.eval u : ℤ_[p]) : ℚ_[p])) := by ring
        have hnorm : ‖((gf.eval (u3 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ = ‖((gf.eval u : ℤ_[p]) : ℚ_[p])‖ := by
          conv_lhs => rw [hsp]; exact padic_norm_add_eq_left hdiff3
        rw [Padic.norm_eq_zpow_neg_valuation hgf3_ne,
          Padic.norm_eq_zpow_neg_valuation hgfu_lt.1] at hnorm
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
        have heq := zpow_right_injective₀ (by positivity) (ne_of_gt hp1) hnorm
        omega
      have hmod3 := toZModPow_poly_eval (p := p) R gf cs u3 hcoeff
      have hv3 := valMod_lt_of_toZModPow_val_lt (gf.eval (u3 : ℤ_[p]))
        (modPolyEval (p ^ R) cs u3) hmod3 hgf3_ne (by omega)
      omega
    have hallOk : (fModes.all fun (x : PPoly × RescaleMode) => match x.2 with
        | .zero => true
        | .nonzero _ cs => decide (valMod p R (modPolyEval (p ^ R) cs u3) + m ≤ R)) = true := by
      rw [List.all_eq_true]
      rintro ⟨f, md⟩ hmem
      cases md with
      | zero => rfl
      | nonzero k0 cs => exact decide_eq_true (hallOk_spec f k0 cs hmem)
    change (if (!fModes.all fun (x : PPoly × RescaleMode) => match x.2 with
        | .zero => true
        | .nonzero _ cs => decide (valMod p R (modPolyEval (p ^ R) cs u3) + m ≤ R)) = true
      then PasForm.falsum else _).eval _ _
    rw [hallOk]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine (substForm_iff 1 m _ φ hqf (le_refl m) x ρ (PasForm.consEnv c ρ) ν
      (PasForm.consEnv γ ν) (fun _ => rfl) ?_).2 hφ
    intro f hf
    obtain ⟨md, hmem⟩ := hcov f hf
    rw [lookupSpec_map_of_mem hnodup _ (fun q _ => by
      rcases q with ⟨q1, q2⟩; cases q2 <;> rfl) hmem]
    cases md with
    | zero =>
      have h0 := modeCond_sound R (toUPoly f) .zero c ρ γ ν (hfModes_ok f .zero hmem)
      rw [← uEval_toUPoly, hx_eq]; exact h0 ((p : ℚ_[p]) ^ γ * (u : ℚ_[p]))
    | nonzero k0 cs =>
      dsimp only
      obtain ⟨_, hge, hcoeff⟩ := modeCond_sound R (toUPoly f) (.nonzero k0 cs) c ρ γ ν
        (hfModes_ok f (.nonzero k0 cs) hmem) (hcs_len f k0 cs hmem).2
      set Mf := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly f) k0)
      set gf := rescaledPoly (toUPoly f) c ρ γ Mf hge
      have hok := hallOk_spec f k0 cs hmem
      have hmod3 := toZModPow_poly_eval (p := p) R gf cs u3 hcoeff
      have h3_ne0 : modPolyEval (p ^ R) cs u3 % p ^ R ≠ 0 := by
        intro h0; have : valMod p R (modPolyEval (p ^ R) cs u3) = R := by simp [valMod, h0]
        omega
      have hg3 := (padic_val_ac_of_toZModPow (p := p) R m (modPolyEval (p ^ R) cs u3)
        hm (gf.eval (u3 : ℤ_[p])) hmod3).2 h3_ne0
      have hconst := padic_const_ball (p := p) gf (u3 : ℤ_[p]) u (k := R) hm hu3_dist
        hg3.1 (by rw [hg3.2.1]; omega)
      have hfx_eq : evalPPoly f (PasForm.consEnv x ρ) =
          (p : ℚ_[p]) ^ Mf * ((gf.eval u : ℤ_[p]) : ℚ_[p]) := by
        have h1 := rescaledPoly_eval (toUPoly f) c ρ γ Mf hge u
        rw [← hx_eq, uEval_toUPoly] at h1
        rw [h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel, zpow_zero, one_mul]
      refine ⟨by rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hconst.1, ?_, ?_⟩
      · rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hconst.1,
          padic_valuation_p_zpow, hconst.2.1, hg3.2.1]
        simp only [evalVTerm, Mf]; rfl
      · rw [hfx_eq, padicAC_p_zpow_mul m Mf hconst.1, hconst.2.2, hg3.2.2 hok]

/-! ### Section 4: Full QE Correctness (`elimExK_iff`, `elimAll_iff`, `decidePas_iff`) -/

theorem elimExK_iff : ∀ (d : ℕ) (φ : PasForm),
    φ.isQF → φ.maxPolyLen ≤ d + 1 →
    ∀ (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ),
      (elimExK p d φ).eval ρ ν ↔ ∃ x : ℚ_[p], φ.eval (PasForm.consEnv x ρ) ν := by
  intro d
  induction d with
  | zero =>
    intro φ hqf hdeg ρ ν
    unfold elimExK
    constructor
    · intro h; exact ⟨0, (eval_formAt0 φ hqf ρ ν).1 h⟩
    · rintro ⟨x, hx⟩
      exact (eval_formAt0_of_deg0 φ hqf (fun f hf => le_trans (PasForm.length_toUPoly_le_maxPolyLen hf) hdeg) x ρ ν).2 hx
  | succ d ih =>
    intro φ hqf hdeg ρ ν
    unfold elimExK
    set Fs := φ.polys.dedup
    set centers := lowPolys d Fs
    set offC := offCenterCond p d φ
    have hoffC_qf : offC.isQF := offCenterCond_isQF p d φ
    -- Helper: `ψh` for `h ∈ centers` has `isQF` and `maxPolyLen ≤ d + 1`!
    have hψ_spec : ∀ (χ : PasForm) (h : PUPoly), h ∈ centers →
        (simpBigAnd [PasForm.atom (.eq0 (ofUPoly h)),
          PasForm.not (PasForm.atom (.eq0 (ppolyShift (uLeadCoeff h)))),
          redFormModH p h χ]).isQF ∧
        (simpBigAnd [PasForm.atom (.eq0 (ofUPoly h)),
          PasForm.not (PasForm.atom (.eq0 (ppolyShift (uLeadCoeff h)))),
          redFormModH p h χ]).maxPolyLen ≤ d + 1 := by
      intro χ h hh
      have hh_len : 2 ≤ h.length ∧ h.length ≤ d + 1 := by
        unfold centers lowPolys at hh
        simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hh
        exact hh.2
      have hqf_ψ : (simpBigAnd [PasForm.atom (.eq0 (ofUPoly h)),
          PasForm.not (PasForm.atom (.eq0 (ppolyShift (uLeadCoeff h)))),
          redFormModH p h χ]).isQF := by
        apply simpBigAnd_isQF
        intro ξ hξ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
        rcases hξ with rfl | rfl | rfl
        · simp [PasForm.isQF]
        · simp [PasForm.not, PasForm.isQF]
        · exact redFormModH_isQF _ _ _
      refine ⟨hqf_ψ, ?_⟩
      -- Every polynomial in `simpBigAnd [a, b, c]` has `(toUPoly f).length ≤ d + 1`:
      have hmpl_append : ∀ ps qs : List PPoly,
          maxPolyLenList (ps ++ qs) = max (maxPolyLenList ps) (maxPolyLenList qs) := by
        intro ps qs; induction ps with
        | nil => simp [maxPolyLenList]
        | cons a tl ih => simp [maxPolyLenList, ih, Nat.max_assoc]
      have hmax_le : ∀ ψ₁ ψ₂ : PasForm, (simpAnd ψ₁ ψ₂).maxPolyLen ≤ max ψ₁.maxPolyLen ψ₂.maxPolyLen := by
        intro ψ₁ ψ₂; unfold simpAnd
        split <;> simp [PasForm.maxPolyLen, PasForm.and, PasForm.not, PasForm.tru, PasForm.polys,
          maxPolyLenList, hmpl_append] <;> omega
      have h1 : (PasForm.atom (.eq0 (ofUPoly h))).maxPolyLen ≤ d + 1 := by
        have : (toUPoly (ofUPoly h)).length ≤ h.length := ofUPoly_toUPoly_length_le h
        simp only [PasForm.maxPolyLen, PasForm.polys, PasAtom.polys, maxPolyLenList]; omega
      have h2 : (PasForm.not (PasForm.atom (.eq0 (ppolyShift (uLeadCoeff h))))).maxPolyLen ≤ d + 1 := by
        have : (toUPoly (ppolyShift (uLeadCoeff h))).length ≤ 1 := toUPoly_ppolyShift_length_le _
        simp only [PasForm.not, PasForm.maxPolyLen, PasForm.polys, PasAtom.polys, maxPolyLenList,
          List.append_nil]; omega
      have h3 : (redFormModH p h χ).maxPolyLen ≤ d + 1 := by
        have hlt := redFormModH_maxPolyLen_lt p h (by omega) χ
        have haux : ∀ (ps : List PPoly), (∀ f ∈ ps, (toUPoly f).length ≤ d + 1) →
            maxPolyLenList ps ≤ d + 1 := by
          intro ps; induction ps with
          | nil => intro _; simp [maxPolyLenList]
          | cons a tl ihp =>
            intro hall; simp only [maxPolyLenList]
            exact max_le (hall a List.mem_cons_self)
              (ihp (fun f hf => hall f (List.mem_cons_of_mem _ hf)))
        exact haux _ (fun f hf => le_of_lt (lt_of_lt_of_le (hlt f hf) hh_len.2))
      -- Unfold `simpBigAnd` on the 3-element list:
      change (simpAnd (PasForm.atom (.eq0 (ofUPoly h)))
        (simpAnd (PasForm.not (PasForm.atom (.eq0 (ppolyShift (uLeadCoeff h)))))
          (simpAnd (redFormModH p h χ) PasForm.tru))).maxPolyLen ≤ d + 1
      have htru : PasForm.tru.maxPolyLen = 0 := rfl
      have := hmax_le (redFormModH p h χ) PasForm.tru
      have := hmax_le (PasForm.not (PasForm.atom (.eq0 (ppolyShift (uLeadCoeff h)))))
        (simpAnd (redFormModH p h χ) PasForm.tru)
      have := hmax_le (PasForm.atom (.eq0 (ofUPoly h)))
        (simpAnd (PasForm.not (PasForm.atom (.eq0 (ppolyShift (uLeadCoeff h)))))
          (simpAnd (redFormModH p h χ) PasForm.tru))
      omega
    constructor
    · -- SOUNDNESS:
      intro h
      rw [eval_simpBigOr] at h
      rcases h with ⟨_, hmem, hbr⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · -- Branch 0 (`x = 0`):
        exact ⟨0, (eval_formAt0 φ hqf ρ ν).1 hbr⟩
      · -- Branch 1 (`x = c` root of `h ∈ centers`):
        rw [eval_simpBigOr] at hbr
        rcases hbr with ⟨_, hm', hel⟩
        rcases List.mem_map.1 hm' with ⟨h, hh_mem, rfl⟩
        have hsp := hψ_spec φ h hh_mem
        rw [ih _ hsp.1 hsp.2] at hel
        obtain ⟨x, hx⟩ := hel
        rw [eval_simpBigAnd] at hx
        have hx0 : uEval h x ρ = 0 := by
          simpa [PasForm.eval, evalPasAtom, evalPPoly_ofUPoly] using hx _ List.mem_cons_self
        have hxlc : evalPPoly (uLeadCoeff h) ρ ≠ 0 := by
          simpa [PasForm.not, PasForm.eval, evalPasAtom, evalPPoly_ppolyShift] using
            hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hne_h : h ≠ [] := by intro h0; subst h0; simp [uLeadCoeff, ppolyZero, evalPPoly] at hxlc
        have hxred := hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact ⟨x, (redFormModH_iff h hne_h φ hqf x ρ ν hx0 hxlc).1 hxred⟩
      · -- Branch 2.0 (`c = 0`, `∃ γ`):
        obtain ⟨γ, hγ⟩ := hbr
        rw [eval_formAt0 offC hoffC_qf] at hγ
        exact offCenterCond_sound d φ hqf 0 ρ γ ν hγ
      · -- Branch 2.1 (`c` root of `h ∈ centers`, `∃ γ`):
        rw [eval_simpBigOr] at hbr
        rcases hbr with ⟨_, hm', hel⟩
        rcases List.mem_map.1 hm' with ⟨h, hh_mem, rfl⟩
        obtain ⟨γ, hγ⟩ := hel
        have hsp := hψ_spec offC h hh_mem
        rw [ih _ hsp.1 hsp.2] at hγ
        obtain ⟨c, hc⟩ := hγ
        rw [eval_simpBigAnd] at hc
        have hc0 : uEval h c ρ = 0 := by
          simpa [PasForm.eval, evalPasAtom, evalPPoly_ofUPoly] using hc _ List.mem_cons_self
        have hclc : evalPPoly (uLeadCoeff h) ρ ≠ 0 := by
          simpa [PasForm.not, PasForm.eval, evalPasAtom, evalPPoly_ppolyShift] using
            hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hne_h : h ≠ [] := by intro h0; subst h0; simp [uLeadCoeff, ppolyZero, evalPPoly] at hclc
        have hcred := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hoff := (redFormModH_iff h hne_h offC hoffC_qf c ρ (PasForm.consEnv γ ν) hc0 hclc).1 hcred
        exact offCenterCond_sound d φ hqf c ρ γ ν hoff
    · -- COMPLETENESS:
      rintro ⟨x, hx⟩
      classical
      -- Build the finite nonempty set `S` of candidate centers `{0} ∪ ⋃_{h ∈ centers, lc(h) ≠ 0} roots(h)`:
      let rootFinset (h : PUPoly) : Finset ℚ_[p] :=
        if evalPPoly (uLeadCoeff h) ρ = 0 then ∅ else (uPolyOf h ρ).roots.toFinset
      set S : Finset ℚ_[p] := insert 0 (centers.toFinset.biUnion rootFinset)
      have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
      obtain ⟨c, hc_mem, hc_min⟩ := S.exists_min_image (fun α => ‖x - α‖) hSne
      have hclose : ∀ h ∈ centers, evalPPoly (uLeadCoeff h) ρ ≠ 0 →
          ∀ α : ℚ_[p], uEval h α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖ := by
        intro h hh hlc α hα
        apply hc_min α
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨h, List.mem_toFinset.2 hh, ?_⟩
        simp only [rootFinset, hlc, ↓reduceIte, Multiset.mem_toFinset,
          Polynomial.mem_roots (uPolyOf_ne_zero_of_lc h ρ hlc), Polynomial.IsRoot.def, uPolyOf_eval]
        exact hα
      rw [eval_simpBigOr]
      rcases Finset.mem_insert.1 hc_mem with rfl | hc_root
      · -- `c = 0`:
        by_cases hx0 : x = 0
        · subst hx0
          refine ⟨_, List.mem_cons_self, (eval_formAt0 φ hqf ρ ν).2 hx⟩
        · -- `x ≠ 0`, witness Branch 2.0 (`c = 0`, `γ = (x - 0).valuation`):
          refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          refine ⟨(x - 0).valuation, (eval_formAt0 offC hoffC_qf ρ (PasForm.consEnv (x - 0).valuation ν)).2 ?_⟩
          exact offCenterCond_complete d φ hqf hdeg 0 x ρ ν hx0 hx hclose
      · -- `c` is a root of some `h ∈ centers` with `lc(h) ≠ 0`:
        rw [Finset.mem_biUnion] at hc_root
        obtain ⟨h, hh_fin, hc_in⟩ := hc_root
        have hh_mem : h ∈ centers := List.mem_toFinset.1 hh_fin
        have hlc : evalPPoly (uLeadCoeff h) ρ ≠ 0 := by
          intro h0; simp [rootFinset, h0] at hc_in
        have hne_h : h ≠ [] := by intro h0; subst h0; simp [uLeadCoeff, ppolyZero, evalPPoly] at hlc
        simp only [rootFinset, hlc, ↓reduceIte, Multiset.mem_toFinset,
          Polynomial.mem_roots (uPolyOf_ne_zero_of_lc h ρ hlc), Polynomial.IsRoot.def,
          uPolyOf_eval] at hc_in
        by_cases hxc : x = c
        · -- `x = c`, witness Branch 1!
          subst hxc
          refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [eval_simpBigOr]
          refine ⟨_, List.mem_map.2 ⟨h, hh_mem, rfl⟩, ?_⟩
          have hsp := hψ_spec φ h hh_mem
          rw [ih _ hsp.1 hsp.2]
          refine ⟨x, ?_⟩
          rw [eval_simpBigAnd]
          intro ψ hψ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl | rfl
          · simpa [PasForm.eval, evalPasAtom, evalPPoly_ofUPoly] using hc_in
          · simpa [PasForm.not, PasForm.eval, evalPasAtom, evalPPoly_ppolyShift] using hlc
          · exact (redFormModH_iff h hne_h φ hqf x ρ ν hc_in hlc).2 hx
        · -- `x ≠ c`, witness Branch 2.1!
          refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
          rw [eval_simpBigOr]
          refine ⟨_, List.mem_map.2 ⟨h, hh_mem, rfl⟩, ?_⟩
          refine ⟨(x - c).valuation, ?_⟩
          have hsp := hψ_spec offC h hh_mem
          rw [ih _ hsp.1 hsp.2]
          refine ⟨c, ?_⟩
          rw [eval_simpBigAnd]
          intro ψ hψ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl | rfl
          · simpa [PasForm.eval, evalPasAtom, evalPPoly_ofUPoly] using hc_in
          · simpa [PasForm.not, PasForm.eval, evalPasAtom, evalPPoly_ppolyShift] using hlc
          · exact (redFormModH_iff h hne_h offC hoffC_qf c ρ (PasForm.consEnv (x - c).valuation ν) hc_in hlc).2
              (offCenterCond_complete d φ hqf hdeg c x ρ ν hxc hx hclose)

theorem elimAll_iff (φ : PasForm) :
    ∀ (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ), (elimAll p φ).eval ρ ν ↔ φ.eval ρ ν := by
  induction φ with
  | atom _ | falsum => intro _ _; rfl
  | imp φ ψ ih1 ih2 =>
    intro ρ ν; simp only [elimAll, PasForm.eval, ih1 ρ ν, ih2 ρ ν]
  | exZ φ ih =>
    intro ρ ν
    simp only [elimAll, PasForm.eval]
    rw [elimExZ_iff _ (elimAll_isQF p φ)]
    exact exists_congr fun y => ih ρ (PasForm.consEnv y ν)
  | exK φ ih =>
    intro ρ ν
    simp only [elimAll, PasForm.eval]
    rw [elimAllZ_iff _ (elimExK_isKFree p _ _ (elimAll_isQF p φ))]
    rw [elimExK_iff _ _ (elimAll_isQF p φ) (by omega)]
    exact exists_congr fun x => ih (PasForm.consEnv x ρ) ν

/-- Full soundness and completeness of the computable decision procedure `decidePas`
    for closed `PasForm` sentences over `ℚ_[p]`. -/
theorem decidePas_iff (φ : PasForm) :
    decidePas p φ = true ↔ φ.eval (fun _ => (0 : ℚ_[p])) (fun _ => 0) := by
  unfold decidePas
  rw [evalClosedQF_iff (p := p) (elimAll p φ) (elimAll_isQF p φ), elimAll_iff]

end FODecide.Padic
