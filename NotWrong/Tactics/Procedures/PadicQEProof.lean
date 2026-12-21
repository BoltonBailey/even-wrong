/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.PadicQE

/-!
# `p`-adic Fields — Soundness & Completeness of `elimExK`, `elimAll`, and `decidePas`

Proves:
1. `modeCond_spec` and `exists_modeCond`: exact characterization of `modeCond` via `rescaledPoly`.
2. `padic_hensel_linear_at_root`, `hasHenselRootInBall_spec`, `isConstInBall_spec`.
3. `offCenterCond_sound` & `offCenterCond_complete`.
4. `elimExK_iff`, `elimAll_iff`, and `decidePas_iff`.
-/

@[expose] public section

namespace FODecide.Padic

section QEProofs

variable {p : ℕ} [Fact p.Prime]

/-! ### Section 1: `rescaledPoly` Coefficients and `modeCond` -/

theorem rescaledPoly_coeff (f : PUPoly) (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ M : ℤ)
    (hge : ∀ k < f.length, uEval (uHasseDeriv k f) c ρ = 0 ∨
      M ≤ (uEval (uHasseDeriv k f) c ρ).valuation + k * γ) (k : ℕ) :
    (((rescaledPoly f c ρ γ M hge).coeff k : ℤ_[p]) : ℚ_[p]) =
      if k < f.length then
        (p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k f) c ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)
      else 0 := by
  unfold rescaledPoly
  change (algebraMap ℤ_[p] ℚ_[p]) ((Polynomial.lcoeff ℤ_[p] k) (∑ x ∈ (Finset.range f.length).attach, _)) = _
  rw [map_sum, map_sum]
  by_cases hk : k < f.length
  · simp only [hk, ↓reduceIte]
    have hmem : (⟨k, Finset.mem_range.2 hk⟩ : ↥(Finset.range f.length)) ∈
        (Finset.range f.length).attach := Finset.mem_attach _ _
    rw [Finset.sum_eq_single ⟨k, Finset.mem_range.2 hk⟩]
    · set ak : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k f) c ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ), _⟩
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, if_pos rfl]; rfl
    · intro b _ hne
      have hne' : k ≠ b.1 := fun h => hne (Subtype.ext h.symm)
      set ak : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv b.1 f) c ρ * (p : ℚ_[p]) ^ ((b.1 : ℤ) * γ), _⟩
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp [hne']
    · intro h; exact absurd hmem h
  · simp only [hk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b _
    have hne : k ≠ b.1 := by have := Finset.mem_range.1 b.2; omega
    set ak : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv b.1 f) c ρ * (p : ℚ_[p]) ^ ((b.1 : ℤ) * γ), _⟩
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp [hne]

/-- Soundness of `modeCond p R u md`. -/
theorem modeCond_sound (R : ℕ) (u : PUPoly) (md : RescaleMode)
    (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ : ℤ) (ν : ℕ → ℤ)
    (h : (modeCond p R u md).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν)) :
    match md with
    | .zero => ∀ t : ℚ_[p], uEval u (c + t) ρ = 0
    | .nonzero k0 cs =>
      cs.length = u.length →
      let M := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm u k0)
      uEval (uHasseDeriv k0 u) c ρ ≠ 0 ∧
      ∃ hge : ∀ k < u.length, uEval (uHasseDeriv k u) c ρ = 0 ∨
        M ≤ (uEval (uHasseDeriv k u) c ρ).valuation + k * γ,
        ∀ k, PadicInt.toZModPow R ((rescaledPoly u c ρ γ M hge).coeff k) =
          (cs.getD k 0 : ZMod (p ^ R)) := by
  cases md with
  | zero =>
    intro t
    rw [uEval_taylor]
    apply Finset.sum_eq_zero
    intro k hk
    have hkl : k < u.length := Finset.mem_range.1 hk
    simp only [modeCond, eval_simpBigAnd, List.mem_map, List.mem_range] at h
    have hk0 := h (.atom (.eq0 (ofUPoly (uHasseDeriv k u)))) ⟨k, hkl, rfl⟩
    simp only [PasForm.eval, evalPasAtom, evalPPoly_ofUPoly] at hk0
    rw [hk0, zero_mul]
  | nonzero k0 cs =>
    intro hcs_len
    simp only [modeCond, eval_simpAnd, PasForm.eval_not, PasForm.eval, evalPasAtom,
      evalPPoly_ofUPoly, eval_simpBigAnd, List.mem_map, List.mem_range] at h
    obtain ⟨hk0_ne, hcoeffs⟩ := h
    set M := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm u k0)
    have hspec : ∀ k < u.length,
        ∃ hge_k : uEval (uHasseDeriv k u) c ρ = 0 ∨
          M ≤ (uEval (uHasseDeriv k u) c ρ).valuation + k * γ,
        ∀ (z : ℤ_[p]), ((z : ℤ_[p]) : ℚ_[p]) =
            (p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k u) c ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ) →
          PadicInt.toZModPow R z = (cs.getD k 0 : ZMod (p ^ R)) := by
      intro k hkl
      have hk := hcoeffs _ ⟨k, hkl, rfl⟩
      have hsp := (coeffCondAt_spec (p := p) R (ofUPoly (uHasseDeriv k u)) k (minValTerm u k0)
        (cs.getD k 0) (PasForm.consEnv c ρ) γ ν).1 hk
      simp only [evalPPoly_ofUPoly] at hsp
      obtain ⟨hge_k, hmod_k⟩ := hsp
      refine ⟨hge_k, fun z hz => ?_⟩
      have hzeq : z = ⟨(p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k u) c ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ),
          by rw [← hz]; exact z.2⟩ := Subtype.ext hz
      rw [hzeq]; exact hmod_k
    have hge : ∀ k < u.length, uEval (uHasseDeriv k u) c ρ = 0 ∨
        M ≤ (uEval (uHasseDeriv k u) c ρ).valuation + k * γ := fun k hkl => (hspec k hkl).1
    refine ⟨hk0_ne, hge, fun k => ?_⟩
    by_cases hkl : k < u.length
    · have hcoeff := rescaledPoly_coeff u c ρ γ M hge k
      simp only [hkl, ↓reduceIte] at hcoeff
      exact (hspec k hkl).2 _ hcoeff
    · have hcoeff := rescaledPoly_coeff u c ρ γ M hge k
      simp only [hkl, ↓reduceIte] at hcoeff
      have hz0 : (rescaledPoly u c ρ γ M hge).coeff k = 0 := Subtype.ext hcoeff
      have hget : cs.getD k 0 = 0 := by
        simp [List.getD, List.getElem?_eq_none (by omega : cs.length ≤ k)]
      rw [hz0, map_zero, hget, Nat.cast_zero]

/-- Length invariant for `candModesFor`. -/
theorem candModesFor_cs_len (p R : ℕ) (u : PUPoly) :
    ∀ md ∈ candModesFor p R u,
      match md with
      | .zero => True
      | .nonzero k0 cs => k0 < u.length ∧ cs.length = u.length := by
  intro md hmd
  simp only [candModesFor, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hmd
  rcases hmd with rfl | ⟨k0, hk0, cs, hcs, rfl⟩
  · trivial
  · rw [mem_listProduct] at hcs
    exact ⟨hk0, by simpa using hcs.length_eq⟩

/-- Completeness of `candModesFor` + `modeCond`: for any `u, c, ρ, γ`, some `md ∈ candModesFor p R u`
    satisfies `modeCond p R u md`. -/
theorem exists_modeCond (R : ℕ) (hR : 1 ≤ R) (u : PUPoly)
    (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ : ℤ) (ν : ℕ → ℤ) :
    ∃ md ∈ candModesFor p R u,
      (modeCond p R u md).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) := by
  classical
  by_cases hall0 : ∀ k < u.length, uEval (uHasseDeriv k u) c ρ = 0
  · refine ⟨.zero, List.mem_cons_self, ?_⟩
    simp only [modeCond, eval_simpBigAnd, List.mem_map, List.mem_range]
    rintro _ ⟨k, hkl, rfl⟩
    simp [PasForm.eval, evalPasAtom, evalPPoly_ofUPoly, hall0 k hkl]
  · push Not at hall0
    set S := (Finset.range u.length).filter (fun k => uEval (uHasseDeriv k u) c ρ ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨k, hkl, hkne⟩ := hall0
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hkl, hkne⟩⟩
    obtain ⟨k0, hk0_mem, hk0_min⟩ := S.exists_min_image
      (fun k => (uEval (uHasseDeriv k u) c ρ).valuation + (k : ℤ) * γ) hSne
    have hk0_lt : k0 < u.length := Finset.mem_range.1 (Finset.mem_filter.1 hk0_mem).1
    have hk0_ne : uEval (uHasseDeriv k0 u) c ρ ≠ 0 := (Finset.mem_filter.1 hk0_mem).2
    set M := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm u k0)
    have hM_eq : M = (uEval (uHasseDeriv k0 u) c ρ).valuation + (k0 : ℤ) * γ := by
      simp [M, minValTerm, evalVTerm, evalPPoly_ofUPoly, PasForm.consEnv]
    have hge : ∀ k < u.length, uEval (uHasseDeriv k u) c ρ = 0 ∨
        M ≤ (uEval (uHasseDeriv k u) c ρ).valuation + (k : ℤ) * γ := by
      intro k hkl
      by_cases h0 : uEval (uHasseDeriv k u) c ρ = 0
      · exact Or.inl h0
      · right; rw [hM_eq]; exact hk0_min k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hkl, h0⟩)
    set g := rescaledPoly u c ρ γ M hge
    have hpick : ∀ k < u.length, ∃ r ∈ candResidues p R (k == k0) (ofUPoly (uHasseDeriv k u)),
        PadicInt.toZModPow R (g.coeff k) = (r : ZMod (p ^ R)) := by
      intro k hkl
      have hcoeff := rescaledPoly_coeff u c ρ γ M hge k
      simp only [hkl, ↓reduceIte] at hcoeff
      exact mem_candResidues (k := (k : ℤ)) R hR (k == k0) (ofUPoly (uHasseDeriv k u))
        (PasForm.consEnv c ρ) γ M (by simpa [evalPPoly_ofUPoly] using hge k hkl)
        (fun hbeq => by
          have heq : k = k0 := beq_iff_eq.1 hbeq
          subst heq; simpa [evalPPoly_ofUPoly] using ⟨hk0_ne, hM_eq.symm⟩)
        (g.coeff k) (by simpa [evalPPoly_ofUPoly] using hcoeff)
    choose rf hrf_mem hrf_eq using hpick
    set cs : List ℕ := (List.range u.length).attach.map fun k => rf k.1 (List.mem_range.1 k.2)
    have hcs_getD : ∀ k (hkl : k < u.length), cs.getD k 0 = rf k hkl := by
      intro k hkl
      have hlen : cs.length = u.length := by simp [cs]
      rw [List.getD_eq_getElem _ _ (by omega : k < cs.length)]
      simp [cs]
    have hcs_mem : cs ∈ listProduct ((List.range u.length).map fun k =>
        candResidues p R (k == k0) (ofUPoly (uHasseDeriv k u))) := by
      rw [mem_listProduct]
      have haux : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < u.length),
          List.Forall₂ (fun x s => x ∈ s)
            (l.attach.map fun k => rf k.1 (hl k.1 k.2))
            (l.map fun k => candResidues p R (k == k0) (ofUPoly (uHasseDeriv k u))) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl ihl =>
          intro hl
          simp only [List.attach_cons, List.map_cons, List.map_map]
          refine List.Forall₂.cons (hrf_mem a (hl a (by simp))) ?_
          simpa [Function.comp] using ihl (fun x hx => hl x (by simp [hx]))
      exact haux (List.range u.length) (fun x hx => List.mem_range.1 hx)
    refine ⟨.nonzero k0 cs, ?_, ?_⟩
    · simp only [candModesFor, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
      exact Or.inr ⟨k0, hk0_lt, cs, hcs_mem, rfl⟩
    · simp only [modeCond, eval_simpAnd, PasForm.eval_not, PasForm.eval, evalPasAtom,
        evalPPoly_ofUPoly, eval_simpBigAnd, List.mem_map, List.mem_range]
      refine ⟨hk0_ne, ?_⟩
      rintro _ ⟨k, hkl, rfl⟩
      rw [hcs_getD k hkl]
      apply (coeffCondAt_spec (p := p) R (ofUPoly (uHasseDeriv k u)) k (minValTerm u k0)
        (rf k hkl) (PasForm.consEnv c ρ) γ ν).2
      refine ⟨by simpa [evalPPoly_ofUPoly] using hge k hkl, ?_⟩
      have hcoeff := rescaledPoly_coeff u c ρ γ M hge k
      simp only [hkl, ↓reduceIte] at hcoeff
      have hzeq : (⟨(p : ℚ_[p]) ^ (-M) * evalPPoly (ofUPoly (uHasseDeriv k u)) (PasForm.consEnv c ρ) *
          (p : ℚ_[p]) ^ ((k : ℤ) * γ), by
            rw [evalPPoly_ofUPoly, ← hcoeff]; exact (g.coeff k).2⟩ : ℤ_[p]) = g.coeff k := by
        apply Subtype.ext; simpa [evalPPoly_ofUPoly] using hcoeff.symm
      rw [hzeq]; exact hrf_eq k hkl

/-! ### Section 2: Ball-Level Hensel & Constant-Ball Lemmas -/

/-- Linear approximation of `g(u)` around a simple root `α` on the ENTIRE ball `‖u - α‖ ≤ p^{-(C + m)}`. -/
theorem padic_hensel_linear_at_root (g : Polynomial ℤ_[p]) (α : ℤ_[p]) {C m : ℕ} (hm : 1 ≤ m)
    (hroot : g.eval α = 0)
    (hd_ne : ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) ≠ 0)
    (hd_le : ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]).valuation ≤ C)
    (u : ℤ_[p]) (hdist : ‖u - α‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ))) :
    (g.eval u = 0 ↔ u = α) ∧
    (u ≠ α →
      ((g.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
      ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation =
        ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]).valuation + ((u - α : ℤ_[p]) : ℚ_[p]).valuation ∧
      padicAC p m ((g.eval u : ℤ_[p]) : ℚ_[p]) =
        padicAC p m ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * padicAC p m ((u - α : ℤ_[p]) : ℚ_[p])) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hne_imp : u ≠ α →
      ((g.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
      ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation =
        ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]).valuation + ((u - α : ℤ_[p]) : ℚ_[p]).valuation ∧
      padicAC p m ((g.eval u : ℤ_[p]) : ℚ_[p]) =
        padicAC p m ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * padicAC p m ((u - α : ℤ_[p]) : ℚ_[p]) := by
    intro hne
    obtain ⟨q, hq⟩ := poly_eval_sub_eq_mul_add_sq_mul g u α
    rw [hroot, sub_zero] at hq
    have hcast : ((g.eval u : ℤ_[p]) : ℚ_[p]) =
        ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p]) +
        (((u - α : ℤ_[p]) : ℚ_[p]) ^ 2 * ((q : ℤ_[p]) : ℚ_[p])) := by
      have := congrArg (algebraMap ℤ_[p] ℚ_[p]) hq; simpa using this
    rw [hcast]
    have huα_ne : ((u - α : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      intro h0; exact hne (sub_eq_zero.1 (Subtype.ext h0))
    have hlin_ne : ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      mul_ne_zero hd_ne huα_ne
    have hlin_val : (((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p])).valuation =
        ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]).valuation + ((u - α : ℤ_[p]) : ℚ_[p]).valuation :=
      Padic.valuation_mul hd_ne huα_ne
    have hlin_ac : padicAC p m (((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p])) =
        padicAC p m ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * padicAC p m ((u - α : ℤ_[p]) : ℚ_[p]) :=
      padicAC_mul m hd_ne huα_ne
    by_cases hq0 : ((u - α : ℤ_[p]) : ℚ_[p]) ^ 2 * ((q : ℤ_[p]) : ℚ_[p]) = 0
    · rw [hq0, add_zero]; exact ⟨hlin_ne, hlin_val, hlin_ac⟩
    · have hq_ne : ((q : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h0 => hq0 (by simp [h0])
      have hq_val_nonneg : 0 ≤ ((q : ℤ_[p]) : ℚ_[p]).valuation := by
        have h1 : ‖((q : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (0 : ℤ) := by simpa using PadicInt.norm_le_one q
        rw [Padic.norm_eq_zpow_neg_valuation hq_ne, zpow_le_zpow_iff_right₀ hp1] at h1; omega
      have huα_val_ge : ((C + m : ℕ) : ℤ) ≤ ((u - α : ℤ_[p]) : ℚ_[p]).valuation := by
        have h1 : ‖((u - α : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) := hdist
        rw [Padic.norm_eq_zpow_neg_valuation huα_ne, zpow_le_zpow_iff_right₀ hp1] at h1; omega
      have hquad_val : (((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p])).valuation + m ≤
          (((u - α : ℤ_[p]) : ℚ_[p]) ^ 2 * ((q : ℤ_[p]) : ℚ_[p])).valuation := by
        rw [hlin_val, Padic.valuation_mul (pow_ne_zero 2 huα_ne) hq_ne, sq,
            Padic.valuation_mul huα_ne huα_ne]
        have huα_val_ge' : (C : ℤ) + (m : ℤ) ≤ ((u - α : ℤ_[p]) : ℚ_[p]).valuation := by
          exact_mod_cast huα_val_ge
        omega
      have hlt : (((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p])).valuation <
          (((u - α : ℤ_[p]) : ℚ_[p]) ^ 2 * ((q : ℤ_[p]) : ℚ_[p])).valuation := by omega
      exact ⟨padic_add_ne_zero_of_val_lt hlin_ne hq0 hlt,
        (padic_valuation_add_of_val_lt hlin_ne hq0 hlt).trans hlin_val,
        (padicAC_add_of_val_ge hm hlin_ne hq0 hquad_val).trans hlin_ac⟩
  refine ⟨⟨fun hgu => ?_, fun h => by rw [h, hroot]⟩, hne_imp⟩
  by_contra hne
  exact (hne_imp hne).1 (by simp [hgu])

/-- Distance bound in `ℤ_[p]` from `PadicInt.toZModPow`. -/
theorem norm_sub_le_of_toZModPow_eq (k : ℕ) (a b : ℤ_[p])
    (h : PadicInt.toZModPow k a = PadicInt.toZModPow k b) :
    ‖a - b‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  have h0 : PadicInt.toZModPow k (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at h0
  exact h0

/-- Exact characterization of `hasHenselRootInBall p C m R0 R cs u0 = true`. -/
theorem hasHenselRootInBall_spec {C m R0 R : ℕ} (hm : 1 ≤ m)
    (hR0 : R0 = C + m) (hR : 2 * C + 2 * m ≤ R)
    (g : Polynomial ℤ_[p]) (cs : List ℕ) (u0 : ℕ)
    (hcs : ∀ k, PadicInt.toZModPow R (g.coeff k) = (cs.getD k 0 : ZMod (p ^ R)))
    (hh : hasHenselRootInBall p C m R0 R cs u0 = true) :
    let dEv := modPolyDeriv (p ^ R) cs u0
    ((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
    ((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation = (valMod p R dEv : ℤ) ∧
    padicAC p m ((g.derivative.eval (u0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = (acMod p R m dEv : ZMod (p ^ m)) ∧
    ∃ α : ℤ_[p],
      g.eval α = 0 ∧
      ‖α - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) ∧
      (∀ u : ℤ_[p], ‖u - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) →
        (g.eval u = 0 ↔ u = α) ∧
        (u ≠ α →
          ((g.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
          ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation =
            (valMod p R dEv : ℤ) + ((u - α : ℤ_[p]) : ℚ_[p]).valuation ∧
          padicAC p m ((g.eval u : ℤ_[p]) : ℚ_[p]) =
            (acMod p R m dEv : ZMod (p ^ m)) * padicAC p m ((u - α : ℤ_[p]) : ℚ_[p]))) := by
  have hp : p.Prime := Fact.out
  simp only [hasHenselRootInBall, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, beq_iff_eq] at hh
  obtain ⟨hdVal_le, u1, _, hu1_mod, hg1_ge⟩ := hh
  set dEv := modPolyDeriv (p ^ R) cs u0
  have hdEv_mod_ne : dEv % p ^ R ≠ 0 := by
    intro h0
    have : valMod p R dEv = R := by simp [valMod, h0]
    omega
  have hd_mod := toZModPow_poly_deriv_eval R g cs u0 hcs
  obtain ⟨hd_ne, hd_val, hd_ac⟩ := (padic_val_ac_of_toZModPow R m dEv hm _ hd_mod).2 hdEv_mod_ne
  have hd_ac' := hd_ac (by omega)
  -- `‖(u1 : ℤ_[p]) - (u0 : ℤ_[p])‖ ≤ p^{-R0}`:
  have hu1_dist : ‖(u1 : ℤ_[p]) - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
    apply norm_sub_le_of_toZModPow_eq
    rw [map_natCast, map_natCast]
    have hmod_eq : ∀ n : ℕ, (n : ZMod (p ^ R0)) = ((n % p ^ R0 : ℕ) : ZMod (p ^ R0)) := by
      intro n
      have hdiv := Nat.div_add_mod n (p ^ R0)
      have hcast : (n : ZMod (p ^ R0)) = ((p ^ R0 * (n / p ^ R0) + n % p ^ R0 : ℕ) : ZMod (p ^ R0)) := by
        rw [hdiv]
      rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hmod_eq u1, hmod_eq u0, hu1_mod]
  -- `g'(u1)` has same valuation and `ac_m` as `g'(u0)`:
  have hd1 := padic_const_ball g.derivative (u0 : ℤ_[p]) (u1 : ℤ_[p]) hm hu1_dist hd_ne (by omega)
  -- `v(g(u1)) ≥ 2 * C + m` (or `g(u1) = 0`):
  have hg1_mod := toZModPow_poly_eval R g cs u1 hcs
  have hg1_val_ge : ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0 ∨
      (2 * C + m : ℤ) ≤ ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation := by
    by_cases h0 : modPolyEval (p ^ R) cs u1 % p ^ R = 0
    · rcases (padic_val_ac_of_toZModPow R m _ hm _ hg1_mod).1 h0 with hz | hge
      · exact Or.inl hz
      · exact Or.inr (by omega)
    · right
      have hv := ((padic_val_ac_of_toZModPow R m _ hm _ hg1_mod).2 h0).2.1
      omega
  obtain ⟨α, hα_root, hα_dist1, _, _⟩ :=
    padic_hensel_ball g (u1 : ℤ_[p]) hm hd1.1 (by omega) hg1_val_ge
  have hα_dist0 : ‖α - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
    have hsplit : α - (u0 : ℤ_[p]) = (α - (u1 : ℤ_[p])) + ((u1 : ℤ_[p]) - (u0 : ℤ_[p])) := by ring
    rw [hsplit]
    exact le_trans (PadicInt.nonarchimedean _ _) (max_le (by simpa [hR0] using hα_dist1) hu1_dist)
  have hdα := padic_const_ball g.derivative (u0 : ℤ_[p]) α hm hα_dist0 hd_ne (by omega)
  refine ⟨hd_ne, hd_val, hd_ac', α, hα_root, hα_dist0, fun u hu_dist => ?_⟩
  have huα_dist : ‖u - α‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) := by
    have hsplit : u - α = (u - (u0 : ℤ_[p])) + (-(α - (u0 : ℤ_[p]))) := by ring
    rw [hsplit, ← hR0]
    exact le_trans (PadicInt.nonarchimedean _ _) (max_le hu_dist (by rw [norm_neg]; exact hα_dist0))
  have hlin := padic_hensel_linear_at_root g α hm hα_root hdα.1 (by omega) u huα_dist
  refine ⟨hlin.1, fun hne => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hlin.2 hne
  rw [hdα.2.1, hd_val] at h2
  rw [hdα.2.2, hd_ac'] at h3
  exact ⟨h1, h2, h3⟩

/-- Exact characterization of `isConstInBall p C m R0 R cs u0 = true`:
    `g` is constant in valuation and `ac_m` on every ball `B(α, p^{-R1})` inside `B(u0, p^{-R0})`! -/
theorem isConstInBall_spec {C m R0 R1 R : ℕ} (hm : 1 ≤ m)
    (hR0 : R0 = C + m) (hR1 : R1 = 2 * C + 2 * m) (hR : 2 * C + 2 * m ≤ R)
    (g : Polynomial ℤ_[p]) (cs : List ℕ) (u0 : ℕ)
    (hcs : ∀ k, PadicInt.toZModPow R (g.coeff k) = (cs.getD k 0 : ZMod (p ^ R)))
    (hc : isConstInBall p C m R0 R cs u0 = true)
    (α u : ℤ_[p]) (hα : ‖α - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)))
    (hu : ‖u - α‖ ≤ (p : ℝ) ^ (-(R1 : ℤ))) :
    ((g.eval α : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
    ((g.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
    ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation = ((g.eval α : ℤ_[p]) : ℚ_[p]).valuation ∧
    padicAC p m ((g.eval u : ℤ_[p]) : ℚ_[p]) = padicAC p m ((g.eval α : ℤ_[p]) : ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  simp only [isConstInBall, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hc
  set N1 := 2 * C + m
  set u1 := (PadicInt.toZModPow N1 α).val
  have hu1_lt : u1 < p ^ N1 := ZMod.val_lt _
  have hu1_eq : PadicInt.toZModPow N1 α = (u1 : ZMod (p ^ N1)) := (ZMod.natCast_zmod_val _).symm
  have hu1_mod : u1 % p ^ R0 = u0 % p ^ R0 := by
    have hα_mod : PadicInt.toZModPow R0 α = (u0 : ZMod (p ^ R0)) := by
      rw [← sub_eq_zero, ← map_natCast (PadicInt.toZModPow R0) u0, ← map_sub,
        ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
      exact hα
    have hcast := PadicInt.cast_toZModPow R0 N1 (by omega) α
    rw [hα_mod, hu1_eq, ZMod.cast_natCast (pow_dvd_pow p (by omega : R0 ≤ N1))] at hcast
    have hmod_eq : ∀ n : ℕ, ((n % p ^ R0 : ℕ) : ZMod (p ^ R0)) = (n : ZMod (p ^ R0)) := by
      intro n
      have hdiv := Nat.div_add_mod n (p ^ R0)
      have h1 : (n : ZMod (p ^ R0)) = ((p ^ R0 * (n / p ^ R0) + n % p ^ R0 : ℕ) : ZMod (p ^ R0)) := by
        rw [hdiv]
      rw [h1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [← hmod_eq u1, ← hmod_eq u0] at hcast
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (pow_pos hp.pos R0)),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (pow_pos hp.pos R0))] at hv
    exact hv
  have hlt : valMod p R (modPolyEval (p ^ R) cs u1) < N1 := (hc u1 hu1_lt).resolve_left (by simp [hu1_mod])
  have hmod_ne : modPolyEval (p ^ R) cs u1 % p ^ R ≠ 0 := by
    intro h0
    have : valMod p R (modPolyEval (p ^ R) cs u1) = R := by simp [valMod, h0]
    omega
  have hg1_mod := toZModPow_poly_eval R g cs u1 hcs
  obtain ⟨hg1_ne, hg1_val, _⟩ := (padic_val_ac_of_toZModPow R m _ hm _ hg1_mod).2 hmod_ne
  have hα_dist1 : ‖α - (u1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(N1 : ℤ)) := by
    apply norm_sub_le_of_toZModPow_eq; rw [hu1_eq, map_natCast]
  -- Wait: `padic_const_ball` from `u1` to `α` needs `v(g(u1)) + m ≤ N1`?
  -- No! We only need `v(g(α)) < N1`! Since `‖g(α) - g(u1)‖ ≤ ‖α - u1‖ ≤ p^{-N1}` and `v(g(u1)) < N1`,
  -- `g(α) ≠ 0` and `v(g(α)) = v(g(u1)) < N1`!
  have hgα_val : ((g.eval α : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
      ((g.eval α : ℤ_[p]) : ℚ_[p]).valuation = ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation := by
    have hdiff : ‖((g.eval α : ℤ_[p]) : ℚ_[p]) - ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ ≤
        (p : ℝ) ^ (-(N1 : ℤ)) := by
      have h1 := padic_polynomial_dist g α (u1 : ℤ_[p])
      have haeval : ∀ x : ℤ_[p], g.aeval x = g.eval x := fun x => by
        rw [Polynomial.aeval_def]; exact Polynomial.eval₂_id
      rw [haeval, haeval] at h1
      exact le_trans h1 hα_dist1
    have hsplit : ((g.eval α : ℤ_[p]) : ℚ_[p]) =
        ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) +
        (((g.eval α : ℤ_[p]) : ℚ_[p]) - ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) := by ring
    rw [hsplit]
    by_cases hd0 : ((g.eval α : ℤ_[p]) : ℚ_[p]) - ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0
    · rw [hd0, add_zero]; exact ⟨hg1_ne, rfl⟩
    · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      rw [Padic.norm_eq_zpow_neg_valuation hd0, zpow_le_zpow_iff_right₀ hp1] at hdiff
      have hlt_v : ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation <
          (((g.eval α : ℤ_[p]) : ℚ_[p]) - ((g.eval (u1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])).valuation := by omega
      exact ⟨padic_add_ne_zero_of_val_lt hg1_ne hd0 hlt_v,
        padic_valuation_add_of_val_lt hg1_ne hd0 hlt_v⟩
  have hconst := padic_const_ball g α u hm hu hgα_val.1 (by omega)
  exact ⟨hgα_val.1, hconst.1, hconst.2.1, hconst.2.2⟩

/-! ### Section 3: Addition Valuation/`ac_m` Helper and Soundness of `offCenterCond` -/

/-- Addition of two nonzero elements in `ℚ_[p]` when `v(x) ≤ v(y)` and `v(x) + δ = v(y)` (`0 ≤ δ < m`),
    with non-cancellation when `δ = 0`: `ac_1(x) + ac_1(y) ≠ 0 (mod p)`. -/
theorem padic_add_val_ac_of_delta {m δ : ℕ} (hm : 1 ≤ m) {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    {ax ay : ℕ} (hax : padicAC p m x = (ax : ZMod (p ^ m)))
    (hay : padicAC p m y = (ay : ZMod (p ^ m)))
    (hv : y.valuation = x.valuation + δ)
    (hnc : δ = 0 → (ax + ay) % p ≠ 0) :
    x + y ≠ 0 ∧
    (x + y).valuation = x.valuation ∧
    padicAC p m (x + y) = (((ax + p ^ δ * ay) % p ^ m : ℕ) : ZMod (p ^ m)) := by
  have hp : p.Prime := Fact.out
  have hmod_eq : ∀ n : ℕ, ((n % p ^ m : ℕ) : ZMod (p ^ m)) = (n : ZMod (p ^ m)) := by
    intro n
    have hdiv := Nat.div_add_mod n (p ^ m)
    have hcast : (n : ZMod (p ^ m)) = ((p ^ m * (n / p ^ m) + n % p ^ m : ℕ) : ZMod (p ^ m)) := by
      rw [hdiv]
    rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [hmod_eq]
  -- Write `x = p^{v(x)} * ux`, `y = p^{v(x)} * (p^δ * uy)` where `ux = padicUnit x`, `uy = padicUnit y`!
  set ux := padicUnit x
  set uy := padicUnit y
  set w : ℤ_[p] := ux + (p : ℤ_[p]) ^ δ * uy
  have hxy : x + y = (p : ℚ_[p]) ^ x.valuation * ((w : ℤ_[p]) : ℚ_[p]) := by
    have hx_eq : x = (p : ℚ_[p]) ^ x.valuation * ((ux : ℤ_[p]) : ℚ_[p]) := by
      rw [padicUnit_coe hx, mul_comm (x), ← mul_assoc, ← zpow_add₀ padic_p_ne_zero,
        add_neg_cancel, zpow_zero, one_mul]
    have hy_eq : y = (p : ℚ_[p]) ^ x.valuation * ((p : ℚ_[p]) ^ δ * ((uy : ℤ_[p]) : ℚ_[p])) := by
      have h1 : y = (p : ℚ_[p]) ^ y.valuation * ((uy : ℤ_[p]) : ℚ_[p]) := by
        rw [padicUnit_coe hy, mul_comm (y), ← mul_assoc, ← zpow_add₀ padic_p_ne_zero,
          add_neg_cancel, zpow_zero, one_mul]
      rw [h1, hv, zpow_add₀ padic_p_ne_zero, zpow_natCast, mul_assoc]
    conv_lhs => rw [hx_eq, hy_eq]
    simp only [w, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast]; ring
  have hw_mod : PadicInt.toZModPow m w = ((ax + p ^ δ * ay : ℕ) : ZMod (p ^ m)) := by
    simp only [w, map_add, map_mul, map_pow, map_natCast]
    change padicAC p m x + (p : ZMod (p ^ m)) ^ δ * padicAC p m y = _
    rw [hax, hay]; push_cast; rfl
  have hw_mod1_ne : PadicInt.toZModPow 1 w ≠ 0 := by
    have hcast := PadicInt.cast_toZModPow 1 m hm w
    rw [hw_mod, ZMod.cast_natCast (pow_dvd_pow p hm)] at hcast
    rw [← hcast, pow_one, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    by_cases hδ0 : δ = 0
    · subst hδ0; simp only [pow_zero, one_mul] at hdvd
      exact hnc rfl (Nat.mod_eq_zero_of_dvd hdvd)
    · have hp_dvd_term : p ∣ p ^ δ * ay := dvd_mul_of_dvd_left (dvd_pow_self p hδ0) ay
      have hp_dvd_ax : p ∣ ax := (Nat.dvd_add_left hp_dvd_term).1 hdvd
      have hnot := padicAC_not_dvd_p (p := p) (m := m) hm hx
      have hcast1 := PadicInt.cast_toZModPow 1 m hm ux
      change ZMod.cast (padicAC p m x) = padicAC p 1 x at hcast1
      rw [hax, ZMod.cast_natCast (pow_dvd_pow p hm)] at hcast1
      have hax0 : (ax : ZMod (p ^ 1)) = 0 := by rw [pow_one, ZMod.natCast_eq_zero_iff]; exact hp_dvd_ax
      have h1_eq : padicAC p 1 x = 0 := hcast1.symm.trans hax0
      have hnot1 := padicAC_not_dvd_p (p := p) (m := 1) (le_refl 1) hx
      rw [h1_eq, ZMod.val_zero] at hnot1
      exact hnot1 (dvd_zero p)
  have hw_ne : ((w : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0; exact hw_mod1_ne (by have : w = 0 := Subtype.ext h0; rw [this, map_zero])
  have hw_val : ((w : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
    have hle1 : ‖((w : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one w
    have hge0 : 0 ≤ ((w : ℤ_[p]) : ℚ_[p]).valuation := by
      rw [Padic.norm_eq_zpow_neg_valuation hw_ne] at hle1
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have h1 : (p : ℝ) ^ (-((w : ℤ_[p]) : ℚ_[p]).valuation) ≤ (p : ℝ) ^ (0 : ℤ) := by simpa using hle1
      rw [zpow_le_zpow_iff_right₀ hp1] at h1; omega
    by_contra hne0
    have hge1 : (1 : ℤ) ≤ ((w : ℤ_[p]) : ℚ_[p]).valuation := by omega
    exact hw_mod1_ne ((padic_toZModPow_eq_zero_iff 1 w).2 (Or.inr hge1))
  refine ⟨?_, ?_, ?_⟩
  · rw [hxy]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hw_ne
  · rw [hxy, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hw_ne, padic_valuation_p_zpow,
      hw_val, add_zero]
  · rw [hxy, padicAC_p_zpow_mul m x.valuation hw_ne]
    have hu : padicUnit ((w : ℤ_[p]) : ℚ_[p]) = w := by
      apply Subtype.ext
      simp only [padicUnit, hw_ne, ↓reduceDIte, hw_val, neg_zero, zpow_zero, mul_one]
    rw [padicAC, hu, hw_mod]

theorem lookupSpec_map_of_mem {l : List (PPoly × RescaleMode)}
    (hnodup : (l.map Prod.fst).Nodup) (g : PPoly × RescaleMode → PPoly × PolySpec)
    (hfst : ∀ q ∈ l, (g q).1 = q.1)
    {a : PPoly} {md : RescaleMode} (hmem : (a, md) ∈ l) :
    lookupSpec (l.map g) a = (g (a, md)).2 := by
  induction l with
  | nil => simp at hmem
  | cons q tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, lookupSpec]
    rcases List.mem_cons.1 hmem with rfl | htl
    · rw [hfst (a, md) (by simp)]; simp
    · have hne : a ≠ q.1 := fun h => hnodup.1 (h ▸ List.mem_map.2 ⟨(a, md), htl, rfl⟩)
      rw [hfst q (by simp)]; simp only [hne, ↓reduceIte]
      exact ih hnodup.2 (fun r hr => hfst r (by simp [hr])) htl

theorem find?_of_mem_nodup {α β : Type*} [DecidableEq α] {l : List (α × β)}
    (hnodup : (l.map Prod.fst).Nodup) {a : α} {b : β} (hmem : (a, b) ∈ l) :
    l.find? (fun p => p.1 == a) = some (a, b) := by
  induction l with
  | nil => simp at hmem
  | cons p tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.find?]
    rcases List.mem_cons.1 hmem with rfl | htl
    · simp
    · have hne : p.1 ≠ a := fun h => hnodup.1 (h ▸ List.mem_map.2 ⟨(a, b), htl, rfl⟩)
      have hf : (p.1 == a) = false := by simp [hne]
      simp only [hf]
      exact ih hnodup.2 htl

theorem unit_of_mem_unitsMod {R : ℕ} (hR : 1 ≤ R) {u : ℕ} (hu : u ∈ unitsMod p R) :
    ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧ ((u : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
  have hp : p.Prime := Fact.out
  have hR0 : R ≠ 0 := by omega
  simp only [unitsMod, hR0, beq_iff_eq, ↓reduceIte, List.mem_filter, List.mem_range, bne_iff_ne,
    ne_eq] at hu
  have hnd : ¬ p ∣ u := fun hdvd => hu.2 (Nat.mod_eq_zero_of_dvd hdvd)
  have hu0 : u ≠ 0 := fun h0 => hu.2 (by simp [h0])
  exact ⟨Nat.cast_ne_zero.2 hu0, padic_valuation_natCast_of_not_dvd hnd⟩

/-- Soundness of `concreteUnitBranch`. -/
theorem concreteUnitBranch_sound (m R : ℕ) (hm : 1 ≤ m) (hR : 1 ≤ R)
    (φ : PasForm) (hqf : φ.isQF) (hM : φ.maxAcMod ≤ m)
    (fModes : List (PPoly × RescaleMode))
    (hnodup : (fModes.map Prod.fst).Nodup)
    (hcov : ∀ f ∈ φ.polys, ∃ md, (f, md) ∈ fModes)
    (hcs_len : ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fModes → cs.length = (toUPoly f).length)
    (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ : ℤ) (ν : ℕ → ℤ)
    (hmodes : ∀ f md, (f, md) ∈ fModes →
      (modeCond p R (toUPoly f) md).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν))
    (u3 : ℕ) (hu3 : u3 ∈ unitsMod p R)
    (hbr : (concreteUnitBranch p m R φ fModes u3).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν)) :
    ∃ x : ℚ_[p], φ.eval (PasForm.consEnv x ρ) ν := by
  unfold concreteUnitBranch at hbr
  dsimp only at hbr
  split_ifs at hbr with hnotok
  · exact False.elim hbr
  · have hallOk : ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fModes →
        valMod p R (modPolyEval (p ^ R) cs u3) + m ≤ R := by
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hnotok
      intro f k0 cs hmem
      simpa using hnotok (f, .nonzero k0 cs) hmem
    set x : ℚ_[p] := c + (p : ℚ_[p]) ^ γ * ((u3 : ℤ_[p]) : ℚ_[p])
    refine ⟨x, (substForm_iff 1 m _ φ hqf hM x ρ (PasForm.consEnv c ρ) ν (PasForm.consEnv γ ν)
      (fun i => rfl) ?_).1 hbr⟩
    intro f hf
    obtain ⟨md, hmem⟩ := hcov f hf
    rw [lookupSpec_map_of_mem hnodup _ (fun q _ => by cases q.2 <;> rfl) hmem]
    have hms := modeCond_sound R (toUPoly f) md c ρ γ ν (hmodes f md hmem)
    cases md with
    | zero =>
      simp only [← uEval_toUPoly]
      exact hms ((p : ℚ_[p]) ^ γ * ((u3 : ℤ_[p]) : ℚ_[p]))
    | nonzero k0 cs =>
      obtain ⟨_, hge, hcoeff_mod⟩ := hms (hcs_len f k0 cs hmem)
      set M := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly f) k0)
      set g := rescaledPoly (toUPoly f) c ρ γ M hge
      have hgeval := rescaledPoly_eval (toUPoly f) c ρ γ M hge (u3 : ℤ_[p])
      have hgmod := toZModPow_poly_eval R g cs u3 hcoeff_mod
      have hvm := hallOk f k0 cs hmem
      have hmod_ne : modPolyEval (p ^ R) cs u3 % p ^ R ≠ 0 := by
        intro h0
        have : valMod p R (modPolyEval (p ^ R) cs u3) = R := by simp [valMod, h0]
        omega
      obtain ⟨hg_ne, hg_val, hg_ac⟩ := (padic_val_ac_of_toZModPow R m _ hm _ hgmod).2 hmod_ne
      have hg_ac' := hg_ac hvm
      have hfx_eq : evalPPoly f (PasForm.consEnv x ρ) =
          (p : ℚ_[p]) ^ M * ((g.eval (u3 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
        rw [← uEval_toUPoly, hgeval, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel,
          zpow_zero, one_mul]
      have hfx_ne : evalPPoly f (PasForm.consEnv x ρ) ≠ 0 := by
        rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hg_ne
      refine ⟨hfx_ne, ?_, ?_⟩
      · rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hg_ne,
          padic_valuation_p_zpow, hg_val]
        simp [M, evalVTerm]
      · rw [hfx_eq, padicAC_p_zpow_mul m M hg_ne, hg_ac']

/-- Soundness of `henselNearBranch`. -/
theorem henselNearBranch_sound {C m R0 R1 R : ℕ} (hm : 1 ≤ m)
    (hR0 : R0 = C + m) (hR1 : R1 = 2 * C + 2 * m) (hR : 3 * C + 3 * m ≤ R)
    (φ : PasForm) (hqf : φ.isQF) (hM : φ.maxAcMod ≤ m)
    (fModes : List (PPoly × RescaleMode))
    (hnodup : (fModes.map Prod.fst).Nodup)
    (hcov : ∀ f ∈ φ.polys, ∃ md, (f, md) ∈ fModes)
    (hcs_len : ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fModes → cs.length = (toUPoly f).length)
    (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ : ℤ) (ν : ℕ → ℤ)
    (hmodes : ∀ f md, (f, md) ∈ fModes →
      (modeCond p R (toUPoly f) md).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν))
    (u0 : ℕ) (fj : PPoly) (k0j : ℕ) (csj : List ℕ)
    (hfj_mem : (fj, RescaleMode.nonzero k0j csj) ∈ fModes)
    (hhj : hasHenselRootInBall p C m R0 R csj u0 = true)
    (hclass : ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fModes →
      hasHenselRootInBall p C m R0 R cs u0 = true ∨ isConstInBall p C m R0 R cs u0 = true)
    (fj' : PUPoly) (hfj'_mem : fj' ∈ trimPrefixes (toUPoly fj)) (hfj'_len : 2 ≤ fj'.length)
    (bLc : ℕ) (hbLc : bLc ∈ unitsMod p m)
    (remModes : List (PPoly × RescaleMode))
    (hrem_nodup : (remModes.map Prod.fst).Nodup)
    (hrem_len : ∀ fi k0r csr, (fi, RescaleMode.nonzero k0r csr) ∈ remModes →
      csr.length = (uPrem (toUPoly fi) fj').2.length)
    (hbr : (henselNearBranch p C m R0 R1 R φ fModes u0 fj k0j csj fj' bLc remModes).eval
      (PasForm.consEnv c ρ) (PasForm.consEnv γ ν)) :
    ∃ x : ℚ_[p], φ.eval (PasForm.consEnv x ρ) ν := by
  have hp : p.Prime := Fact.out
  have hmod_eq : ∀ n : ℕ, ((n % p ^ m : ℕ) : ZMod (p ^ m)) = (n : ZMod (p ^ m)) := by
    intro n
    have hdiv := Nat.div_add_mod n (p ^ m)
    have hcast : (n : ZMod (p ^ m)) = ((p ^ m * (n / p ^ m) + n % p ^ m : ℕ) : ZMod (p ^ m)) := by
      rw [hdiv]
    rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  unfold henselNearBranch at hbr
  dsimp only at hbr
  split_ifs at hbr with hnotrem
  · exact False.elim hbr
  · have hremOk : ∀ fi mdi, (fi, mdi) ∈ fModes → fi ≠ fj →
        match mdi with
        | .zero => True
        | .nonzero _ _ =>
          match remModes.find? (fun q => q.1 == fi) with
          | some (_, .zero) => True
          | some (_, .nonzero _ csr) => valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0
          | none => False := by
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hnotrem
      intro fi mdi hmem hne
      have h1 := hnotrem (fi, mdi) hmem
      simp only [hne, ↓reduceIte] at h1
      cases mdi with
      | zero => trivial
      | nonzero k0i csi =>
        cases hfind : remModes.find? (fun q => q.1 == fi) with
        | none => simp [hfind] at h1
        | some r =>
          rcases r with ⟨r1, rmd⟩
          cases rmd with
          | zero => trivial
          | nonzero k0r csr => simpa [hfind] using h1
    rw [eval_simpBigAnd] at hbr
    -- Extract `lcCond`, `trimDropCond`, `remConds`, and `simpOr part0 partNonzero`:
    have hlc_cond : evalPPoly (ppolyShift (uLeadCoeff fj')) (PasForm.consEnv c ρ) ≠ 0 ∧
        padicAC p m (evalPPoly (ppolyShift (uLeadCoeff fj')) (PasForm.consEnv c ρ)) = (bLc : ZMod (p ^ m)) := by
      have h1 := hbr _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
      simpa [PasForm.eval, evalPasAtom] using h1
    have hlc_eq : evalPPoly (ppolyShift (uLeadCoeff fj')) (PasForm.consEnv c ρ) =
        evalPPoly (uLeadCoeff fj') ρ := evalPPoly_shift (uLeadCoeff fj') c ρ
    have hlc_ne : evalPPoly (uLeadCoeff fj') ρ ≠ 0 := hlc_eq ▸ hlc_cond.1
    have hlc_ac : padicAC p m (evalPPoly (uLeadCoeff fj') ρ) = (bLc : ZMod (p ^ m)) := hlc_eq ▸ hlc_cond.2
    -- From `trimDropCond`, `uEval fj' z ρ = uEval (toUPoly fj) z ρ` for all `z`:
    have hfj'_eval : ∀ z : ℚ_[p], uEval fj' z ρ = uEval (toUPoly fj) z ρ := by
      have hdrop : ∀ idx < (toUPoly fj).length - fj'.length,
          evalPPoly ((toUPoly fj).getD (fj'.length + idx) []) ρ = 0 := by
        have h1 := hbr _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
        rw [eval_simpBigAnd] at h1
        intro idx hidx
        have h2 := h1 _ (List.mem_map.2 ⟨idx, List.mem_range.2 hidx, rfl⟩)
        simp only [PasForm.eval, evalPasAtom] at h2
        exact (evalPPoly_shift _ c ρ).symm.trans h2
      -- Since `fj' ∈ trimPrefixes (toUPoly fj)`, `fj'` is a prefix of `toUPoly fj`!
      have hpref : ∀ (fuel : ℕ) (u v : PUPoly), v ∈ trimPrefixesAux fuel u →
          v.length ≤ u.length ∧ ∀ k < v.length, v.getD k [] = u.getD k [] := by
        intro fuel; induction fuel with
        | zero => intro u v hv; simp [trimPrefixesAux] at hv
        | succ fuel ih =>
          intro u v hv
          cases u with
          | nil => simp [trimPrefixesAux] at hv
          | cons a tl =>
            rcases List.mem_cons.1 hv with rfl | htl
            · exact ⟨le_refl _, fun _ _ => rfl⟩
            · obtain ⟨hlen, hget⟩ := ih (uDropLast (a :: tl)) v htl
              rw [uDropLast_length] at hlen
              refine ⟨by omega, fun k hk => ?_⟩
              rw [hget k hk]
              have hdrop_get : ∀ (w : PUPoly) (i : ℕ), i < w.length - 1 →
                  (uDropLast w).getD i [] = w.getD i [] := by
                intro w; induction w with
                | nil => intro i hi; simp at hi
                | cons b tl' ihw =>
                  intro i hi
                  cases tl' with
                  | nil => simp at hi
                  | cons d tl'' =>
                    cases i with
                    | zero => rfl
                    | succ i =>
                      simp only [uDropLast, List.getD_cons_succ]
                      exact ihw i (by simp at hi ⊢; omega)
              exact hdrop_get (a :: tl) k (by omega)
      obtain ⟨hlen_le, hget_eq⟩ := hpref (toUPoly fj).length (toUPoly fj) fj' hfj'_mem
      intro z
      rw [uEval_eq_sum, uEval_eq_sum]
      symm
      rw [← Finset.sum_subset (Finset.range_mono hlen_le)]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [hget_eq k (Finset.mem_range.1 hk)]
      · intro k hk1 hk2
        have hkl : k < (toUPoly fj).length := Finset.mem_range.1 hk1
        have hkge : fj'.length ≤ k := by simp only [Finset.mem_range] at hk2; omega
        have hzero := hdrop (k - fj'.length) (by omega)
        have hadd : fj'.length + (k - fj'.length) = k := by omega
        rw [hadd] at hzero
        rw [hzero, zero_mul]
    -- Get the unique Hensel root `αj` of `gj` in `B(u0, p^{-R0})`!
    have hmsj := modeCond_sound R (toUPoly fj) (.nonzero k0j csj) c ρ γ ν
      (hmodes fj (.nonzero k0j csj) hfj_mem) (hcs_len fj k0j csj hfj_mem)
    obtain ⟨_, hgej, hcoeffj⟩ := hmsj
    set Mj_val := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly fj) k0j)
    set gj := rescaledPoly (toUPoly fj) c ρ γ Mj_val hgej
    obtain ⟨_, _, _, αj, hαj_root, hαj_dist, hαj_lin⟩ :=
      hasHenselRootInBall_spec hm hR0 (by omega) gj csj u0 hcoeffj hhj
    set xj : ℚ_[p] := c + (p : ℚ_[p]) ^ γ * (αj : ℚ_[p])
    have hfj_root : uEval fj' xj ρ = 0 := by
      rw [hfj'_eval]
      have h1 := rescaledPoly_eval (toUPoly fj) c ρ γ Mj_val hgej αj
      rw [hαj_root] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (zpow_ne_zero _ padic_p_ne_zero)
    -- Verify that `atRootSpec` gives the EXACT value of `evalPPoly fi (consEnv xj ρ)` for all `(fi, mdi) ∈ fModes`!
    have hpow_ac : ∀ n : ℕ, padicAC p m (evalPPoly (uLeadCoeff fj') ρ ^ n) =
        (bLc : ZMod (p ^ m)) ^ n := by
      intro n; induction n with
      | zero =>
        simp only [pow_zero, padicAC]
        have h1 : padicUnit (1 : ℚ_[p]) = 1 := by apply Subtype.ext; simp [padicUnit]
        rw [h1, map_one]
      | succ n ihn =>
        rw [pow_succ, padicAC_mul m (pow_ne_zero n hlc_ne) hlc_ne, ihn, hlc_ac, pow_succ]
    have hpow_val : ∀ n : ℕ, (evalPPoly (uLeadCoeff fj') ρ ^ n).valuation =
        (n : ℤ) * (evalPPoly (uLeadCoeff fj') ρ).valuation := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, Padic.valuation_mul (pow_ne_zero n hlc_ne) hlc_ne, ihn]; push_cast; ring
    have hatRoot_ok : ∀ fi mdi, (fi, mdi) ∈ fModes →
        match (if fi = fj then none else match mdi with
          | .zero => none
          | .nonzero _ _ =>
            let (kPrem, rU) := uPrem (toUPoly fi) fj'
            match remModes.find? (fun q => q.1 == fi) with
            | some (_, .nonzero k0r csr) =>
              let rEv := modPolyEval (p ^ R0) csr u0
              let rV := valMod p R0 rEv
              let rAc := acMod p R0 m rEv
              let vt := VTerm.add (.add (minValTerm rU k0r) (.const (rV : ℤ)))
                (.smul (-(kPrem : ℤ)) (.valOf (ppolyShift (uLeadCoeff fj'))))
              let ac := (rAc * (modInv p m bLc) ^ kPrem) % p ^ m
              some (vt, ac)
            | _ => none) with
        | none => evalPPoly fi (PasForm.consEnv xj ρ) = 0
        | some (vt, ac) =>
            evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 ∧
            (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
              evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vt ∧
            padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) = (ac : ZMod (p ^ m)) := by
      intro fi mdi hmem
      by_cases heq : fi = fj
      · subst heq; simp only [↓reduceIte]
        rw [← uEval_toUPoly, ← hfj'_eval]; exact hfj_root
      · simp only [heq, ↓reduceIte]
        cases mdi with
        | zero =>
          have h0 := modeCond_sound R (toUPoly fi) .zero c ρ γ ν (hmodes fi .zero hmem)
          rw [← uEval_toUPoly]; exact h0 _
        | nonzero k0i csi =>
          have hrem_i := hremOk fi (.nonzero k0i csi) hmem heq
          have hrem_cond : (match remModes.find? (fun (q : PPoly × RescaleMode) => q.1 == fi) with
              | some (_, rmd) => modeCond p R0 (uPrem (toUPoly fi) fj').2 rmd
              | none => .falsum).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) := by
            have h1 := hbr _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.2 ⟨(fi, .nonzero k0i csi), hmem, rfl⟩)))
            simp only [heq, ↓reduceIte] at h1
            exact h1
          have hprem := uPrem_spec (toUPoly fi) fj' (List.ne_nil_of_length_pos (by omega)) xj ρ
          obtain ⟨_, q, hq⟩ := hprem
          rw [uEval_toUPoly, hfj_root, mul_zero, zero_add] at hq
          set kPrem := (uPrem (toUPoly fi) fj').1
          set rU := (uPrem (toUPoly fi) fj').2
          cases hfind : remModes.find? (fun (q : PPoly × RescaleMode) => q.1 == fi) with
          | none => simp [hfind] at hrem_i
          | some rpair =>
            rcases rpair with ⟨fi', rmd⟩
            have hfi'_mem : (fi', rmd) ∈ remModes := List.mem_of_find?_eq_some hfind
            have hfi'_eq : fi' = fi := beq_iff_eq.1 (by simpa using List.find?_some hfind)
            subst fi'
            simp only [hfind] at hrem_i hrem_cond ⊢
            cases rmd with
            | zero =>
              have hr0 := modeCond_sound R0 rU .zero c ρ γ ν hrem_cond ((p : ℚ_[p]) ^ γ * (αj : ℚ_[p]))
              rw [hr0] at hq
              exact (mul_eq_zero.1 hq).resolve_left (pow_ne_zero kPrem hlc_ne)
            | nonzero k0r csr =>
              have hmsr := modeCond_sound R0 rU (.nonzero k0r csr) c ρ γ ν hrem_cond
                (hrem_len fi k0r csr hfi'_mem)
              obtain ⟨_, hger, hcoeffr⟩ := hmsr
              set Mr := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm rU k0r)
              set gr := rescaledPoly rU c ρ γ Mr hger
              have hgr_mod := toZModPow_poly_eval R0 gr csr u0 hcoeffr
              have hr_mod_ne : modPolyEval (p ^ R0) csr u0 % p ^ R0 ≠ 0 := by
                intro h0; have : valMod p R0 (modPolyEval (p ^ R0) csr u0) = R0 := by simp [valMod, h0]
                omega
              obtain ⟨hgr0_ne, hgr0_val, hgr0_ac⟩ :=
                (padic_val_ac_of_toZModPow R0 m _ hm _ hgr_mod).2 hr_mod_ne
              have hgr0_ac' := hgr0_ac hrem_i
              have hgr_const := padic_const_ball gr (u0 : ℤ_[p]) αj hm hαj_dist hgr0_ne (by omega)
              have hrx_eq : uEval rU xj ρ = (p : ℚ_[p]) ^ Mr * ((gr.eval αj : ℤ_[p]) : ℚ_[p]) := by
                have h1 := rescaledPoly_eval rU c ρ γ Mr hger αj
                rw [h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel, zpow_zero, one_mul]
              have hrx_ne : uEval rU xj ρ ≠ 0 := by
                rw [hrx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hgr_const.1
              have hfi_ne : evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hq; exact hrx_ne hq.symm
              refine ⟨hfi_ne, ?_, ?_⟩
              · have hv1 : (evalPPoly (uLeadCoeff fj') ρ ^ kPrem * evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
                    (uEval rU xj ρ).valuation := congrArg Padic.valuation hq
                rw [Padic.valuation_mul (pow_ne_zero kPrem hlc_ne) hfi_ne, hpow_val kPrem,
                  hrx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hgr_const.1,
                  padic_valuation_p_zpow, hgr_const.2.1, hgr0_val] at hv1
                simp only [evalVTerm, hlc_eq]
                change (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
                  Mr + (valMod p R0 (modPolyEval (p ^ R0) csr u0) : ℤ) +
                    -(kPrem : ℤ) * (evalPPoly (uLeadCoeff fj') ρ).valuation
                linarith
              · have hac1 : padicAC p m (evalPPoly (uLeadCoeff fj') ρ ^ kPrem * evalPPoly fi (PasForm.consEnv xj ρ)) =
                    padicAC p m (uEval rU xj ρ) := congrArg (padicAC p m) hq
                rw [padicAC_mul m (pow_ne_zero kPrem hlc_ne) hfi_ne, hpow_ac kPrem,
                  hrx_eq, padicAC_p_zpow_mul m Mr hgr_const.1, hgr_const.2.2, hgr0_ac'] at hac1
                rw [hmod_eq]
                push_cast
                have hinv := modInv_spec (p := p) m bLc hbLc
                have hinv_pow : ((bLc : ZMod (p ^ m)) ^ kPrem) * ((modInv p m bLc : ZMod (p ^ m)) ^ kPrem) = 1 := by
                  rw [← mul_pow, hinv, one_pow]
                calc padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ))
                    = 1 * padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) := (one_mul _).symm
                  _ = ((bLc : ZMod (p ^ m)) ^ kPrem * (modInv p m bLc : ZMod (p ^ m)) ^ kPrem) *
                        padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) := by rw [hinv_pow]
                  _ = (bLc : ZMod (p ^ m)) ^ kPrem * padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) *
                        (modInv p m bLc : ZMod (p ^ m)) ^ kPrem := by ring
                  _ = (acMod p R0 m (modPolyEval (p ^ R0) csr u0) : ZMod (p ^ m)) *
                        (modInv p m bLc : ZMod (p ^ m)) ^ kPrem := by rw [hac1]
    -- Now split `simpOr part0 partNonzero`:
    have hor := hbr _ (List.mem_append_right _ List.mem_cons_self)
    rw [eval_simpOr] at hor
    rcases hor with hpart0 | hpartNZ
    · -- Part 1 (`t' = 0`, `x = xj`):
      refine ⟨xj, (substForm_iff 1 m _ φ hqf hM xj ρ (PasForm.consEnv c ρ) ν (PasForm.consEnv γ ν)
        (fun _ => rfl) ?_).1 hpart0⟩
      intro fi hfi
      obtain ⟨mdi, hmem⟩ := hcov fi hfi
      rw [lookupSpec_map_of_mem hnodup _ (fun q _ => by split <;> rfl) hmem]
      have hok := hatRoot_ok fi mdi hmem
      set opt :=
        if fi = fj then none
        else match mdi with
          | RescaleMode.zero => none
          | RescaleMode.nonzero _ _ =>
            match remModes.find? (fun (q : PPoly × RescaleMode) => q.1 == fi) with
            | some (_, RescaleMode.nonzero k0r csr) =>
              some
                (((minValTerm (uPrem (toUPoly fi) fj').2 k0r).add
                      (VTerm.const ↑(valMod p R0 (modPolyEval (p ^ R0) csr u0)))).add
                    (VTerm.smul (-↑(uPrem (toUPoly fi) fj').1) (VTerm.valOf (ppolyShift (uLeadCoeff fj')))),
                  acMod p R0 m (modPolyEval (p ^ R0) csr u0) * modInv p m bLc ^ (uPrem (toUPoly fi) fj').1 % p ^ m)
            | _ => none
      change (match (match opt with | none => (fi, PolySpec.zero) | some (vt, ac) => (fi, PolySpec.valAc vt ac)).2 with
        | PolySpec.zero => evalPPoly fi (PasForm.consEnv xj ρ) = 0
        | PolySpec.valAc vt ac =>
          evalPPoly fi (PasForm.consEnv xj ρ) ≠ 0 ∧
          (evalPPoly fi (PasForm.consEnv xj ρ)).valuation = evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vt ∧
          padicAC p m (evalPPoly fi (PasForm.consEnv xj ρ)) = ↑ac)
      cases hopt : opt with
      | none => rw [hopt] at hok; exact hok
      | some vt_ac => rw [hopt] at hok; exact hok
    · -- Part 2 (`t' ≠ 0`, `γ' ≥ R1`, `w ∈ unitsMod p m`):
      rw [eval_simpBigOr] at hpartNZ
      rcases hpartNZ with ⟨_, hmemw, hbigch⟩
      rcases List.mem_map.1 hmemw with ⟨w, hw_mem, rfl⟩
      rw [eval_simpBigOr] at hbigch
      rcases hbigch with ⟨_, hmemch, helim⟩
      rcases List.mem_map.1 hmemch with ⟨choices, hch_mem, rfl⟩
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
          · simp [PasForm.isQF])] at helim
      obtain ⟨γ', hγ'⟩ := helim
      rw [eval_simpAnd, eval_simpBigAnd] at hγ'
      obtain ⟨hgamConds, hsubst⟩ := hγ'
      have hγ'_ge : (R1 : ℤ) ≤ γ' := by
        have h1 := hgamConds _ (List.mem_cons_self)
        simpa [PasForm.eval, evalPasAtom, evalVTerm, PasForm.consEnv] using h1
      -- Construct `t' ∈ ℤ_[p]` with `v(t') = γ' ≥ R1` and `ac_m(t') = w`:
      have hw_ndvd : ¬ p ∣ w := by
        have h1 : m ≠ 0 := by omega
        simp only [unitsMod, h1, beq_iff_eq, ↓reduceIte, List.mem_filter, List.mem_range,
          bne_iff_ne, ne_eq] at hw_mem
        exact fun hdvd => hw_mem.2 (Nat.mod_eq_zero_of_dvd hdvd)
      obtain ⟨t'Q, ht'_ne, ht'_val, ht'_ac⟩ := exists_of_val_ac (p := p) hm γ' w hw_ndvd
      have ht'_norm : ‖t'Q‖ ≤ (p : ℝ) ^ (-(R1 : ℤ)) := by
        rw [Padic.norm_eq_zpow_neg_valuation ht'_ne, ht'_val]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        rw [zpow_le_zpow_iff_right₀ hp1]; omega
      have ht'_le1 : ‖t'Q‖ ≤ 1 := by
        refine le_trans ht'_norm ?_
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have h1 : (p : ℝ) ^ (-(R1 : ℤ)) ≤ (p : ℝ) ^ (0 : ℤ) := by
          rw [zpow_le_zpow_iff_right₀ hp1]; omega
        simpa using h1
      set t' : ℤ_[p] := ⟨t'Q, ht'_le1⟩
      set u : ℤ_[p] := αj + t'
      set x : ℚ_[p] := c + (p : ℚ_[p]) ^ γ * (u : ℚ_[p])
      have hu_dist_αj : ‖u - αj‖ ≤ (p : ℝ) ^ (-(R1 : ℤ)) := by
        have : u - αj = t' := by simp [u]
        rw [this]; exact ht'_norm
      have hu_dist0 : ‖u - (u0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(R0 : ℤ)) := by
        have hsplit : u - (u0 : ℤ_[p]) = (u - αj) + (αj - (u0 : ℤ_[p])) := by ring
        rw [hsplit]
        refine le_trans (PadicInt.nonarchimedean _ _) (max_le ?_ hαj_dist)
        refine le_trans hu_dist_αj ?_
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        rw [zpow_le_zpow_iff_right₀ hp1]; omega
      have hu_ne_αj : u ≠ αj := by
        intro h0
        have ht0 : t' = 0 := by simpa [u] using h0
        exact ht'_ne (congrArg Subtype.val ht0)
      -- Now verify `substForm_iff` for `x`!
      set ν2 := PasForm.consEnv γ' (PasForm.consEnv γ ν)
      refine ⟨x, (substForm_iff 2 m _ φ hqf hM x ρ (PasForm.consEnv c ρ) ν ν2
        (fun _ => rfl) ?_).1 hsubst⟩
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
            by_cases h2 : hasHenselRootInBall p C m R0 R csi u0 = true
            · simp only [h2, ↓reduceIte]
              split <;> rfl
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              split <;> rfl) hmem]
      by_cases heq : fi = fj
      · subst heq
        simp only [↓reduceIte]
        obtain ⟨hg_ne, hg_val, hg_ac⟩ := (hαj_lin u hu_dist0).2 hu_ne_αj
        have hfx_eq : evalPPoly fi (PasForm.consEnv x ρ) =
            (p : ℚ_[p]) ^ Mj_val * ((gj.eval u : ℤ_[p]) : ℚ_[p]) := by
          have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mj_val hgej u
          rw [← uEval_toUPoly, h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel,
            zpow_zero, one_mul]
        have hfx_ne : evalPPoly fi (PasForm.consEnv x ρ) ≠ 0 := by
          rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hg_ne
        have huα_eq : ((u - αj : ℤ_[p]) : ℚ_[p]) = t'Q := by
          have : u - αj = t' := add_sub_cancel_left αj t'
          rw [this]
        refine ⟨hfx_ne, ?_, ?_⟩
        · rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hg_ne,
            padic_valuation_p_zpow, hg_val, huα_eq, ht'_val]
          simp only [Mj_val, evalVTerm, evalVTerm_shiftZ1, ν2, PasForm.consEnv]; ring
        · rw [hfx_eq, padicAC_p_zpow_mul m Mj_val hg_ne, hg_ac, huα_eq, ht'_ac, hmod_eq, Nat.cast_mul]
      · simp only [heq, ↓reduceIte]
        cases mdi with
        | zero =>
          have h0 := modeCond_sound R (toUPoly fi) .zero c ρ γ ν (hmodes fi .zero hmem)
          rw [← uEval_toUPoly]; exact h0 _
        | nonzero k0i csi =>
          have hmsi := modeCond_sound R (toUPoly fi) (.nonzero k0i csi) c ρ γ ν
            (hmodes fi (.nonzero k0i csi) hmem) (hcs_len fi k0i csi hmem)
          obtain ⟨_, hgei, hcoeffi⟩ := hmsi
          set Mi_val := evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) (minValTerm (toUPoly fi) k0i)
          set gi := rescaledPoly (toUPoly fi) c ρ γ Mi_val hgei
          have hfx_eq : evalPPoly fi (PasForm.consEnv x ρ) =
              (p : ℚ_[p]) ^ Mi_val * ((gi.eval u : ℤ_[p]) : ℚ_[p]) := by
            have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mi_val hgei u
            rw [← uEval_toUPoly, h1, ← mul_assoc, ← zpow_add₀ padic_p_ne_zero, add_neg_cancel,
              zpow_zero, one_mul]
          have hroot_i := hatRoot_ok fi (.nonzero k0i csi) hmem
          simp only [heq, ↓reduceIte] at hroot_i
          by_cases hhi : hasHenselRootInBall p C m R0 R csi u0 = true
          · simp only [hhi, ↓reduceIte]
            obtain ⟨_, _, _, αi, hαi_root, hαi_dist, hαi_lin⟩ :=
              hasHenselRootInBall_spec hm hR0 (by omega) gi csi u0 hcoeffi hhi
            -- Check `atRootSpec fi (.nonzero k0i csi)`:
            set opt :=
              match remModes.find? (fun (q : PPoly × RescaleMode) => q.1 == fi) with
              | some (_, RescaleMode.nonzero k0r csr) =>
                some
                  (((minValTerm (uPrem (toUPoly fi) fj').2 k0r).add
                        (VTerm.const ↑(valMod p R0 (modPolyEval (p ^ R0) csr u0)))).add
                      (VTerm.smul (-((uPrem (toUPoly fi) fj').1 : ℤ)) (VTerm.valOf (ppolyShift (uLeadCoeff fj')))),
                    acMod p R0 m (modPolyEval (p ^ R0) csr u0) * modInv p m bLc ^ (uPrem (toUPoly fi) fj').1 % p ^ m)
              | _ => none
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
              rw [hopt]
              dsimp only
              -- `fi(xj) = 0`, so `gi(αj) = 0`, so `αj = αi`!
              have hgi_αj : gi.eval αj = 0 := by
                apply Subtype.ext
                change ((gi.eval αj : ℤ_[p]) : ℚ_[p]) = 0
                rw [rescaledPoly_eval, uEval_toUPoly, hroot_i, mul_zero]
              have hαeq : αj = αi := (hαi_lin αj hαj_dist).1.1 hgi_αj
              have hu_ne_αi : u ≠ αi := hαeq ▸ hu_ne_αj
              obtain ⟨hg_ne, hg_val, hg_ac⟩ := (hαi_lin u hu_dist0).2 hu_ne_αi
              have hfx_ne : evalPPoly fi (PasForm.consEnv x ρ) ≠ 0 := by
                rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hg_ne
              have huα_eq : ((u - αi : ℤ_[p]) : ℚ_[p]) = t'Q := by
                rw [← hαeq]
                have : u - αj = t' := add_sub_cancel_left αj t'
                rw [this]
              refine ⟨hfx_ne, ?_, ?_⟩
              · rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hg_ne,
                  padic_valuation_p_zpow, hg_val, huα_eq, ht'_val]
                simp only [Mi_val, evalVTerm, evalVTerm_shiftZ1, ν2, PasForm.consEnv]; ring
              · rw [hfx_eq, padicAC_p_zpow_mul m Mi_val hg_ne, hg_ac, huα_eq, ht'_ac, hmod_eq, Nat.cast_mul]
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
              rw [hopt]
              dsimp only
              obtain ⟨hfi_xj_ne, hfi_xj_val, hfi_xj_ac⟩ := hroot_i
              -- `αj ≠ αi` since `fi(xj) ≠ 0`!
              have hαj_ne_αi : αj ≠ αi := by
                intro h0
                have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mi_val hgei αj
                have h2 : gi.eval αj = 0 := h0 ▸ hαi_root
                rw [h2, uEval_toUPoly] at h1
                exact hfi_xj_ne ((mul_eq_zero.1 h1.symm).resolve_left (zpow_ne_zero _ padic_p_ne_zero))
              obtain ⟨hgi_αj_ne, hgi_αj_val, hgi_αj_ac⟩ := (hαi_lin αj hαj_dist).2 hαj_ne_αi
              -- Compute `v(αj - αi)` and `ac_m(αj - αi)` from `hfi_xj_val` and `hfi_xj_ac`!
              have hgi_αj_eq : ((gi.eval αj : ℤ_[p]) : ℚ_[p]) =
                  (p : ℚ_[p]) ^ (-Mi_val) * evalPPoly fi (PasForm.consEnv xj ρ) := by
                have h1 := rescaledPoly_eval (toUPoly fi) c ρ γ Mi_val hgei αj
                rwa [uEval_toUPoly] at h1
              set dEv_i := modPolyDeriv (p ^ R) csi u0
              set diV := valMod p R dEv_i
              set diAc := acMod p R m dEv_i
              have hd_spec := hasHenselRootInBall_spec hm hR0 (by omega) gi csi u0 hcoeffi hhi
              have hdiAc_unit : diAc ∈ unitsMod p m := by
                have hdi_ne := hd_spec.1
                have hdi_ac := hd_spec.2.2.1
                have hnot := padicAC_not_dvd_p (p := p) (m := m) hm hdi_ne
                rw [hdi_ac] at hnot
                have hlt : diAc < p ^ m := Nat.mod_lt _ (pow_pos hp.pos m)
                rw [ZMod.val_natCast_of_lt hlt] at hnot
                have hm0 : m ≠ 0 := by omega
                simp only [unitsMod, beq_iff_eq, hm0, ↓reduceIte, List.mem_filter, List.mem_range,
                  bne_iff_ne, ne_eq, decide_eq_true_eq]
                exact ⟨hlt, fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)⟩
              have hαdiff_ne : ((αj - αi : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
                intro h0; exact hαj_ne_αi (sub_eq_zero.1 (Subtype.ext h0))
              have hαdiff_val : ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation =
                  evalVTerm (PasForm.consEnv c ρ) ν2
                    (VTerm.add (vtRoot.shiftZ 1)
                      (.neg (.add ((minValTerm (toUPoly fi) k0i).shiftZ 1) (.const (diV : ℤ))))) := by
                have hv1 := congrArg Padic.valuation hgi_αj_eq
                rw [hgi_αj_val, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hfi_xj_ne,
                  padic_valuation_p_zpow, hfi_xj_val] at hv1
                simp only [evalVTerm, evalVTerm_shiftZ1, ν2]
                change ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation =
                  evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) vtRoot + -(Mi_val + (diV : ℤ))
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
              -- Retrieve the choice `ch` for `fi` from `pairs = otherHensels.zip choices`:
              set otherHensels := fModes.filter fun (f', md') =>
                f' != fj && match md' with
                | .nonzero _ csi' => hasHenselRootInBall p C m R0 R csi' u0
                | .zero => false
              have hfi_other : (fi, .nonzero k0i csi) ∈ otherHensels := by
                simp [otherHensels, List.mem_filter, hmem, heq, hhi]
              have hlen_ch : choices.length = otherHensels.length := by
                rw [mem_listProduct] at hch_mem
                have hlen := hch_mem.length_eq
                simp only [List.length_map] at hlen
                exact hlen
              have hpair_ex : ∃ ch, ((fi, .nonzero k0i csi), ch) ∈ otherHensels.zip choices := by
                obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hfi_other
                refine ⟨choices[idx]'(by omega), ?_⟩
                rw [List.mem_iff_getElem]
                refine ⟨idx, by simp [hlen_ch]; exact hidx, by simp [hget]⟩
              obtain ⟨ch, hpair_mem⟩ := hpair_ex
              have hother_nodup : ((otherHensels.zip choices).map (fun q => q.1.1)).Nodup := by
                have hmap : (otherHensels.zip choices).map (fun q => q.1.1) =
                    otherHensels.map Prod.fst := by
                  calc (otherHensels.zip choices).map (fun q => q.1.1)
                      = ((otherHensels.zip choices).map Prod.fst).map Prod.fst := by
                          rw [List.map_map]; rfl
                    _ = otherHensels.map Prod.fst := by rw [List.map_fst_zip (by omega)]
                rw [hmap]
                exact hnodup.sublist (List.Sublist.map _ (List.filter_sublist))
              have hfind_pair : (otherHensels.zip choices).find? (fun q => q.1.1 == fi) =
                  some ((fi, .nonzero k0i csi), ch) := by
                -- Same as `find?_of_mem_nodup`!
                have haux : ∀ (l : List ((PPoly × RescaleMode) × ℕ)),
                    (l.map (fun q => q.1.1)).Nodup → ((fi, .nonzero k0i csi), ch) ∈ l →
                    l.find? (fun q => q.1.1 == fi) = some ((fi, .nonzero k0i csi), ch) := by
                  intro l; induction l with
                  | nil => intro _ hm; simp at hm
                  | cons q tl ihl =>
                    intro hnd hm
                    simp only [List.map_cons, List.nodup_cons] at hnd
                    simp only [List.find?]
                    rcases List.mem_cons.1 hm with rfl | htl
                    · simp
                    · have hne' : q.1.1 ≠ fi := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨_, htl, rfl⟩)
                      have hf : (q.1.1 == fi) = false := by simp [hne']
                      simp only [hf]; exact ihl hnd.2 htl
                exact haux _ hother_nodup hpair_mem
              have hch_cond := hgamConds _ (List.mem_cons_of_mem _
                (List.mem_map.2 ⟨((fi, .nonzero k0i csi), ch), hpair_mem, rfl⟩))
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
              rw [hopt] at hch_cond
              dsimp only at hch_cond
              -- Now compute `u - αi = (αj - αi) + t'` in all 3 cases of `ch`:
              have huαi_split : ((u - αi : ℤ_[p]) : ℚ_[p]) = ((αj - αi : ℤ_[p]) : ℚ_[p]) + t'Q := by
                change ((αj + t' - αi : ℤ_[p]) : ℚ_[p]) = _
                push_cast; ring
              have hαdiff_val' : ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation =
                  evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν)) (VTerm.shiftZ 1 vtRoot) +
                    -(evalVTerm (PasForm.consEnv c ρ) (PasForm.consEnv γ' (PasForm.consEnv γ ν))
                        (VTerm.shiftZ 1 (minValTerm (toUPoly fi) k0i)) +
                      (valMod p R (modPolyDeriv (p ^ R) csi u0) : ℤ)) := by
                simpa only [evalVTerm, ν2] using hαdiff_val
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
                    have hadd := padic_add_val_ac_of_delta hm hαdiff_ne ht'_ne hαdiff_ac ht'_ac hveq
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
                        have hadd := padic_add_val_ac_of_delta hm hαdiff_ne ht'_ne hαdiff_ac ht'_ac hveq hnc
                        rw [huαi_split]
                        refine ⟨hadd.1, ?_, ?_⟩
                        · rw [hadd.2.1]; simp only [evalVTerm, ν2, PasForm.consEnv]; omega
                        · simpa using hadd.2.2
                    · have hchmf : (ch == m) = false := by simp [hcheqm]
                      simp only [hchmf, Bool.false_eq_true, ↓reduceIte] at hch_cond ⊢
                      by_cases hch2m : ch < 2 * m
                      · simp only [hch2m, ↓reduceIte, eval_simpAnd, PasForm.eval, evalPasAtom,
                          evalVTerm, ν2, PasForm.consEnv] at hch_cond ⊢
                        rw [← hαdiff_val'] at hch_cond
                        have hveq : ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation =
                            t'Q.valuation + ((ch - m : ℕ) : ℤ) := by omega
                        have hadd := padic_add_val_ac_of_delta hm ht'_ne hαdiff_ne ht'_ac hαdiff_ac hveq
                          (fun h => by omega)
                        rw [huαi_split, add_comm]
                        exact ⟨hadd.1, by rw [hadd.2.1]; exact ht'_val, hadd.2.2⟩
                      · simp only [hch2m, ↓reduceIte, PasForm.eval, evalPasAtom, evalVTerm,
                          ν2, PasForm.consEnv] at hch_cond ⊢
                        rw [← hαdiff_val'] at hch_cond
                        have hlt : t'Q.valuation < ((αj - αi : ℤ_[p]) : ℚ_[p]).valuation := by omega
                        rw [huαi_split, add_comm]
                        exact ⟨padic_add_ne_zero_of_val_lt ht'_ne hαdiff_ne hlt,
                          (padic_valuation_add_of_val_lt ht'_ne hαdiff_ne hlt).trans ht'_val,
                          (padicAC_add_of_val_ge hm ht'_ne hαdiff_ne (by omega)).trans ht'_ac⟩
              have hu_ne_αi : u ≠ αi := by
                intro h0; exact huαi_ok.1 (by simp [h0])
              obtain ⟨hg_ne, hg_val, hg_ac⟩ := (hαi_lin u hu_dist0).2 hu_ne_αi
              have hfx_ne : evalPPoly fi (PasForm.consEnv x ρ) ≠ 0 := by
                rw [hfx_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hg_ne
              simp only [hfind_pair]
              refine ⟨hfx_ne, ?_, ?_⟩
              · rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hg_ne,
                  padic_valuation_p_zpow, hg_val, huαi_ok.2.1]
                simp only [evalVTerm, evalVTerm_shiftZ1, ν2, Mi_val]
                split_ifs <;> ring
              · rw [hfx_eq, padicAC_p_zpow_mul m Mi_val hg_ne, hg_ac, huαi_ok.2.2, hmod_eq]
                split_ifs <;> simp only [Nat.cast_mul]
          · -- `f_i` is `isConstInBall`!
            simp only [hhi, Bool.false_eq_true, ↓reduceIte]
            have hci : isConstInBall p C m R0 R csi u0 = true :=
              (hclass fi k0i csi hmem).resolve_left hhi
            have hconst := isConstInBall_spec hm hR0 hR1 (by omega) gi csi u0 hcoeffi hci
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
            set opt :=
              match remModes.find? (fun (q : PPoly × RescaleMode) => q.1 == fi) with
              | some (_, RescaleMode.nonzero k0r csr) =>
                some
                  (((minValTerm (uPrem (toUPoly fi) fj').2 k0r).add
                        (VTerm.const ↑(valMod p R0 (modPolyEval (p ^ R0) csr u0)))).add
                      (VTerm.smul (-((uPrem (toUPoly fi) fj').1 : ℤ)) (VTerm.valOf (ppolyShift (uLeadCoeff fj')))),
                    acMod p R0 m (modPolyEval (p ^ R0) csr u0) * modInv p m bLc ^ (uPrem (toUPoly fi) fj').1 % p ^ m)
              | _ => none
            cases hopt : opt with
            | none =>
              rw [hopt] at hroot_i; exact absurd hroot_i hfxj_ne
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
              rw [hopt]
              dsimp only
              refine ⟨hfx_ne, ?_, ?_⟩
              · have hval_xj : (evalPPoly fi (PasForm.consEnv xj ρ)).valuation =
                    Mi_val + ((gi.eval αj : ℤ_[p]) : ℚ_[p]).valuation := by
                  rw [hfxj_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hconst.1,
                    padic_valuation_p_zpow]
                rw [hfx_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hconst.2.1,
                  padic_valuation_p_zpow, hconst.2.2.1, ← hval_xj, hroot_i.2.1, evalVTerm_shiftZ1]
              · rw [hfx_eq, padicAC_p_zpow_mul m Mi_val hconst.2.1, hconst.2.2.2,
                  ← padicAC_p_zpow_mul m Mi_val hconst.1, ← hfxj_eq, hroot_i.2.2]

/-- Soundness of `offCenterCond`. -/
theorem offCenterCond_sound (d : ℕ) (φ : PasForm) (hqf : φ.isQF)
    (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ : ℤ) (ν : ℕ → ℤ)
    (h : (offCenterCond p d φ).eval (PasForm.consEnv c ρ) (PasForm.consEnv γ ν)) :
    ∃ x : ℚ_[p], φ.eval (PasForm.consEnv x ρ) ν := by
  unfold offCenterCond at h
  rw [eval_simpBigOr] at h
  rcases h with ⟨_, hmem, hpair⟩
  rcases List.mem_map.1 hmem with ⟨fModes, hfModes_mem, rfl⟩
  rw [eval_simpAnd] at hpair
  obtain ⟨hconds, hor⟩ := hpair
  rw [eval_simpBigAnd] at hconds
  have hmodes : ∀ f md, (f, md) ∈ fModes →
      (modeCond p (3 * D_bound p (d + 1) + 3 * φ.maxAcMod) (toUPoly f) md).eval
        (PasForm.consEnv c ρ) (PasForm.consEnv γ ν) := fun f md hm =>
    hconds _ (List.mem_map.2 ⟨(f, md), hm, rfl⟩)
  -- Key list invariants from `hfModes_mem`:
  rw [mem_listProduct] at hfModes_mem
  have hfst_eq : fModes.map Prod.fst = φ.polys.dedup := by
    have h1 : ∀ (l : List PPoly) (fm : List (PPoly × RescaleMode)),
        List.Forall₂ (fun x s => x ∈ s) fm
          (l.map fun f => (candModesFor p (3 * D_bound p (d + 1) + 3 * φ.maxAcMod) (toUPoly f)).map fun md => (f, md)) →
        fm.map Prod.fst = l := by
      intro l; induction l with
      | nil => intro fm hf; cases hf; rfl
      | cons a tl ihl =>
        intro fm hf; cases hf with
        | cons ha htl =>
          rcases List.mem_map.1 ha with ⟨md, _, rfl⟩
          simp [ihl _ htl]
    exact h1 _ _ hfModes_mem
  have hnodup : (fModes.map Prod.fst).Nodup := hfst_eq ▸ List.nodup_dedup _
  have hcov : ∀ f ∈ φ.polys, ∃ md, (f, md) ∈ fModes := by
    intro f hf
    have hf' : f ∈ fModes.map Prod.fst := hfst_eq ▸ List.mem_dedup.2 hf
    rcases List.mem_map.1 hf' with ⟨⟨f', md⟩, hmem', rfl⟩
    exact ⟨md, hmem'⟩
  have hcs_len : ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fModes → cs.length = (toUPoly f).length := by
    have h1 : ∀ (l : List PPoly) (fm : List (PPoly × RescaleMode)),
        List.Forall₂ (fun x s => x ∈ s) fm
          (l.map fun f => (candModesFor p (3 * D_bound p (d + 1) + 3 * φ.maxAcMod) (toUPoly f)).map fun md => (f, md)) →
        ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fm → cs.length = (toUPoly f).length := by
      intro l; induction l with
      | nil => intro fm hf; cases hf; intro _ _ _ hm; simp at hm
      | cons a tl ihl =>
        intro fm hf; cases hf with
        | cons ha htl =>
          intro f k0 cs hmem'
          rcases List.mem_cons.1 hmem' with rfl | htl_m
          · rcases List.mem_map.1 ha with ⟨md, hmd, heq⟩
            injection heq with h1 h2; subst h1; subst h2
            exact (candModesFor_cs_len _ _ _ _ hmd).2
          · exact ihl _ htl f k0 cs htl_m
    exact h1 _ _ hfModes_mem
  have hm := φ.maxAcMod_pos
  rw [eval_simpOr] at hor
  rcases hor with hA | hB
  · rw [eval_simpBigOr] at hA
    rcases hA with ⟨_, hmem3, hbr⟩
    rcases List.mem_map.1 hmem3 with ⟨u3, hu3, rfl⟩
    exact concreteUnitBranch_sound φ.maxAcMod (3 * D_bound p (d + 1) + 3 * φ.maxAcMod)
      hm (by omega) φ hqf (le_refl _) fModes hnodup hcov hcs_len c ρ γ ν hmodes u3 hu3 hbr
  · rw [eval_simpBigOr] at hB
    rcases hB with ⟨_, hmem0, hB1⟩
    rcases List.mem_map.1 hmem0 with ⟨u0, _, rfl⟩
    rw [eval_simpBigOr] at hB1
    rcases hB1 with ⟨_, hmemj, hB2⟩
    rcases List.mem_map.1 hmemj with ⟨⟨fj, mdj⟩, hfj_mem, rfl⟩
    cases mdj with
    | zero => exact False.elim hB2
    | nonzero k0j csj =>
      dsimp only at hB2
      split_ifs at hB2 with hnh hnc
      · exact False.elim hB2
      · exact False.elim hB2
      · have hhj : hasHenselRootInBall p (D_bound p (d + 1)) φ.maxAcMod
            (D_bound p (d + 1) + φ.maxAcMod) (3 * D_bound p (d + 1) + 3 * φ.maxAcMod) csj u0 = true := by
          simpa using hnh
        have hclass : ∀ f k0 cs, (f, RescaleMode.nonzero k0 cs) ∈ fModes →
            hasHenselRootInBall p (D_bound p (d + 1)) φ.maxAcMod
              (D_bound p (d + 1) + φ.maxAcMod) (3 * D_bound p (d + 1) + 3 * φ.maxAcMod) cs u0 = true ∨
            isConstInBall p (D_bound p (d + 1)) φ.maxAcMod
              (D_bound p (d + 1) + φ.maxAcMod) (3 * D_bound p (d + 1) + 3 * φ.maxAcMod) cs u0 = true := by
          simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hnc
          intro f k0 cs hmem'
          simpa using hnc (f, .nonzero k0 cs) hmem'
        rw [eval_simpBigOr] at hB2
        rcases hB2 with ⟨_, hmemp, hB3⟩
        rcases List.mem_map.1 hmemp with ⟨fj', hfj'_f, rfl⟩
        have hfj'_mem : fj' ∈ trimPrefixes (toUPoly fj) := (List.mem_filter.1 hfj'_f).1
        have hfj'_len : 2 ≤ fj'.length := by simpa using (List.mem_filter.1 hfj'_f).2
        rw [eval_simpBigOr] at hB3
        rcases hB3 with ⟨_, hmemb, hB4⟩
        rcases List.mem_map.1 hmemb with ⟨bLc, hbLc, rfl⟩
        rw [eval_simpBigOr] at hB4
        rcases hB4 with ⟨_, hmemr, hbr⟩
        rcases List.mem_map.1 hmemr with ⟨remModes, hrem_mem, rfl⟩
        rw [mem_listProduct] at hrem_mem
        have hrem_fst : remModes.map Prod.fst = fModes.map Prod.fst := by
          have h1 : ∀ (fm : List (PPoly × RescaleMode)) (rm : List (PPoly × RescaleMode)),
              List.Forall₂ (fun x s => x ∈ s) rm
                (fm.map fun (fi, mdi) =>
                  if fi = fj then [(fi, RescaleMode.zero)]
                  else match mdi with
                  | .zero => [(fi, RescaleMode.zero)]
                  | .nonzero _ _ =>
                    (candModesFor p (D_bound p (d + 1) + φ.maxAcMod) (uPrem (toUPoly fi) fj').2).map
                      fun rmd => (fi, rmd)) →
              rm.map Prod.fst = fm.map Prod.fst := by
            intro fm; induction fm with
            | nil => intro rm hr; cases hr; rfl
            | cons q tl ihf =>
              intro rm hr; cases hr with
              | cons hq htl =>
                rcases q with ⟨fi, mdi⟩
                dsimp only at hq
                split_ifs at hq
                · simp only [List.mem_singleton] at hq; subst hq; simp [ihf _ htl]
                · cases mdi with
                  | zero => simp only [List.mem_singleton] at hq; subst hq; simp [ihf _ htl]
                  | nonzero _ _ =>
                    rcases List.mem_map.1 hq with ⟨rmd, _, rfl⟩; simp [ihf _ htl]
          exact h1 _ _ hrem_mem
        have hrem_nodup : (remModes.map Prod.fst).Nodup := hrem_fst ▸ hnodup
        have hrem_len : ∀ fi k0r csr, (fi, RescaleMode.nonzero k0r csr) ∈ remModes →
            csr.length = (uPrem (toUPoly fi) fj').2.length := by
          have h1 : ∀ (fm : List (PPoly × RescaleMode)) (rm : List (PPoly × RescaleMode)),
              List.Forall₂ (fun x s => x ∈ s) rm
                (fm.map fun (fi, mdi) =>
                  if fi = fj then [(fi, RescaleMode.zero)]
                  else match mdi with
                  | .zero => [(fi, RescaleMode.zero)]
                  | .nonzero _ _ =>
                    (candModesFor p (D_bound p (d + 1) + φ.maxAcMod) (uPrem (toUPoly fi) fj').2).map
                      fun rmd => (fi, rmd)) →
              ∀ fi k0r csr, (fi, RescaleMode.nonzero k0r csr) ∈ rm →
                csr.length = (uPrem (toUPoly fi) fj').2.length := by
            intro fm; induction fm with
            | nil => intro rm hr; cases hr; intro _ _ _ h; simp at h
            | cons q tl ihf =>
              intro rm hr; cases hr with
              | cons hq htl =>
                intro fi k0r csr hmem'
                rcases List.mem_cons.1 hmem' with rfl | htl_m
                · rcases q with ⟨fi', mdi⟩
                  dsimp only at hq
                  split_ifs at hq
                  · simp at hq
                  · cases mdi with
                    | zero => simp at hq
                    | nonzero _ _ =>
                      rcases List.mem_map.1 hq with ⟨rmd, hrmd, heq⟩
                      injection heq with h1 h2; subst h1; subst h2
                      exact (candModesFor_cs_len _ _ _ _ hrmd).2
                · exact ihf _ htl fi k0r csr htl_m
          exact h1 _ _ hrem_mem
        exact henselNearBranch_sound hm rfl rfl (le_refl _) φ hqf (le_refl _) fModes hnodup hcov
          hcs_len c ρ γ ν hmodes u0 fj k0j csj hfj_mem hhj hclass fj' hfj'_mem hfj'_len bLc hbLc
          remModes hrem_nodup hrem_len hbr

end QEProofs

end FODecide.Padic
