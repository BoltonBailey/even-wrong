/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.PadicHensel

/-!
# `p`-adic Fields — Cohen's Dichotomy and Concrete Modular Ball Lemmas

1. `D_bound`, `B_bound`: computable derivative/Hensel valuation bounds by degree `d`.
2. `cohen_dichotomy`: for any polynomial `f` of degree `≤ d` and any center `c` at least as close
   to `x` as all roots of all nonzero derivatives `f^{(1)}, ..., f^{(d-1)}`, either the rescaled
   polynomial `g(u)` has `v(g(u)) < B_bound p d m` (constant ball) or `v(g'(u)) ≤ D_bound p d`
   (Hensel ball).
3. Concrete modular polynomial evaluation (`modPolyEval`, `modPolyDeriv`, `valMod`, `acMod`)
   and bridge lemmas to `PadicInt.toZModPow`, `padic_const_ball`, and `padic_hensel_ball`.
-/

@[expose] public section

namespace FODecide.Padic

/-! ### Section 1: Computable Degree Bounds `D_bound` and `B_bound` -/

/-- Paired recursion returning `(D_bound p d, B_bound p d 1)`. -/
def dBoundPair (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | d + 1 =>
    let (_, bPrev) := dBoundPair p d
    let D := maxPadicValComp p (d + 1) + (bPrev - 1)
    (D, 2 * D + 1)

def D_bound (p d : ℕ) : ℕ := (dBoundPair p d).1

def B_bound (p d m : ℕ) : ℕ := 2 * D_bound p d + m

theorem B_bound_one_eq (p d : ℕ) : B_bound p d 1 = (dBoundPair p d).2 := by
  cases d <;> simp [B_bound, D_bound, dBoundPair]

theorem D_bound_succ (p d : ℕ) :
    D_bound p (d + 1) = maxPadicValComp p (d + 1) + (B_bound p d 1 - 1) := by
  rw [B_bound_one_eq]; simp [D_bound, dBoundPair]

theorem B_bound_pos (p d m : ℕ) (hm : 1 ≤ m) : 1 ≤ B_bound p d m := by
  unfold B_bound; omega

/-! ### Section 2: Hasse Derivatives of `uDeriv` and Cohen's Dichotomy -/

theorem uDeriv_length_le (u : PUPoly) : (uDeriv u).length ≤ u.length - 1 :=
  uHasseDeriv_length_le 1 u

theorem uEval_hasseDeriv_deriv {R : Type*} [CommRing R] (k : ℕ) (u : PUPoly) (c : R) (ρ : ℕ → R) :
    uEval (uHasseDeriv k (uDeriv u)) c ρ = ((k + 1 : ℕ) : R) * uEval (uHasseDeriv (k + 1) u) c ρ := by
  -- Use `uEval_hasseDeriv` and `uDeriv` coefficient formula!
  have hgetD : ∀ (v : PUPoly) (j i : ℕ),
      evalPPoly ((uHasseDerivAux 1 j v).getD i []) ρ =
        if j = 0 then ((i + 1 : ℕ) : R) * evalPPoly (v.getD (i + 1) []) ρ
        else ((i + j : ℕ) : R) * evalPPoly (v.getD i []) ρ := by
    intro v
    induction v with
    | nil =>
      intro j i; simp [uHasseDerivAux, evalPPoly]
    | cons a tl ih =>
      intro j i
      unfold uHasseDerivAux
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.zero_lt_one, ↓reduceIte, ih 1 i, Nat.one_ne_zero, List.getD_cons_succ]
      · have hlt : ¬ (j < 1) := by omega
        simp only [hlt, hj0, ↓reduceIte]
        cases i with
        | zero =>
          simp [evalPPoly_mul, evalPPoly_const, Nat.choose_one_right]
        | succ i =>
          simp only [List.getD_cons_succ, ih (j + 1) i, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte]
          have hadd : i + (j + 1) = i + 1 + j := by omega
          rw [hadd]
  rw [uEval_hasseDeriv, uEval_hasseDeriv, Finset.mul_sum]
  have hlen : (uDeriv u).length = u.length - 1 := by
    have h1 : ∀ (v : PUPoly) (j : ℕ),
        (uHasseDerivAux 1 j v).length = if j = 0 then v.length - 1 else v.length := by
      intro v; induction v with
      | nil => intro j; simp [uHasseDerivAux]
      | cons a tl ih =>
        intro j; unfold uHasseDerivAux
        by_cases hj0 : j = 0
        · subst hj0; simp [ih 1]
        · have hlt : ¬ (j < 1) := by omega
          simp [hlt, hj0, ih (j + 1)]
    simpa [uDeriv, uHasseDeriv] using h1 u 0
  rw [hlen]
  cases u with
  | nil => simp
  | cons a tl =>
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    have h0 : Nat.choose 0 (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.succ_pos k)
    simp only [h0, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hg := hgetD (a :: tl) 0 i
    simp only [↓reduceIte] at hg
    change (Nat.choose i k : R) * evalPPoly ((uHasseDerivAux 1 0 (a :: tl)).getD i []) ρ * c ^ (i - k) = _
    rw [hg]
    have hch : (i + 1) * Nat.choose i k = (k + 1) * Nat.choose (i + 1) (k + 1) := by
      have := Nat.add_one_mul_choose_eq i k
      linarith
    have hchR : ((i + 1 : ℕ) : R) * (Nat.choose i k : R) =
        ((k + 1 : ℕ) : R) * (Nat.choose (i + 1) (k + 1) : R) := by
      have := congrArg (Nat.cast (R := R)) hch
      simpa [Nat.cast_mul] using this
    have hsub : i + 1 - (k + 1) = i - k := by omega
    rw [hsub]
    calc (Nat.choose i k : R) * (((i + 1 : ℕ) : R) * evalPPoly ((a :: tl).getD (i + 1) []) ρ) * c ^ (i - k)
        = (((i + 1 : ℕ) : R) * (Nat.choose i k : R)) * evalPPoly ((a :: tl).getD (i + 1) []) ρ * c ^ (i - k) := by ring
      _ = (((k + 1 : ℕ) : R) * (Nat.choose (i + 1) (k + 1) : R)) *
            evalPPoly ((a :: tl).getD (i + 1) []) ρ * c ^ (i - k) := by rw [hchR]
      _ = ((k + 1 : ℕ) : R) * ((Nat.choose (i + 1) (k + 1) : R) *
            evalPPoly ((a :: tl).getD (i + 1) []) ρ * c ^ (i - k)) := by ring

section CohenDichotomy

variable {p : ℕ} [Fact p.Prime]

/-- Iterated formal derivative `uDeriv^[k] f`. -/
def uIterDeriv : ℕ → PUPoly → PUPoly
  | 0, f => f
  | k + 1, f => uIterDeriv k (uDeriv f)

theorem uIterDeriv_succ_right (k : ℕ) (f : PUPoly) :
    uIterDeriv (k + 1) f = uIterDeriv k (uDeriv f) := rfl

/-- **Cohen's Dichotomy** (100% over `ℚ_[p]`):
    For any polynomial `f` with `f.length ≤ d + 1`, any `c, x ∈ ℚ_[p]` with `t = x - c ≠ 0`,
    `γ = t.valuation`, `u = p^{-γ} * t ∈ ℤ_[p]^×`, and `M = min_k (v(f^{[k]}(c)) + k * γ)`:
    if `c` is at least as close to `x` as every root of every nonzero iterated derivative
    `uIterDeriv k f` (`1 ≤ k ≤ d`), then for `g := rescaledPoly f c ρ γ M hge` and any `m ≥ 1`:
    either `g(u) ≠ 0 ∧ v(g(u)) < B_bound p d m`, or `g'(u) ≠ 0 ∧ v(g'(u)) ≤ D_bound p d`! -/
theorem cohen_dichotomy :
    ∀ (d : ℕ) (f : PUPoly) (_hdeg : f.length ≤ d + 1)
      (ρ : ℕ → ℚ_[p]) (c x : ℚ_[p]) (ht : x - c ≠ 0)
      (u : ℤ_[p]) (hu_eq : (p : ℚ_[p]) ^ (x - c).valuation * (u : ℚ_[p]) = x - c)
      (M : ℤ)
      (hge : ∀ k < f.length, uEval (uHasseDeriv k f) c ρ = 0 ∨
        M ≤ (uEval (uHasseDeriv k f) c ρ).valuation + k * (x - c).valuation)
      (hmin : ∃ k0 < f.length, uEval (uHasseDeriv k0 f) c ρ ≠ 0 ∧
        (uEval (uHasseDeriv k0 f) c ρ).valuation + k0 * (x - c).valuation = M)
      (hclose : ∀ k, 1 ≤ k → k ≤ d →
        (∃ y : ℚ_[p], uEval (uIterDeriv k f) y ρ ≠ 0) →
        ∀ α : ℚ_[p], uEval (uIterDeriv k f) α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖)
      (m : ℕ) (hm : 1 ≤ m),
      let g := rescaledPoly f c ρ (x - c).valuation M hge
      (((g.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
        ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation < (B_bound p d m : ℤ)) ∨
      (((g.derivative.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
        ((g.derivative.eval u : ℤ_[p]) : ℚ_[p]).valuation ≤ (D_bound p d : ℤ)) := by
  intro d
  induction d with
  | zero =>
    intro f hdeg ρ c x ht u hu_eq M hge hmin _ m hm
    left
    obtain ⟨k0, hk0_lt, hk0_ne, hk0_eq⟩ := hmin
    have hk0 : k0 = 0 := by omega
    subst hk0
    have hflen : f.length = 1 := by omega
    have hgeval : (((rescaledPoly f c ρ (x - c).valuation M hge).eval u : ℤ_[p]) : ℚ_[p]) =
        (p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv 0 f) c ρ := by
      rw [rescaledPoly_eval, hu_eq, add_sub_cancel]
      have h1 := uEval_taylor f c (x - c) ρ
      rw [add_sub_cancel, hflen, Finset.sum_range_one, pow_zero, mul_one] at h1
      rw [h1]
    rw [hgeval]
    have hne : (p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv 0 f) c ρ ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hk0_ne
    refine ⟨hne, ?_⟩
    rw [Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hk0_ne, padic_valuation_p_zpow]
    simp only [Nat.cast_zero, zero_mul, add_zero] at hk0_eq
    have : (B_bound p 0 m : ℤ) = (m : ℤ) := by simp [B_bound, D_bound, dBoundPair]
    omega
  | succ d ih =>
    intro f hdeg ρ c x ht u hu_eq M hge hmin hclose m hm
    set γ := (x - c).valuation
    set g := rescaledPoly f c ρ γ M hge
    by_cases hsmall : ((g.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
        ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation < (B_bound p (d + 1) m : ℤ)
    · exact Or.inl hsmall
    · right
      have hge_B : ((g.eval u : ℤ_[p]) : ℚ_[p]) = 0 ∨
          (B_bound p (d + 1) m : ℤ) ≤ ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation := by
        by_cases h0 : ((g.eval u : ℤ_[p]) : ℚ_[p]) = 0
        · exact Or.inl h0
        · right; by_contra hlt; exact hsmall ⟨h0, by omega⟩
      have hu_ne : (u : ℚ_[p]) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu_eq; exact ht hu_eq.symm
      have hu_val : ((u : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
        have h1 : ((p : ℚ_[p]) ^ γ * (u : ℚ_[p])).valuation = γ := by rw [hu_eq]
        rw [Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hu_ne, padic_valuation_p_zpow] at h1
        omega
      -- Step 1: Some `k2 ≥ 1` achieves `M` (otherwise `k = 0` strictly dominates and `v(g(u)) = 0 < B`).
      have hk2_ex : ∃ k2, 1 ≤ k2 ∧ k2 < f.length ∧ uEval (uHasseDeriv k2 f) c ρ ≠ 0 ∧
          (uEval (uHasseDeriv k2 f) c ρ).valuation + k2 * γ = M := by
        by_contra hno
        push Not at hno
        obtain ⟨k0, hk0_lt, hk0_ne, hk0_eq⟩ := hmin
        have hk0 : k0 = 0 := by
          by_contra hne0
          exact hno k0 (by omega) hk0_lt hk0_ne hk0_eq
        subst hk0
        have hdom : ∀ k ∈ Finset.range f.length, k ≠ 0 →
            uEval (uHasseDeriv k f) c ρ * (x - c) ^ k ≠ 0 →
            (uEval (uHasseDeriv 0 f) c ρ * (x - c) ^ 0).valuation + 1 ≤
              (uEval (uHasseDeriv k f) c ρ * (x - c) ^ k).valuation := by
          intro k hk hk_ne hterm_ne
          have hkl : k < f.length := Finset.mem_range.1 hk
          have hfk_ne : uEval (uHasseDeriv k f) c ρ ≠ 0 := fun h0 => hterm_ne (by simp [h0])
          have hpow_val : ∀ n : ℕ, ((x - c) ^ n).valuation = (n : ℤ) * γ := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ, Padic.valuation_mul (pow_ne_zero n ht) ht, ihn]; push_cast; ring
          rw [pow_zero, mul_one, Padic.valuation_mul hfk_ne (pow_ne_zero k ht), hpow_val k]
          have hle := (hge k hkl).resolve_left hfk_ne
          have hneq := hno k (by omega) hkl hfk_ne
          simp only [Nat.cast_zero, zero_mul, add_zero] at hk0_eq
          omega
        have hsum := padic_sum_dominant (Finset.range f.length)
          (fun k => uEval (uHasseDeriv k f) c ρ * (x - c) ^ k)
          (Finset.mem_range.2 hk0_lt) (by simpa using hk0_ne) (le_refl 1) hdom
        have hfx : uEval f x ρ = ∑ k ∈ Finset.range f.length, uEval (uHasseDeriv k f) c ρ * (x - c) ^ k := by
          have := uEval_taylor f c (x - c) ρ; rwa [add_sub_cancel] at this
        have hgeval : ((g.eval u : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ (-M) * uEval f x ρ := by
          rw [rescaledPoly_eval, hu_eq, add_sub_cancel]
        rw [hgeval, hfx] at hge_B
        have hval0 : ((p : ℚ_[p]) ^ (-M) *
            ∑ k ∈ Finset.range f.length, uEval (uHasseDeriv k f) c ρ * (x - c) ^ k).valuation = 0 := by
          rw [Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hsum.1, padic_valuation_p_zpow,
            hsum.2.1, pow_zero, mul_one]
          simp only [Nat.cast_zero, zero_mul, add_zero] at hk0_eq
          omega
        rcases hge_B with h0 | hle
        · exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hsum.1 h0
        · rw [hval0] at hle
          have := B_bound_pos p (d + 1) m hm
          omega
      obtain ⟨k2, hk2_pos, hk2_lt, hk2_ne, hk2_eq⟩ := hk2_ex
      -- Step 2: Apply IH to `h = uDeriv f` (length ≤ d + 1 - 1 = d)!
      set h := uDeriv f
      have hdeg_h : h.length ≤ d + 1 := le_trans (uDeriv_length_le f) (by omega)
      have hk2_sub_lt : k2 - 1 < h.length := by
        have hlen : (uDeriv f).length = f.length - 1 := by
          have h1 : ∀ (v : PUPoly) (j : ℕ),
              (uHasseDerivAux 1 j v).length = if j = 0 then v.length - 1 else v.length := by
            intro v; induction v with
            | nil => intro j; simp [uHasseDerivAux]
            | cons a tl ihv =>
              intro j; unfold uHasseDerivAux
              by_cases hj0 : j = 0
              · subst hj0; simp [ihv 1]
              · have hlt : ¬ (j < 1) := by omega
                simp [hlt, hj0, ihv (j + 1)]
          simpa [uDeriv, uHasseDeriv] using h1 f 0
        change k2 - 1 < (uDeriv f).length
        omega
      have hk2_h_ne : uEval (uHasseDeriv (k2 - 1) h) c ρ ≠ 0 := by
        rw [uEval_hasseDeriv_deriv]
        have hsub : k2 - 1 + 1 = k2 := by omega
        rw [hsub]
        exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hk2_ne
      -- Existence of minimum valuation `M'` among nonzero Hasse derivatives of `h` at `c`:
      have hM'_ex : ∃ M' : ℤ,
          (∀ j < h.length, uEval (uHasseDeriv j h) c ρ = 0 ∨
            M' ≤ (uEval (uHasseDeriv j h) c ρ).valuation + j * γ) ∧
          (∃ j0 < h.length, uEval (uHasseDeriv j0 h) c ρ ≠ 0 ∧
            (uEval (uHasseDeriv j0 h) c ρ).valuation + j0 * γ = M') := by
        classical
        set S := (Finset.range h.length).filter (fun j => uEval (uHasseDeriv j h) c ρ ≠ 0)
        have hSne : S.Nonempty := ⟨k2 - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk2_sub_lt, hk2_h_ne⟩⟩
        obtain ⟨j0, hj0_mem, hj0_min⟩ := S.exists_min_image
          (fun j => (uEval (uHasseDeriv j h) c ρ).valuation + (j : ℤ) * γ) hSne
        refine ⟨(uEval (uHasseDeriv j0 h) c ρ).valuation + (j0 : ℤ) * γ, ?_, j0,
          Finset.mem_range.1 (Finset.mem_filter.1 hj0_mem).1, (Finset.mem_filter.1 hj0_mem).2, rfl⟩
        intro j hj
        by_cases h0 : uEval (uHasseDeriv j h) c ρ = 0
        · exact Or.inl h0
        · exact Or.inr (hj0_min j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h0⟩))
      obtain ⟨M', hge', hmin'⟩ := hM'_ex
      -- Compare `M'` with `M`:
      have hM'_le : M' ≤ (maxPadicValComp p (d + 1) : ℤ) + M - γ := by
        have h1 := (hge' (k2 - 1) hk2_sub_lt).resolve_left hk2_h_ne
        rw [uEval_hasseDeriv_deriv] at h1
        have hsub : k2 - 1 + 1 = k2 := by omega
        rw [hsub, Padic.valuation_mul (Nat.cast_ne_zero.2 (by omega)) hk2_ne] at h1
        have hk2_val := padic_valuation_natCast_le_maxPadicValComp (p := p) hk2_pos (by omega : k2 ≤ d + 1)
        have hsubZ : ((k2 - 1 : ℕ) : ℤ) = (k2 : ℤ) - 1 := by omega
        rw [hsubZ] at h1
        linarith
      -- Check closest-center hypothesis for `h`:
      have hclose_h : ∀ k, 1 ≤ k → k ≤ d →
          (∃ y : ℚ_[p], uEval (uIterDeriv k h) y ρ ≠ 0) →
          ∀ α : ℚ_[p], uEval (uIterDeriv k h) α ρ = 0 → ‖x - c‖ ≤ ‖x - α‖ := by
        intro k hk1 hkd
        exact hclose (k + 1) (by omega) (by omega)
      -- Apply IH to `h` with `m = 1`!
      have hih := ih h hdeg_h ρ c x ht u hu_eq M' hge' hmin' hclose_h 1 (le_refl 1)
      set gh := rescaledPoly h c ρ γ M' hge'
      rcases hih with ⟨hgh_ne, hgh_lt⟩ | ⟨hghd_ne, hghd_le⟩
      · -- Subcase 1: `gh(u) ≠ 0` and `v(gh(u)) < B_bound p d 1`!
        rw [rescaledPoly_eval, hu_eq, add_sub_cancel] at hgh_ne hgh_lt
        have hhx_ne : uEval h x ρ ≠ 0 := fun h0 => hgh_ne (by simp [h0])
        rw [Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hhx_ne, padic_valuation_p_zpow] at hgh_lt
        rw [rescaledPoly_deriv_eval, hu_eq, add_sub_cancel]
        refine ⟨mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hhx_ne, ?_⟩
        rw [Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hhx_ne, padic_valuation_p_zpow,
          D_bound_succ]
        have hBpos := B_bound_pos p d 1 (le_refl 1)
        omega
      · -- Subcase 2: if `gh(u) ≠ 0 ∧ v(gh(u)) < B_bound p d 1`, same as Subcase 1;
        -- otherwise `padic_hensel_ball` gives a root of `h = uDeriv f` strictly closer to `x` than `c`!
        by_cases hgh_small : ((gh.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
            ((gh.eval u : ℤ_[p]) : ℚ_[p]).valuation < (B_bound p d 1 : ℤ)
        · obtain ⟨hgh_ne, hgh_lt⟩ := hgh_small
          rw [rescaledPoly_eval, hu_eq, add_sub_cancel] at hgh_ne hgh_lt
          have hhx_ne : uEval h x ρ ≠ 0 := fun h0 => hgh_ne (by simp [h0])
          rw [Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hhx_ne, padic_valuation_p_zpow] at hgh_lt
          rw [rescaledPoly_deriv_eval, hu_eq, add_sub_cancel]
          refine ⟨mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hhx_ne, ?_⟩
          rw [Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hhx_ne, padic_valuation_p_zpow,
            D_bound_succ]
          have hBpos := B_bound_pos p d 1 (le_refl 1)
          omega
        · exfalso
          have hgh_ge : ((gh.eval u : ℤ_[p]) : ℚ_[p]) = 0 ∨
              (2 * D_bound p d + 1 : ℤ) ≤ ((gh.eval u : ℤ_[p]) : ℚ_[p]).valuation := by
            by_cases h0 : ((gh.eval u : ℤ_[p]) : ℚ_[p]) = 0
            · exact Or.inl h0
            · right; by_contra hlt; exact hgh_small ⟨h0, by unfold B_bound; omega⟩
          obtain ⟨αu, hαu_root, hαu_dist, _, _⟩ :=
            padic_hensel_ball gh u (le_refl 1) hghd_ne hghd_le hgh_ge
          set α : ℚ_[p] := c + (p : ℚ_[p]) ^ γ * (αu : ℚ_[p])
          have hα_root : uEval h α ρ = 0 := by
            have h1 := rescaledPoly_eval h c ρ γ M' hge' αu
            rw [hαu_root] at h1
            have h2 : (p : ℚ_[p]) ^ (-M') * uEval h α ρ = 0 := h1.symm
            exact (mul_eq_zero.1 h2).resolve_left (zpow_ne_zero _ padic_p_ne_zero)
          -- `h` is not identically zero since `h'(x) ≠ 0` (from `hghd_ne`)!
          have hh_nontriv : ∃ y : ℚ_[p], uEval h y ρ ≠ 0 := by
            by_contra hall
            push Not at hall
            have hpoly0 : uToPoly h ρ = 0 := by
              haveI : Infinite ℚ_[p] := Infinite.of_injective Nat.cast Nat.cast_injective
              apply Polynomial.funext; intro z; rw [uToPoly_eval, hall z, Polynomial.eval_zero]
            have hder0 : uEval (uDeriv h) x ρ = 0 := by
              rw [uEval_deriv, hpoly0, Polynomial.derivative_zero, Polynomial.eval_zero]
            rw [rescaledPoly_deriv_eval, hu_eq, add_sub_cancel, hder0, mul_zero] at hghd_ne
            exact hghd_ne rfl
          have hfar := hclose 1 (le_refl 1) (by omega) hh_nontriv α hα_root
          have hclose_α : ‖x - α‖ < ‖x - c‖ := by
            have hdiff : x - α = (p : ℚ_[p]) ^ γ * ((u : ℚ_[p]) - (αu : ℚ_[p])) := by
              have hx : x = c + (p : ℚ_[p]) ^ γ * (u : ℚ_[p]) := by rw [hu_eq]; ring
              simp only [α]; rw [hx]; ring
            rw [hdiff, norm_mul, norm_zpow, Padic.norm_p]
            have hxc_norm : ‖x - c‖ = (p : ℝ) ^ (-γ) := Padic.norm_eq_zpow_neg_valuation ht
            rw [hxc_norm, inv_zpow, ← zpow_neg]
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
            have hdist_lt : ‖(u : ℚ_[p]) - (αu : ℚ_[p])‖ < 1 := by
              have h1 : ‖(u : ℚ_[p]) - (αu : ℚ_[p])‖ = ‖αu - u‖ := by
                rw [← norm_neg]; congr 1; simp [neg_sub]
              rw [h1]
              calc ‖αu - u‖ ≤ (p : ℝ) ^ (-((D_bound p d + 1 : ℕ) : ℤ)) := hαu_dist
                _ < (p : ℝ) ^ (0 : ℤ) := by rw [zpow_lt_zpow_iff_right₀ hp1]; push_cast; omega
                _ = 1 := zpow_zero _
            have hpos : 0 < (p : ℝ) ^ (-γ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
            calc (p : ℝ) ^ (-γ) * ‖(u : ℚ_[p]) - (αu : ℚ_[p])‖
                < (p : ℝ) ^ (-γ) * 1 := mul_lt_mul_of_pos_left hdist_lt hpos
              _ = (p : ℝ) ^ (-γ) := mul_one _
          linarith

end CohenDichotomy

/-! ### Section 3: Concrete Modular Polynomial Arithmetic and Bridge to `ℤ_[p]` -/

/-- Evaluate a polynomial with natural-number coefficients `cs` at `u` modulo `N`. -/
def modPolyEval (N : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: tl, u => (c + u * modPolyEval N tl u) % N

/-- Evaluate the formal derivative of `cs` at `u` modulo `N`. -/
def modPolyDerivAux (N : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], _ => 0
  | j, c :: tl, u =>
    if j == 0 then modPolyDerivAux N 1 tl u
    else (j * c + u * modPolyDerivAux N (j + 1) tl u) % N

def modPolyDeriv (N : ℕ) (cs : List ℕ) (u : ℕ) : ℕ :=
  modPolyDerivAux N 0 cs u

/-- `p`-adic valuation of `a mod p^R`, capped at `R`. -/
def valMod (p R a : ℕ) : ℕ :=
  let r := a % p ^ R
  if r == 0 then R else padicValNatAux p R r

/-- `ac_m` of `a mod p^R` (valid when `valMod p R a + m ≤ R`). -/
def acMod (p R m a : ℕ) : ℕ :=
  let r := a % p ^ R
  let v := valMod p R a
  (r / p ^ v) % p ^ m

section ModularBridge

variable {p : ℕ} [Fact p.Prime]

theorem padic_toZModPow_eq_zero_iff (R : ℕ) (z : ℤ_[p]) :
    PadicInt.toZModPow R z = 0 ↔
      ((z : ℤ_[p]) : ℚ_[p]) = 0 ∨ (R : ℤ) ≤ ((z : ℤ_[p]) : ℚ_[p]).valuation := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw⟩
    by_cases hz : ((z : ℤ_[p]) : ℚ_[p]) = 0
    · exact Or.inl hz
    · right
      have hcast : ((z : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ R * ((w : ℤ_[p]) : ℚ_[p]) := by
        have := congrArg (algebraMap ℤ_[p] ℚ_[p]) hw
        simpa using this
      have hw_ne : ((w : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h0 => hz (by rw [hcast, h0, mul_zero])
      have hw_val : 0 ≤ ((w : ℤ_[p]) : ℚ_[p]).valuation := by
        have h1 : ‖((w : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (0 : ℤ) := by simpa using PadicInt.norm_le_one w
        rw [Padic.norm_eq_zpow_neg_valuation hw_ne, zpow_le_zpow_iff_right₀ hp1] at h1; omega
      rw [hcast, Padic.valuation_mul (pow_ne_zero R padic_p_ne_zero) hw_ne, ← zpow_natCast,
        padic_valuation_p_zpow]
      omega
  · rintro (hz | hval)
    · refine ⟨0, Subtype.ext ?_⟩; simpa using hz
    · by_cases hz0 : ((z : ℤ_[p]) : ℚ_[p]) = 0
      · refine ⟨0, Subtype.ext ?_⟩; simpa using hz0
      · have hnorm : ‖((z : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (-(R : ℤ))‖ ≤ 1 := by
          have hne : ((z : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (-(R : ℤ)) ≠ 0 :=
            mul_ne_zero hz0 (zpow_ne_zero _ padic_p_ne_zero)
          rw [Padic.norm_eq_zpow_neg_valuation hne,
            Padic.valuation_mul hz0 (zpow_ne_zero _ padic_p_ne_zero), padic_valuation_p_zpow]
          have hle0 : (p : ℝ) ^ (-(((z : ℤ_[p]) : ℚ_[p]).valuation + -(R : ℤ))) ≤ (p : ℝ) ^ (0 : ℤ) := by
            rw [zpow_le_zpow_iff_right₀ hp1]; omega
          simpa using hle0
        refine ⟨⟨((z : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (-(R : ℤ)), hnorm⟩, Subtype.ext ?_⟩
        change ((z : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ R * (((z : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (-(R : ℤ)))
        rw [← zpow_natCast (p : ℚ_[p]), mul_comm ((p : ℚ_[p]) ^ (R : ℤ)), mul_assoc,
          ← zpow_add₀ padic_p_ne_zero, neg_add_cancel, zpow_zero, mul_one]

/-- Bridge from `PadicInt.toZModPow R z = (a : ZMod (p ^ R))` to `z.valuation` and `padicAC p m z`! -/
theorem padic_val_ac_of_toZModPow (R m a : ℕ) (hm : 1 ≤ m) (z : ℤ_[p])
    (hmod : PadicInt.toZModPow R z = (a : ZMod (p ^ R))) :
    (a % p ^ R = 0 → ((z : ℤ_[p]) : ℚ_[p]) = 0 ∨ (R : ℤ) ≤ ((z : ℤ_[p]) : ℚ_[p]).valuation) ∧
    (a % p ^ R ≠ 0 →
      ((z : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
      ((z : ℤ_[p]) : ℚ_[p]).valuation = (valMod p R a : ℤ) ∧
      (valMod p R a + m ≤ R →
        padicAC p m ((z : ℤ_[p]) : ℚ_[p]) = (acMod p R m a : ZMod (p ^ m)))) := by
  have hp : p.Prime := Fact.out
  set r := a % p ^ R
  have hr_mod : (a : ZMod (p ^ R)) = (r : ZMod (p ^ R)) := by
    have hdiv := Nat.div_add_mod a (p ^ R)
    have hcast : (a : ZMod (p ^ R)) = ((p ^ R * (a / p ^ R) + r : ℕ) : ZMod (p ^ R)) := by
      rw [hdiv]
    rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [hr_mod] at hmod
  constructor
  · intro hr0
    rw [hr0, Nat.cast_zero] at hmod
    exact (padic_toZModPow_eq_zero_iff R z).1 hmod
  · intro hr_ne
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
    have hr_lt : r < p ^ R := Nat.mod_lt a (pow_pos hp.pos R)
    have hdiff_mod : PadicInt.toZModPow R (z - (r : ℤ_[p])) = 0 := by
      rw [map_sub, hmod, map_natCast, sub_self]
    have hdiff := (padic_toZModPow_eq_zero_iff R (z - (r : ℤ_[p]))).1 hdiff_mod
    -- Valuation of `(r : ℚ_[p])`:
    have hr_val_nat : ((r : ℚ_[p])).valuation = (valMod p R a : ℤ) := by
      have hvm : valMod p R a = padicValNatAux p R r := by
        simp [valMod, r, hr_ne]
      rw [hvm]
      have hr_le : r ≤ p ^ R := le_of_lt hr_lt
      -- Wait: `padicValNatAux p R r` uses `fuel = R`, and `v_p(r) < R` since `r < p ^ R`!
      have haux : ∀ (fuel n : ℕ), 0 < n → n < p ^ fuel →
          ((n : ℚ_[p])).valuation = (padicValNatAux p fuel n : ℤ) := by
        intro fuel
        induction fuel with
        | zero => intro n hn hlt; simp at hlt; omega
        | succ fuel ihf =>
          intro n hn hlt
          unfold padicValNatAux
          have hp1 : ¬ (p ≤ 1) := by have := hp.two_le; omega
          have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn]
          simp only [hp1, hn0, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
          split_ifs with hrem
          · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hrem
            have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
            have hdiv_lt : n / p < p ^ fuel := by
              rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hlt
            have hmul : (n : ℚ_[p]) = (p : ℚ_[p]) * ((n / p : ℕ) : ℚ_[p]) := by
              exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
            rw [hmul, Padic.valuation_mul padic_p_ne_zero (Nat.cast_ne_zero.2 (Nat.ne_of_gt hdiv_pos)),
              Padic.valuation_p, ihf (n / p) hdiv_pos hdiv_lt]
            push_cast; ring
          · exact padic_valuation_natCast_of_not_dvd (fun hdvd => hrem (Nat.mod_eq_zero_of_dvd hdvd))
      exact haux R r hr_pos hr_lt
    have hv_lt : valMod p R a < R := by
      have haux_lt : ∀ (fuel n : ℕ), 0 < n → n < p ^ fuel → padicValNatAux p fuel n < fuel := by
        intro fuel; induction fuel with
        | zero => intro n hn hlt; simp at hlt; omega
        | succ fuel ihf =>
          intro n hn hlt
          unfold padicValNatAux
          have hp1 : ¬ (p ≤ 1) := by have := hp.two_le; omega
          have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn]
          simp only [hp1, hn0, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
          split_ifs with hrem
          · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hrem
            have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
            have hdiv_lt : n / p < p ^ fuel := by
              rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hlt
            have := ihf (n / p) hdiv_pos hdiv_lt; omega
          · omega
      have hvm : valMod p R a = padicValNatAux p R r := by simp [valMod, r, hr_ne]
      rw [hvm]; exact haux_lt R r hr_pos hr_lt
    have hr_ne_Q : (r : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hr_ne
    have hsplit : ((z : ℤ_[p]) : ℚ_[p]) = (r : ℚ_[p]) + (((z - (r : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) := by
      push_cast; ring
    have hz_ne : ((z : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      rw [hsplit]
      rcases hdiff with h0 | hge
      · rw [h0, add_zero]; exact hr_ne_Q
      · by_cases hd0 : ((z - (r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0
        · rw [hd0, add_zero]; exact hr_ne_Q
        · exact padic_add_ne_zero_of_val_lt hr_ne_Q hd0 (by omega)
    have hz_val : ((z : ℤ_[p]) : ℚ_[p]).valuation = (valMod p R a : ℤ) := by
      rw [hsplit]
      rcases hdiff with h0 | hge
      · rw [h0, add_zero, hr_val_nat]
      · by_cases hd0 : ((z - (r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0
        · rw [hd0, add_zero, hr_val_nat]
        · rw [padic_valuation_add_of_val_lt hr_ne_Q hd0 (by omega), hr_val_nat]
    refine ⟨hz_ne, hz_val, ?_⟩
    intro hvm_le
    -- First show `padicAC p m z = padicAC p m (r : ℚ_[p])`!
    have hac_eq : padicAC p m ((z : ℤ_[p]) : ℚ_[p]) = padicAC p m (r : ℚ_[p]) := by
      rw [hsplit]
      rcases hdiff with h0 | hge
      · rw [h0, add_zero]
      · by_cases hd0 : ((z - (r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0
        · rw [hd0, add_zero]
        · exact padicAC_add_of_val_ge hm hr_ne_Q hd0 (by omega)
    rw [hac_eq]
    -- Now compute `padicAC p m (r : ℚ_[p]) = (acMod p R m a : ZMod (p ^ m))`!
    set v := valMod p R a
    have hpv_dvd : p ^ v ∣ r := by
      have haux_dvd : ∀ (fuel n : ℕ), 0 < n → n < p ^ fuel → p ^ (padicValNatAux p fuel n) ∣ n := by
        intro fuel; induction fuel with
        | zero => intro n hn hlt; simp at hlt; omega
        | succ fuel ihf =>
          intro n hn hlt
          unfold padicValNatAux
          have hp1 : ¬ (p ≤ 1) := by have := hp.two_le; omega
          have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn]
          simp only [hp1, hn0, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
          split_ifs with hrem
          · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hrem
            have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
            have hdiv_lt : n / p < p ^ fuel := by
              rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hlt
            have h1 := ihf (n / p) hdiv_pos hdiv_lt
            rw [add_comm, pow_succ']
            calc p * p ^ padicValNatAux p fuel (n / p) ∣ p * (n / p) := Nat.mul_dvd_mul_left p h1
              _ = n := Nat.mul_div_cancel' hdvd
          · simp
      have hvm : v = padicValNatAux p R r := by simp [v, valMod, r, hr_ne]
      rw [hvm]; exact haux_dvd R r hr_pos hr_lt
    have hr_fac : (r : ℚ_[p]) = (p : ℚ_[p]) ^ (v : ℤ) * ((r / p ^ v : ℕ) : ℚ_[p]) := by
      rw [zpow_natCast]
      exact_mod_cast (Nat.mul_div_cancel' hpv_dvd).symm
    have hq_pos : 0 < r / p ^ v := Nat.div_pos (Nat.le_of_dvd hr_pos hpv_dvd) (pow_pos hp.pos v)
    have hq_ne : ((r / p ^ v : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hq_pos)
    have hq_val : ((r / p ^ v : ℕ) : ℚ_[p]).valuation = 0 := by
      have h1 := hr_val_nat
      rw [hr_fac, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hq_ne,
        padic_valuation_p_zpow] at h1
      omega
    rw [hr_fac, padicAC_p_zpow_mul m v hq_ne]
    -- `padicAC p m ((r / p^v : ℕ) : ℚ_[p]) = ((r / p^v) : ZMod (p^m))`:
    have hu_eq : padicUnit ((r / p ^ v : ℕ) : ℚ_[p]) = ((r / p ^ v : ℕ) : ℤ_[p]) := by
      apply Subtype.ext
      simp only [padicUnit, hq_ne, ↓reduceDIte, hq_val, neg_zero, zpow_zero, mul_one]
      rfl
    rw [padicAC, hu_eq, map_natCast]
    unfold acMod
    change ((r / p ^ v : ℕ) : ZMod (p ^ m)) = (((r / p ^ v) % p ^ m : ℕ) : ZMod (p ^ m))
    have hdiv := Nat.div_add_mod (r / p ^ v) (p ^ m)
    have hcast : ((r / p ^ v : ℕ) : ZMod (p ^ m)) =
        ((p ^ m * ((r / p ^ v) / p ^ m) + (r / p ^ v) % p ^ m : ℕ) : ZMod (p ^ m)) := by
      rw [hdiv]
    rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

theorem toZModPow_poly_eval (R : ℕ) (g : Polynomial ℤ_[p]) (cs : List ℕ) (u0 : ℕ)
    (hcs : ∀ k, PadicInt.toZModPow R (g.coeff k) = (cs.getD k 0 : ZMod (p ^ R))) :
    PadicInt.toZModPow R (g.eval (u0 : ℤ_[p])) = (modPolyEval (p ^ R) cs u0 : ZMod (p ^ R)) := by
  have hmod : ∀ (l : List ℕ) (x : ℕ),
      (modPolyEval (p ^ R) l x : ZMod (p ^ R)) =
        ∑ k ∈ Finset.range l.length, (l.getD k 0 : ZMod (p ^ R)) * (x : ZMod (p ^ R)) ^ k := by
    intro l x
    induction l with
    | nil => simp [modPolyEval]
    | cons c tl ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [modPolyEval, List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ]
      have hdiv := Nat.div_add_mod (c + x * modPolyEval (p ^ R) tl x) (p ^ R)
      have hrem : (((c + x * modPolyEval (p ^ R) tl x) % p ^ R : ℕ) : ZMod (p ^ R)) =
          ((c + x * modPolyEval (p ^ R) tl x : ℕ) : ZMod (p ^ R)) := by
        have h1 : ((c + x * modPolyEval (p ^ R) tl x : ℕ) : ZMod (p ^ R)) =
            ((p ^ R * ((c + x * modPolyEval (p ^ R) tl x) / p ^ R) +
              (c + x * modPolyEval (p ^ R) tl x) % p ^ R : ℕ) : ZMod (p ^ R)) := by rw [hdiv]
        rw [h1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [hrem]; push_cast; rw [ih, Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; rw [pow_succ']; ring
  rw [hmod]
  rw [Polynomial.eval_eq_sum_range' (n := max (g.natDegree + 1) cs.length) (by omega)]
  rw [map_sum]
  have hsub : Finset.range cs.length ⊆ Finset.range (max (g.natDegree + 1) cs.length) :=
    Finset.range_mono (le_max_right _ _)
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow, map_natCast, hcs k]
  · intro k _ hk
    have hge : cs.length ≤ k := by simp only [Finset.mem_range] at hk; omega
    have hget : cs.getD k 0 = 0 := by simp [List.getD, List.getElem?_eq_none hge]
    rw [map_mul, hcs k, hget, Nat.cast_zero, zero_mul]

theorem toZModPow_poly_deriv_eval (R : ℕ) (g : Polynomial ℤ_[p]) (cs : List ℕ) (u0 : ℕ)
    (hcs : ∀ k, PadicInt.toZModPow R (g.coeff k) = (cs.getD k 0 : ZMod (p ^ R))) :
    PadicInt.toZModPow R (g.derivative.eval (u0 : ℤ_[p])) =
      (modPolyDeriv (p ^ R) cs u0 : ZMod (p ^ R)) := by
  have hmodAux : ∀ (l : List ℕ) (j x : ℕ),
      (modPolyDerivAux (p ^ R) j l x : ZMod (p ^ R)) =
        ∑ k ∈ Finset.range l.length,
          if j = 0 then ((k : ℕ) : ZMod (p ^ R)) * (l.getD k 0 : ZMod (p ^ R)) * (x : ZMod (p ^ R)) ^ (k - 1)
          else ((k + j : ℕ) : ZMod (p ^ R)) * (l.getD k 0 : ZMod (p ^ R)) * (x : ZMod (p ^ R)) ^ k := by
    intro l
    induction l with
    | nil => intro j x; simp [modPolyDerivAux]
    | cons c tl ih =>
      intro j x
      rw [List.length_cons, Finset.sum_range_succ']
      unfold modPolyDerivAux
      by_cases hj0 : j = 0
      · subst hj0
        simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero,
          List.getD_cons_succ, Nat.add_sub_cancel]
        rw [ih 1 x]
        apply Finset.sum_congr rfl
        intro i _; simp
      · have hjf : (j == 0) = false := by simp [hj0]
        simp only [hjf, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, zero_add, pow_zero,
          mul_one, List.getD_cons_succ]
        have hdiv := Nat.div_add_mod (j * c + x * modPolyDerivAux (p ^ R) (j + 1) tl x) (p ^ R)
        have hrem : (((j * c + x * modPolyDerivAux (p ^ R) (j + 1) tl x) % p ^ R : ℕ) : ZMod (p ^ R)) =
            ((j * c + x * modPolyDerivAux (p ^ R) (j + 1) tl x : ℕ) : ZMod (p ^ R)) := by
          have h1 : ((j * c + x * modPolyDerivAux (p ^ R) (j + 1) tl x : ℕ) : ZMod (p ^ R)) =
              ((p ^ R * ((j * c + x * modPolyDerivAux (p ^ R) (j + 1) tl x) / p ^ R) +
                (j * c + x * modPolyDerivAux (p ^ R) (j + 1) tl x) % p ^ R : ℕ) : ZMod (p ^ R)) := by rw [hdiv]
          rw [h1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [hrem]; push_cast; rw [ih (j + 1) x, Finset.mul_sum, add_comm]
        simp only [hj0, ↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        have hj1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
        simp only [hj1, ↓reduceIte]
        have hadd : i + (j + 1) = i + 1 + j := by omega
        rw [hadd, pow_succ']; push_cast; ring
  unfold modPolyDeriv
  rw [hmodAux cs 0 u0]
  simp only [↓reduceIte]
  rw [Polynomial.eval_eq_sum_range' (n := max (g.derivative.natDegree + 1) cs.length) (by omega)]
  rw [map_sum]
  -- Reindex `g.derivative.coeff k = g.coeff (k + 1) * (k + 1)`:
  have hsub : Finset.range (cs.length - 1) ⊆
      Finset.range (max (g.derivative.natDegree + 1) cs.length) :=
    Finset.range_mono (le_trans (Nat.sub_le _ _) (le_max_right _ _))
  have hrhs : ∑ k ∈ Finset.range cs.length,
      (k : ZMod (p ^ R)) * (cs.getD k 0 : ZMod (p ^ R)) * (u0 : ZMod (p ^ R)) ^ (k - 1) =
      ∑ k ∈ Finset.range (cs.length - 1),
        ((k + 1 : ℕ) : ZMod (p ^ R)) * (cs.getD (k + 1) 0 : ZMod (p ^ R)) * (u0 : ZMod (p ^ R)) ^ k := by
    cases cs with
    | nil => simp
    | cons c tl =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      simp
  rw [hrhs]
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.coeff_derivative, map_mul, map_mul, hcs (k + 1), map_add, map_natCast, map_one,
      map_pow, map_natCast]
    push_cast; ring
  · intro k _ hk
    have hge : cs.length ≤ k + 1 := by simp only [Finset.mem_range] at hk; omega
    have hget : cs.getD (k + 1) 0 = 0 := by simp [List.getD, List.getElem?_eq_none hge]
    rw [Polynomial.coeff_derivative, map_mul, map_mul, hcs (k + 1), hget, Nat.cast_zero, zero_mul, zero_mul]

end ModularBridge

end FODecide.Padic
