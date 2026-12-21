module

public import NotWrong.Tactics.Procedures.RealExpCalculus

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Quantitative Multivariate Implicit Function Theorem in `ModelsMW`

This module proves the quantitative multivariate Newton existence and uniqueness theorem
(`mw_newton_exists` and `mw_newton_unique`) in **any** model `M` of `mwAxioms` (including
non-Archimedean models), using only `mw_min_sum_sq_on_box` and `expPoly_taylor_bound` from
`RealExpCalculus.lean`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section QuantIFT

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Helper: if `A : Matrix (Fin n) (Fin n) K` over a linearly ordered field satisfies
`∀ i j, |(A - 1) i j| ≤ ε` with `n * ε < 1`, then `Aᵀ *ᵥ v = 0 → v = 0`. -/
private lemma diag_dom_transpose_ker {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (ε : K) (hε_nn : 0 ≤ ε) (hε_lt : (n : K) * ε < 1)
    (hA : ∀ i j, |(A - 1) i j| ≤ ε) (v : Fin n → K) (hv : Aᵀ.mulVec v = 0) : v = 0 := by
  by_cases hn : n = 0
  · subst hn; exact Subsingleton.elim v 0
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) hne
    have hvj₀ : |v j₀| = 0 := by
      by_contra hne0
      have hpos : 0 < |v j₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)
      have hrow : ∑ i : Fin n, A i j₀ * v i = 0 := by
        have := congr_fun hv j₀
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
      have hsplit : v j₀ = - ∑ i : Fin n, (A - 1) i j₀ * v i := by
        have hsum : ∑ i : Fin n, A i j₀ * v i = v j₀ + ∑ i : Fin n, (A - 1) i j₀ * v i := by
          have h1 : ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) K) i j₀ * v i = v j₀ := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro i _ hij; simp [Matrix.one_apply_ne hij]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [← h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.sub_apply]; ring
        linarith
      have hle : |v j₀| ≤ (n : K) * ε * |v j₀| := by
        conv_lhs => rw [hsplit, abs_neg]
        calc |∑ i : Fin n, (A - 1) i j₀ * v i|
            ≤ ∑ i : Fin n, |(A - 1) i j₀ * v i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin n, |(A - 1) i j₀| * |v i| :=
              Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ _i : Fin n, ε * |v j₀| :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul (hA i j₀) (hj₀_max i (Finset.mem_univ i)) (abs_nonneg _) hε_nn
          _ = (n : K) * (ε * |v j₀|) := by simp
          _ = (n : K) * ε * |v j₀| := by ring
      have hlt : (n : K) * ε * |v j₀| < 1 * |v j₀| := mul_lt_mul_of_pos_right hε_lt hpos
      linarith
    funext i
    have hi : |v i| ≤ 0 := hvj₀ ▸ hj₀_max i (Finset.mem_univ i)
    exact abs_nonpos_iff.mp hi

/-- **Quantitative Multivariate Newton Existence Theorem** in any model `M ⊨ mwAxioms`:
Suppose `Q : Fin n → MvPolynomial (Fin (n + n)) M` is already preconditioned at `q : Fin n → M`
(i.e. `J_Q(q) = I_n`, or more generally `|(J_Q(x) - I_n)_{i, j}| ≤ ε` on `B = q + [-r, r]^n`),
and on `B` each `Q_i` satisfies the Taylor bound `|Q_i(x) - Q_i(q) - (x_i - q_i)| ≤ C * (∑ |x_j - q_j|)^2`.
If `|Q_i(q)| < r / (4 * (n + 1))`, `C * (n * r)^2 < r / 4`, and `n * ε < 1`,
then `Q` has a zero `a ∈ B`! -/
theorem mw_newton_exists_precond (hM : ModelsMW M) {n : ℕ}
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M)
    (q : Fin n → M) (r C ε : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    0 < r → 0 ≤ C → 0 ≤ ε →
    (n : M) * ε < 1 →
    (∀ i : Fin n, |aeval (expLiftRing (mExp (M := M)) n q) (Q i)| < r / (4 * ((n : M) + 1))) →
    C * ((n : M) * r) ^ 2 < r / 4 →
    (∀ x : Fin n → M, (∀ j, |x j - q j| ≤ r) → ∀ i : Fin n,
      |aeval (expLiftRing (mExp (M := M)) n x) (Q i) -
        aeval (expLiftRing (mExp (M := M)) n q) (Q i) - (x i - q i)| ≤
        C * (∑ j : Fin n, |x j - q j|) ^ 2) →
    (∀ x : Fin n → M, (∀ j, |x j - q j| ≤ r) → ∀ i j : Fin n,
      |(expSysJacRing (mExp (M := M)) n Q x - 1) i j| ≤ ε) →
    ∃ a : Fin n → M, (∀ j, |a j - q j| < r) ∧
      ∀ i : Fin n, aeval (expLiftRing (mExp (M := M)) n a) (Q i) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hr_pos hC_nn hε_nn hε_lt hQq hCr hTaylor hJac
  let lo : Fin n → M := fun j => q j - r
  let hi : Fin n → M := fun j => q j + r
  have hlohi : ∀ j, lo j ≤ hi j := fun j => by dsimp only [lo, hi]; linarith
  obtain ⟨a, haB, ha_min⟩ := mw_min_sum_sq_on_box hM Q lo hi hlohi
  have ha_abs : ∀ j, |a j - q j| ≤ r := fun j => by
    have ⟨h1, h2⟩ := haB j
    dsimp only [lo, hi] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hqB : ∀ j, lo j ≤ q j ∧ q j ≤ hi j := fun j => by
    dsimp only [lo, hi]; constructor <;> linarith
  -- Step 1: `a` lies strictly in the interior of `B` (`∀ j, |a j - q j| < r`)!
  have ha_int : ∀ j, |a j - q j| < r := by
    intro j₀
    by_contra hge
    push Not at hge
    have heq : |a j₀ - q j₀| = r := le_antisymm (ha_abs j₀) hge
    -- Lower bound `|Q_{j₀}(a)| ≥ r / 2`!
    have hsum_le : ∑ j : Fin n, |a j - q j| ≤ (n : M) * r := by
      calc ∑ j : Fin n, |a j - q j|
          ≤ ∑ _j : Fin n, r := Finset.sum_le_sum fun j _ => ha_abs j
        _ = (n : M) * r := by simp
    have hsum_nn : 0 ≤ ∑ j : Fin n, |a j - q j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hsq_le : (∑ j : Fin n, |a j - q j|) ^ 2 ≤ ((n : M) * r) ^ 2 := by nlinarith
    have hT := hTaylor a ha_abs j₀
    have hT2 : |aeval (expLiftRing (mExp (M := M)) n a) (Q j₀) -
        aeval (expLiftRing (mExp (M := M)) n q) (Q j₀) - (a j₀ - q j₀)| < r / 4 :=
      lt_of_le_of_lt (le_trans hT (mul_le_mul_of_nonneg_left hsq_le hC_nn)) hCr
    have hq_lt : |aeval (expLiftRing (mExp (M := M)) n q) (Q j₀)| < r / 4 := by
      have h1 : (1 : M) ≤ (n : M) + 1 := by linarith [Nat.cast_nonneg (α := M) n]
      have h4pos : (0 : M) < 4 := by norm_num
      have hdiv : r / (4 * ((n : M) + 1)) ≤ r / 4 := by
        apply div_le_div_of_nonneg_left (le_of_lt hr_pos) h4pos (by linarith)
      exact lt_of_lt_of_le (hQq j₀) hdiv
    have hQa_ge : r / 2 < |aeval (expLiftRing (mExp (M := M)) n a) (Q j₀)| := by
      have htri : |a j₀ - q j₀| ≤ |aeval (expLiftRing (mExp (M := M)) n a) (Q j₀)| +
          |aeval (expLiftRing (mExp (M := M)) n q) (Q j₀)| +
          |aeval (expLiftRing (mExp (M := M)) n a) (Q j₀) -
            aeval (expLiftRing (mExp (M := M)) n q) (Q j₀) - (a j₀ - q j₀)| := by
        have h1 : a j₀ - q j₀ = aeval (expLiftRing (mExp (M := M)) n a) (Q j₀) -
            aeval (expLiftRing (mExp (M := M)) n q) (Q j₀) -
            (aeval (expLiftRing (mExp (M := M)) n a) (Q j₀) -
              aeval (expLiftRing (mExp (M := M)) n q) (Q j₀) - (a j₀ - q j₀)) := by ring
        calc |a j₀ - q j₀|
            ≤ |aeval (expLiftRing (mExp (M := M)) n a) (Q j₀) -
                aeval (expLiftRing (mExp (M := M)) n q) (Q j₀)| +
              |aeval (expLiftRing (mExp (M := M)) n a) (Q j₀) -
                aeval (expLiftRing (mExp (M := M)) n q) (Q j₀) - (a j₀ - q j₀)| := by
                conv_lhs => rw [h1]
                exact abs_sub _ _
          _ ≤ |aeval (expLiftRing (mExp (M := M)) n a) (Q j₀)| +
              |aeval (expLiftRing (mExp (M := M)) n q) (Q j₀)| + _ := by
                linarith [abs_sub (aeval (expLiftRing (mExp (M := M)) n a) (Q j₀))
                  (aeval (expLiftRing (mExp (M := M)) n q) (Q j₀))]
      linarith
    have hFa_gt : (r / 2) ^ 2 < ∑ i : Fin n, (aeval (expLiftRing (mExp (M := M)) n a) (Q i)) ^ 2 := by
      have hsingle : (aeval (expLiftRing (mExp (M := M)) n a) (Q j₀)) ^ 2 ≤
          ∑ i : Fin n, (aeval (expLiftRing (mExp (M := M)) n a) (Q i)) ^ 2 :=
        Finset.single_le_sum (f := fun i => (aeval (expLiftRing (mExp (M := M)) n a) (Q i)) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j₀)
      have hsq_gt : (r / 2) ^ 2 < (aeval (expLiftRing (mExp (M := M)) n a) (Q j₀)) ^ 2 := by
        rw [← sq_abs (aeval (expLiftRing (mExp (M := M)) n a) (Q j₀))]
        nlinarith [abs_nonneg (aeval (expLiftRing (mExp (M := M)) n a) (Q j₀))]
      linarith
    -- Upper bound `F(q) ≤ (r / 2)^2`!
    have hFq_le : ∑ i : Fin n, (aeval (expLiftRing (mExp (M := M)) n q) (Q i)) ^ 2 ≤ (r / 2) ^ 2 := by
      have hterm : ∀ i : Fin n, (aeval (expLiftRing (mExp (M := M)) n q) (Q i)) ^ 2 ≤
          (r / (4 * ((n : M) + 1))) ^ 2 := fun i => by
        rw [← sq_abs]
        have hlt := hQq i
        nlinarith [abs_nonneg (aeval (expLiftRing (mExp (M := M)) n q) (Q i))]
      have hsum_q : ∑ i : Fin n, (aeval (expLiftRing (mExp (M := M)) n q) (Q i)) ^ 2 ≤
          (n : M) * (r / (4 * ((n : M) + 1))) ^ 2 := by
        calc ∑ i : Fin n, (aeval (expLiftRing (mExp (M := M)) n q) (Q i)) ^ 2
            ≤ ∑ _i : Fin n, (r / (4 * ((n : M) + 1))) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
          _ = (n : M) * (r / (4 * ((n : M) + 1))) ^ 2 := by simp
      have hn1_pos : (0 : M) < (n : M) + 1 := by linarith [Nat.cast_nonneg (α := M) n]
      have hcmp : (n : M) * (r / (4 * ((n : M) + 1))) ^ 2 ≤ (r / 2) ^ 2 := by
        rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have hn_nn : (0 : M) ≤ (n : M) := Nat.cast_nonneg n
        nlinarith [sq_nonneg r, sq_nonneg (n : M)]
      linarith
    linarith [ha_min q hqB]
  -- Step 2: At the interior minimizer `a`, the gradient of `F` vanishes: `J_Q(a)ᵀ *ᵥ Q(a) = 0`!
  let R : M := (∑ j : Fin n, |q j|) + r + 1
  have hR_nn : 0 ≤ R := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (q j))]
  have ha_R : ∀ j, |a j| ≤ R := fun j => by
    have h1 : |a j| ≤ |a j - q j| + |q j| := by
      have : a j = (a j - q j) + q j := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    have h2 : |q j| ≤ ∑ k : Fin n, |q k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (q k)) (Finset.mem_univ j)
    linarith [ha_abs j]
  have hgrad0 : (expSysJacRing (mExp (M := M)) n Q a)ᵀ.mulVec
      (fun i => aeval (expLiftRing (mExp (M := M)) n a) (Q i)) = 0 := by
    ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    -- Get uniform Lipschitz and Taylor constants `L_i, C_i` on `[-R, R]^n` for each `Q i`!
    have hex_LC : ∀ i : Fin n, ∃ L C' : M, 0 ≤ L ∧ 0 ≤ C' ∧
        (∀ x y : Fin n → M, (∀ j, |x j| ≤ R) → (∀ j, |y j| ≤ R) → (∀ j, |y j - x j| ≤ (2 : M)⁻¹) →
          |aeval (expLiftRing (mExp (M := M)) n y) (Q i) -
            aeval (expLiftRing (mExp (M := M)) n x) (Q i) -
            ∑ j : Fin n, aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n j (Q i)) * (y j - x j)| ≤
            C' * (∑ j : Fin n, |y j - x j|) ^ 2) := fun i => by
      obtain ⟨L, C', hL, hC', _, hT⟩ := expPoly_taylor_bound hM (Q i) R hR_nn
      exact ⟨L, C', hL, hC', hT⟩
    choose Lf Cf hLf hCf hTf using hex_LC
    let g : M := ∑ i : Fin n, expSysJacRing (mExp (M := M)) n Q a i l *
      aeval (expLiftRing (mExp (M := M)) n a) (Q i)
    change g = 0
    by_contra hg_ne
    -- Perturb `a` along coordinate `l` by `t` of opposite sign to `g` and tiny magnitude!
    have hdist_pos : 0 < r - |a l - q l| := sub_pos.mpr (ha_int l)
    let K_quad : M := 1 + ∑ i : Fin n,
      (2 * |aeval (expLiftRing (mExp (M := M)) n a) (Q i)| * Cf i +
       (|expSysJacRing (mExp (M := M)) n Q a i l| + Cf i) ^ 2)
    have hK_pos : 0 < K_quad := by
      have hnn : 0 ≤ ∑ i : Fin n,
          (2 * |aeval (expLiftRing (mExp (M := M)) n a) (Q i)| * Cf i +
           (|expSysJacRing (mExp (M := M)) n Q a i l| + Cf i) ^ 2) :=
        Finset.sum_nonneg fun i _ => add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hCf i)) (sq_nonneg _)
      linarith
    let δ : M := min (min (r - |a l - q l|) ((2 : M)⁻¹)) (|g| / (2 * K_quad))
    have hδ_pos : 0 < δ := lt_min (lt_min hdist_pos (by norm_num)) (div_pos (abs_pos.mpr hg_ne) (by linarith))
    have hδ_le_dist : δ ≤ r - |a l - q l| := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le_half : δ ≤ (2 : M)⁻¹ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le_g : δ ≤ |g| / (2 * K_quad) := min_le_right _ _
    let t : M := if 0 < g then -δ else δ
    have ht_abs : |t| = δ := by
      dsimp only [t]; split_ifs
      · rw [abs_neg, abs_of_pos hδ_pos]
      · rw [abs_of_pos hδ_pos]
    have hgt : g * t = -(|g| * δ) := by
      dsimp only [t]; split_ifs with hgp
      · rw [abs_of_pos hgp]; ring
      · have hgn : g < 0 := lt_of_le_of_ne (not_lt.mp hgp) hg_ne
        rw [abs_of_neg hgn]; ring
    let x : Fin n → M := Function.update a l (a l + t)
    have hx_sub : ∀ j, x j - a j = if j = l then t else 0 := fun j => by
      dsimp only [x]; by_cases hjl : j = l
      · subst hjl; simp
      · simp [hjl]
    have hx_abs_q : ∀ j, |x j - q j| ≤ r := fun j => by
      by_cases hjl : j = l
      · subst hjl
        have h1 : x j - q j = (a j - q j) + t := by dsimp only [x]; simp; ring
        rw [h1]
        calc |(a j - q j) + t| ≤ |a j - q j| + |t| := abs_add_le _ _
          _ = |a j - q j| + δ := by rw [ht_abs]
          _ ≤ r := by linarith
      · dsimp only [x]; rw [Function.update_of_ne hjl]; exact ha_abs j
    have hxB : ∀ j, lo j ≤ x j ∧ x j ≤ hi j := fun j => by
      have h := abs_le.mp (hx_abs_q j)
      dsimp only [lo, hi]; constructor <;> linarith
    have hx_R : ∀ j, |x j| ≤ R := fun j => by
      have h1 : |x j| ≤ |x j - q j| + |q j| := by
        have : x j = (x j - q j) + q j := by ring
        conv_lhs => rw [this]
        exact abs_add_le _ _
      have h2 : |q j| ≤ ∑ k : Fin n, |q k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (q k)) (Finset.mem_univ j)
      linarith [hx_abs_q j]
    have hx_diff_half : ∀ j, |x j - a j| ≤ (2 : M)⁻¹ := fun j => by
      rw [hx_sub j]; split_ifs
      · rw [ht_abs]; exact hδ_le_half
      · rw [abs_zero]; norm_num
    have hsum_xa : ∑ j : Fin n, |x j - a j| = δ := by
      rw [Finset.sum_eq_single l]
      · rw [hx_sub l, if_pos rfl, ht_abs]
      · intro j _ hjl; rw [hx_sub j, if_neg hjl, abs_zero]
      · intro h; exact absurd (Finset.mem_univ l) h
    -- Compare `F(x) - F(a) ≤ 2 * g * t + K_quad * δ^2 < 0`!
    have hterm_le : ∀ i : Fin n,
        (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2 -
        (aeval (expLiftRing (mExp (M := M)) n a) (Q i)) ^ 2 ≤
        2 * (expSysJacRing (mExp (M := M)) n Q a i l *
          aeval (expLiftRing (mExp (M := M)) n a) (Q i)) * t +
        (2 * |aeval (expLiftRing (mExp (M := M)) n a) (Q i)| * Cf i +
         (|expSysJacRing (mExp (M := M)) n Q a i l| + Cf i) ^ 2) * δ ^ 2 := fun i => by
      set qi := aeval (expLiftRing (mExp (M := M)) n a) (Q i)
      set ji := expSysJacRing (mExp (M := M)) n Q a i l
      set ri := aeval (expLiftRing (mExp (M := M)) n x) (Q i) - qi - ji * t
      have hri_le : |ri| ≤ Cf i * δ ^ 2 := by
        have hT := hTf i a x ha_R hx_R hx_diff_half
        rw [hsum_xa] at hT
        have hlin : ∑ j : Fin n, aeval (expLiftRing (mExp (M := M)) n a) (expPDerivRing n j (Q i)) *
            (x j - a j) = ji * t := by
          rw [Finset.sum_eq_single l]
          · rw [hx_sub l, if_pos rfl]; rfl
          · intro j _ hjl; rw [hx_sub j, if_neg hjl, mul_zero]
          · intro h; exact absurd (Finset.mem_univ l) h
        rw [hlin] at hT; exact hT
      have hqx : aeval (expLiftRing (mExp (M := M)) n x) (Q i) = qi + ji * t + ri := by
        dsimp only [ri]; ring
      rw [hqx]
      have hexp : (qi + ji * t + ri) ^ 2 - qi ^ 2 =
          2 * (ji * qi) * t + 2 * qi * ri + (ji * t + ri) ^ 2 := by ring
      rw [hexp]
      have h1 : 2 * qi * ri ≤ 2 * |qi| * (Cf i * δ ^ 2) := by
        calc 2 * qi * ri ≤ |2 * qi * ri| := le_abs_self _
          _ = 2 * |qi| * |ri| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : M) < 2)]
          _ ≤ 2 * |qi| * (Cf i * δ ^ 2) :=
              mul_le_mul_of_nonneg_left hri_le (mul_nonneg (by norm_num) (abs_nonneg _))
      have hδ_le_1 : δ ≤ 1 := le_trans hδ_le_half (by norm_num)
      have h2 : |ji * t + ri| ≤ (|ji| + Cf i) * δ := by
        calc |ji * t + ri| ≤ |ji * t| + |ri| := abs_add_le _ _
          _ = |ji| * δ + |ri| := by rw [abs_mul, ht_abs]
          _ ≤ |ji| * δ + Cf i * δ ^ 2 := by linarith
          _ ≤ |ji| * δ + Cf i * δ := by
              have hsq : δ ^ 2 ≤ δ := by nlinarith
              nlinarith [hCf i]
          _ = (|ji| + Cf i) * δ := by ring
      have h3 : (ji * t + ri) ^ 2 ≤ (|ji| + Cf i) ^ 2 * δ ^ 2 := by
        rw [← sq_abs (ji * t + ri)]
        have hnn : 0 ≤ (|ji| + Cf i) * δ := mul_nonneg (add_nonneg (abs_nonneg _) (hCf i)) (le_of_lt hδ_pos)
        calc |ji * t + ri| ^ 2 ≤ ((|ji| + Cf i) * δ) ^ 2 := by nlinarith [abs_nonneg (ji * t + ri)]
          _ = (|ji| + Cf i) ^ 2 * δ ^ 2 := by ring
      linarith
    have hF_diff : ∑ i : Fin n, (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2 -
        ∑ i : Fin n, (aeval (expLiftRing (mExp (M := M)) n a) (Q i)) ^ 2 ≤
        2 * g * t + K_quad * δ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i : Fin n, ((aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2 -
              (aeval (expLiftRing (mExp (M := M)) n a) (Q i)) ^ 2)
          ≤ ∑ i : Fin n, (2 * (expSysJacRing (mExp (M := M)) n Q a i l *
              aeval (expLiftRing (mExp (M := M)) n a) (Q i)) * t +
            (2 * |aeval (expLiftRing (mExp (M := M)) n a) (Q i)| * Cf i +
             (|expSysJacRing (mExp (M := M)) n Q a i l| + Cf i) ^ 2) * δ ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = 2 * g * t + (∑ i : Fin n, (2 * |aeval (expLiftRing (mExp (M := M)) n a) (Q i)| * Cf i +
             (|expSysJacRing (mExp (M := M)) n Q a i l| + Cf i) ^ 2)) * δ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ 2 * g * t + K_quad * δ ^ 2 := by
            dsimp only [K_quad]; nlinarith [sq_nonneg δ]
    have hneg : 2 * g * t + K_quad * δ ^ 2 < 0 := by
      have h1 : 2 * g * t = -2 * |g| * δ := by
        have := congr_arg (2 * ·) hgt; linarith
      have h2 : K_quad * δ ≤ |g| / 2 := by
        have := mul_le_mul_of_nonneg_left hδ_le_g (le_of_lt hK_pos)
        have hmul : K_quad * (|g| / (2 * K_quad)) = |g| / 2 := by
          field_simp [ne_of_gt hK_pos]
        linarith
      have h3 : K_quad * δ ^ 2 ≤ (|g| / 2) * δ := by nlinarith
      have hg_pos : 0 < |g| := abs_pos.mpr hg_ne
      nlinarith
    linarith [ha_min x hxB]
  -- Step 3: Diagonal dominance of `J_Q(a)` implies `Q(a) = 0`!
  have hQa0 : (fun i : Fin n => aeval (expLiftRing (mExp (M := M)) n a) (Q i)) = 0 :=
    diag_dom_transpose_ker (expSysJacRing (mExp (M := M)) n Q a) ε hε_nn hε_lt (hJac a ha_abs) _ hgrad0
  exact ⟨a, ha_int, fun i => congr_fun hQa0 i⟩

/-- **Quantitative Multivariate Newton Uniqueness Theorem** in any model `M ⊨ mwAxioms`:
On a box `B = q + [-r, r]^n` where `|(J_Q(x) - I_n)_{i, j}| ≤ ε` (`n * ε < 1/2`) and
`|Q_i(y) - Q_i(x) - ∑_j J_Q(x)_{i, j} (y_j - x_j)| ≤ C * (∑ |y_j - x_j|)^2` with
`C * (n : M)^2 * (2 * r) < 1/2`, `Q` has at most ONE zero in `B`! -/
theorem mw_newton_unique_precond (hM : ModelsMW M) {n : ℕ}
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M)
    (q : Fin n → M) (r C ε : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    0 ≤ r → 0 ≤ C → 0 ≤ ε →
    (n : M) * ε + C * ((n : M) ^ 2 * (2 * r)) < 1 →
    (∀ x y : Fin n → M, (∀ j, |x j - q j| ≤ r) → (∀ j, |y j - q j| ≤ r) → ∀ i : Fin n,
      |aeval (expLiftRing (mExp (M := M)) n y) (Q i) -
        aeval (expLiftRing (mExp (M := M)) n x) (Q i) -
        ∑ j : Fin n, expSysJacRing (mExp (M := M)) n Q x i j * (y j - x j)| ≤
        C * (∑ j : Fin n, |y j - x j|) ^ 2) →
    (∀ x : Fin n → M, (∀ j, |x j - q j| ≤ r) → ∀ i j : Fin n,
      |(expSysJacRing (mExp (M := M)) n Q x - 1) i j| ≤ ε) →
    ∀ x y : Fin n → M, (∀ j, |x j - q j| ≤ r) → (∀ j, |y j - q j| ≤ r) →
      (∀ i, aeval (expLiftRing (mExp (M := M)) n x) (Q i) = 0) →
      (∀ i, aeval (expLiftRing (mExp (M := M)) n y) (Q i) = 0) →
      x = y := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hr_nn hC_nn hε_nn hlt hTaylor hJac x y hxB hyB hx0 hy0
  by_cases hn : n = 0
  · subst hn; exact Subsingleton.elim x y
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun j => |y j - x j|) hne
    set M₀ : M := |y i₀ - x i₀|
    have hM₀_le : M₀ ≤ 2 * r := by
      have h1 : y i₀ - x i₀ = (y i₀ - q i₀) - (x i₀ - q i₀) := by ring
      rw [show M₀ = |y i₀ - x i₀| from rfl, h1]
      calc |(y i₀ - q i₀) - (x i₀ - q i₀)| ≤ |y i₀ - q i₀| + |x i₀ - q i₀| := abs_sub _ _
        _ ≤ r + r := add_le_add (hyB i₀) (hxB i₀)
        _ = 2 * r := by ring
    have hM₀_zero : M₀ = 0 := by
      by_contra hne0
      have hpos : 0 < M₀ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)
      have hsum_le : ∑ j : Fin n, |y j - x j| ≤ (n : M) * M₀ := by
        calc ∑ j : Fin n, |y j - x j| ≤ ∑ _j : Fin n, M₀ := Finset.sum_le_sum fun j _ => hi₀_max j (Finset.mem_univ j)
          _ = (n : M) * M₀ := by simp
      have hsum_nn : 0 ≤ ∑ j : Fin n, |y j - x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      have hT := hTaylor x y hxB hyB i₀
      rw [hx0 i₀, hy0 i₀, sub_self, zero_sub, abs_neg] at hT
      have hT2 : |∑ j : Fin n, expSysJacRing (mExp (M := M)) n Q x i₀ j * (y j - x j)| ≤
          C * ((n : M) ^ 2 * (2 * r)) * M₀ := by
        have hsq : (∑ j : Fin n, |y j - x j|) ^ 2 ≤ ((n : M) * M₀) ^ 2 := by nlinarith
        have hsq2 : ((n : M) * M₀) ^ 2 ≤ (n : M) ^ 2 * (2 * r) * M₀ := by
          have : ((n : M) * M₀) ^ 2 = (n : M) ^ 2 * M₀ * M₀ := by ring
          rw [this]; nlinarith [sq_nonneg (n : M)]
        calc |∑ j : Fin n, expSysJacRing (mExp (M := M)) n Q x i₀ j * (y j - x j)|
            ≤ C * (∑ j : Fin n, |y j - x j|) ^ 2 := hT
          _ ≤ C * ((n : M) * M₀) ^ 2 := mul_le_mul_of_nonneg_left hsq hC_nn
          _ ≤ C * ((n : M) ^ 2 * (2 * r) * M₀) := mul_le_mul_of_nonneg_left hsq2 hC_nn
          _ = C * ((n : M) ^ 2 * (2 * r)) * M₀ := by ring
      have hrem : |∑ j : Fin n, (expSysJacRing (mExp (M := M)) n Q x - 1) i₀ j * (y j - x j)| ≤
          (n : M) * ε * M₀ := by
        calc |∑ j : Fin n, (expSysJacRing (mExp (M := M)) n Q x - 1) i₀ j * (y j - x j)|
            ≤ ∑ j : Fin n, |(expSysJacRing (mExp (M := M)) n Q x - 1) i₀ j * (y j - x j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |(expSysJacRing (mExp (M := M)) n Q x - 1) i₀ j| * |y j - x j| :=
              Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ _j : Fin n, ε * M₀ :=
              Finset.sum_le_sum fun j _ => mul_le_mul (hJac x hxB i₀ j) (hi₀_max j (Finset.mem_univ j))
                (abs_nonneg _) hε_nn
          _ = (n : M) * ε * M₀ := by simp; ring
      have hdecomp : y i₀ - x i₀ =
          (∑ j : Fin n, expSysJacRing (mExp (M := M)) n Q x i₀ j * (y j - x j)) -
          (∑ j : Fin n, (expSysJacRing (mExp (M := M)) n Q x - 1) i₀ j * (y j - x j)) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ∑ j : Fin n, (expSysJacRing (mExp (M := M)) n Q x i₀ j * (y j - x j) -
            (expSysJacRing (mExp (M := M)) n Q x - 1) i₀ j * (y j - x j)) =
            ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) M) i₀ j * (y j - x j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.sub_apply]; ring
        rw [h1, Finset.sum_eq_single i₀]
        · simp
        · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hM_le : M₀ ≤ ((n : M) * ε + C * ((n : M) ^ 2 * (2 * r))) * M₀ := by
        have htri : M₀ ≤ |∑ j : Fin n, expSysJacRing (mExp (M := M)) n Q x i₀ j * (y j - x j)| +
            |∑ j : Fin n, (expSysJacRing (mExp (M := M)) n Q x - 1) i₀ j * (y j - x j)| := by
          rw [show M₀ = |y i₀ - x i₀| from rfl, hdecomp]; exact abs_sub _ _
        linarith
      have hM_lt : ((n : M) * ε + C * ((n : M) ^ 2 * (2 * r))) * M₀ < 1 * M₀ :=
        mul_lt_mul_of_pos_right hlt hpos
      linarith
    funext j
    have hj : |y j - x j| ≤ 0 := hM₀_zero ▸ hi₀_max j (Finset.mem_univ j)
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hj)).symm

end QuantIFT

end FODecide.RealExp
