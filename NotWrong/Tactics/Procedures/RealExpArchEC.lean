/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpCharbonnel
public import NotWrong.Tactics.Procedures.RealExpResLift

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Archimedean Bounded Existential Closedness (`RealExpArchEC`)

For any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms` where `M` is Archimedean
(`∀ x : M, ∃ k : ℕ, |x| ≤ (k : M)`), every system of exponential polynomial equations over `M`
that has a **bounded** solution `b ∈ (convexHullSubring hM hN ι)^n` in `N^n` also has a solution
`c ∈ M^n` (`polySysEC_of_bounded_archimedean`).

Proof: Minimize `F(x) = ∑ i, P_i(x, e^x)^2` on `[-B, B]^n ⊆ M^n` via
`exists_min_expPoly_on_closed_bdd`. If the minimum `m₀ > 0`, approximate `b` in `[-ι B, ι B]^n`
to accuracy `1 / N₀` by a rational grid point `c ∈ [-B, B]^n ∩ M^n`, contradicting the uniform
Lipschitz bound from `expPoly_taylor_bound_in_M`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section ArchEC

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Helper: in any linearly ordered field `N`, any `x ∈ [-K, K]` (`K : ℕ`) can be approximated
within `1 / N₀` by a rational `z / N₀` (`z : ℤ`) with `|z / N₀| ≤ K`. -/
private lemma exists_rat_approx_in_box {K' : Type*} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K']
    (K N₀ : ℕ) (hN₀ : 0 < N₀) (x : K') (hx : |x| ≤ (K : K')) :
    ∃ z : ℤ, |(z : K') / (N₀ : K')| ≤ (K : K') ∧ |x - (z : K') / (N₀ : K')| ≤ (1 : K') / (N₀ : K') := by
  have hN₀_pos : (0 : K') < (N₀ : K') := Nat.cast_pos.mpr hN₀
  -- Inductively find `j : ℕ` (`j ≤ 2 * K * N₀`) with `-(K * N₀) + j ≤ N₀ * x ≤ -(K * N₀) + (j + 1)`!
  have hstep : ∀ (m : ℕ) (y : K'), 0 ≤ y → y ≤ (m : K') →
      ∃ j : ℕ, j ≤ m ∧ |y - (j : K')| ≤ 1 := by
    intro m
    induction m with
    | zero =>
        intro y hy0 hym
        have hy : y = 0 := le_antisymm (by simpa using hym) hy0
        exact ⟨0, le_refl 0, by simp [hy]⟩
    | succ m ih =>
        intro y hy0 hym
        by_cases hle : y ≤ (m : K')
        · obtain ⟨j, hjm, hdist⟩ := ih y hy0 hle
          exact ⟨j, Nat.le_succ_of_le hjm, hdist⟩
        · push Not at hle
          refine ⟨m + 1, le_refl _, ?_⟩
          rw [abs_le]
          push_cast at hym ⊢
          exact ⟨by linarith, by linarith⟩
  let y : K' := (N₀ : K') * x + ((K * N₀ : ℕ) : K')
  have hy0 : 0 ≤ y := by
    have h1 := (abs_le.mp hx).1
    have h2 : -((K : K') * (N₀ : K')) ≤ (N₀ : K') * x := by nlinarith
    dsimp only [y]; push_cast; linarith
  have hym : y ≤ ((2 * K * N₀ : ℕ) : K') := by
    have h1 := (abs_le.mp hx).2
    have h2 : (N₀ : K') * x ≤ (K : K') * (N₀ : K') := by nlinarith
    dsimp only [y]; push_cast; linarith
  obtain ⟨j, hjle, hdist⟩ := hstep (2 * K * N₀) y hy0 hym
  let z : ℤ := (j : ℤ) - ((K * N₀ : ℕ) : ℤ)
  refine ⟨z, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hN₀_pos, div_le_iff₀ hN₀_pos, abs_le]
    have hj_lo : -((K : K') * (N₀ : K')) ≤ (z : K') := by
      dsimp only [z]; push_cast; linarith [Nat.cast_nonneg (α := K') j]
    have hj_hi : (z : K') ≤ (K : K') * (N₀ : K') := by
      have hj_le' : (j : K') ≤ ((2 * K * N₀ : ℕ) : K') := by exact_mod_cast hjle
      dsimp only [z]; push_cast at hj_le' ⊢; linarith
    exact ⟨hj_lo, hj_hi⟩
  · have hdiff : x - (z : K') / (N₀ : K') = (y - (j : K')) / (N₀ : K') := by
      dsimp only [y, z]
      push_cast
      field_simp [ne_of_gt hN₀_pos]
      ring
    rw [hdiff, abs_div, abs_of_pos hN₀_pos]
    exact div_le_div_of_nonneg_right hdist (le_of_lt hN₀_pos)

/-- **Archimedean Bounded Existential Closedness**:
For any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms` with `M` Archimedean,
every `ExpPoly` system over `M` with a bounded solution `b ∈ (convexHullSubring hM hN ι)^n` in `N^n`
also has a solution `c ∈ M^n`. -/
theorem polySysEC_of_bounded_archimedean (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N)
    (hArch : letI := mwField hM; letI := mwLinearOrder hM; ∀ x : M, ∃ k : ℕ, |x| ≤ (k : M))
    {n r : ℕ} (P : letI := mwField hM; Fin r → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    (∃ b : Fin n → N, (∀ k : Fin n, b k ∈ convexHullSubring hM hN ι) ∧
      ∀ i : Fin r, aeval (expLiftRing (mExp (M := N)) n b)
        (MvPolynomial.map (embRingHom hM hN ι) (P i)) = 0) →
    (∃ c : Fin n → M, ∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) n c) (P i) = 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  rintro ⟨b, hbV, hb0⟩
  -- Find a natural number `K : ℕ` (`K ≥ 1`) with `∀ k, |b k| ≤ (K : N)`!
  have hK_ex : ∃ K : ℕ, 0 < K ∧ ∀ k : Fin n, |b k| ≤ (K : N) := by
    have hrec : ∀ (m : ℕ) (hm : m ≤ n), ∃ K : ℕ, 0 < K ∧ ∀ k : Fin n, k.1 < m → |b k| ≤ (K : N) := by
      intro m; induction m with
      | zero => intro _; exact ⟨1, Nat.zero_lt_one, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ m ih =>
          intro hm
          obtain ⟨K₁, hK₁_pos, hK₁⟩ := ih (Nat.le_of_succ_le hm)
          obtain ⟨Bm, hBm⟩ := hbV ⟨m, hm⟩
          obtain ⟨K₂, hK₂⟩ := hArch Bm
          refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁_pos (le_max_left _ _), fun k hk => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | h2
          · exact le_trans (hK₁ k h1) (by exact_mod_cast le_max_left K₁ K₂)
          · have hk_eq : k = ⟨m, hm⟩ := Fin.ext h2
            rw [hk_eq]
            have hBm_le : ι Bm ≤ (K₂ : N) := by
              have h1 : Bm ≤ (K₂ : M) := le_trans (le_abs_self Bm) hK₂
              have h2 := emb_le hM hN ι h1
              have hcast : ι (K₂ : M) = (K₂ : N) := by
                change embRingHom hM hN ι (K₂ : M) = _; exact map_natCast _ K₂
              rwa [hcast] at h2
            exact le_trans hBm (le_trans hBm_le (by exact_mod_cast le_max_right K₁ K₂))
    obtain ⟨K, hK_pos, hK⟩ := hrec n (le_refl n)
    exact ⟨K, hK_pos, fun k => hK k k.2⟩
  obtain ⟨K, hK_pos, hKb⟩ := hK_ex
  let F : MvPolynomial (Fin (n + n)) M := ∑ i : Fin r, (P i) ^ 2
  have hF_eval_M : ∀ x : Fin n → M,
      aeval (expLiftRing (mExp (M := M)) n x) F =
        ∑ i : Fin r, (aeval (expLiftRing (mExp (M := M)) n x) (P i)) ^ 2 := fun x => by
    dsimp only [F]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_pow]
  have hF_eval_N : ∀ x : Fin n → N,
      aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map (embRingHom hM hN ι) F) =
        ∑ i : Fin r, (aeval (expLiftRing (mExp (M := N)) n x)
          (MvPolynomial.map (embRingHom hM hN ι) (P i))) ^ 2 := fun x => by
    dsimp only [F]; rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_pow, map_pow]
  have hFb0 : aeval (expLiftRing (mExp (M := N)) n b) (MvPolynomial.map (embRingHom hM hN ι) F) = 0 := by
    rw [hF_eval_N]; exact Finset.sum_eq_zero fun i _ => by rw [hb0 i, zero_pow two_ne_zero]
  -- Minimize `F` on `[-K, K]^n ⊆ M^n`!
  have hK_nn : (0 : M) ≤ (K : M) := Nat.cast_nonneg K
  have hbox_ne : ∃ x : Fin n → M, ∀ k, |x k| ≤ (K : M) := ⟨fun _ => 0, fun _ => by simp [hK_nn]⟩
  obtain ⟨x0, hx0_box, hx0_min⟩ :=
    exists_min_expPoly_on_closed_bdd hM (defPred_box hM (K : M)) hbox_ne (isDefClosed_box hM (K : M))
      ⟨(K : M), fun _ h => h⟩ F
  set m0 := aeval (expLiftRing (mExp (M := M)) n x0) F
  have hm0_nn : 0 ≤ m0 := by
    dsimp only [m0]; rw [hF_eval_M]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hm0_nn with hm0_eq | hm0_pos
  · refine ⟨x0, fun i => ?_⟩
    have hsum0 : ∑ j : Fin r, (aeval (expLiftRing (mExp (M := M)) n x0) (P j)) ^ 2 = 0 := by
      rw [← hF_eval_M]; exact hm0_eq.symm
    have hsq0 : (aeval (expLiftRing (mExp (M := M)) n x0) (P i)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq0
  · exfalso
    -- Uniform Lipschitz bound for `map ι F` on `[-K, K]^n` in `N` with constant `L ∈ M`!
    obtain ⟨_, L, _, _, hL_nn, _, _, hLip, _⟩ := expPoly_taylor_bound_in_M hM hN ι F (K : M) hK_nn
    obtain ⟨N1, hN1⟩ := hArch ((L + 1) * (n : M) / m0)
    let N₀ : ℕ := max 2 (N1 + 1)
    have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by omega) (le_max_left 2 (N1 + 1))
    have hN₀_ge2 : (2 : N) ≤ (N₀ : N) := by exact_mod_cast le_max_left 2 (N1 + 1)
    have hN₀_gt : (L + 1) * (n : M) / m0 < (N₀ : M) := by
      have h1 : (L + 1) * (n : M) / m0 ≤ (N1 : M) := le_trans (le_abs_self _) hN1
      have h2 : (N1 : M) < ((N1 + 1 : ℕ) : M) := by push_cast; linarith
      have h3 : ((N1 + 1 : ℕ) : M) ≤ (N₀ : M) := by exact_mod_cast le_max_right 2 (N1 + 1)
      linarith
    -- Approximate each `b k` by `z k / N₀` (`|z k / N₀| ≤ K`, `|b k - z k / N₀| ≤ 1 / N₀ ≤ 1/2`)!
    have happrox : ∀ k : Fin n, ∃ z : ℤ,
        |(z : N) / (N₀ : N)| ≤ (K : N) ∧ |b k - (z : N) / (N₀ : N)| ≤ (1 : N) / (N₀ : N) :=
      fun k => exists_rat_approx_in_box K N₀ hN₀_pos (b k) (hKb k)
    choose z hzK hzdist using happrox
    let c : Fin n → M := fun k => (z k : M) / (N₀ : M)
    have hιc : ∀ k : Fin n, ι (c k) = (z k : N) / (N₀ : N) := fun k => by
      change embRingHom hM hN ι ((z k : M) / (N₀ : M)) = _
      rw [map_div₀, map_intCast, map_natCast]
    have hc_box : ∀ k : Fin n, |c k| ≤ (K : M) := fun k => by
      have h1 := hzK k
      rw [← hιc k, ← emb_abs hM hN ι] at h1
      have hKcast : (K : N) = ι (K : M) := by
        change _ = embRingHom hM hN ι (K : M); exact (map_natCast _ K).symm
      rw [hKcast] at h1
      by_contra hgt; push Not at hgt
      have := emb_lt hM hN ι hgt; linarith
    have hFc_ge : m0 ≤ aeval (expLiftRing (mExp (M := M)) n c) F := hx0_min c hc_box
    have hFc_N : aeval (expLiftRing (mExp (M := N)) n (fun k => ι (c k)))
        (MvPolynomial.map (embRingHom hM hN ι) F) =
        ι (aeval (expLiftRing (mExp (M := M)) n c) F) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      change _ = embRingHom hM hN ι (MvPolynomial.eval₂ (algebraMap M M) (expLiftRing (mExp (M := M)) n c) F)
      rw [MvPolynomial.hom_eval₂]
      congr 1; funext l
      simp only [Function.comp_apply, expLiftRing]
      split_ifs with hl
      · rfl
      · exact (emb_exp ι _).symm
    have hK_ι : ι (K : M) = (K : N) := by
      change embRingHom hM hN ι (K : M) = _; exact map_natCast _ K
    have hLip_cb := hLip b (fun k => ι (c k))
      (fun k => by rw [hK_ι]; exact hKb k)
      (fun k => by rw [hK_ι, hιc k]; exact hzK k)
      (fun k => by
        rw [abs_sub_comm, hιc k]
        have h1 : (1 : N) / (N₀ : N) ≤ (2 : N)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by norm_num) hN₀_ge2
        exact le_trans (hzdist k) h1)
    rw [hFb0, sub_zero, hFc_N] at hLip_cb
    have hsum_le : ∑ k : Fin n, |ι (c k) - b k| ≤ (n : N) / (N₀ : N) := by
      calc ∑ k : Fin n, |ι (c k) - b k|
          ≤ ∑ _k : Fin n, (1 : N) / (N₀ : N) := Finset.sum_le_sum fun k _ => by
              rw [abs_sub_comm, hιc k]; exact hzdist k
        _ = (n : N) * ((1 : N) / (N₀ : N)) := by simp
        _ = (n : N) / (N₀ : N) := by ring
    have hN₀_pos_M : (0 : M) < (N₀ : M) := Nat.cast_pos.mpr hN₀_pos
    have hsmall_M : L * (n : M) / (N₀ : M) < m0 := by
      have h1 : (L + 1) * (n : M) < m0 * (N₀ : M) := by
        have h := mul_lt_mul_of_pos_right hN₀_gt hm0_pos
        rw [div_mul_cancel₀ _ (ne_of_gt hm0_pos)] at h
        linarith
      have h2 : L * (n : M) < m0 * (N₀ : M) := by nlinarith [Nat.cast_nonneg (α := M) n]
      exact (div_lt_iff₀ hN₀_pos_M).mpr h2
    have hsmall_N : ι L * ((n : N) / (N₀ : N)) < ι m0 := by
      have h1 := emb_lt hM hN ι hsmall_M
      have hcast : ι (L * (n : M) / (N₀ : M)) = ι L * ((n : N) / (N₀ : N)) := by
        change embRingHom hM hN ι (L * (n : M) / (N₀ : M)) = _
        rw [map_div₀, map_mul, map_natCast, map_natCast, mul_div_assoc]; rfl
      rwa [hcast] at h1
    have hge_N : ι m0 ≤ ι (aeval (expLiftRing (mExp (M := M)) n c) F) := emb_le hM hN ι hFc_ge
    have habs_ge : ι (aeval (expLiftRing (mExp (M := M)) n c) F) ≤
        |ι (aeval (expLiftRing (mExp (M := M)) n c) F)| := le_abs_self _
    have hL_nn_N : (0 : N) ≤ ι L := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hL_nn
    have hmul_le : ι L * ∑ k : Fin n, |ι (c k) - b k| ≤ ι L * ((n : N) / (N₀ : N)) :=
      mul_le_mul_of_nonneg_left hsum_le hL_nn_N
    linarith

end ArchEC

end FODecide.RealExp
