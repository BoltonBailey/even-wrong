/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpFiberCut

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Critical-Point Reduction and Clopen Partition Bounds for Bounded `ExpPoly` Sets

Building on `RealExpDefConn.lean`, `RealExpFiberCut.lean`, and `RealExpKhovanskiiAxiom.lean`,
this module proves:
1. **`exists_min_on_expPoly_box`**: Every `ExpPoly` `G` attains its minimum on any nonempty
   bounded `ExpPoly` zero set `K = { x ∈ [-B, B]^n | P(x, e^x) = 0 }`.
2. **`expPoly_interior_coord_min_critical`**: At any interior local minimum `x₀ ∈ (-B, B)^n`
   of coordinate `x i₀` on `{ P(x, e^x) = 0 }`, `P(x₀) = 0` and `∂_j P(x₀) = 0` for all `j ≠ i₀`
   (an `n × n` `ExpPoly` system!).
3. **`expPoly_interior_sqDist_min_critical`**: At any interior local minimum `x₀ ∈ (-B, B)^n`
   of `∑ i, (x i - c i)^2` on `{ P(x, e^x) = 0 }`,
   `(x₀ i - c i) * ∂_j P(x₀) = (x₀ j - c j) * ∂_i P(x₀)` for all `i, j`.
4. **`expPoly_clopen_partition_critical_points`**: Any `r` pairwise disjoint nonempty definable
   closed subsets `C_0, ..., C_{r-1}` partitioning `K ⊆ (-B, B)^n` yield `r` pairwise distinct
   solutions `p_0, ..., p_{r-1} ∈ (-B, B)^n` of the `n × n` critical system
   `(P = 0, ∂_j P = 0 (j ≠ i₀))`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section Charbonnel

variable {M : Type*} [ringUnaryLang.Structure M]

/-! ## Section 1: Minimum of an `ExpPoly` on a Bounded `ExpPoly` Zero Set -/

/-- `fun v : Fin (n + 1) → M => aeval (expLiftRing mExp n (fun i => v i.succ)) G ≤ v 0` is `DefPred`. -/
lemma defPred_expPoly_le_head (hM : ModelsMW M) {n : ℕ}
    (G : letI := mwField hM; MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M (n + 1) (fun v : Fin (n + 1) → M =>
      aeval (expLiftRing (mExp (M := M)) n (fun i => v i.succ)) G ≤ v 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  -- Lift `G` to `G' : MvPolynomial (Fin ((n+1) + (n+1))) M` with `G'(v_0, v_1, ..., v_n) = G(v_1, ..., v_n) - v_0`!
  let liftIdx : Fin (n + n) → Fin ((n + 1) + (n + 1)) := fun k =>
    if h : k.1 < n then ⟨k.1 + 1, by omega⟩ else ⟨n + 1 + (k.1 - n) + 1, by have := k.2; omega⟩
  let G' : MvPolynomial (Fin ((n + 1) + (n + 1))) M :=
    MvPolynomial.rename liftIdx G - MvPolynomial.X (0 : Fin ((n + 1) + (n + 1)))
  have hG'_eval : ∀ v : Fin (n + 1) → M,
      aeval (expLiftRing (mExp (M := M)) (n + 1) v) G' =
        aeval (expLiftRing (mExp (M := M)) n (fun i => v i.succ)) G - v 0 := fun v => by
    dsimp only [G']
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    have h0 : expLiftRing (mExp (M := M)) (n + 1) v (0 : Fin ((n + 1) + (n + 1))) = v 0 := by
      simp [expLiftRing]
    rw [h0]
    congr 1
    have hcomp : expLiftRing (mExp (M := M)) (n + 1) v ∘ liftIdx =
        expLiftRing (mExp (M := M)) n (fun i => v i.succ) := by
      funext k
      dsimp only [Function.comp_apply, liftIdx, expLiftRing]
      by_cases hk : k.1 < n
      · rw [dif_pos hk, dif_pos hk, dif_pos (by omega : k.1 + 1 < n + 1)]
        rfl
      · have hk2 := k.2
        rw [dif_neg hk, dif_neg hk, dif_neg (by omega : ¬ (n + 1 + (k.1 - n) + 1 < n + 1))]
        congr 1; congr 1; exact Fin.ext (by simp; omega)
    rw [hcomp]
  obtain ⟨m, t, params, hlc, hfv, hev⟩ := exists_reTerm_of_expPoly hM G'
  have hle := DefPred.le_terms hM (n := n + 1) (m := m) t .zero hlc rfl hfv rfl params
  refine hle.iff fun v => ?_
  rw [hev v, hG'_eval v]
  have hz : RETerm.zero.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn params) = (0 : M) := rfl
  rw [hz]
  exact sub_nonpos

/-- Every `ExpPoly` `G` attains its minimum on any nonempty closed bounded definable subset `K ⊆ M^n`. -/
theorem exists_min_expPoly_on_closed_bdd (hM : ModelsMW M) {n : ℕ}
    {K : (Fin n → M) → Prop} (hK_def : DefPred M n K)
    (hK_ne : ∃ x, K x) (hK_cl : IsDefClosed hM K)
    (hK_bdd : letI := mwField hM; letI := mwLinearOrder hM;
      ∃ R : M, ∀ x, K x → ∀ i : Fin n, |x i| ≤ R)
    (G : letI := mwField hM; MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ x₀ : Fin n → M, K x₀ ∧
      ∀ x : Fin n → M, K x →
        aeval (expLiftRing (mExp (M := M)) n x₀) G ≤ aeval (expLiftRing (mExp (M := M)) n x) G :=
  DefPred.exists_min hM hK_def hK_ne hK_cl hK_bdd
    (defPred_expPoly_le_head hM G) (isDefContinuous_expPoly hM G)

/-- Every `ExpPoly` `G` attains its minimum on any nonempty bounded `ExpPoly` zero set
`{ x ∈ [-B, B]^n | P(x, e^x) = 0 }`. -/
theorem exists_min_on_expPoly_box (hM : ModelsMW M) {n : ℕ}
    (P G : letI := mwField hM; MvPolynomial (Fin (n + n)) M) (B : M)
    (hne : letI := mwField hM; letI := mwLinearOrder hM;
      ∃ x : Fin n → M, (∀ i, |x i| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) n x) P = 0) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ x₀ : Fin n → M, (∀ i, |x₀ i| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) n x₀) P = 0 ∧
      ∀ x : Fin n → M, (∀ i, |x i| ≤ B) → aeval (expLiftRing (mExp (M := M)) n x) P = 0 →
        aeval (expLiftRing (mExp (M := M)) n x₀) G ≤ aeval (expLiftRing (mExp (M := M)) n x) G := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  let K : (Fin n → M) → Prop := fun x =>
    (∀ i, |x i| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) n x) P = 0
  have hK_def : DefPred M n K := (defPred_box hM B).and (defPred_expPoly_eq_zero hM P)
  have hK_cl : IsDefClosed hM K := isDefClosed_and hM (isDefClosed_box hM B) (isDefClosed_expPoly_zero hM P)
  have hK_bdd : ∃ R : M, ∀ x, K x → ∀ i : Fin n, |x i| ≤ R := ⟨B, fun _ hx => hx.1⟩
  obtain ⟨x₀, ⟨hx₀B, hx₀P⟩, hmin⟩ := exists_min_expPoly_on_closed_bdd hM hK_def hne hK_cl hK_bdd G
  exact ⟨x₀, hx₀B, hx₀P, fun x hxB hxP => hmin x ⟨hxB, hxP⟩⟩

/-! ## Section 2: Critical-Point Equations for Coordinate & Distance Extrema -/

/-- Partial derivative of coordinate polynomial `X (Fin.castAdd n i₀)` with respect to `k`:
equals `1` if `k = i₀`, else `0`. -/
lemma expPDerivRing_coord (hM : ModelsMW M) {n : ℕ} (i₀ k : Fin n) :
    letI := mwField hM
    expPDerivRing (M := M) n k (MvPolynomial.X (Fin.castAdd n i₀)) =
      if k = i₀ then 1 else 0 := by
  letI := mwField hM
  dsimp only [expPDerivRing]
  have hne : Fin.natAdd n k ≠ Fin.castAdd n i₀ := by
    intro h
    have := congr_arg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  rw [MvPolynomial.pderiv_X_of_ne hne.symm, mul_zero, add_zero]
  by_cases hki : k = i₀
  · subst hki; rw [if_pos rfl, MvPolynomial.pderiv_X_self]
  · rw [if_neg hki]
    have hne2 : Fin.castAdd n k ≠ Fin.castAdd n i₀ := fun h => hki (Fin.ext (by
      have := congr_arg Fin.val h; simpa using this))
    exact MvPolynomial.pderiv_X_of_ne hne2.symm

/-- **Coordinate-Minimum Critical Point Theorem**:
If `x₀ : Fin n → M` is a local minimum of coordinate `x ↦ x i₀` on `{ x | P(x, e^x) = 0 }`,
then `∂_j P(x₀) = 0` for every `j ≠ i₀`! -/
theorem expPoly_coord_min_critical (hM : ModelsMW M) {n : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M)
    (i₀ : Fin n) (x₀ : Fin n → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    aeval (expLiftRing (mExp (M := M)) n x₀) P = 0 →
    (∃ δ₀ : M, 0 < δ₀ ∧ ∀ y : Fin n → M, (∀ k : Fin n, |y k - x₀ k| ≤ δ₀) →
      aeval (expLiftRing (mExp (M := M)) n y) P = 0 → x₀ i₀ ≤ y i₀) →
    ∀ j : Fin n, j ≠ i₀ →
      aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n j P) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hPx0 ⟨δ₀, hδ₀_pos, hmin⟩ j hji
  let G : MvPolynomial (Fin (n + n)) M := MvPolynomial.X (Fin.castAdd n i₀)
  have hG_eval : ∀ y : Fin n → M, aeval (expLiftRing (mExp (M := M)) n y) G = y i₀ := fun y => by
    simp [G, expLiftRing, i₀.2]
  have hlag := expPoly_lagrange_multipliers hM P G x₀ hPx0
    ⟨δ₀, hδ₀_pos, fun y hy hPy => by rw [hG_eval x₀, hG_eval y]; exact hmin y hy hPy⟩ i₀ j
  rw [expPDerivRing_coord hM i₀ i₀, expPDerivRing_coord hM i₀ j,
    if_pos rfl, if_neg hji, map_one, map_zero, one_mul, zero_mul] at hlag
  exact hlag

/-- Partial derivative of squared-distance polynomial `∑ k, (X k - C (c k))^2` wrt `i` is
`2 * (X i - C (c i))`. -/
lemma expPDerivRing_sqDist (hM : ModelsMW M) {n : ℕ} (c : Fin n → M) (i : Fin n) :
    letI := mwField hM
    expPDerivRing (M := M) n i
      (∑ k : Fin n, (MvPolynomial.X (Fin.castAdd n k) - MvPolynomial.C (c k)) ^ 2) =
      2 * (MvPolynomial.X (Fin.castAdd n i) - MvPolynomial.C (c i)) := by
  letI := mwField hM
  dsimp only [expPDerivRing]
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · have hne : Fin.natAdd n i ≠ Fin.castAdd n i := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    have hpd2 : pderiv (Fin.natAdd n i)
        ((MvPolynomial.X (Fin.castAdd n i) - MvPolynomial.C (c i)) ^ 2) = 0 := by
      rw [Derivation.leibniz_pow, map_sub, pderiv_X_of_ne hne.symm, pderiv_C, sub_self, smul_zero, smul_zero]
    have hpd1 : pderiv (Fin.castAdd n i)
        ((MvPolynomial.X (Fin.castAdd n i) - MvPolynomial.C (c i)) ^ 2) =
        2 * (MvPolynomial.X (Fin.castAdd n i) - MvPolynomial.C (c i)) := by
      rw [Derivation.leibniz_pow, map_sub, pderiv_X_self, pderiv_C, sub_zero, smul_eq_mul,
        mul_one, pow_one, nsmul_eq_mul]; norm_num
    rw [hpd1, hpd2, mul_zero, add_zero]
  · intro k _ hki
    have hne1 : Fin.castAdd n i ≠ Fin.castAdd n k := fun h => hki.symm (Fin.ext (by
      have := congr_arg Fin.val h; simpa using this))
    have hne2 : Fin.natAdd n i ≠ Fin.castAdd n k := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    simp only [Derivation.leibniz_pow, map_sub, pderiv_X_of_ne hne1.symm, pderiv_X_of_ne hne2.symm,
      pderiv_C, sub_self, smul_zero, mul_zero, add_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Squared-Distance Minimum Critical Point Theorem**:
If `x₀ : Fin n → M` is a local minimum of `∑ k, (x k - c k)^2` on `{ x | P(x, e^x) = 0 }`, then
`(x₀ i - c i) * ∂_j P(x₀) = (x₀ j - c j) * ∂_i P(x₀)` for all `i, j : Fin n`. -/
theorem expPoly_sqDist_min_critical (hM : ModelsMW M) {n : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M)
    (c x₀ : Fin n → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    aeval (expLiftRing (mExp (M := M)) n x₀) P = 0 →
    (∃ δ₀ : M, 0 < δ₀ ∧ ∀ y : Fin n → M, (∀ k : Fin n, |y k - x₀ k| ≤ δ₀) →
      aeval (expLiftRing (mExp (M := M)) n y) P = 0 →
      ∑ k : Fin n, (x₀ k - c k) ^ 2 ≤ ∑ k : Fin n, (y k - c k) ^ 2) →
    ∀ i j : Fin n,
      (x₀ i - c i) * aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n j P) =
      (x₀ j - c j) * aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n i P) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hPx0 ⟨δ₀, hδ₀_pos, hmin⟩ i j
  let G : MvPolynomial (Fin (n + n)) M :=
    ∑ k : Fin n, (MvPolynomial.X (Fin.castAdd n k) - MvPolynomial.C (c k)) ^ 2
  have hG_eval : ∀ y : Fin n → M, aeval (expLiftRing (mExp (M := M)) n y) G =
      ∑ k : Fin n, (y k - c k) ^ 2 := fun y => by
    dsimp only [G]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [expLiftRing, k.2]
  have hlag := expPoly_lagrange_multipliers hM P G x₀ hPx0
    ⟨δ₀, hδ₀_pos, fun y hy hPy => by rw [hG_eval x₀, hG_eval y]; exact hmin y hy hPy⟩ i j
  rw [expPDerivRing_sqDist hM c i, expPDerivRing_sqDist hM c j] at hlag
  have hev : ∀ k : Fin n,
      aeval (expLiftRing (mExp (M := M)) n x₀)
        (2 * (MvPolynomial.X (Fin.castAdd n k) - MvPolynomial.C (c k))) = 2 * (x₀ k - c k) := fun k => by
    simp [expLiftRing, k.2]
  rw [hev i, hev j] at hlag
  have h2ne : (2 : M) ≠ 0 := by norm_num
  have hlag2 : 2 * ((x₀ i - c i) * aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n j P)) =
      2 * ((x₀ j - c j) * aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n i P)) := by
    linarith
  exact mul_left_cancel₀ h2ne hlag2

/-! ## Section 3: Clopen Partition Critical-Point Extraction -/

/-- **Clopen Partition Critical Points**:
If `K = { x ∈ [-B, B]^n | P(x, e^x) = 0 }` is contained in the open box `(-B, B)^n` and
partitioned into `r` pairwise disjoint nonempty definable closed subsets `C_0, ..., C_{r-1}`,
then for any coordinate `i₀ : Fin n`, there exist `r` pairwise distinct points
`p : Fin r → (Fin n → M)` in `(-B, B)^n` each satisfying `P(p t) = 0` and
`∂_j P(p t) = 0` for all `j ≠ i₀`! -/
theorem expPoly_clopen_partition_critical_points (hM : ModelsMW M) {n r : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M)
    (B : M) (i₀ : Fin n)
    (C : Fin r → (Fin n → M) → Prop) :
    letI := mwField hM; letI := mwLinearOrder hM
    (∀ t : Fin r, DefPred M n (C t)) →
    (∀ t : Fin r, IsDefClosed hM (C t)) →
    (∀ t : Fin r, ∃ x, C t x) →
    (∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → ∀ x, ¬ (C t₁ x ∧ C t₂ x)) →
    (∀ t : Fin r, ∀ x, C t x → (∀ k : Fin n, |x k| < B) ∧ aeval (expLiftRing (mExp (M := M)) n x) P = 0) →
    (∀ x : Fin n → M, (∀ k : Fin n, |x k| ≤ B) → aeval (expLiftRing (mExp (M := M)) n x) P = 0 →
      ∃ t : Fin r, C t x) →
    ∃ p : Fin r → (Fin n → M),
      Function.Injective p ∧
      ∀ t : Fin r,
        C t (p t) ∧
        aeval (expLiftRing (mExp (M := M)) n (p t)) P = 0 ∧
        ∀ j : Fin n, j ≠ i₀ →
          aeval (expLiftRing (mExp (M := M)) n (p t)) (expPDerivRing n j P) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hC_def hC_cl hC_ne hC_disj hC_sub hC_cov
  -- For each `t : Fin r`, minimize `x i₀` on `C t`!
  have hp_ex : ∀ t : Fin r, ∃ x₀ : Fin n → M,
      C t x₀ ∧
      aeval (expLiftRing (mExp (M := M)) n x₀) P = 0 ∧
      ∀ j : Fin n, j ≠ i₀ →
        aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n j P) = 0 := fun t => by
    let G : MvPolynomial (Fin (n + n)) M := MvPolynomial.X (Fin.castAdd n i₀)
    have hCt_bdd : ∃ R : M, ∀ x, C t x → ∀ k : Fin n, |x k| ≤ R :=
      ⟨B, fun x hx k => le_of_lt ((hC_sub t x hx).1 k)⟩
    obtain ⟨x₀, hx₀C, hx₀_min⟩ :=
      exists_min_expPoly_on_closed_bdd hM (hC_def t) (hC_ne t) (hC_cl t) hCt_bdd G
    have hx₀_int : ∀ k : Fin n, |x₀ k| < B := (hC_sub t x₀ hx₀C).1
    have hx₀P : aeval (expLiftRing (mExp (M := M)) n x₀) P = 0 := (hC_sub t x₀ hx₀C).2
    -- Build `δ₀ > 0` such that `B_∞(x₀, δ₀) ⊆ [-B, B]^n` AND `B_∞(x₀, δ₀)` is disjoint from every `C s` (`s ≠ t`)!
    have hsep_s : ∀ s : Fin r, s ≠ t → ∃ δ : M, 0 < δ ∧
        ∀ y : Fin n → M, (∀ k : Fin n, |y k - x₀ k| ≤ δ) → ¬ C s y := fun s hst => by
      have hnot : ¬ C s x₀ := fun h => hC_disj s t hst x₀ ⟨h, hx₀C⟩
      exact (isDefClosed_iff_isDefOpen_not hM (C s)).mp (hC_cl s) x₀ hnot
    -- Take minimum of all `δ_s` (`s ≠ t`) and `(B - |x₀ k|) / 2` (`k : Fin n`)!
    have hbox_δ : ∃ δB : M, 0 < δB ∧ ∀ y : Fin n → M, (∀ k : Fin n, |y k - x₀ k| ≤ δB) → ∀ k, |y k| ≤ B := by
      have hrec : ∀ (m : ℕ) (hm : m ≤ n), ∃ δ : M, 0 < δ ∧
          ∀ y : Fin n → M, (∀ k : Fin n, |y k - x₀ k| ≤ δ) → ∀ k : Fin n, k.1 < m → |y k| ≤ B := by
        intro m
        induction m with
        | zero => intro _; exact ⟨1, zero_lt_one, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ m ih =>
            intro hm
            obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih (Nat.le_of_succ_le hm)
            let km : Fin n := ⟨m, hm⟩
            let δ₂ : M := B - |x₀ km|
            have hδ₂_pos : 0 < δ₂ := sub_pos.mpr (hx₀_int km)
            refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy k hk => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
            · exact hδ₁ y (fun l => le_trans (hy l) (min_le_left _ _)) k hlt
            · rw [show k = km from Fin.ext heq]
              have htri : |y km| ≤ |y km - x₀ km| + |x₀ km| := by
                calc |y km| = |(y km - x₀ km) + x₀ km| := by congr 1; ring
                  _ ≤ |y km - x₀ km| + |x₀ km| := abs_add_le _ _
              have hle : |y km - x₀ km| ≤ δ₂ := le_trans (hy km) (min_le_right _ _)
              dsimp only [δ₂] at hle; linarith
      obtain ⟨δB, hδB_pos, hδB⟩ := hrec n (le_refl n)
      exact ⟨δB, hδB_pos, fun y hy k => hδB y hy k k.2⟩
    obtain ⟨δB, hδB_pos, hδB⟩ := hbox_δ
    have hall_δ : ∃ δ₀ : M, 0 < δ₀ ∧
        ∀ y : Fin n → M, (∀ k : Fin n, |y k - x₀ k| ≤ δ₀) →
          (∀ k, |y k| ≤ B) ∧ ∀ s : Fin r, s ≠ t → ¬ C s y := by
      have hrec : ∀ (m : ℕ) (hm : m ≤ r), ∃ δ : M, 0 < δ ∧
          ∀ y : Fin n → M, (∀ k : Fin n, |y k - x₀ k| ≤ δ) →
            (∀ k, |y k| ≤ B) ∧ ∀ s : Fin r, s.1 < m → s ≠ t → ¬ C s y := by
        intro m
        induction m with
        | zero => intro _; exact ⟨δB, hδB_pos, fun y hy => ⟨hδB y hy, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
        | succ m ih =>
            intro hm
            obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih (Nat.le_of_succ_le hm)
            let sm : Fin r := ⟨m, hm⟩
            by_cases hst : sm = t
            · refine ⟨δ₁, hδ₁_pos, fun y hy => ⟨(hδ₁ y hy).1, fun s hs hne => ?_⟩⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
              · exact (hδ₁ y hy).2 s hlt hne
              · exact absurd (Fin.ext heq |>.trans hst) hne
            · obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hsep_s sm hst
              refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy => ?_⟩
              have hy1 : ∀ k, |y k - x₀ k| ≤ δ₁ := fun k => le_trans (hy k) (min_le_left _ _)
              have hy2 : ∀ k, |y k - x₀ k| ≤ δ₂ := fun k => le_trans (hy k) (min_le_right _ _)
              refine ⟨(hδ₁ y hy1).1, fun s hs hne => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
              · exact (hδ₁ y hy1).2 s hlt hne
              · rw [show s = sm from Fin.ext heq]; exact hδ₂ y hy2
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hrec r (le_refl r)
      exact ⟨δ₀, hδ₀_pos, fun y hy => ⟨(hδ₀ y hy).1, fun s hne => (hδ₀ y hy).2 s s.2 hne⟩⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hall_δ
    refine ⟨x₀, hx₀C, hx₀P, expPoly_coord_min_critical hM P i₀ x₀ hx₀P ⟨δ₀, hδ₀_pos, fun y hy hPy => ?_⟩⟩
    obtain ⟨hyB, hnot_other⟩ := hδ₀ y hy
    obtain ⟨s, hys⟩ := hC_cov y hyB hPy
    have hst : s = t := by
      by_contra hne; exact hnot_other s hne hys
    subst hst
    have hmin_y := hx₀_min y hys
    simpa [G, expLiftRing, i₀.2] using hmin_y
  choose p hp using hp_ex
  refine ⟨p, fun t₁ t₂ h => ?_, hp⟩
  by_contra hne
  exact hC_disj t₁ t₂ hne (p t₁) ⟨(hp t₁).1, h ▸ (hp t₂).1⟩

end Charbonnel

end FODecide.RealExp
