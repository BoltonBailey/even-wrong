/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpArchEC
public import NotWrong.Tactics.Procedures.RealExpKhovanskiiAxiom
public import NotWrong.Tactics.Procedures.RealExpBounded

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Discharging the Bounded Khovanskii Residue Hypothesis from Bounded EC (`RealExpBoundedRes`)

This module proves **`no_bounded_khovanskii_res_indep_of_bounded_EC`**:
if `ι : M ↪[ringUnaryLang] N` is an embedding of models of `mwFullAxioms` satisfying **bounded
existential closedness** (`∀ n r P, (∃ b ∈ V^n, P(b, e^b) = 0) → ∃ c ∈ M^n, P(c, e^c) = 0`),
then for every `k : ℕ`, every `u : Fin k → convexHullSubring hM hN ι`, and every square system
`Q : Fin k → MvPolynomial (Fin (k + k)) M` with `Q(u, e^u) = 0` and `det J_Q(u) ∉ m_V`,
every residue `mkV (u j)` lies in `Set.range (resEmb hM hN ι)`!

In particular, this immediately discharges the `hno_bdd` hypothesis of
`res_trdeg_of_no_bounded_khovanskii` (`RealExpResTrdeg.lean`) and
`khovanskii_no_unbounded_with_res_indep` (`RealExpBoundedNoInf.lean`)!
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section BoundedRes

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Lift an `MvPolynomial (Fin (k + k)) M` to `MvPolynomial (Fin (m + m)) M` via the first `k`
variables (when `k ≤ m`), preserving `expLiftRing` evaluation. -/
private noncomputable def liftExpPoly {K : Type*} [CommRing K] {k m : ℕ} (hkm : k ≤ m)
    (P : MvPolynomial (Fin (k + k)) K) : MvPolynomial (Fin (m + m)) K :=
  MvPolynomial.rename (fun i : Fin (k + k) =>
    if h : i.1 < k then (⟨i.1, by omega⟩ : Fin (m + m))
    else (⟨m + (i.1 - k), by omega⟩ : Fin (m + m))) P

private lemma eval_liftExpPoly {K : Type*} [CommRing K] {f : K → K} {k m : ℕ} (hkm : k ≤ m)
    (P : MvPolynomial (Fin (k + k)) K) (x : Fin m → K) :
    aeval (expLiftRing f m x) (liftExpPoly hkm P) =
      aeval (expLiftRing f k (fun j => x ⟨j.1, by omega⟩)) P := by
  dsimp only [liftExpPoly]
  rw [MvPolynomial.aeval_rename]
  refine congr_arg (fun g => aeval g P) (funext fun i => ?_)
  by_cases h : i.1 < k
  · simp only [Function.comp_apply, expLiftRing, h, ↓reduceDIte, show i.1 < m by omega]
  · simp only [Function.comp_apply, expLiftRing, h, ↓reduceDIte, show ¬ (m + (i.1 - k) < m) by omega]
    congr 2; exact Fin.ext (Nat.add_sub_cancel_left m (i.1 - k))

private lemma map_liftExpPoly {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    {k m : ℕ} (hkm : k ≤ m) (P : MvPolynomial (Fin (k + k)) K) :
    MvPolynomial.map φ (liftExpPoly hkm P) = liftExpPoly hkm (MvPolynomial.map φ P) := by
  dsimp only [liftExpPoly]
  exact MvPolynomial.map_rename φ _ P

/-- **Bounded EC implies every non-degenerate bounded Khovanskii point has residues in `M`**:
Given `ι : M ↪ N` models of `mwFullAxioms` satisfying bounded EC, if `u : Fin k → V` solves
`Q(u, e^u) = 0` with `det J_Q(u) ∉ m_V`, then `∀ j, mkV (u j) ∈ Set.range (resEmb hM hN ι)`. -/
theorem res_mem_range_of_nondeg_of_bounded_EC
    (hM : ∀ idx φ, mwFullAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv [])
    (hN : ∀ idx φ, mwFullAxioms idx = some φ → ∀ fenv : ℕ → N, φ.eval fenv [])
    (ι : M ↪[ringUnaryLang] N) :
    let hM_mw : ModelsMW M := fun idx φ h => hM (2 * idx) φ (mwAxioms_subset_mwFullAxioms idx φ h)
    let hN_mw : ModelsMW N := fun idx φ h => hN (2 * idx) φ (mwAxioms_subset_mwFullAxioms idx φ h)
    letI := mwField hM_mw; letI := mwField hN_mw
    (∀ (n r : ℕ) (P : Fin r → MvPolynomial (Fin (n + n)) M),
      (∃ b : Fin n → N, (∀ j, b j ∈ convexHullSubring hM_mw hN_mw ι) ∧
        ∀ i : Fin r, aeval (expLiftRing (mExp (M := N)) n b)
          (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (P i)) = 0) →
      (∃ c : Fin n → M, ∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) n c) (P i) = 0)) →
    ∀ {k : ℕ} (u : Fin k → convexHullSubring hM_mw hN_mw ι)
      (Q : Fin k → MvPolynomial (Fin (k + k)) M),
      (∀ i : Fin k, aeval (expLiftRing (mExp (M := N)) k (fun j => (u j).1))
        (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i)) = 0) →
      (∃ hdetV : (expSysJacRing (mExp (M := N)) k
          (fun i => MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i))
          (fun j => (u j).1)).det ∈ convexHullSubring hM_mw hN_mw ι,
        Ideal.Quotient.mk (infinitesimalIdeal hM_mw hN_mw ι) ⟨_, hdetV⟩ ≠ 0) →
      ∀ j : Fin k, Ideal.Quotient.mk (infinitesimalIdeal hM_mw hN_mw ι) (u j) ∈
        Set.range (resEmb hM_mw hN_mw ι) := by
  classical
  intro hM_mw hN_mw
  letI := mwField hM_mw; letI := mwLinearOrder hM_mw
  letI := mwField hN_mw; letI := mwLinearOrder hN_mw
  haveI := mwIsStrictOrderedRing hM_mw; haveI := mwIsStrictOrderedRing hN_mw
  intro hBddEC k u Q hQ0 ⟨hdetV, hdet_mk⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀_not⟩ := hnot
  let V := convexHullSubring hM_mw hN_mw ι
  let mId := infinitesimalIdeal hM_mw hN_mw ι
  let mkV : V →+* ResField hM_mw hN_mw ι := Ideal.Quotient.mk mId
  -- Step 1: Collect all non-degenerate zeros of `Q` in `M^k` into a `Finset` using `mwFull_khovanskii_nondeg_zeros`!
  let d : ℕ := Finset.univ.sup fun i : Fin k => (Q i).totalDegree
  have hQ_deg : ∀ i : Fin k, (Q i).totalDegree ≤ d := fun i =>
    Finset.le_sup (f := fun i : Fin k => (Q i).totalDegree) (Finset.mem_univ i)
  have hfin : Set.Finite { c : Fin k → M |
      (∀ i, aeval (expLiftRing (mExp (M := M)) k c) (Q i) = 0) ∧
      (expSysJacRing (mExp (M := M)) k Q c).det ≠ 0 } := by
    by_contra hinf
    have hcard := Set.Infinite.exists_subset_card_eq hinf (khovanskiiBound' k k d + 1)
    obtain ⟨S, hSsub, hScard⟩ := hcard
    have hbound := mwFull_khovanskii_nondeg_zeros hM Q hQ_deg S
      (fun c hc => (hSsub hc).1) (fun c hc => (hSsub hc).2)
    omega
  let Sfin : Finset (Fin k → M) := hfin.toFinset
  set s := Sfin.card
  let eS : Fin s ≃ Sfin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let cList : Fin s → (Fin k → M) := fun t => (eS t).1
  have hcList_cov : ∀ c : Fin k → M,
      (∀ i, aeval (expLiftRing (mExp (M := M)) k c) (Q i) = 0) →
      (expSysJacRing (mExp (M := M)) k Q c).det ≠ 0 →
      ∃ t : Fin s, cList t = c := fun c hc0 hcdet => by
    have hmem : c ∈ Sfin := hfin.mem_toFinset.mpr ⟨hc0, hcdet⟩
    refine ⟨eS.symm ⟨c, hmem⟩, ?_⟩
    dsimp only [cList]; simp
  -- Step 2: Build the bounded Rabinowitsch witnesses in `V`!
  -- (a) `v_det = (det J_Q(u))⁻¹ ∈ V`
  have hvdet_spec := inv_mem_convexHull_of_res_ne_zero hM_mw hN_mw ι ⟨_, hdetV⟩ hdet_mk
  let vdet : N := ((expSysJacRing (mExp (M := N)) k
    (fun i => MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i)) (fun j => (u j).1)).det)⁻¹
  have hvdet_V : vdet ∈ V := hvdet_spec.2
  have hvdet_mul : vdet * (expSysJacRing (mExp (M := N)) k
      (fun i => MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i)) (fun j => (u j).1)).det = 1 :=
    inv_mul_cancel₀ hvdet_spec.1
  -- (b) For each `t : Fin s`, `distSq_t := ∑ j, ((u j).1 - ι (cList t j))^2 ∈ V` has nonzero residue!
  have hvt_ex : ∀ t : Fin s, ∃ vt : N, vt ∈ V ∧
      vt * (∑ j : Fin k, ((u j).1 - ι (cList t j)) ^ 2) = 1 := fun t => by
    let term : Fin k → V := fun j => u j - ⟨ι (cList t j), emb_mem_convexHull hM_mw hN_mw ι (cList t j)⟩
    let dV : V := ∑ j : Fin k, (term j) ^ 2
    have hdV_val : dV.1 = ∑ j : Fin k, ((u j).1 - ι (cList t j)) ^ 2 := by
      change V.subtype (∑ j : Fin k, (term j) ^ 2) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [term]
    have hdV_ne : mkV dV ≠ 0 := by
      intro h0
      have hterm0 : mkV (term j₀) = 0 := by
        -- Sum of squares in ordered field `ResField` is 0 iff each term is 0!
        have hsum0 : ∑ j : Fin k, (mkV (term j)) ^ 2 = 0 := by
          have h1 : mkV dV = ∑ j : Fin k, (mkV (term j)) ^ 2 := by
            dsimp only [dV]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ => map_pow mkV _ 2
          exact h1.symm.trans h0
        -- Actually check directly in `N`: `((u j₀).1 - ι (cList t j₀))^2 ≤ dV.1 ∈ m_V`!
        have hm_dV : dV ∈ mId := Ideal.Quotient.eq_zero_iff_mem.mp h0
        have hsq_m : (term j₀) ^ 2 ∈ mId := by
          intro ε hε
          have hle : |(term j₀).1 ^ 2| ≤ |dV.1| := by
            rw [abs_of_nonneg (sq_nonneg _), hdV_val, abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
            exact Finset.single_le_sum (f := fun j => ((u j).1 - ι (cList t j)) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
          exact lt_of_le_of_lt hle (hm_dV ε hε)
        have hsq0 : (mkV (term j₀)) ^ 2 = 0 := by
          rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsq_m
        exact sq_eq_zero_iff.mp hsq0
      apply hj₀_not
      refine ⟨cList t j₀, ?_⟩
      have hsub : mkV (term j₀) = mkV (u j₀) - resEmb hM_mw hN_mw ι (cList t j₀) := by
        dsimp only [term]; rw [map_sub]; rfl
      rw [hsub, sub_eq_zero] at hterm0
      exact hterm0.symm
    have hinv := inv_mem_convexHull_of_res_ne_zero hM_mw hN_mw ι dV hdV_ne
    refine ⟨dV.1⁻¹, hinv.2, ?_⟩
    rw [← hdV_val, inv_mul_cancel₀ hinv.1]
  choose vt hvtV hvt_mul using hvt_ex
  -- Step 3: Assemble the `ExpPoly` system in `m = k + 1 + s` variables with `r = k + 1 + s` equations!
  let m := k + 1 + s
  have hkm : k ≤ m := by omega
  let detPoly : MvPolynomial (Fin (k + k)) M :=
    (Matrix.of fun i j : Fin k => expPDerivRing k j (Q i)).det
  have hdetPoly_eval_M : ∀ x : Fin k → M,
      aeval (expLiftRing (mExp (M := M)) k x) detPoly = (expSysJacRing (mExp (M := M)) k Q x).det := fun x => by
    dsimp only [detPoly, expSysJacRing]
    change (aeval (expLiftRing (mExp (M := M)) k x)).toRingHom _ = _
    rw [RingHom.map_det]
    rfl
  have hdetPoly_eval_N : ∀ x : Fin k → N,
      aeval (expLiftRing (mExp (M := N)) k x) (MvPolynomial.map (embRingHom hM_mw hN_mw ι) detPoly) =
        (expSysJacRing (mExp (M := N)) k
          (fun i => MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i)) x).det := fun x => by
    dsimp only [detPoly, expSysJacRing]
    rw [RingHom.map_det]
    change (aeval (expLiftRing (mExp (M := N)) k x)).toRingHom _ = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    congr 1
    -- `map ι (expPDerivRing k j (Q i)) = expPDerivRing k j (map ι (Q i))`!
    dsimp only [expPDerivRing]
    rw [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
  let P : Fin m → MvPolynomial (Fin (m + m)) M := fun idx =>
    if h1 : idx.1 < k then liftExpPoly hkm (Q ⟨idx.1, h1⟩)
    else if h2 : idx.1 = k then
      MvPolynomial.X ⟨k, by omega⟩ * liftExpPoly hkm detPoly - 1
    else
      let t : Fin s := ⟨idx.1 - (k + 1), by omega⟩
      MvPolynomial.X ⟨idx.1, by omega⟩ *
        (∑ j : Fin k, (MvPolynomial.X ⟨j.1, by omega⟩ - MvPolynomial.C (cList t j)) ^ 2) - 1
  let b : Fin m → N := fun idx =>
    if h1 : idx.1 < k then (u ⟨idx.1, h1⟩).1
    else if h2 : idx.1 = k then vdet
    else vt ⟨idx.1 - (k + 1), by omega⟩
  have hbV : ∀ idx : Fin m, b idx ∈ V := fun idx => by
    dsimp only [b]
    split_ifs with h1 h2
    · exact (u ⟨idx.1, h1⟩).2
    · exact hvdet_V
    · exact hvtV _
  have hb_first : (fun j : Fin k => b ⟨j.1, by omega⟩) = fun j => (u j).1 := by
    funext j; simp [b, j.2]
  have hb0 : ∀ idx : Fin m, aeval (expLiftRing (mExp (M := N)) m b)
      (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (P idx)) = 0 := fun idx => by
    dsimp only [P]
    split_ifs with h1 h2
    · rw [map_liftExpPoly, eval_liftExpPoly, hb_first]; exact hQ0 ⟨idx.1, h1⟩
    · rw [map_sub, map_mul, MvPolynomial.map_X, map_one, map_liftExpPoly,
        map_sub, map_mul, aeval_X, map_one, eval_liftExpPoly, hb_first, hdetPoly_eval_N]
      have hbk : expLiftRing (mExp (M := N)) m b ⟨k, by omega⟩ = vdet := by
        dsimp only [expLiftRing]; rw [dif_pos (show k < m by omega)]
        simp [b]
      rw [hbk, hvdet_mul, sub_self]
    · set t : Fin s := ⟨idx.1 - (k + 1), by omega⟩
      rw [map_sub, map_mul, MvPolynomial.map_X, map_one, map_sum,
        map_sub, map_mul, aeval_X, map_one, map_sum]
      have hbi : expLiftRing (mExp (M := N)) m b ⟨idx.1, by omega⟩ = vt t := by
        dsimp only [expLiftRing]; rw [dif_pos idx.2]
        simp [b, h1, h2, t]
      rw [hbi]
      have hsum : ∑ j : Fin k, aeval (expLiftRing (mExp (M := N)) m b)
            (MvPolynomial.map (embRingHom hM_mw hN_mw ι)
              ((MvPolynomial.X ⟨j.1, by omega⟩ - MvPolynomial.C (cList t j)) ^ 2)) =
          ∑ j : Fin k, ((u j).1 - ι (cList t j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.map_C,
          map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        have hbj : expLiftRing (mExp (M := N)) m b ⟨j.1, by omega⟩ = (u j).1 := by
          dsimp only [expLiftRing]; rw [dif_pos (show j.1 < m by omega)]
          simp [b, j.2]
        rw [hbj]; rfl
      rw [hsum, hvt_mul t, sub_self]
  -- Step 4: Apply `hBddEC` to get a new non-degenerate zero `c ∈ M^k` distinct from all `cList t`!
  obtain ⟨cFull, hcFull⟩ := hBddEC m m P ⟨b, hbV, hb0⟩
  let c : Fin k → M := fun j => cFull ⟨j.1, by omega⟩
  have hc_Q : ∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) k c) (Q i) = 0 := fun i => by
    have h := hcFull ⟨i.1, by omega⟩
    dsimp only [P] at h
    rw [dif_pos i.2, eval_liftExpPoly] at h
    exact h
  have hc_det : (expSysJacRing (mExp (M := M)) k Q c).det ≠ 0 := by
    have h := hcFull ⟨k, by omega⟩
    dsimp only [P] at h
    rw [dif_neg (Nat.lt_irrefl k), dif_pos rfl, map_sub, map_mul, aeval_X, map_one,
      eval_liftExpPoly, hdetPoly_eval_M, sub_eq_zero] at h
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  obtain ⟨t, ht⟩ := hcList_cov c hc_Q hc_det
  have h := hcFull ⟨k + 1 + t.1, by omega⟩
  dsimp only [P] at h
  rw [dif_neg (show ¬ (k + 1 + t.1 < k) by omega),
    dif_neg (show ¬ (k + 1 + t.1 = k) by omega),
    map_sub, map_mul, aeval_X, map_one, map_sum, sub_eq_zero] at h
  have hsum0 : ∑ j : Fin k, aeval (expLiftRing (mExp (M := M)) m cFull)
      ((MvPolynomial.X ⟨j.1, by omega⟩ - MvPolynomial.C (cList ⟨k + 1 + t.1 - (k + 1), by omega⟩ j)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    have hcj : expLiftRing (mExp (M := M)) m cFull ⟨j.1, by omega⟩ = c j := by
      dsimp only [expLiftRing]; rw [dif_pos (show j.1 < m by omega)]
    have ht_eq : (⟨k + 1 + t.1 - (k + 1), by omega⟩ : Fin s) = t := Fin.ext (Nat.add_sub_cancel_left (k + 1) t.1)
    rw [hcj, ht_eq, ht, sub_self, zero_pow two_ne_zero]
  rw [hsum0, mul_zero] at h
  exact zero_ne_one h

/-- Immediate corollary: if `M ↪ N ⊨ mwFullAxioms` satisfies bounded EC, then NO bounded
Khovanskii point `u : Fin k → V` (`k ≥ 1`) has residues `ℚ`-linearly independent mod `resEmb(M)`! -/
theorem no_bounded_khovanskii_res_indep_of_bounded_EC
    (hM : ∀ idx φ, mwFullAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv [])
    (hN : ∀ idx φ, mwFullAxioms idx = some φ → ∀ fenv : ℕ → N, φ.eval fenv [])
    (ι : M ↪[ringUnaryLang] N) :
    let hM_mw : ModelsMW M := fun idx φ h => hM (2 * idx) φ (mwAxioms_subset_mwFullAxioms idx φ h)
    let hN_mw : ModelsMW N := fun idx φ h => hN (2 * idx) φ (mwAxioms_subset_mwFullAxioms idx φ h)
    letI := mwField hM_mw; letI := mwField hN_mw
    (∀ (n r : ℕ) (P : Fin r → MvPolynomial (Fin (n + n)) M),
      (∃ b : Fin n → N, (∀ j, b j ∈ convexHullSubring hM_mw hN_mw ι) ∧
        ∀ i : Fin r, aeval (expLiftRing (mExp (M := N)) n b)
          (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (P i)) = 0) →
      (∃ c : Fin n → M, ∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) n c) (P i) = 0)) →
    ∀ (k : ℕ) (_hk : 1 ≤ k) (u : Fin k → convexHullSubring hM_mw hN_mw ι),
      (∀ q : Fin k → ℚ, (∃ c : M, ∑ j : Fin k, (q j : ResField hM_mw hN_mw ι) *
        Ideal.Quotient.mk (infinitesimalIdeal hM_mw hN_mw ι) (u j) = resEmb hM_mw hN_mw ι c) → q = 0) →
      ∀ (Q : Fin k → MvPolynomial (Fin (k + k)) M),
        (∀ i : Fin k, aeval (expLiftRing (mExp (M := N)) k (fun j => (u j).1))
          (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i)) = 0) →
        ∀ hdetV : (expSysJacRing (mExp (M := N)) k
          (fun i => MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i))
          (fun j => (u j).1)).det ∈ convexHullSubring hM_mw hN_mw ι,
          Ideal.Quotient.mk (infinitesimalIdeal hM_mw hN_mw ι) ⟨_, hdetV⟩ = 0 := by
  intro hM_mw hN_mw
  letI := mwField hM_mw; letI := mwField hN_mw
  intro hBddEC k hk u hu_ind Q hQ0 hdetV
  by_contra hne
  have hmem := res_mem_range_of_nondeg_of_bounded_EC hM hN ι hBddEC u Q hQ0 ⟨hdetV, hne⟩ ⟨0, hk⟩
  obtain ⟨c, hc⟩ := hmem
  let q : Fin k → ℚ := fun j => if j = ⟨0, hk⟩ then 1 else 0
  have hq0 : q = 0 := hu_ind q ⟨c, by
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [q, hc]
    · intro j _ hj; simp [q, hj]
    · intro h; exact absurd (Finset.mem_univ _) h⟩
  have h1 := congr_fun hq0 ⟨0, hk⟩
  simp [q] at h1

end BoundedRes

end FODecide.RealExp
