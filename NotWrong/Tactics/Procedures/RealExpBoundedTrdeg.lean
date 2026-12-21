/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpBoundedRes
public import NotWrong.Tactics.Procedures.RealExpResTrdeg

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Restricted Existential Closedness Implies No Bounded Khovanskii Points and Bounded Transcendence

This module defines `RestrictedEC` (bounded quantifier-free `ExpPoly` existential closedness for
`ι : M ↪ N`) and proves two clean consequences:
1. **`no_bounded_khovanskii_of_restrictedEC`**: If `M ↪ N ⊨ mwFullAxioms` satisfies `RestrictedEC`,
   then NO bounded tuple `w : Fin k → V` (`k ≥ 1`) that is `ℚ`-linearly independent modulo `M`
   (including infinitesimal tuples `ε : Fin q → m_V`!) can be a Khovanskii point over `M`.
2. **`restrictedEC_imp_bounded_EC`**: `RestrictedEC` immediately implies the `polySysEC_of_bounded`
   hypothesis of `RealExpBoundedRes.no_bounded_khovanskii_res_indep_of_bounded_EC`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section BoundedTrdeg

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- **Restricted Existential Closedness (`RestrictedEC`)**: every bounded quantifier-free
`ExpPoly` system (conjunction of `P_i(x, e^x) = 0` and `Q_t(x, e^x) ≠ 0` on `[-B, B]^n`)
over `M` that has a solution in `N` already has a solution in `M`. -/
def RestrictedEC (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) : Prop :=
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  ∀ (n r s : ℕ) (B : M)
    (P : Fin r → MvPolynomial (Fin (n + n)) M)
    (Q : Fin s → MvPolynomial (Fin (n + n)) M),
    (∃ b : Fin n → N, (∀ j, |b j| ≤ ι B) ∧
      (∀ i : Fin r, aeval (expLiftRing (mExp (M := N)) n b)
        (MvPolynomial.map (embRingHom hM hN ι) (P i)) = 0) ∧
      (∀ t : Fin s, aeval (expLiftRing (mExp (M := N)) n b)
        (MvPolynomial.map (embRingHom hM hN ι) (Q t)) ≠ 0)) →
    ∃ c : Fin n → M, (∀ j, |c j| ≤ B) ∧
      (∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) n c) (P i) = 0) ∧
      (∀ t : Fin s, aeval (expLiftRing (mExp (M := M)) n c) (Q t) ≠ 0)

/-- `RestrictedEC` implies `polySysEC_of_bounded` (`s = 0`). -/
theorem restrictedEC_imp_bounded_EC (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) (hREC : RestrictedEC hM hN ι) :
    letI := mwField hM; letI := mwField hN
    ∀ (n r : ℕ) (P : Fin r → MvPolynomial (Fin (n + n)) M),
      (∃ b : Fin n → N, (∀ j, b j ∈ convexHullSubring hM hN ι) ∧
        ∀ i : Fin r, aeval (expLiftRing (mExp (M := N)) n b)
          (MvPolynomial.map (embRingHom hM hN ι) (P i)) = 0) →
      ∃ c : Fin n → M, ∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) n c) (P i) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro n r P ⟨b, hbV, hb0⟩
  choose B_j hB_j using hbV
  let B : M := ∑ j : Fin n, |B_j j|
  have hbB : ∀ j : Fin n, |b j| ≤ ι B := fun j => by
    have h1 : B_j j ≤ |B_j j| := le_abs_self _
    have h2 : |B_j j| ≤ B := Finset.single_le_sum (fun l _ => abs_nonneg (B_j l)) (Finset.mem_univ j)
    have h3 : ι (B_j j) ≤ ι B := emb_le hM hN ι (le_trans h1 h2)
    exact le_trans (hB_j j) h3
  obtain ⟨c, _, hc0, _⟩ := hREC n r 0 B P Fin.elim0 ⟨b, hbB, hb0, fun t => Fin.elim0 t⟩
  exact ⟨c, hc0⟩

/-- **No Bounded Khovanskii Points under `RestrictedEC`**:
If `M ↪ N ⊨ mwFullAxioms` satisfies `RestrictedEC`, then NO bounded tuple `w : Fin k → V` (`k ≥ 1`)
that is `ℚ`-linearly independent modulo `M` (including infinitesimal tuples `ε : Fin q → m_V`!)
can be a Khovanskii point over `M`! -/
theorem no_bounded_khovanskii_of_restrictedEC
    (hM : ∀ idx φ, mwFullAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv [])
    (hN : ∀ idx φ, mwFullAxioms idx = some φ → ∀ fenv : ℕ → N, φ.eval fenv [])
    (ι : M ↪[ringUnaryLang] N) :
    let hM_mw : ModelsMW M := fun idx φ h => hM (2 * idx) φ (mwAxioms_subset_mwFullAxioms idx φ h)
    let hN_mw : ModelsMW N := fun idx φ h => hN (2 * idx) φ (mwAxioms_subset_mwFullAxioms idx φ h)
    letI := mwField hM_mw; letI := mwField hN_mw
    RestrictedEC hM_mw hN_mw ι →
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (w : Fin k → convexHullSubring hM_mw hN_mw ι),
        (∀ q : Fin k → ℚ, (∑ j : Fin k, (q j : N) * (w j).1) ∈ (embRingHom hM_mw hN_mw ι).fieldRange → q = 0) →
        ∀ (Q : Fin k → MvPolynomial (Fin (k + k)) M),
          (∀ i : Fin k, aeval (expLiftRing (mExp (M := N)) k (fun j => (w j).1))
            (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i)) = 0) →
          (expSysJacRing (mExp (M := N)) k
            (fun i => MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Q i)) (fun j => (w j).1)).det = 0 := by
  intro hM_mw hN_mw
  letI := mwField hM_mw; letI := mwLinearOrder hM_mw
  letI := mwField hN_mw; letI := mwLinearOrder hN_mw
  haveI := mwIsStrictOrderedRing hM_mw; haveI := mwIsStrictOrderedRing hN_mw
  intro hREC k hk1 w hw_lin Q hQ0
  by_contra hdet_ne
  -- Step 1: Uniform bound `B ∈ M` with `∀ j, |(w j).1| ≤ ι B`
  choose B_j hB_j using fun j => (w j).2
  let B : M := ∑ j : Fin k, |B_j j|
  have hwB : ∀ j : Fin k, |(w j).1| ≤ ι B := fun j =>
    le_trans (hB_j j) (emb_le hM_mw hN_mw ι
      (le_trans (le_abs_self _) (Finset.single_le_sum (fun l _ => abs_nonneg (B_j l)) (Finset.mem_univ j))))
  -- Step 2: Enumerate all finitely many non-degenerate zeros of `Q` in `M^k` via Khovanskii!
  let d : ℕ := Finset.univ.sup fun i : Fin k => (Q i).totalDegree
  have hQ_deg : ∀ i : Fin k, (Q i).totalDegree ≤ d :=
    fun i => Finset.le_sup (f := fun j : Fin k => (Q j).totalDegree) (Finset.mem_univ i)
  have hfin : { c : Fin k → M | (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) k c) (Q i) = 0) ∧
      (expSysJacRing (mExp (M := M)) k Q c).det ≠ 0 }.Finite := by
    have hcard := mwFull_khovanskii_nondeg_zeros hM Q hQ_deg
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (khovanskiiBound' k k d + 1)
    have hle := hcard S (fun c hc => (hS_sub hc).1) (fun c hc => (hS_sub hc).2)
    omega
  let Sfin : Finset (Fin k → M) := hfin.toFinset
  let s : ℕ := Sfin.card
  let eS : Fin s ≃ Sfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)).symm
  let cList : Fin s → Fin k → M := fun t => (eS t).1
  have hcList_cov : ∀ c : Fin k → M,
      (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) k c) (Q i) = 0) →
      (expSysJacRing (mExp (M := M)) k Q c).det ≠ 0 →
      ∃ t : Fin s, cList t = c := fun c hc0 hcdet => by
    have hmem : c ∈ Sfin := hfin.mem_toFinset.mpr ⟨hc0, hcdet⟩
    exact ⟨eS.symm ⟨c, hmem⟩, by simp [cList]⟩
  -- Step 3: `w` is distinct from `ι ∘ cList t` for every `t : Fin s`!
  have hw_ne_c : ∀ t : Fin s, ∑ j : Fin k, ((w j).1 - ι (cList t j)) ^ 2 ≠ 0 := by
    intro t hsum0
    have hsq0 : ∀ j : Fin k, ((w j).1 - ι (cList t j)) ^ 2 = 0 := fun j => by
      have hge := Finset.single_le_sum (f := fun l : Fin k => ((w l).1 - ι (cList t l)) ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      exact le_antisymm (hsum0 ▸ hge) (sq_nonneg _)
    have h0 : (w ⟨0, hk1⟩).1 = ι (cList t ⟨0, hk1⟩) := sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq0 ⟨0, hk1⟩))
    let q : Fin k → ℚ := fun j => if j.1 = 0 then 1 else 0
    have hq_mem : (∑ j : Fin k, (q j : N) * (w j).1) ∈ (embRingHom hM_mw hN_mw ι).fieldRange := by
      have hsum : ∑ j : Fin k, (q j : N) * (w j).1 = (w ⟨0, hk1⟩).1 := by
        rw [Finset.sum_eq_single ⟨0, hk1⟩]
        · simp [q]
        · intro j _ hne
          have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext h)
          simp [q, hj0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, h0]
      exact ⟨cList t ⟨0, hk1⟩, rfl⟩
    have hq0 := hw_lin q hq_mem
    have h1 := congr_fun hq0 ⟨0, hk1⟩
    simp [q] at h1
  -- Step 4: Build the `1 + s` disequality polynomials (`detPoly` and `∑ (X j - C (cList t j))^2`)!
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
    dsimp only [expPDerivRing]
    rw [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
  let Qneq : Fin (1 + s) → MvPolynomial (Fin (k + k)) M := fun idx =>
    if h0 : idx.1 = 0 then detPoly
    else ∑ j : Fin k, (MvPolynomial.X ⟨j.1, by omega⟩ - MvPolynomial.C (cList ⟨idx.1 - 1, by omega⟩ j)) ^ 2
  have hw_neq : ∀ idx : Fin (1 + s),
      aeval (expLiftRing (mExp (M := N)) k (fun j => (w j).1))
        (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (Qneq idx)) ≠ 0 := fun idx => by
    dsimp only [Qneq]
    split_ifs with h0
    · rw [hdetPoly_eval_N]; exact hdet_ne
    · rw [map_sum, map_sum]
      have hsum : ∑ j : Fin k, aeval (expLiftRing (mExp (M := N)) k (fun j => (w j).1))
            (MvPolynomial.map (embRingHom hM_mw hN_mw ι)
              ((MvPolynomial.X ⟨j.1, by omega⟩ - MvPolynomial.C (cList ⟨idx.1 - 1, by omega⟩ j)) ^ 2)) =
          ∑ j : Fin k, ((w j).1 - ι (cList ⟨idx.1 - 1, by omega⟩ j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.map_C,
          map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        have hwj : expLiftRing (mExp (M := N)) k (fun l => (w l).1) ⟨j.1, by omega⟩ = (w j).1 := by
          simp [expLiftRing, j.2]
        rw [hwj]; rfl
      rw [hsum]
      exact hw_ne_c ⟨idx.1 - 1, by omega⟩
  -- Step 5: Apply `RestrictedEC` to obtain a new non-degenerate zero `c ∈ M^k` distinct from all `cList t`!
  obtain ⟨c, _, hcQ, hcNeq⟩ := hREC k k (1 + s) B Q Qneq ⟨fun j => (w j).1, hwB, hQ0, hw_neq⟩
  have hcdet : (expSysJacRing (mExp (M := M)) k Q c).det ≠ 0 := by
    have h0 := hcNeq ⟨0, by omega⟩
    dsimp only [Qneq] at h0
    simp only [↓reduceDIte] at h0
    rwa [hdetPoly_eval_M] at h0
  obtain ⟨t, ht⟩ := hcList_cov c hcQ hcdet
  have ht_neq := hcNeq ⟨t.1 + 1, by omega⟩
  dsimp only [Qneq] at ht_neq
  simp only [show t.1 + 1 ≠ 0 by omega, ↓reduceDIte, map_sum] at ht_neq
  apply ht_neq
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  have hcj : expLiftRing (mExp (M := M)) k c ⟨j.1, by omega⟩ = c j := by
    simp [expLiftRing, j.2]
  have ht_eq : (⟨t.1 + 1 - 1, by omega⟩ : Fin s) = t := Fin.ext (Nat.add_sub_cancel t.1 1)
  rw [hcj, ht_eq, ht, sub_self, zero_pow two_ne_zero]

end BoundedTrdeg

end FODecide.RealExp
