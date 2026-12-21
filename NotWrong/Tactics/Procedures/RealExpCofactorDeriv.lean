/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpLinearAlign
public import NotWrong.Tactics.Procedures.RealExpResTrans

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Zero-Coordinate Elimination and Cofactor Derivations for Exponential Fields

This module proves two foundational algebraic lemmas for arbitrary models `M ↪[ringUnaryLang] N`
of `mwAxioms`:

1. **`khovanskii_elim_zero`**: If `bstar : Fin (n + 1) → N` is a Khovanskii point over `M` with
   `bstar (Fin.last n) = 0`, then `fun i : Fin n => bstar i.castSucc` is an `n`-dimensional
   Khovanskii point over `M`.
2. **`khovanskii_align_nonzero_inf`**: Combining `khovanskii_align_bounded`,
   `khovanskii_shift_coords`, `khovanskii_int_linTrans`, and `khovanskii_elim_zero`, any
   minimal-dimension unbounded Khovanskii point `bstar : Fin n → N` over `M` can be aligned so
   that its first `m ≥ 1` coordinates are `ℚ`-linearly independent mod `V`, its next `r`
   coordinates lie in `V` with residues `ℚ`-linearly independent mod `resEmb(M)`, and its last
   `s` coordinates lie in `m_V` and are `ℚ`-linearly independent over `ℚ`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section ElimZero

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Substitute `X_{last} = 0` and `Y_{last} = 1` in `MvPolynomial (Fin ((n+1)+(n+1))) M`,
producing a polynomial in `MvPolynomial (Fin (n + n)) M`. -/
noncomputable def substLastZero {R : Type*} [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin ((n + 1) + (n + 1))) R →ₐ[R] MvPolynomial (Fin (n + n)) R :=
  MvPolynomial.aeval fun k : Fin ((n + 1) + (n + 1)) =>
    if hk : k.1 < n then MvPolynomial.X ⟨k.1, by omega⟩
    else if hk' : k.1 = n then 0
    else if hk'' : k.1 < (n + 1) + n then MvPolynomial.X ⟨n + (k.1 - (n + 1)), by omega⟩
    else 1

lemma substLastZero_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (n : ℕ)
    (P : MvPolynomial (Fin ((n + 1) + (n + 1))) R) :
    MvPolynomial.map f (substLastZero n P) = substLastZero n (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substLastZero]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p k ih =>
      simp only [map_mul, MvPolynomial.map_X, substLastZero, MvPolynomial.aeval_X] at ih ⊢
      congr 1
      split_ifs <;> simp

lemma eval_substLastZero {R : Type*} [CommRing R] (expFn : R → R) (hexp0 : expFn 0 = 1)
    (n : ℕ) (x : Fin n → R) (P : MvPolynomial (Fin ((n + 1) + (n + 1))) R) :
    aeval (expLiftRing expFn n x) (substLastZero n P) =
      aeval (expLiftRing expFn (n + 1) (Fin.snoc x 0)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substLastZero]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p k ih =>
      simp only [map_mul, substLastZero, MvPolynomial.aeval_X] at ih ⊢
      congr 1
      by_cases hk : k.1 < n
      · simp only [hk, ↓reduceDIte, MvPolynomial.aeval_X]
        have hk1 : k.1 < n + 1 := by omega
        simp only [expLiftRing, hk, hk1, ↓reduceDIte]
        have hidx : (⟨k.1, hk1⟩ : Fin (n + 1)) = (⟨k.1, hk⟩ : Fin n).castSucc := rfl
        rw [hidx, Fin.snoc_castSucc]
      · by_cases hk' : k.1 = n
        · simp only [hk, hk', lt_irrefl, ↓reduceDIte, map_zero]
          have hk1 : k.1 < n + 1 := by omega
          simp only [expLiftRing, hk1, ↓reduceDIte]
          have hidx : (⟨k.1, hk1⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hk'
          rw [hidx, Fin.snoc_last]
        · by_cases hk'' : k.1 < (n + 1) + n
          · simp only [hk, hk', hk'', ↓reduceDIte, MvPolynomial.aeval_X]
            have hnot1 : ¬(k.1 < n + 1) := by omega
            have hnot2 : ¬(n + (k.1 - (n + 1)) < n) := by omega
            simp only [expLiftRing, hnot1, hnot2, ↓reduceDIte]
            have hsub : n + (k.1 - (n + 1)) - n = k.1 - (n + 1) := by omega
            have hlt : k.1 - (n + 1) < n := by omega
            have hidx : (⟨k.1 - (n + 1), by omega⟩ : Fin (n + 1)) = (⟨k.1 - (n + 1), hlt⟩ : Fin n).castSucc := rfl
            rw [hidx, Fin.snoc_castSucc]
            congr 2; exact Fin.ext hsub
          · simp only [hk, hk', hk'', ↓reduceDIte, map_one]
            have hnot1 : ¬(k.1 < n + 1) := by omega
            simp only [expLiftRing, hnot1, ↓reduceDIte]
            have hk_lt := k.2
            have heq : k.1 - (n + 1) = n := by omega
            have hidx : (⟨k.1 - (n + 1), by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext heq
            rw [hidx, Fin.snoc_last, hexp0]

lemma expPDerivRing_substLastZero {R : Type*} [CommRing R] (n : ℕ) (j : Fin n)
    (P : MvPolynomial (Fin ((n + 1) + (n + 1))) R) :
    expPDerivRing n j (substLastZero n P) =
      substLastZero n (expPDerivRing (n + 1) j.castSucc P) := by
  let D1 : MvPolynomial (Fin (n + n)) R →ₗ[R] MvPolynomial (Fin (n + n)) R :=
    (MvPolynomial.pderiv (Fin.castAdd n j)).toLinearMap +
      (LinearMap.mulLeft R (MvPolynomial.X (Fin.natAdd n j))).comp
        (MvPolynomial.pderiv (Fin.natAdd n j)).toLinearMap
  let D2 : MvPolynomial (Fin ((n + 1) + (n + 1))) R →ₗ[R] MvPolynomial (Fin ((n + 1) + (n + 1))) R :=
    (MvPolynomial.pderiv (Fin.castAdd (n + 1) j.castSucc)).toLinearMap +
      (LinearMap.mulLeft R (MvPolynomial.X (Fin.natAdd (n + 1) j.castSucc))).comp
        (MvPolynomial.pderiv (Fin.natAdd (n + 1) j.castSucc)).toLinearMap
  have hD1_eq : ∀ f, D1 f = expPDerivRing n j f := fun _ => rfl
  have hD2_eq : ∀ f, D2 f = expPDerivRing (n + 1) j.castSucc f := fun _ => rfl
  have hD1_leib : ∀ f g, D1 (f * g) = f * D1 g + g * D1 f := fun f g => by
    simp only [hD1_eq, expPDerivRing, Derivation.leibniz, smul_eq_mul]; ring
  have hD2_leib : ∀ f g, D2 (f * g) = f * D2 g + g * D2 f := fun f g => by
    simp only [hD2_eq, expPDerivRing, Derivation.leibniz, smul_eq_mul]; ring
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [substLastZero, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        expPDerivRing, MvPolynomial.pderiv_C, mul_zero, add_zero, map_zero]
  | add p q ihp ihq =>
      change D1 (substLastZero n (p + q)) = substLastZero n (D2 (p + q))
      rw [map_add, map_add, map_add, map_add, hD1_eq, hD1_eq, hD2_eq, hD2_eq, ihp, ihq]
  | mul_X p k ih =>
      change D1 (substLastZero n (p * MvPolynomial.X k)) =
        substLastZero n (D2 (p * MvPolynomial.X k))
      rw [map_mul, hD1_leib, hD2_leib, map_add, map_mul, map_mul,
        hD1_eq, hD1_eq, hD2_eq, hD2_eq, ih]
      congr 1
      congr 1
      -- Check on a single variable `X k`!
      change expPDerivRing n j (substLastZero n (MvPolynomial.X k)) =
        substLastZero n (expPDerivRing (n + 1) j.castSucc (MvPolynomial.X k))
      simp only [expPDerivRing]
      by_cases hk : k.1 < n
      · simp only [substLastZero, hk, ↓reduceDIte, MvPolynomial.aeval_X,
          MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul]
        split_ifs with h1 h2 h3 h4 h5 h6 h7 <;>
          simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at * <;>
          first | omega | simp
      · by_cases hk' : k.1 = n
        · simp only [substLastZero, hk, hk', ↓reduceDIte, MvPolynomial.aeval_X,
            MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, map_zero]
          split_ifs with h1 h2 <;>
            simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at * <;>
            first | omega | simp
        · by_cases hk'' : k.1 < (n + 1) + n
          · simp only [substLastZero, hk, hk', hk'', ↓reduceDIte, MvPolynomial.aeval_X,
              MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul]
            have hlt1 : ¬((Fin.natAdd (n + 1) j.castSucc).1 < n) := by simp; omega
            have hne_n : (Fin.natAdd (n + 1) j.castSucc).1 ≠ n := by simp; omega
            have hlt2 : (Fin.natAdd (n + 1) j.castSucc).1 < (n + 1) + n := by simp; omega
            simp only [hlt1, hne_n, hlt2, ↓reduceDIte]
            split_ifs with h1 h2 h3 h4 <;>
              simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at * <;>
              first
                | omega
                | (simp only [mul_zero, add_zero, zero_add, mul_one, map_zero, map_one];
                   try exact congr_arg MvPolynomial.X (Fin.ext (by simp only [Fin.val_natAdd]; omega)))
          · simp only [substLastZero, hk, hk', hk'', ↓reduceDIte, MvPolynomial.aeval_X,
              MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, map_one, map_zero]
            split_ifs with h1 h2 <;>
              simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at * <;>
              first | omega | simp

/-- **Zero-Coordinate Elimination for Khovanskii Points**:
If `bstar : Fin (n + 1) → N` is a Khovanskii point over `M` with `bstar (Fin.last n) = 0`, then
`fun i : Fin n => bstar i.castSucc` is an `n`-dimensional Khovanskii point over `M`. -/
theorem khovanskii_elim_zero (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ}
    (bstar : Fin (n + 1) → N)
    (Q : letI := mwField hM; Fin (n + 1) → MvPolynomial (Fin ((n + 1) + (n + 1))) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin (n + 1), aeval (expLiftRing (mExp (M := N)) (n + 1) bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) (n + 1)
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    bstar (Fin.last n) = 0 →
    ∃ Q' : Fin n → MvPolynomial (Fin (n + n)) M,
      (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n (fun j => bstar j.castSucc))
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i))
        (fun j => bstar j.castSucc)).det ≠ 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet hlast0
  let x : Fin n → N := fun j => bstar j.castSucc
  have hb_snoc : bstar = Fin.snoc x 0 := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.snoc_last, hlast0]
    · rw [Fin.snoc_castSucc]
  -- Expand `det J` along the last column (`Fin.last n`)!
  -- Since `det J ≠ 0`, at least one row `i₀ : Fin (n + 1)` has nonzero cofactor:
  -- `det (J.submatrix i₀.succAbove Fin.castSucc) ≠ 0`!
  let J : Matrix (Fin (n + 1)) (Fin (n + 1)) N :=
    expSysJacRing (mExp (M := N)) (n + 1)
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar
  have hex_row : ∃ i₀ : Fin (n + 1), (J.submatrix i₀.succAbove Fin.castSucc).det ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hJdet
    rw [Matrix.det_succ_column J (Fin.last n)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsub : J.submatrix i.succAbove (Fin.last n).succAbove =
        J.submatrix i.succAbove Fin.castSucc := by
      ext r c; simp [Fin.succAbove_last]
    rw [hsub, hno i, mul_zero]
  obtain ⟨i₀, hi₀⟩ := hex_row
  let Q' : Fin n → MvPolynomial (Fin (n + n)) M := fun i => substLastZero n (Q (i₀.succAbove i))
  refine ⟨Q', ?_, ?_⟩
  · intro i
    dsimp only [Q']
    rw [substLastZero_map, eval_substLastZero (mExp (M := N)) (m_exp_zero hN) n x, ← hb_snoc]
    exact hQ0 (i₀.succAbove i)
  · have hJ_eq : expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) x =
        J.submatrix i₀.succAbove Fin.castSucc := by
      ext i j
      dsimp only [expSysJacRing, J, Q', Matrix.of_apply, Matrix.submatrix_apply]
      rw [substLastZero_map, expPDerivRing_substLastZero,
        eval_substLastZero (mExp (M := N)) (m_exp_zero hN) n x, ← hb_snoc]
    rw [hJ_eq]
    exact hi₀

/-- Any Khovanskii point `bstar : Fin (n + 1) → N` with `bstar k = 0` for some `k : Fin (n + 1)`
yields an `n`-dimensional Khovanskii point `fun j : Fin n => bstar (k.succAbove j)` over `M`. -/
theorem khovanskii_elim_zero_at (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ}
    (bstar : Fin (n + 1) → N)
    (Q : letI := mwField hM; Fin (n + 1) → MvPolynomial (Fin ((n + 1) + (n + 1))) M)
    (k : Fin (n + 1)) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin (n + 1), aeval (expLiftRing (mExp (M := N)) (n + 1) bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) (n + 1)
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    bstar k = 0 →
    ∃ Q' : Fin n → MvPolynomial (Fin (n + n)) M,
      (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n (fun j => bstar (k.succAbove j)))
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i))
        (fun j => bstar (k.succAbove j))).det ≠ 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet hk0
  -- Permute coordinate `k` to `Fin.last n` via the permutation matrix of `e : Fin (n + 1) ≃ Fin (n + 1)`
  -- where `e (Fin.last n) = k` and `e j.castSucc = k.succAbove j`!
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := Fin.lastCases k k.succAbove
      invFun := fun i =>
        if h1 : i.1 < k.1 then ⟨i.1, by omega⟩
        else if h2 : i = k then Fin.last n
        else ⟨i.1 - 1, by omega⟩
      left_inv := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.lastCases_last, lt_irrefl, ↓reduceDIte]
        · simp only [Fin.lastCases_castSucc]
          have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
          by_cases hjk : j.castSucc < k
          · have hval : (k.succAbove j).1 = j.1 := by
              rw [Fin.succAbove_of_castSucc_lt k j hjk]; rfl
            have hlt : (k.succAbove j).1 < k.1 := by rw [hval]; exact hjk
            simp only [hlt, ↓reduceDIte]; exact Fin.ext hval
          · have hge : k ≤ j.castSucc := not_lt.mp hjk
            have hval : (k.succAbove j).1 = j.1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc k j hge]; rfl
            have hnotlt : ¬((k.succAbove j).1 < k.1) := by
              have : k.1 ≤ j.1 := hge
              omega
            simp only [hnotlt, hne, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      right_inv := fun i => by
        by_cases h1 : i.1 < k.1
        · simp only [h1, ↓reduceDIte]
          have hlt : (⟨i.1, by omega⟩ : Fin (n + 1)) = (⟨i.1, by omega⟩ : Fin n).castSucc := rfl
          rw [hlt, Fin.lastCases_castSucc, Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ h1]
          rfl
        · by_cases h2 : i = k
          · subst h2; simp only [lt_irrefl, ↓reduceDIte, Fin.lastCases_last]
          · simp only [h1, h2, ↓reduceDIte]
            have hgt : k.1 < i.1 := lt_of_le_of_ne (not_lt.mp h1) (fun h => h2 (Fin.ext h.symm))
            have hcast : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) = (⟨i.1 - 1, by omega⟩ : Fin n).castSucc := rfl
            rw [hcast, Fin.lastCases_castSucc,
              Fin.succAbove_of_le_castSucc k ⟨i.1 - 1, by omega⟩ (show k.1 ≤ i.1 - 1 by omega)]
            exact Fin.ext (by simp; omega) }
  let zstar : Fin (n + 1) → N := bstar ∘ e
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => if e j = i then 1 else 0
  have hAdet : A.det ≠ 0 := by
    have hmul : A * Aᵀ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, A, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : e (e.symm i) ≠ j := by rwa [Equiv.apply_symm_apply]
          simp [hij, hne]
      · intro r _ hr
        have hne : e r ≠ i := fun h => hr (by rw [← h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro h0
    have h1 := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hb_eq : bstar = (A.map (Int.cast : ℤ → N)) *ᵥ zstar := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, zstar, Function.comp_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro j _ hj
      have hne : e j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨Qz, hQz0, hQzJ⟩ := khovanskii_int_linTrans hM hN ι A hAdet zstar bstar hb_eq Q hQ0 hJdet
  have hz_last : zstar (Fin.last n) = 0 := by
    simp only [zstar, Function.comp_apply, e, Equiv.coe_fn_mk, Fin.lastCases_last, hk0]
  obtain ⟨Q', hQ'0, hQ'J⟩ := khovanskii_elim_zero hM hN ι zstar Qz hQz0 hQzJ hz_last
  have hz_cast : (fun j : Fin n => zstar j.castSucc) = (fun j : Fin n => bstar (k.succAbove j)) := by
    ext j; simp [zstar, e]
  rw [hz_cast] at hQ'0 hQ'J
  exact ⟨Q', hQ'0, hQ'J⟩

end ElimZero

end FODecide.RealExp
