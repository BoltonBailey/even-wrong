module

public import NotWrong.Tactics.Procedures.RealExpKhovanskiiPoint
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

set_option maxHeartbeats 2800000

/-!
# Reduction of Any Nonempty Exponential Variety to a Khovanskii Point

This module proves `exists_khovanskii_point_in_variety`: given `M ↪ N` models of `mwAxioms` and
any polynomial system `P : Fin r → MvPolynomial (Fin (n + n)) M` with a solution `b ∈ N^n`,
there exists a **Khovanskii point** `b* ∈ N^n` over `M` solving `P`:
there exist `Q : Fin n → MvPolynomial (Fin (n + n)) M` such that:
1. `∀ i : Fin r, aeval (expLiftRing mExp n b*) (map ι (P i)) = 0`,
2. `∀ i : Fin n, aeval (expLiftRing mExp n b*) (map ι (Q i)) = 0`, and
3. `(expSysJacRing mExp n (fun i => map ι (Q i)) b*).det ≠ 0`.
-/

namespace FODecide.RealExp

open FirstOrder Language MvPolynomial Theories Matrix

/-! ## Section 1: Schur Complement Identity for Bordered Matrices -/

section BorderedDet

/-- Bordered `(k + 1) × (k + 1)` matrix with top-left `k × k` block `A`, top-right column `b`,
bottom-left row `c`, and bottom-right scalar `d`. -/
def borderMat {R : Type*} {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (b c : Fin k → R) (d : R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j =>
    Fin.lastCases
      (Fin.lastCases d c j)
      (fun i' => Fin.lastCases (b i') (fun j' => A i' j') j)
      i

/-- Schur complement formula: for an invertible `k × k` matrix `A` over a field `K`,
`det (borderMat A b c d) = det A * (d - ∑ j, c j * (A⁻¹ *ᵥ b) j)`. -/
lemma det_borderMat {K : Type*} [Field K] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) (hA : A.det ≠ 0) (b c : Fin k → K) (d : K) :
    (borderMat A b c d).det = A.det * (d - ∑ j : Fin k, c j * (A⁻¹ *ᵥ b) j) := by
  let e : Fin (k + 1) ≃ Fin k ⊕ Unit :=
    { toFun := Fin.lastCases (Sum.inr ()) Sum.inl
      invFun := Sum.elim Fin.castSucc (fun _ => Fin.last k)
      left_inv := fun i => by refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
      right_inv := fun x => by rcases x with i' | ⟨⟩ <;> simp }
  let M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) K :=
    Matrix.fromBlocks A (Matrix.of fun i _ => b i) (Matrix.of fun _ j => c j) (Matrix.of fun _ _ => d)
  have hM_eq : (borderMat A b c d).submatrix e.symm e.symm = M := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [M, e, borderMat, Matrix.fromBlocks]
  have hdet_eq : (borderMat A b c d).det = M.det := by
    rw [← hM_eq, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq]
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  let U : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) K :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K)
      (Matrix.of fun i _ => -(A⁻¹ *ᵥ b) i)
      (0 : Matrix Unit (Fin k) K)
      (1 : Matrix Unit Unit K)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hMU : M * U = Matrix.fromBlocks A 0 (Matrix.of fun _ j => c j)
      (Matrix.of fun _ _ => d - ∑ j : Fin k, c j * (A⁻¹ *ᵥ b) j) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i ⟨⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq,
        mul_one, Fintype.univ_punit, Finset.sum_singleton, Matrix.zero_apply]
      have h1 : ∑ j : Fin k, A i j * -(A⁻¹ *ᵥ b) j = -(A *ᵥ (A⁻¹ *ᵥ b)) i := by
        simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
      rw [h1, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, neg_add_cancel]
    · simp
    · ext ⟨⟩ ⟨⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq,
        mul_one, Fintype.univ_punit, Finset.sum_singleton, mul_neg, Finset.sum_neg_distrib]
      ring
  calc M.det = M.det * U.det := by rw [hU_det, mul_one]
    _ = (M * U).det := (Matrix.det_mul M U).symm
    _ = A.det * (Matrix.of fun (_ _ : Unit) => d - ∑ j : Fin k, c j * (A⁻¹ *ᵥ b) j).det := by
        rw [hMU, Matrix.det_fromBlocks_zero₁₂]
    _ = A.det * (d - ∑ j : Fin k, c j * (A⁻¹ *ᵥ b) j) := by
        simp [Matrix.det_unique]

/-- Variant: `det (borderMat A b c₁ d₁) - det (borderMat A b c₂ d₂)` when `c₁ = c₂` is
`A.det * (d₁ - d₂)`. -/
lemma det_borderMat_sub_last {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) (b c : Fin k → R) (d₁ d₂ : R) :
    (borderMat A b c d₁).det - (borderMat A b c d₂).det = A.det * (d₁ - d₂) := by
  have h1 : ∀ d : R, (borderMat A b c d).det =
      ∑ j : Fin (k + 1), (-1 : R) ^ ((Fin.last k).1 + j.1) *
        borderMat A b c d (Fin.last k) j *
        ((borderMat A b c d).submatrix (Fin.last k).succAbove j.succAbove).det :=
    fun d => Matrix.det_succ_row (borderMat A b c d) (Fin.last k)
  rw [h1 d₁, h1 d₂, ← Finset.sum_sub_distrib, Fin.sum_univ_castSucc]
  have hcast : ∑ j : Fin k,
      ((-1 : R) ^ ((Fin.last k).1 + j.castSucc.1) * borderMat A b c d₁ (Fin.last k) j.castSucc *
        ((borderMat A b c d₁).submatrix (Fin.last k).succAbove j.castSucc.succAbove).det -
       (-1 : R) ^ ((Fin.last k).1 + j.castSucc.1) * borderMat A b c d₂ (Fin.last k) j.castSucc *
        ((borderMat A b c d₂).submatrix (Fin.last k).succAbove j.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hval : borderMat A b c d₁ (Fin.last k) j.castSucc = borderMat A b c d₂ (Fin.last k) j.castSucc := by
      simp [borderMat]
    have hsub : (borderMat A b c d₁).submatrix (Fin.last k).succAbove j.castSucc.succAbove =
        (borderMat A b c d₂).submatrix (Fin.last k).succAbove j.castSucc.succAbove := by
      ext i' j'
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, borderMat, Matrix.of_apply,
        Fin.lastCases_castSucc]
    rw [hval, hsub, sub_self]
  rw [hcast, zero_add]
  have hsubA : (borderMat A b c d₁).submatrix (Fin.last k).succAbove (Fin.last k).succAbove = A := by
    ext i' j'; simp [borderMat, Fin.succAbove_last]
  have hsubA2 : (borderMat A b c d₂).submatrix (Fin.last k).succAbove (Fin.last k).succAbove = A := by
    ext i' j'; simp [borderMat, Fin.succAbove_last]
  have hsign : (-1 : R) ^ ((Fin.last k).1 + (Fin.last k).1) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
  rw [hsubA, hsubA2, hsign, one_mul]
  simp only [borderMat, Matrix.of_apply, Fin.lastCases_last]
  ring

end BorderedDet

/-! ## Section 2: Symmetric Left-Side Gronwall Uniqueness -/

section GronwallLeft

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Left-sided definable Gronwall uniqueness on `[t₁, t₀]` along a curve `γ` uniquely determined
in a box by `Q(x, e^x) = 0`: if `v(t) = (∑ j, G_j(γ(t))^2) * mExp(-2 C (t₀ - t))` satisfies
`v(t₀) = 0`, is continuous, and has left derivative `≥ 0` (i.e. `v(t - h) - v(t) ≤ η * h` for
small `h > 0`), then `G_j(γ(t)) = 0` for all `t ∈ [t₁, t₀]`. -/
theorem mw_gronwall_on_curve_left (hM : ModelsMW M) {n k s : ℕ}
    (Q : letI := mwField hM; Fin k → MvPolynomial (Fin (n + n)) M)
    (G : letI := mwField hM; Fin s → MvPolynomial (Fin (n + n)) M)
    (a₀ : Fin n → M) (dep : Fin k ↪ Fin n) (l : Fin n)
    (r t₁ t₀ C : M) (γ : M → (Fin n → M)) :
    letI := mwField hM; letI := mwLinearOrder hM
    let v : M → M := fun t =>
      (∑ j : Fin s, (aeval (expLiftRing (mExp (M := M)) n (γ t)) (G j)) ^ 2) *
        mExp (-(2 * C * (t₀ - t)))
    t₁ ≤ t₀ →
    (∀ t, t₁ ≤ t → t ≤ t₀ →
      (γ t) l = t ∧
      (∀ m, m ≠ l → m ∉ Set.range dep → (γ t) m = a₀ m) ∧
      (∀ j : Fin k, |(γ t) (dep j) - a₀ (dep j)| ≤ r) ∧
      (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n (γ t)) (Q i) = 0) ∧
      (∀ x : Fin n → M, x l = t →
        (∀ m, m ≠ l → m ∉ Set.range dep → x m = a₀ m) →
        (∀ j : Fin k, |x (dep j) - a₀ (dep j)| ≤ r) →
        (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n x) (Q i) = 0) →
        x = γ t)) →
    v t₀ = 0 →
    (∀ t, t₁ ≤ t → t ≤ t₀ → ∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧
      ∀ s', t₁ ≤ s' → s' ≤ t₀ → |s' - t| ≤ δ → |v s' - v t| ≤ ε) →
    (∀ t, t₁ < t → t ≤ t₀ → ∀ η : M, 0 < η → ∃ h₀ : M, 0 < h₀ ∧ t₁ ≤ t - h₀ ∧
      ∀ h : M, 0 < h → h ≤ h₀ → v (t - h) - v t ≤ η * h) →
    ∀ t, t₁ ≤ t → t ≤ t₀ → ∀ j : Fin s,
      aeval (expLiftRing (mExp (M := M)) n (γ t)) (G j) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro v ht₁₀ hγ hv0 hv_cont hv_deriv
  suffices hzero : ∀ t, t₁ ≤ t → t ≤ t₀ → v t = 0 by
    intro t ht1 ht0 j
    have hvt := hzero t ht1 ht0
    have hexp_pos : 0 < mExp (-(2 * C * (t₀ - t))) := mw_exp_pos hM _
    have hsum_zero : ∑ i : Fin s, (aeval (expLiftRing (mExp (M := M)) n (γ t)) (G i)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hvt with h1 | h2
      · exact h1
      · exact absurd h2 (ne_of_gt hexp_pos)
    have hsq_le : (aeval (expLiftRing (mExp (M := M)) n (γ t)) (G j)) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i : Fin s => (aeval (expLiftRing (mExp (M := M)) n (γ t)) (G i)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans (le_of_eq hsum_zero)
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hle_eta : ∀ η : M, 0 < η → ∀ t, t₁ ≤ t → t ≤ t₀ → v t ≤ η * (t₀ - t) := by
    intro η hη
    obtain ⟨dQ, cQ, hcQ⟩ := poly_family_to_reTerms hM Q
    obtain ⟨dG, cG, hcG⟩ := poly_family_to_reTerms hM G
    let MonQ := (monomialsList (n + n) dQ).length
    let MonG := (monomialsList (n + n) dG).length
    let m := n + 5 + k * MonQ + s * MonG
    let zs : Fin m → M := fun i =>
      if h1 : i.1 < n then a₀ ⟨i.1, h1⟩
      else if hn0 : i.1 = n then r
      else if hn1 : i.1 = n + 1 then t₁
      else if hn2 : i.1 = n + 2 then t₀
      else if hn3 : i.1 = n + 3 then C
      else if hn4 : i.1 = n + 4 then η
      else if h2 : i.1 < n + 5 + k * MonQ then
        cQ ⟨i.1 - (n + 5), by have h2' : i.1 < n + 5 + k * MonQ := h2; dsimp only [MonQ] at h2' ⊢; omega⟩
      else
        cG ⟨i.1 - (n + 5 + k * MonQ), by have hi := i.2; dsimp only [m, MonQ, MonG] at hi h2 ⊢; omega⟩
    -- `φ(t, zs)` says `t₁ ≤ t ∧ t ≤ t₀ ∧ ∀ s', t ≤ s' ≤ t₀ → v(s') ≤ η * (t₀ - s')`!
    -- Then `S = { t | φ(t, zs) }` is bounded below by `t₁` and contains `t₀`, so we take `tstar = inf S` via `mw_dedekind_glb`!
    let boxCond : REForm :=
      .and (.eq (.bvar l.1) (.bvar n))
        (.and (REForm.andList (List.ofFn fun j : Fin k =>
            absSubLeForm (.bvar (dep j).1) (.bvar (n + 2 + (dep j).1)) (.bvar (2 * n + 2))))
          (REForm.andList (List.ofFn fun m_idx : Fin n =>
            if m_idx = l ∨ m_idx ∈ Set.range dep then REForm.top
            else .eq (.bvar m_idx.1) (.bvar (n + 2 + m_idx.1)))))
    let qCond : REForm :=
      REForm.andList (List.ofFn fun i : Fin k =>
        .eq (genericExpPolyTerm n dQ (2 * n + 7) 0 i.1) .zero)
    let sumGsq : RETerm :=
      sumTerms (List.ofFn fun j : Fin s =>
        let t := genericExpPolyTerm n dG (2 * n + 7 + k * MonQ) 0 j.1
        .mul t t)
    -- `t₁` is `2*n+3`, `t₀` is `2*n+4`, `C` is `2*n+5`, `η` is `2*n+6`
    let expTerm : RETerm :=
      .exp (.neg (.mul (.add .one .one) (.mul (.bvar (2 * n + 5)) (.add (.bvar (2 * n + 4)) (.neg (.bvar n))))))
    let vTerm : RETerm := .mul sumGsq expTerm
    let rhsTerm : RETerm := .mul (.bvar (2 * n + 6)) (.add (.bvar (2 * n + 4)) (.neg (.bvar n)))
    let φ : REForm :=
      .and (REForm.leForm (.bvar (1 + (n + 1))) (.bvar 0))
        (.and (REForm.leForm (.bvar 0) (.bvar (1 + (n + 2))))
          (.all (REForm.allN n
            (.imp (.and (REForm.leForm (.bvar (n + 1)) (.bvar n))
                    (.and (REForm.leForm (.bvar n) (.bvar (2 * n + 4)))
                      (.and boxCond qCond)))
              (REForm.leForm vTerm rhsTerm)))))
    have hlc_q : qCond.lcAt (n + 2 + m) = true := by
      apply REForm.lcAt_andList
      intro ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨i, rfl⟩ := hψ
      simp only [REForm.lcAt, RETerm.lcAt, Bool.and_eq_true, and_true]
      unfold genericExpPolyTerm
      apply lcAt_sumTerms
      intro t ht; rw [List.mem_ofFn] at ht; obtain ⟨j, rfl⟩ := ht
      simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, lcAt_monomialExpTerm (by omega) _⟩
      have hi : i.1 * MonQ + j.1 < k * MonQ := by
        have h1 : (i.1 + 1) * MonQ ≤ k * MonQ := Nat.mul_le_mul_right MonQ i.2
        have h2 : j.1 < MonQ := j.2
        rw [Nat.add_mul, one_mul] at h1; omega
      change 2 * n + 7 + i.1 * MonQ + j.1 < n + 2 + m
      dsimp only [m, MonQ, MonG] at hi ⊢; omega
    have hlc_v : vTerm.lcAt (n + 2 + m) = true := by
      simp only [vTerm, RETerm.lcAt, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply lcAt_sumTerms
        intro t ht; rw [List.mem_ofFn] at ht; obtain ⟨j, rfl⟩ := ht
        simp only [RETerm.lcAt, Bool.and_eq_true, and_self]
        unfold genericExpPolyTerm
        apply lcAt_sumTerms
        intro u hu; rw [List.mem_ofFn] at hu; obtain ⟨j', rfl⟩ := hu
        simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, lcAt_monomialExpTerm (by omega) _⟩
        have hj : j.1 * MonG + j'.1 < s * MonG := by
          have h1 : (j.1 + 1) * MonG ≤ s * MonG := Nat.mul_le_mul_right MonG j.2
          have h2 : j'.1 < MonG := j'.2
          rw [Nat.add_mul, one_mul] at h1; omega
        change 2 * n + 7 + k * MonQ + j.1 * MonG + j'.1 < n + 2 + m
        dsimp only [m, MonQ, MonG] at hj ⊢; omega
      · simp only [expTerm, RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq, true_and]
        dsimp only [m]; omega
    have hlc_φ : φ.lcAt (m + 1) = true := by
      apply REForm.lcAt_and
      · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]; dsimp [m]; omega) (by simp [RETerm.lcAt])
      · apply REForm.lcAt_and
        · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]; dsimp [m]; omega)
        · change (REForm.allN n _).lcAt (m + 1 + 1) = true
          apply REForm.lcAt_allN
          have hnm : m + 1 + 1 + n = n + 2 + m := by omega
          rw [hnm]
          simp only [REForm.lcAt, Bool.and_eq_true]
          refine ⟨?_, REForm.lcAt_leForm hlc_v (by simp [rhsTerm, RETerm.lcAt]; dsimp [m]; omega)⟩
          apply REForm.lcAt_and
          · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt]; omega)
          · apply REForm.lcAt_and
            · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]; omega)
                (by simp [RETerm.lcAt]; dsimp [m]; omega)
            · apply REForm.lcAt_and
              · apply REForm.lcAt_and
                · simp [REForm.lcAt, RETerm.lcAt]; omega
                · apply REForm.lcAt_and
                  · apply REForm.lcAt_andList
                    intro ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨j, rfl⟩ := hψ
                    exact lcAt_absSubLeForm (by simp [RETerm.lcAt]; omega)
                      (by simp [RETerm.lcAt]; dsimp [m]; omega)
                      (by simp [RETerm.lcAt]; dsimp [m]; omega)
                  · apply REForm.lcAt_andList
                    intro ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨mi, rfl⟩ := hψ
                    split_ifs
                    · rfl
                    · simp [REForm.lcAt, RETerm.lcAt]; dsimp [m]; omega
              · exact hlc_q
    have hfv_φ : φ.maxFVar = 0 := by
      have hfv_box1 : (REForm.andList (List.ofFn fun j : Fin k =>
          absSubLeForm (.bvar (dep j).1) (.bvar (n + 2 + (dep j).1)) (.bvar (2 * n + 2)))).maxFVar = 0 := by
        apply maxFVar_andList
        intro ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨j, rfl⟩ := hψ
        exact maxFVar_absSubLeForm rfl rfl rfl
      have hfv_box2 : (REForm.andList (List.ofFn fun m_idx : Fin n =>
          if m_idx = l ∨ m_idx ∈ Set.range dep then REForm.top
          else .eq (.bvar m_idx.1) (.bvar (n + 2 + m_idx.1)))).maxFVar = 0 := by
        apply maxFVar_andList
        intro ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨mi, rfl⟩ := hψ
        split_ifs <;> rfl
      have hfv_q : qCond.maxFVar = 0 := by
        apply maxFVar_andList
        intro ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨i, rfl⟩ := hψ
        simp only [REForm.maxFVar, RETerm.maxFVar, Nat.max_zero]
        unfold genericExpPolyTerm
        apply maxFVar_sumTerms
        intro t ht; rw [List.mem_ofFn] at ht; obtain ⟨j, rfl⟩ := ht
        simp [RETerm.maxFVar, maxFVar_monomialExpTerm]
      have hfv_v : vTerm.maxFVar = 0 := by
        simp only [vTerm, expTerm, RETerm.maxFVar, Nat.max_zero]
        apply maxFVar_sumTerms
        intro t ht; rw [List.mem_ofFn] at ht; obtain ⟨j, rfl⟩ := ht
        simp only [RETerm.maxFVar, Nat.max_self]
        unfold genericExpPolyTerm
        apply maxFVar_sumTerms
        intro u hu; rw [List.mem_ofFn] at hu; obtain ⟨j', rfl⟩ := hu
        simp [RETerm.maxFVar, maxFVar_monomialExpTerm]
      have hfv_box : boxCond.maxFVar = 0 := by
        simp only [boxCond, REForm.and, REForm.not, REForm.maxFVar, RETerm.maxFVar,
          hfv_box1, hfv_box2, Nat.max_zero]
      have hfv_rhs : rhsTerm.maxFVar = 0 := rfl
      unfold φ
      simp only [REForm.and, REForm.not, REForm.leForm, REForm.ex, REForm.maxFVar,
        RETerm.maxFVar, RETerm.maxFVar_shift, Nat.max_zero]
      apply maxFVar_allN
      simp only [REForm.maxFVar, RETerm.maxFVar, RETerm.maxFVar_shift,
        hfv_box, hfv_q, hfv_v, hfv_rhs, Nat.max_zero]
    have hzs_get : ∀ i : Fin m, (List.ofFn zs).getD i.1 0 = zs i := fun i => by
      simp [List.getD_eq_getElem?_getD, dif_pos i.2]
    have hzs_cQ : List.ofFn zs =
        (List.ofFn a₀ ++ [r, t₁, t₀, C, η]) ++ List.ofFn cQ ++ List.ofFn cG := by
      apply List.ext_getElem
      · simp [m, MonQ, MonG]; omega
      · intro i h1 h2
        rw [List.getElem_ofFn]
        by_cases hlt1 : i < n
        · simp only [zs, dif_pos hlt1, List.append_assoc]
          rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlt1), List.getElem_ofFn]
        · by_cases hlt2 : i < n + 5
          · simp only [zs, dif_neg hlt1, List.append_assoc]
            rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
              List.getElem_append_left (by simp [List.length_ofFn]; omega)]
            have hd : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = n + 3 ∨ i = n + 4 := by omega
            rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [List.length_ofFn]
          · by_cases hlt3 : i < n + 5 + k * MonQ
            · simp only [zs, dif_neg hlt1, show ¬ i = n by omega, show ¬ i = n + 1 by omega,
                show ¬ i = n + 2 by omega, show ¬ i = n + 3 by omega, show ¬ i = n + 4 by omega,
                ↓reduceDIte, dif_pos hlt3, List.append_assoc]
              rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
                List.getElem_append_right (by simp [List.length_ofFn]; omega),
                List.getElem_append_left (by simp [List.length_ofFn]; dsimp only [MonQ] at hlt3 ⊢; omega),
                List.getElem_ofFn]
              congr 1; apply Fin.ext; simp [List.length_ofFn]; omega
            · simp only [zs, dif_neg hlt1, show ¬ i = n by omega, show ¬ i = n + 1 by omega,
                show ¬ i = n + 2 by omega, show ¬ i = n + 3 by omega, show ¬ i = n + 4 by omega,
                ↓reduceDIte, dif_neg hlt3, List.append_assoc]
              rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
                List.getElem_append_right (by simp [List.length_ofFn]; omega),
                List.getElem_append_right (by simp [List.length_ofFn]; dsimp only [MonQ] at hlt3 ⊢; omega),
                List.getElem_ofFn]
              congr 1; apply Fin.ext; simp [List.length_ofFn]; dsimp only [MonQ]; omega
    have hstruct : ‹ringUnaryLang.Structure M› = ringUnaryStructure M (mExp (M := M)) := by
      ext a f v
      · cases f with
        | zero => exact congr_arg _ (Subsingleton.elim _ _)
        | one => exact congr_arg _ (Subsingleton.elim _ _)
        | neg => exact congr_arg _ (by ext j; fin_cases j; rfl)
        | add => exact congr_arg _ (by ext j; fin_cases j <;> rfl)
        | mul => exact congr_arg _ (by ext j; fin_cases j <;> rfl)
        | f => exact congr_arg _ (by ext j; fin_cases j; rfl)
      · cases f
    have hφ_eval : ∀ t : M, φ.eval (fun _ => 0) (t :: List.ofFn zs) ↔
        t₁ ≤ t ∧ t ≤ t₀ ∧ ∀ s', t ≤ s' → s' ≤ t₀ → v s' ≤ η * (t₀ - s') := by
      intro t
      have hget0 : (t :: List.ofFn zs).getD 0 0 = t := rfl
      have hget_t1 : (t :: List.ofFn zs).getD (1 + (n + 1)) 0 = t₁ := by
        rw [show 1 + (n + 1) = (n + 1) + 1 by omega]
        change (List.ofFn zs).getD (n + 1) 0 = t₁
        rw [hzs_get ⟨n + 1, by dsimp [m]; omega⟩]; simp [zs]
      have hget_t0 : (t :: List.ofFn zs).getD (1 + (n + 2)) 0 = t₀ := by
        rw [show 1 + (n + 2) = (n + 2) + 1 by omega]
        change (List.ofFn zs).getD (n + 2) 0 = t₀
        rw [hzs_get ⟨n + 2, by dsimp [m]; omega⟩]; simp [zs]
      simp only [φ, REForm.eval_and, eval_leForm_mw hM]
      have hbound : ((RETerm.bvar (1 + (n + 1))).eval (fun _ => 0) (t :: List.ofFn zs) ≤
          (RETerm.bvar 0).eval (fun _ => 0) (t :: List.ofFn zs) ∧
          (RETerm.bvar 0).eval (fun _ => 0) (t :: List.ofFn zs) ≤
          (RETerm.bvar (1 + (n + 2))).eval (fun _ => 0) (t :: List.ofFn zs)) ↔
          (t₁ ≤ t ∧ t ≤ t₀) := by
        change ((t :: List.ofFn zs).getD (1 + (n + 1)) 0 ≤ (t :: List.ofFn zs).getD 0 0 ∧
          (t :: List.ofFn zs).getD 0 0 ≤ (t :: List.ofFn zs).getD (1 + (n + 2)) 0) ↔ _
        rw [hget0, hget_t1, hget_t0]
      have hall_iff : (t₁ ≤ t ∧ t ≤ t₀) →
          ((REForm.all (REForm.allN n
            (.imp (.and (REForm.leForm (.bvar (n + 1)) (.bvar n))
                    (.and (REForm.leForm (.bvar n) (.bvar (2 * n + 4)))
                      (.and boxCond qCond)))
              (REForm.leForm vTerm rhsTerm)))).eval (fun _ => 0) (t :: List.ofFn zs) ↔
            ∀ s', t ≤ s' → s' ≤ t₀ → v s' ≤ η * (t₀ - s')) := by
        rintro ⟨ht1, ht0⟩
        simp only [REForm.eval, REForm.eval_allN, REForm.eval_and, eval_leForm_mw hM]
        have hinner : ∀ (s' : M) (y : Fin n → M),
            let benv := List.ofFn y ++ s' :: t :: List.ofFn zs
            ((RETerm.bvar (n + 1)).eval (fun _ => 0) benv ≤ (RETerm.bvar n).eval (fun _ => 0) benv ∧
             (RETerm.bvar n).eval (fun _ => 0) benv ≤ (RETerm.bvar (2 * n + 4)).eval (fun _ => 0) benv ∧
             boxCond.eval (fun _ => 0) benv ∧ qCond.eval (fun _ => 0) benv →
             vTerm.eval (fun _ => 0) benv ≤ rhsTerm.eval (fun _ => 0) benv) ↔
            (t ≤ s' ∧ s' ≤ t₀ ∧
             (y l = s' ∧
              (∀ j : Fin k, |y (dep j) - a₀ (dep j)| ≤ r) ∧
              (∀ mi : Fin n, mi ≠ l → mi ∉ Set.range dep → y mi = a₀ mi)) ∧
             (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n y) (Q i) = 0) →
             (∑ j : Fin s, (aeval (expLiftRing (mExp (M := M)) n y) (G j)) ^ 2) *
               mExp (-(2 * C * (t₀ - s'))) ≤ η * (t₀ - s')) := by
          intro s' y
          set benv := List.ofFn y ++ s' :: t :: List.ofFn zs
          have hgy : ∀ j : Fin n, benv.getD j.1 0 = y j := fun j => by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2),
              List.getElem?_ofFn, dif_pos j.2]; rfl
          have hgs : benv.getD n 0 = s' := by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn,
              Nat.sub_self]; rfl
          have hgt : benv.getD (n + 1) 0 = t := by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
              show n + 1 - n = 1 by omega]; rfl
          have hgz : ∀ idx : Fin m, benv.getD (n + 2 + idx.1) 0 = zs idx := fun idx => by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
              show n + 2 + idx.1 - n = idx.1 + 2 by omega]
            simp only [List.getElem?_cons_succ, List.getElem?_ofFn, dif_pos idx.2]; rfl
          have hga0 : ∀ j : Fin n, benv.getD (n + 2 + j.1) 0 = a₀ j := fun j => by
            rw [hgz ⟨j.1, by dsimp [m]; omega⟩]; simp [zs, dif_pos j.2]
          have hgr : benv.getD (2 * n + 2) 0 = r := by
            have := hgz ⟨n, by dsimp [m]; omega⟩
            rw [show n + 2 + n = 2 * n + 2 by omega] at this
            rw [this]; simp [zs]
          have hgt0 : benv.getD (2 * n + 4) 0 = t₀ := by
            have := hgz ⟨n + 2, by dsimp [m]; omega⟩
            rw [show n + 2 + (n + 2) = 2 * n + 4 by omega] at this
            rw [this]; simp [zs]
          have hgC : benv.getD (2 * n + 5) 0 = C := by
            have := hgz ⟨n + 3, by dsimp [m]; omega⟩
            rw [show n + 2 + (n + 3) = 2 * n + 5 by omega] at this
            rw [this]; simp [zs]
          have hgη : benv.getD (2 * n + 6) 0 = η := by
            have := hgz ⟨n + 4, by dsimp [m]; omega⟩
            rw [show n + 2 + (n + 4) = 2 * n + 6 by omega] at this
            rw [this]; simp [zs]
          have hbox_iff : boxCond.eval (fun _ => 0) benv ↔
              y l = s' ∧
              (∀ j : Fin k, |y (dep j) - a₀ (dep j)| ≤ r) ∧
              (∀ mi : Fin n, mi ≠ l → mi ∉ Set.range dep → y mi = a₀ mi) := by
            simp only [boxCond, REForm.eval_and, REForm.eval_andList, REForm.eval]
            refine and_congr ?_ (and_congr ?_ ?_)
            · change benv.getD l.1 0 = benv.getD n 0 ↔ _; rw [hgy l, hgs]
            · constructor
              · intro h j
                have hj := h _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
                rw [eval_absSubLeForm_mw hM] at hj
                change |benv.getD (dep j).1 0 - benv.getD (n + 2 + (dep j).1) 0| ≤
                  benv.getD (2 * n + 2) 0 at hj
                rwa [hgy (dep j), hga0 (dep j), hgr] at hj
              · intro h ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨j, rfl⟩ := hψ
                rw [eval_absSubLeForm_mw hM]
                change |benv.getD (dep j).1 0 - benv.getD (n + 2 + (dep j).1) 0| ≤
                  benv.getD (2 * n + 2) 0
                rw [hgy (dep j), hga0 (dep j), hgr]; exact h j
            · constructor
              · intro h mi hmil hmidep
                have hmi := h _ (List.mem_ofFn.mpr ⟨mi, rfl⟩)
                have hnot : ¬ (mi = l ∨ mi ∈ Set.range dep) := not_or.mpr ⟨hmil, hmidep⟩
                rw [if_neg hnot] at hmi
                change benv.getD mi.1 0 = benv.getD (n + 2 + mi.1) 0 at hmi
                rwa [hgy mi, hga0 mi] at hmi
              · intro h ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨mi, rfl⟩ := hψ
                split_ifs with hc
                · simp [REForm.top, REForm.eval]
                · push Not at hc
                  change benv.getD mi.1 0 = benv.getD (n + 2 + mi.1) 0
                  rw [hgy mi, hga0 mi]; exact h mi hc.1 hc.2
          have heval_eq : ∀ s1 s2 : ringUnaryLang.Structure M, s1 = s2 → ∀ (tm : RETerm),
              @RETerm.eval M s1 (fun _ => 0) benv tm = @RETerm.eval M s2 (fun _ => 0) benv tm := by
            intro s1 s2 hs tm; subst hs; rfl
          have hq_eval : ∀ i : Fin k,
              (genericExpPolyTerm n dQ (2 * n + 7) 0 i.1).eval (fun _ => 0) benv =
                aeval (expLiftRing (mExp (M := M)) n y) (Q i) := by
            intro i
            have h1 := hcQ i y (s' :: t :: (List.ofFn a₀ ++ [r, t₁, t₀, C, η]))
            have hprefix : List.ofFn y ++ (s' :: t :: (List.ofFn a₀ ++ [r, t₁, t₀, C, η])) ++ List.ofFn cQ =
                benv.take (n + (2 + (n + 5)) + k * MonQ) := by
              have hb : benv = (List.ofFn y ++ (s' :: t :: (List.ofFn a₀ ++ [r, t₁, t₀, C, η])) ++
                  List.ofFn cQ) ++ List.ofFn cG := by
                simp only [benv, hzs_cQ, List.append_assoc, List.cons_append]
              rw [hb, List.take_left' (by simp [List.length_ofFn, MonQ]; omega)]
            have hlen_extra : (s' :: t :: (List.ofFn a₀ ++ [r, t₁, t₀, C, η])).length = n + 7 := by
              simp [List.length_ofFn]
            rw [hlen_extra, show n + (n + 7) = 2 * n + 7 by omega] at h1
            have htake_eq : ∀ tm : RETerm, tm.lcAt (n + (2 + (n + 5)) + k * MonQ) = true →
                tm.eval (fun _ => 0) benv =
                tm.eval (fun _ => 0) (benv.take (n + (2 + (n + 5)) + k * MonQ)) := by
              intro tm htm
              induction tm with
              | bvar idx =>
                  simp only [RETerm.lcAt, decide_eq_true_eq] at htm
                  simp only [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos htm]
              | fvar _ | zero | one => rfl
              | add a b iha ihb =>
                  simp only [RETerm.lcAt, Bool.and_eq_true] at htm
                  simp only [RETerm.eval, iha htm.1, ihb htm.2]
              | mul a b iha ihb =>
                  simp only [RETerm.lcAt, Bool.and_eq_true] at htm
                  simp only [RETerm.eval, iha htm.1, ihb htm.2]
              | neg a iha => simp only [RETerm.eval, iha htm]
              | exp a iha => simp only [RETerm.eval, iha htm]
            rw [htake_eq _ (by
              unfold genericExpPolyTerm
              apply lcAt_sumTerms
              intro tm htm; rw [List.mem_ofFn] at htm; obtain ⟨j, rfl⟩ := htm
              simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨?_, lcAt_monomialExpTerm (by omega) _⟩
              have hi : i.1 * MonQ + j.1 < k * MonQ := by
                have h1' : (i.1 + 1) * MonQ ≤ k * MonQ := Nat.mul_le_mul_right MonQ i.2
                have h2' : j.1 < MonQ := j.2
                rw [Nat.add_mul, one_mul] at h1'; omega
              dsimp only [MonQ] at hi ⊢; omega), ← hprefix]
            exact h1
          have hq_iff : qCond.eval (fun _ => 0) benv ↔
              ∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n y) (Q i) = 0 := by
            simp only [qCond, REForm.eval_andList]
            constructor
            · intro h i
              have hi := h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
              change (genericExpPolyTerm n dQ (2 * n + 7) 0 i.1).eval (fun _ => 0) benv = 0 at hi
              rwa [hq_eval i] at hi
            · intro h ψ hψ; rw [List.mem_ofFn] at hψ; obtain ⟨i, rfl⟩ := hψ
              change (genericExpPolyTerm n dQ (2 * n + 7) 0 i.1).eval (fun _ => 0) benv = 0
              rw [hq_eval i]; exact h i
          have hg_eval : ∀ j : Fin s,
              (genericExpPolyTerm n dG (2 * n + 7 + k * MonQ) 0 j.1).eval (fun _ => 0) benv =
                aeval (expLiftRing (mExp (M := M)) n y) (G j) := by
            intro j
            have h1 := hcG j y (s' :: t :: (List.ofFn a₀ ++ [r, t₁, t₀, C, η]) ++ List.ofFn cQ)
            have hlen_extra : (s' :: t :: (List.ofFn a₀ ++ [r, t₁, t₀, C, η]) ++ List.ofFn cQ).length =
                n + 7 + k * MonQ := by
              simp [List.length_ofFn, MonQ]; omega
            rw [hlen_extra, show n + (n + 7 + k * MonQ) = 2 * n + 7 + k * MonQ by omega] at h1
            have hb : List.ofFn y ++ (s' :: t :: (List.ofFn a₀ ++ [r, t₁, t₀, C, η]) ++ List.ofFn cQ) ++
                List.ofFn cG = benv := by
              simp only [benv, hzs_cQ, List.append_assoc, List.cons_append]
            rwa [hb] at h1
          have hv_eval : vTerm.eval (fun _ => 0) benv =
              (∑ j : Fin s, (aeval (expLiftRing (mExp (M := M)) n y) (G j)) ^ 2) *
                mExp (-(2 * C * (t₀ - s'))) := by
            rw [heval_eq _ _ hstruct vTerm]
            change (@RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0) benv sumGsq) *
              (@RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0) benv expTerm) = _
            congr 1
            · rw [eval_sumTerms, List.map_ofFn, List.sum_ofFn]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Function.comp_apply]
              change (@RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0) benv
                  (genericExpPolyTerm n dG (2 * n + 7 + k * MonQ) 0 j.1)) *
                (@RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0) benv
                  (genericExpPolyTerm n dG (2 * n + 7 + k * MonQ) 0 j.1)) = _
              rw [← heval_eq _ _ hstruct, hg_eval j, sq]
            · change mExp (-((1 + 1) * (benv.getD (2 * n + 5) 0 * (benv.getD (2 * n + 4) 0 + -(benv.getD n 0))))) = _
              rw [hgC, hgs, hgt0]
              congr 1; ring
          have hrhs_eval : rhsTerm.eval (fun _ => 0) benv = η * (t₀ - s') := by
            change benv.getD (2 * n + 6) 0 * (benv.getD (2 * n + 4) 0 + -(benv.getD n 0)) = _
            rw [hgη, hgs, hgt0]; ring
          have hts : (RETerm.bvar (n + 1)).eval (fun _ => 0) benv ≤
              (RETerm.bvar n).eval (fun _ => 0) benv ↔ t ≤ s' := by
            change benv.getD (n + 1) 0 ≤ benv.getD n 0 ↔ _; rw [hgt, hgs]
          have hst0 : (RETerm.bvar n).eval (fun _ => 0) benv ≤
              (RETerm.bvar (2 * n + 4)).eval (fun _ => 0) benv ↔ s' ≤ t₀ := by
            change benv.getD n 0 ≤ benv.getD (2 * n + 4) 0 ↔ _; rw [hgs, hgt0]
          change _ ↔ _
          rw [hts, hst0, hbox_iff, hq_iff, hv_eval, hrhs_eval]
        simp_rw [hinner]
        constructor
        · intro h s' hts hs0
          obtain ⟨h1, h2, h3, h4, _⟩ := hγ s' (le_trans ht1 hts) hs0
          exact h s' (γ s') ⟨hts, hs0, ⟨h1, h3, h2⟩, h4⟩
        · intro h s' y ⟨hts, hs0, ⟨hy1, hy3, hy2⟩, hy4⟩
          obtain ⟨_, _, _, _, huniq⟩ := hγ s' (le_trans ht1 hts) hs0
          have hy_eq : y = γ s' := huniq y hy1 hy2 hy3 hy4
          rw [hy_eq]
          exact h s' hts hs0
      constructor
      · intro h
        have hb := hbound.mp ⟨h.1, h.2.1⟩
        exact ⟨hb.1, hb.2, (hall_iff hb).mp h.2.2⟩
      · rintro ⟨ht1, ht0, hall⟩
        have hb := hbound.mpr ⟨ht1, ht0⟩
        exact ⟨hb.1, hb.2, (hall_iff ⟨ht1, ht0⟩).mpr hall⟩
    let S : Set M := { t : M | φ.eval (fun _ => 0) (t :: List.ofFn zs) }
    have hS_ne : S.Nonempty := by
      refine ⟨t₀, (hφ_eval t₀).mpr ⟨ht₁₀, le_refl _, fun s' hs1 hs0 => ?_⟩⟩
      have hseq : s' = t₀ := le_antisymm hs0 hs1
      subst hseq; rw [hv0, sub_self, mul_zero]
    have hS_bdd : BddBelow S := ⟨t₁, fun t ht => ((hφ_eval t).mp ht).1⟩
    obtain ⟨tstar, htstar_lb, htstar_glb⟩ := mw_dedekind_glb hM m φ hlc_φ hfv_φ zs hS_ne hS_bdd
    have htstar_ge : t₁ ≤ tstar := htstar_glb fun t ht => ((hφ_eval t).mp ht).1
    have htstar_le : tstar ≤ t₀ :=
      htstar_lb ((hφ_eval t₀).mpr ⟨ht₁₀, le_refl _, fun s' hs1 hs0 => by
        have hseq : s' = t₀ := le_antisymm hs0 hs1; subst hseq; rw [hv0, sub_self, mul_zero]⟩)
    have htstar_mem : tstar ∈ S := by
      rw [show tstar ∈ S ↔ φ.eval (fun _ => 0) (tstar :: List.ofFn zs) from Iff.rfl, hφ_eval]
      refine ⟨htstar_ge, htstar_le, fun s' hs1 hs0 => ?_⟩
      by_cases hgt : tstar < s'
      · have hex : ∃ u ∈ S, u < s' := by
          by_contra hno; push Not at hno
          have := htstar_glb hno; linarith
        obtain ⟨u, hu_mem, hu_lt⟩ := hex
        exact ((hφ_eval u).mp hu_mem).2.2 s' (le_of_lt hu_lt) hs0
      · have heq : s' = tstar := le_antisymm (not_lt.mp hgt) hs1
        rw [heq]
        by_contra hvgt
        push Not at hvgt
        let ε := (v tstar - η * (t₀ - tstar)) / 3
        have hε_pos : 0 < ε := by positivity
        obtain ⟨δ1, hδ1_pos, hδ1⟩ := hv_cont tstar htstar_ge htstar_le ε hε_pos
        let δ := min δ1 (ε / η)
        have hδ_pos : 0 < δ := lt_min hδ1_pos (div_pos hε_pos hη)
        have hex : ∃ u ∈ S, u < tstar + δ := by
          by_contra hno; push Not at hno
          have := htstar_glb hno; linarith
        obtain ⟨u, hu_mem, hu_lt⟩ := hex
        have hu_ge : tstar ≤ u := htstar_lb hu_mem
        have hu_le : u ≤ t₀ := ((hφ_eval u).mp hu_mem).2.1
        have hu_v : v u ≤ η * (t₀ - u) := ((hφ_eval u).mp hu_mem).2.2 u (le_refl u) hu_le
        have hdiff := hδ1 u (le_trans htstar_ge hu_ge) hu_le
          (abs_le.mpr ⟨by linarith, by linarith [min_le_left δ1 (ε / η)]⟩)
        have hv_near := (abs_le.mp hdiff).1
        have h3ε : 3 * ε = v tstar - η * (t₀ - tstar) := by simp only [ε]; ring
        have hηu : η * (t₀ - u) ≤ η * (t₀ - tstar) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hη)
        linarith
    have htstar_eq : tstar = t₁ := by
      by_contra hne
      have hgt : t₁ < tstar := lt_of_le_of_ne htstar_ge (Ne.symm hne)
      obtain ⟨h₀, hh₀_pos, hh₀_ge, hh₀⟩ := hv_deriv tstar hgt htstar_le η hη
      have hmem_minus : tstar - h₀ ∈ S := by
        rw [show tstar - h₀ ∈ S ↔ φ.eval (fun _ => 0) ((tstar - h₀) :: List.ofFn zs) from Iff.rfl, hφ_eval]
        refine ⟨hh₀_ge, by linarith, fun s' hs1 hs0 => ?_⟩
        by_cases hge : tstar ≤ s'
        · exact ((hφ_eval tstar).mp htstar_mem).2.2 s' hge hs0
        · push Not at hge
          have hh_pos : 0 < tstar - s' := sub_pos.mpr hge
          have hh_le : tstar - s' ≤ h₀ := by linarith
          have hd := hh₀ (tstar - s') hh_pos hh_le
          rw [sub_sub_cancel] at hd
          have hvtstar := ((hφ_eval tstar).mp htstar_mem).2.2 tstar (le_refl _) htstar_le
          linarith
      have := htstar_lb hmem_minus
      linarith
    rw [htstar_eq] at htstar_mem
    exact ((hφ_eval t₁).mp htstar_mem).2.2
  intro t ht1 ht0
  by_contra hne
  have hpos : 0 < v t := by
    have hv_nn : 0 ≤ v t := mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt (mw_exp_pos hM _))
    exact lt_of_le_of_ne hv_nn (Ne.symm hne)
  by_cases hteq : t = t₀
  · subst hteq; exact absurd hv0 hne
  · have htdiff : 0 < t₀ - t := sub_pos.mpr (lt_of_le_of_ne ht0 hteq)
    have h1 := hle_eta (v t / (2 * (t₀ - t))) (by positivity) t ht1 ht0
    have h2 : v t / (2 * (t₀ - t)) * (t₀ - t) = v t / 2 := by
      field_simp [ne_of_gt htdiff]
    linarith

end GronwallLeft

/-! ## Section 3: Hilbert-Basis-Theorem Reduction to a Khovanskii Point -/

section KhovanskiiReduction

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

lemma map_expPDerivRing {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (j : Fin n) (P : MvPolynomial (Fin (n + n)) R) :
    MvPolynomial.map f (expPDerivRing n j P) = expPDerivRing n j (MvPolynomial.map f P) := by
  simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]

/-- Given `M ↪[ringUnaryLang] N` both models of `mwAxioms` and any polynomial system
`P : Fin r → MvPolynomial (Fin (n + n)) M` with a solution in `N^n`, there exists a
**Khovanskii point** `b* ∈ N^n` over `M` solving `P`. -/
theorem exists_khovanskii_point_in_variety (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n r : ℕ}
    (P : letI := mwField hM; Fin r → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    let Z : Set (Fin n → N) := { x | ∀ i : Fin r,
      aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map (embRingHom hM hN ι) (P i)) = 0 }
    Z.Nonempty →
    ∃ (bstar : Fin n → N) (Q : Fin n → MvPolynomial (Fin (n + n)) M),
      bstar ∈ Z ∧
      (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n bstar)
        (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 := by
  letI : Field M := mwField hM
  letI : Field N := mwField hN
  letI : LinearOrder N := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  intro Z hZ_ne
  let emb : M →+* N := embRingHom hM hN ι
  let ev : (Fin n → N) → MvPolynomial (Fin (n + n)) M →+* N := fun x =>
    (aeval (expLiftRing (mExp (M := N)) n x)).toRingHom.comp (MvPolynomial.map emb)
  have hev_eq : ∀ x F, ev x F = aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map emb F) :=
    fun _ _ => rfl
  let vanishIdeal : (Fin n → N) → Ideal (MvPolynomial (Fin (n + n)) M) := fun x =>
    RingHom.ker (ev x)
  have hmem_vanish : ∀ x F, F ∈ vanishIdeal x ↔ ev x F = 0 := fun _ _ => RingHom.mem_ker
  -- Step 1: Pick `a* ∈ Z` with maximal `vanishIdeal a*` using `IsNoetherianRing`
  have hmax_ideal : ∃ astar ∈ Z, ∀ x ∈ Z, vanishIdeal astar ≤ vanishIdeal x →
      vanishIdeal x = vanishIdeal astar := by
    have hS_ne : (vanishIdeal '' Z).Nonempty := hZ_ne.image vanishIdeal
    obtain ⟨I, ⟨astar, hastar_mem, rfl⟩, hI_max⟩ :=
      set_has_maximal_iff_noetherian.mpr inferInstance (vanishIdeal '' Z) hS_ne
    refine ⟨astar, hastar_mem, fun x hx hle => ?_⟩
    by_contra hne
    have hlt : vanishIdeal astar < vanishIdeal x := lt_of_le_of_ne hle (Ne.symm hne)
    exact hI_max (vanishIdeal x) ⟨x, hx, rfl⟩ hlt
  obtain ⟨astar, hastar_Z, hastar_max⟩ := hmax_ideal
  let Istar := vanishIdeal astar
  -- Step 2: Pick maximal `k ≤ n` with `Q : Fin k → M[X, Y]` in `Istar` and `dep : Fin k ↪ Fin n`
  -- such that `J_Q(astar)` is invertible
  let hasRank (k : ℕ) : Prop :=
    ∃ (Q : Fin k → MvPolynomial (Fin (n + n)) M) (dep : Fin k ↪ Fin n),
      (∀ i : Fin k, Q i ∈ Istar) ∧
      (Matrix.of fun i j : Fin k => ev astar (expPDerivRing n (dep j) (Q i))).det ≠ 0
  have hrank0 : hasRank 0 :=
    ⟨Fin.elim0, ⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun i => Fin.elim0 i, by simp⟩
  have hrank_le : ∀ k, hasRank k → k ≤ n := by
    rintro k ⟨_, dep, _, _⟩
    have := Fintype.card_le_of_injective dep dep.injective
    simpa using this
  -- Find maximum `k ≤ n` satisfying `hasRank k`
  have hex_max_k : ∃ k ≤ n, hasRank k ∧ ∀ k', hasRank k' → k' ≤ k := by
    letI := Classical.decPred hasRank
    let S : Finset ℕ := (Finset.range (n + 1)).filter fun k => hasRank k
    have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), hrank0⟩
    obtain ⟨k, hk_mem, hk_max⟩ := S.exists_max_image id ⟨0, h0_mem⟩
    have hk_lt := (Finset.mem_filter.mp hk_mem).1
    have hk_rank := (Finset.mem_filter.mp hk_mem).2
    refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_lt), hk_rank, fun k' hk' => ?_⟩
    have hk'_mem : k' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrank_le k' hk')), hk'⟩
    exact hk_max k' hk'_mem
  obtain ⟨k, hkn, ⟨Q, dep, hQ_I, hJ_star⟩, hk_max⟩ := hex_max_k
  -- Step 3: If `k = n`, we are done!
  by_cases hkeq : k = n
  · subst hkeq
    have hbij : Function.Bijective dep :=
      (Fintype.bijective_iff_injective_and_card dep).mpr ⟨dep.injective, rfl⟩
    let e : Fin k ≃ Fin k := Equiv.ofBijective dep hbij
    refine ⟨astar, Q, hastar_Z, fun i => (hmem_vanish astar (Q i)).mp (hQ_I i), ?_⟩
    have hmat : (Matrix.of fun i j : Fin k => ev astar (expPDerivRing k (dep j) (Q i))) =
        (expSysJacRing (mExp (M := N)) k (fun i => MvPolynomial.map emb (Q i)) astar).submatrix id e := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, expSysJacRing, e,
        Equiv.ofBijective_apply, hev_eq, map_expPDerivRing]
    rw [hmat, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose] at hJ_star
    intro hzero
    rw [hzero, mul_zero] at hJ_star
    exact hJ_star rfl
  -- Step 4: Otherwise `k < n`, derive a contradiction!
  exfalso
  have hklt : k < n := lt_of_le_of_ne hkn hkeq
  -- Pick `l : Fin n` not in `Set.range dep`
  have hex_l : ∃ l : Fin n, l ∉ Set.range dep := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective dep := hall
    have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin k) :=
      Fintype.card_le_of_surjective dep hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨l, hl⟩ := hex_l
  -- Define polynomial bordered determinant `minorPoly F` for any `F ∈ M[X, Y]`
  let Jpoly : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (n + n)) M) :=
    Matrix.of fun i j => expPDerivRing n (dep j) (Q i)
  let bpoly : Fin k → MvPolynomial (Fin (n + n)) M := fun i => expPDerivRing n l (Q i)
  let minorPoly (F : MvPolynomial (Fin (n + n)) M) : MvPolynomial (Fin (n + n)) M :=
    (borderMat Jpoly bpoly (fun j => expPDerivRing n (dep j) F) (expPDerivRing n l F)).det
  -- Helper: evaluating `minorPoly F` at any `x ∈ N^n` gives `det (borderMat (J x) (b x) (c x) (d x))`
  let JN : (Fin n → N) → Matrix (Fin k) (Fin k) N := fun x =>
    Matrix.of fun i j => ev x (expPDerivRing n (dep j) (Q i))
  let bN : (Fin n → N) → Fin k → N := fun x i => ev x (expPDerivRing n l (Q i))
  have hev_minor : ∀ x F, ev x (minorPoly F) =
      (borderMat (JN x) (bN x) (fun j => ev x (expPDerivRing n (dep j) F))
        (ev x (expPDerivRing n l F))).det := by
    intro x F
    rw [show minorPoly F = (borderMat Jpoly bpoly (fun j => expPDerivRing n (dep j) F)
        (expPDerivRing n l F)).det from rfl, RingHom.map_det]
    congr 1
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      simp [borderMat, JN, bN, Jpoly, bpoly]
  -- Every `F ∈ Istar` has `minorPoly F ∈ Istar` (by maximality of `k`)!
  have hminor_mem : ∀ F ∈ Istar, minorPoly F ∈ Istar := by
    intro F hF
    rw [hmem_vanish]
    by_contra hne
    have hrank_succ : hasRank (k + 1) := by
      let Q' : Fin (k + 1) → MvPolynomial (Fin (n + n)) M := Fin.snoc Q F
      let dep' : Fin (k + 1) ↪ Fin n :=
        ⟨Fin.snoc dep l, fun a b => by
          refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
          · rfl
          · simp [Fin.snoc] at hab
            exact absurd ⟨b', hab.symm⟩ hl
          · simp [Fin.snoc] at hab
            exact absurd ⟨a', hab⟩ hl
          · simp [Fin.snoc] at hab
            exact congr_arg Fin.castSucc hab⟩
      refine ⟨Q', dep', fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [Q', Fin.snoc] using hF
        · simpa [Q', Fin.snoc] using hQ_I i'
      · have hdep'_last : dep' (Fin.last k) = l := Fin.snoc_last (α := fun _ => Fin n) l (⇑dep)
        have hdep'_cast : ∀ j' : Fin k, dep' j'.castSucc = dep j' :=
          fun j' => Fin.snoc_castSucc (α := fun _ => Fin n) l (⇑dep) j'
        have hmat : (Matrix.of fun i j : Fin (k + 1) => ev astar (expPDerivRing n (dep' j) (Q' i))) =
            borderMat (JN astar) (bN astar) (fun j => ev astar (expPDerivRing n (dep j) F))
              (ev astar (expPDerivRing n l F)) := by
          ext i j
          refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [borderMat, Q', hdep'_last, Fin.snoc]
          · simp [borderMat, Q', hdep'_cast, Fin.snoc]
          · simp [borderMat, bN, Q', hdep'_last, Fin.snoc]
          · simp [borderMat, JN, Q', hdep'_cast, Fin.snoc]
        rw [hmat, ← hev_minor astar F]
        exact hne
    have := hk_max (k + 1) hrank_succ
    omega
  -- Step 5: Finite generators `G : Fin s → M[X, Y]` of `Istar` (Hilbert Basis Theorem!)
  have hfg : Istar.FG := IsNoetherian.noetherian Istar
  obtain ⟨Sgen, hSgen⟩ := hfg
  let s := Sgen.card
  let eS : Fin s ≃ Sgen := (Fintype.equivFinOfCardEq (Fintype.card_coe Sgen)).symm
  let G : Fin s → MvPolynomial (Fin (n + n)) M := fun j => (eS j).1
  have hG_I : ∀ j : Fin s, G j ∈ Istar := fun j => by
    rw [← hSgen]; exact Ideal.subset_span (eS j).2
  have hspan_G : Ideal.span (Set.range G) = Istar := by
    rw [← hSgen]
    congr 1
    ext F
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩; exact (eS j).2
    · intro hF; exact ⟨eS.symm ⟨F, hF⟩, by simp [G]⟩
  -- Express `minorPoly (G j) = ∑ m, H j m * G m`
  have hex_H : ∀ j : Fin s, ∃ Hj : Fin s → MvPolynomial (Fin (n + n)) M,
      minorPoly (G j) = ∑ m : Fin s, Hj m * G m := by
    intro j
    have hmem : minorPoly (G j) ∈ Ideal.span (Set.range G) := by
      rw [hspan_G]; exact hminor_mem (G j) (hG_I j)
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  choose H hH using hex_H
  -- Step 6: Choose `p : Fin n → M` (either `0` or `Pi.single l 1`) so that `R_p ∉ Istar`!
  let Rpoly (p : Fin n → M) : MvPolynomial (Fin (n + n)) M :=
    (borderMat Jpoly bpoly
      (fun j => X (Fin.castAdd n (dep j)) - C (p (dep j)))
      (X (Fin.castAdd n l) - C (p l))).det
  have hev_Rpoly : ∀ x p, ev x (Rpoly p) =
      (borderMat (JN x) (bN x)
        (fun j => x (dep j) - emb (p (dep j)))
        (x l - emb (p l))).det := by
    intro x p
    rw [show Rpoly p = (borderMat Jpoly bpoly
      (fun j => X (Fin.castAdd n (dep j)) - C (p (dep j)))
      (X (Fin.castAdd n l) - C (p l))).det from rfl, RingHom.map_det]
    congr 1
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [borderMat, hev_eq, expLiftRing, dif_pos l.2]
    · simp [borderMat, hev_eq, expLiftRing, dif_pos (dep j').2]
    · simp [borderMat, bN, bpoly]
    · simp [borderMat, JN, Jpoly]
  have hex_p : ∃ p : Fin n → M, Rpoly p ∉ Istar := by
    by_cases h0 : Rpoly 0 ∉ Istar
    · exact ⟨0, h0⟩
    · push Not at h0
      refine ⟨Pi.single l 1, fun h1 => ?_⟩
      have h0' : ev astar (Rpoly 0) = 0 := (hmem_vanish astar _).mp h0
      have h1' : ev astar (Rpoly (Pi.single l 1)) = 0 := (hmem_vanish astar _).mp h1
      rw [hev_Rpoly] at h0' h1'
      have hsame_c : (fun j : Fin k => astar (dep j) - emb ((Pi.single l (1 : M) : Fin n → M) (dep j))) =
          (fun j : Fin k => astar (dep j) - emb ((0 : Fin n → M) (dep j))) := by
        ext j
        have hne : dep j ≠ l := fun h => hl ⟨j, h⟩
        simp [Pi.single_eq_of_ne hne]
      rw [hsame_c] at h1'
      have hdiff := det_borderMat_sub_last (JN astar) (bN astar)
        (fun j => astar (dep j) - emb ((0 : Fin n → M) (dep j)))
        (astar l - emb ((0 : Fin n → M) l))
        (astar l - emb ((Pi.single l (1 : M) : Fin n → M) l))
      rw [h0', h1', sub_self] at hdiff
      simp only [Pi.zero_apply, Pi.single_eq_same, map_zero, map_one, sub_zero, sub_sub_cancel,
        mul_one] at hdiff
      exact hJ_star hdiff.symm
  obtain ⟨p, hp_not⟩ := hex_p
  -- Step 7: Minimize `d_p(x) = ∑ m, (x m - emb (p m))^2` on `Z* = { x | ∀ j, ev x (G j) = 0 }`!
  let Zstar : Set (Fin n → N) := { x | ∀ j : Fin s, ev x (G j) = 0 }
  have ha_Zstar : astar ∈ Zstar := fun j => (hmem_vanish astar (G j)).mp (hG_I j)
  have hZstar_ideal : ∀ x ∈ Zstar, vanishIdeal x = Istar := by
    intro x hx
    have hle : Istar ≤ vanishIdeal x := by
      rw [← hspan_G, Ideal.span_le]
      rintro F ⟨j, rfl⟩
      exact (hmem_vanish x (G j)).mpr (hx j)
    have hxZ : x ∈ Z := fun i => by
      have hPi : P i ∈ Istar := (hmem_vanish astar (P i)).mpr (hastar_Z i)
      exact (hmem_vanish x (P i)).mp (hle hPi)
    exact hastar_max x hxZ hle
  obtain ⟨a₁, ha₁_Zstar, ha₁_min⟩ :=
    mw_min_dist_on_variety hN (fun j => MvPolynomial.map emb (G j)) (fun m => emb (p m)) ⟨astar, ha_Zstar⟩
  have ha₁_ideal : vanishIdeal a₁ = Istar := hZstar_ideal a₁ ha₁_Zstar
  -- Since `det Jpoly ∉ Istar = vanishIdeal a₁`, `(JN a₁).det ≠ 0`!
  have hJ_a₁ : (JN a₁).det ≠ 0 := by
    have hnot : Jpoly.det ∉ vanishIdeal a₁ := by
      rw [ha₁_ideal, hmem_vanish]
      change ev astar Jpoly.det ≠ 0
      rw [RingHom.map_det]
      exact hJ_star
    rw [hmem_vanish] at hnot
    change ev a₁ Jpoly.det ≠ 0 at hnot
    rwa [RingHom.map_det] at hnot
  -- Step 8: Apply `mw_ift_1d` at `a₁` to `map emb ∘ Q`!
  let QN : Fin k → MvPolynomial (Fin (n + n)) N := fun i => MvPolynomial.map emb (Q i)
  let GN : Fin s → MvPolynomial (Fin (n + n)) N := fun j => MvPolynomial.map emb (G j)
  have hJN_eq : ∀ x, JN x = Matrix.of fun i j =>
      aeval (expLiftRing (mExp (M := N)) n x) (expPDerivRing n (dep j) (QN i)) := fun x => by
    ext i j; simp [JN, QN, hev_eq, map_expPDerivRing]
  have hQ_a₁ : ∀ i : Fin k, aeval (expLiftRing (mExp (M := N)) n a₁) (QN i) = 0 := fun i => by
    have : Q i ∈ vanishIdeal a₁ := by rw [ha₁_ideal]; exact hQ_I i
    exact (hmem_vanish a₁ (Q i)).mp this
  obtain ⟨r, δ₀, Lγ, Cγ, γ, hr_pos, hδ₀_pos, hLγ_nn, hCγ_nn, hγ0, hγ_prop, hγ_diff⟩ :=
    mw_ift_1d hN QN a₁ dep l hl hQ_a₁ (by dsimp only; rwa [← hJN_eq a₁])
  -- Shrink `δ ≤ δ₀` so that `|det (JN (γ t))| ≥ |det (JN a₁)| / 2 > 0` for all `|t - a₁ l| ≤ δ`!
  let R : N := (∑ m : Fin n, |a₁ m|) + r + δ₀ + 2
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ ∑ m : Fin n, |a₁ m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hγ_in_R : ∀ t, |t - a₁ l| ≤ δ₀ → ∀ m : Fin n, |γ t m| ≤ R := by
    intro t ht m
    obtain ⟨h1, h2, h3, _, _, _⟩ := hγ_prop t ht
    have hdiff_m : |γ t m - a₁ m| ≤ r + δ₀ := by
      by_cases hml : m = l
      · subst hml; rw [h1]; linarith
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; linarith [h3 j]
        · rw [h2 m hml hdep, sub_self, abs_zero]; linarith
    have htri : |γ t m| ≤ |γ t m - a₁ m| + |a₁ m| := by
      have := abs_add_le (γ t m - a₁ m) (a₁ m); rwa [sub_add_cancel] at this
    have ha₁_m : |a₁ m| ≤ ∑ m' : Fin n, |a₁ m'| :=
      Finset.single_le_sum (fun m' _ => abs_nonneg (a₁ m')) (Finset.mem_univ m)
    linarith
  have hγ_half : ∀ t₁ t₂, |t₁ - a₁ l| ≤ δ₀ → |t₂ - a₁ l| ≤ δ₀ →
      |t₂ - t₁| ≤ (2 * (Lγ + 1))⁻¹ → ∀ m : Fin n, |γ t₂ m - γ t₁ m| ≤ (2 : N)⁻¹ := by
    intro t₁ t₂ ht₁ ht₂ hdt m
    obtain ⟨h1l, h1o, _, _, _, _⟩ := hγ_prop t₁ ht₁
    obtain ⟨h2l, h2o, _, _, _, _⟩ := hγ_prop t₂ ht₂
    have hlip := (hγ_diff t₁ t₂ ht₁ ht₂).1
    have hbound : |γ t₂ m - γ t₁ m| ≤ (Lγ + 1) * |t₂ - t₁| := by
      by_cases hml : m = l
      · subst hml; rw [h1l, h2l]; nlinarith [abs_nonneg (t₂ - t₁)]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep
          have h1 := Finset.single_le_sum (f := fun j' : Fin k => |γ t₂ (dep j') - γ t₁ (dep j')|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          nlinarith [abs_nonneg (t₂ - t₁)]
        · rw [h1o m hml hdep, h2o m hml hdep, sub_self, abs_zero]
          exact mul_nonneg (by linarith) (abs_nonneg _)
    have hpos : 0 < Lγ + 1 := by linarith
    have hmul : (Lγ + 1) * |t₂ - t₁| ≤ (2 : N)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hdt (le_of_lt hpos)
      have h2 : (Lγ + 1) * (2 * (Lγ + 1))⁻¹ = (2 : N)⁻¹ := by
        field_simp [ne_of_gt hpos]
      linarith
    exact le_trans hbound hmul
  -- Uniform bound on `|det (JN x)|` near `a₁`, `|(JN x)⁻¹ j i|`, `|ev x (H j m)|`, etc.
  obtain ⟨Ldet, _, hLdet_nn, _, hLdet, _⟩ :=
    expPoly_taylor_bound hN (MvPolynomial.map emb Jpoly.det) R hR_nn
  let d₀ : N := |(JN a₁).det|
  have hd₀_pos : 0 < d₀ := abs_pos.mpr hJ_a₁
  let δ : N := min δ₀ (min ((2 * (Lγ + 1))⁻¹) (d₀ / (2 * (Ldet + 1) * (Lγ + 1))))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (by positivity) (by positivity))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hdet_lb : ∀ t, |t - a₁ l| ≤ δ → d₀ / 2 ≤ |(JN (γ t)).det| := by
    intro t ht
    have ht₀ : |t - a₁ l| ≤ δ₀ := le_trans ht hδ_le_δ₀
    have ha₀ : |a₁ l - a₁ l| ≤ δ₀ := by simp [le_of_lt hδ₀_pos]
    have hhalf := hγ_half (a₁ l) t ha₀ ht₀ (le_trans ht (le_trans (min_le_right _ _) (min_le_left _ _)))
    rw [hγ0] at hhalf
    have hlip := hLdet a₁ (γ t) (by rw [← hγ0]; exact hγ_in_R (a₁ l) ha₀) (hγ_in_R t ht₀) hhalf
    have hdist : ∑ m : Fin n, |γ t m - a₁ m| ≤ (Lγ + 1) * |t - a₁ l| := by
      obtain ⟨h1l, h1o, _, _, _, _⟩ := hγ_prop t ht₀
      have hγ_eq : γ t = updateCoords a₁ dep l (fun j => γ t (dep j)) t := by
        ext m; by_cases hml : m = l
        · subst hml; rw [updateCoords_l, h1l]
        · by_cases hdep : m ∈ Set.range dep
          · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
          · rw [updateCoords_other _ _ _ _ _ hml hdep, h1o m hml hdep]
      have ha_eq : a₁ = updateCoords a₁ dep l (fun j => a₁ (dep j)) (a₁ l) :=
        (updateCoords_self a₁ dep l hl).symm
      have hsub : ∀ m, |γ t m - a₁ m| = |updateCoords a₁ dep l (fun j => γ t (dep j)) t m -
          updateCoords a₁ dep l (fun j => a₁ (dep j)) (a₁ l) m| := fun m => by rw [← hγ_eq, ← ha_eq]
      simp_rw [hsub]
      rw [sum_abs_updateCoords_sub a₁ dep l hl]
      have h1 := (hγ_diff (a₁ l) t ha₀ ht₀).1
      rw [hγ0] at h1
      linarith
    have hdet_eq : ∀ x, aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map emb Jpoly.det) =
        (JN x).det := fun x => by
      change ev x Jpoly.det = (JN x).det
      rw [RingHom.map_det]; rfl
    rw [hdet_eq, hdet_eq] at hlip
    have hbound : |(JN (γ t)).det - (JN a₁).det| ≤ d₀ / 2 := by
      have h1 : Ldet * ∑ m : Fin n, |γ t m - a₁ m| ≤ Ldet * ((Lγ + 1) * δ) := by
        have hle : ∑ m : Fin n, |γ t m - a₁ m| ≤ (Lγ + 1) * δ := by
          have := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ Lγ + 1)
          linarith
        exact mul_le_mul_of_nonneg_left hle hLdet_nn
      have hδ_le : δ ≤ d₀ / (2 * (Ldet + 1) * (Lγ + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hden_pos : 0 < 2 * (Ldet + 1) * (Lγ + 1) := by positivity
      have h2 : (2 * (Ldet + 1) * (Lγ + 1)) * δ ≤ d₀ := by
        have := mul_le_mul_of_nonneg_left hδ_le (le_of_lt hden_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at this
      have h3 : Ldet * ((Lγ + 1) * δ) ≤ (Ldet + 1) * ((Lγ + 1) * δ) := by
        have hnn : 0 ≤ (Lγ + 1) * δ := by positivity
        linarith
      linarith
    have htri : d₀ ≤ |(JN (γ t)).det| + |(JN (γ t)).det - (JN a₁).det| := by
      dsimp only [d₀]
      have := abs_sub_le (JN a₁).det (JN (γ t)).det 0
      simp only [sub_zero, abs_sub_comm (JN a₁).det (JN (γ t)).det] at this
      linarith
    linarith
  -- Step 9: Directional derivative along `γ(t)` for any `F : MvPolynomial (Fin (n + n)) M`:
  -- `|ev (γ t₂) F - ev (γ t₁) F - (ev (γ t₁) (minorPoly F) / (JN (γ t₁)).det) * (t₂ - t₁)| ≤ C_F * (t₂ - t₁)^2`!
  have hcurve_deriv : ∀ (F : MvPolynomial (Fin (n + n)) M),
      ∃ (LF CF : N), 0 ≤ LF ∧ 0 ≤ CF ∧
      (∀ t₁ t₂, |t₁ - a₁ l| ≤ δ → |t₂ - a₁ l| ≤ δ → |t₂ - t₁| ≤ (2 * (Lγ + 1))⁻¹ →
        |ev (γ t₂) F - ev (γ t₁) F| ≤ LF * |t₂ - t₁| ∧
        |ev (γ t₂) F - ev (γ t₁) F - (ev (γ t₁) (minorPoly F) / (JN (γ t₁)).det) * (t₂ - t₁)| ≤
          CF * (t₂ - t₁) ^ 2) := by
    intro F
    obtain ⟨L1, C1, hL1_nn, hC1_nn, hLip1, hTay1⟩ := expPoly_taylor_bound hN (MvPolynomial.map emb F) R hR_nn
    -- Bound `|(JN (γ t₁))⁻¹|` and `|ev (γ t₁) (expPDerivRing n (dep j) F)|` uniformly on `[-R, R]^n`
    let E := mExp R
    let R' := max R E
    have hR'_nn : 0 ≤ R' := le_trans hR_nn (le_max_left R E)
    have hlift_R' : ∀ x : Fin n → N, (∀ m, |x m| ≤ R) →
        ∀ m : Fin (n + n), |expLiftRing (mExp (M := N)) n x m| ≤ R' := by
      intro x hx m
      refine Fin.addCases (fun j => ?_) (fun j => ?_) m
      · simp only [expLiftRing, Fin.coe_castAdd, dif_pos j.2, Fin.eta]
        exact (hx j).trans (le_max_left R E)
      · simp only [expLiftRing, Fin.coe_natAdd, dif_neg (show ¬ n + j.1 < n by omega),
          Nat.add_sub_cancel_left, Fin.eta]
        rw [abs_of_pos (mw_exp_pos hN (x j))]
        exact (mExp_mono hN (abs_le.mp (hx j)).2).trans (le_max_right R E)
    -- Bound entries of `adjugate (JN x)` uniformly by `Badj` (each entry is a polynomial in `x, e^x`!)
    have hBadj_ex : ∃ Badj : N, 0 ≤ Badj ∧ ∀ x : Fin n → N, (∀ m, |x m| ≤ R) →
        ∀ i j : Fin k, |(JN x).adjugate i j| ≤ Badj := by
      have h1 : ∀ i j : Fin k, ∃ Bij : N, 0 ≤ Bij ∧ ∀ x : Fin n → N, (∀ m, |x m| ≤ R) →
          |(JN x).adjugate i j| ≤ Bij := fun i j => by
        obtain ⟨Bij, _, _, hBij_nn, _, _, hval, _, _⟩ :=
          mvPoly_bounds (MvPolynomial.map emb (Jpoly.adjugate i j)) R' hR'_nn
        refine ⟨Bij, hBij_nn, fun x hx => ?_⟩
        have heq : aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map emb (Jpoly.adjugate i j)) =
            (JN x).adjugate i j := by
          change ev x (Jpoly.adjugate i j) = (JN x).adjugate i j
          have hmap := RingHom.map_adjugate (ev x) Jpoly
          exact congr_fun (congr_fun hmap i) j
        rw [← heq]
        exact hval _ (hlift_R' x hx)
      choose Bij hBij_nn hBij using h1
      refine ⟨∑ i : Fin k, ∑ j : Fin k, Bij i j,
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hBij_nn _ _,
        fun x hx i j => (hBij i j x hx).trans ?_⟩
      calc Bij i j ≤ ∑ j' : Fin k, Bij i j' :=
            Finset.single_le_sum (fun j' _ => hBij_nn i j') (Finset.mem_univ j)
        _ ≤ ∑ i' : Fin k, ∑ j' : Fin k, Bij i' j' :=
            Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hBij_nn i' j')
              (Finset.mem_univ i)
    obtain ⟨Badj, hBadj_nn, hBadj⟩ := hBadj_ex
    -- Bound `∑ j, |ev x (expPDerivRing n (dep j) F)| ≤ Bgrad`
    have hBgrad_ex : ∃ Bgrad : N, 0 ≤ Bgrad ∧ ∀ x : Fin n → N, (∀ m, |x m| ≤ R) →
        ∀ j : Fin k, |ev x (expPDerivRing n (dep j) F)| ≤ Bgrad := by
      have h1 : ∀ j : Fin k, ∃ Bj : N, 0 ≤ Bj ∧ ∀ x : Fin n → N, (∀ m, |x m| ≤ R) →
          |ev x (expPDerivRing n (dep j) F)| ≤ Bj := fun j => by
        obtain ⟨Bj, _, _, hBj_nn, _, _, hval, _, _⟩ :=
          mvPoly_bounds (MvPolynomial.map emb (expPDerivRing n (dep j) F)) R' hR'_nn
        exact ⟨Bj, hBj_nn, fun x hx => hval _ (hlift_R' x hx)⟩
      choose Bj hBj_nn hBj using h1
      exact ⟨∑ j : Fin k, Bj j, Finset.sum_nonneg fun j _ => hBj_nn j, fun x hx j =>
        (hBj j x hx).trans (Finset.single_le_sum (fun j' _ => hBj_nn j') (Finset.mem_univ j))⟩
    obtain ⟨Bgrad, hBgrad_nn, hBgrad⟩ := hBgrad_ex
    let M_inv_unif : N := (k : N) * Badj / (d₀ / 2)
    have hMinv_u_nn : 0 ≤ M_inv_unif := by positivity
    refine ⟨L1 * (Lγ + 1), C1 * (Lγ + 1) ^ 2 + Bgrad * M_inv_unif * Cγ,
      by positivity, by positivity, fun t₁ t₂ ht₁ ht₂ hdt => ?_⟩
    have ht₁₀ : |t₁ - a₁ l| ≤ δ₀ := le_trans ht₁ hδ_le_δ₀
    have ht₂₀ : |t₂ - a₁ l| ≤ δ₀ := le_trans ht₂ hδ_le_δ₀
    obtain ⟨h1l, h1o, _, _, _, _⟩ := hγ_prop t₁ ht₁₀
    obtain ⟨h2l, h2o, _, _, _, _⟩ := hγ_prop t₂ ht₂₀
    obtain ⟨hlipγ, hdiffγ⟩ := hγ_diff t₁ t₂ ht₁₀ ht₂₀
    have hγ₁_eq : γ t₁ = updateCoords a₁ dep l (fun j => γ t₁ (dep j)) t₁ := by
      ext m; by_cases hml : m = l
      · subst hml; rw [updateCoords_l, h1l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
        · rw [updateCoords_other _ _ _ _ _ hml hdep, h1o m hml hdep]
    have hγ₂_eq : γ t₂ = updateCoords a₁ dep l (fun j => γ t₂ (dep j)) t₂ := by
      ext m; by_cases hml : m = l
      · subst hml; rw [updateCoords_l, h2l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
        · rw [updateCoords_other _ _ _ _ _ hml hdep, h2o m hml hdep]
    have hdist_γ : ∑ m : Fin n, |γ t₂ m - γ t₁ m| ≤ (Lγ + 1) * |t₂ - t₁| := by
      have hsub : ∀ m, |γ t₂ m - γ t₁ m| = |updateCoords a₁ dep l (fun j => γ t₂ (dep j)) t₂ m -
          updateCoords a₁ dep l (fun j => γ t₁ (dep j)) t₁ m| := fun m => by rw [← hγ₁_eq, ← hγ₂_eq]
      simp_rw [hsub]
      rw [sum_abs_updateCoords_sub a₁ dep l hl]
      linarith
    have hhalf := hγ_half t₁ t₂ ht₁₀ ht₂₀ hdt
    refine ⟨?_, ?_⟩
    · calc |ev (γ t₂) F - ev (γ t₁) F|
          ≤ L1 * ∑ m : Fin n, |γ t₂ m - γ t₁ m| :=
            hLip1 (γ t₁) (γ t₂) (hγ_in_R t₁ ht₁₀) (hγ_in_R t₂ ht₂₀) hhalf
        _ ≤ L1 * ((Lγ + 1) * |t₂ - t₁|) := mul_le_mul_of_nonneg_left hdist_γ hL1_nn
        _ = L1 * (Lγ + 1) * |t₂ - t₁| := by ring
    · -- Taylor of `F` at `γ t₁`:
      have hdet1_lb := hdet_lb t₁ ht₁
      have hdet1_ne : (JN (γ t₁)).det ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hdet1_lb; linarith
      set v : Fin k → N := fun j => γ t₂ (dep j) - γ t₁ (dep j)
      set w : Fin k → N := fun j => -((JN (γ t₁))⁻¹ *ᵥ bN (γ t₁)) j * (t₂ - t₁)
      -- By Schur complement: `ev (γ t₁) (minorPoly F) / det (JN (γ t₁))`
      --   `= ev (γ t₁) (∂F/∂x_l) - ∑ j, ev (γ t₁) (∂F/∂x_{dep j}) * ((JN (γ t₁))⁻¹ *ᵥ bN (γ t₁)) j`
      have hschur : (ev (γ t₁) (minorPoly F) / (JN (γ t₁)).det) * (t₂ - t₁) =
          (∑ j : Fin k, ev (γ t₁) (expPDerivRing n (dep j) F) * w j) +
          ev (γ t₁) (expPDerivRing n l F) * (t₂ - t₁) := by
        rw [hev_minor, det_borderMat (JN (γ t₁)) hdet1_ne, mul_div_cancel_left₀ _ hdet1_ne]
        have hterm : ∀ j : Fin k,
            ev (γ t₁) (expPDerivRing n (dep j) F) * w j =
            -(ev (γ t₁) (expPDerivRing n (dep j) F) * ((JN (γ t₁))⁻¹ *ᵥ bN (γ t₁)) j) * (t₂ - t₁) :=
          fun j => by dsimp [w]; ring
        simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
        ring
      -- First-order linear expansion of `F(γ t₂) - F(γ t₁)`
      have hlinF : ∑ m : Fin n, aeval (expLiftRing (mExp (M := N)) n (γ t₁))
            (expPDerivRing n m (MvPolynomial.map emb F)) * (γ t₂ m - γ t₁ m) =
          (∑ j : Fin k, ev (γ t₁) (expPDerivRing n (dep j) F) * v j) +
          ev (γ t₁) (expPDerivRing n l F) * (t₂ - t₁) := by
        have hsub : ∀ m, γ t₂ m - γ t₁ m =
            updateCoords a₁ dep l (fun j => γ t₂ (dep j)) t₂ m -
            updateCoords a₁ dep l (fun j => γ t₁ (dep j)) t₁ m := fun m => by rw [← hγ₁_eq, ← hγ₂_eq]
        simp_rw [hsub]
        rw [sum_linear_updateCoords_sub a₁ dep l hl]
        simp only [hev_eq, map_expPDerivRing]; rfl
      -- Bound `∑ j, |v j - w j| ≤ M_inv_unif * Cγ * (t₂ - t₁)^2`
      set res : Fin k → N := fun i => (JN (γ t₁) *ᵥ v) i + bN (γ t₁) i * (t₂ - t₁)
      have hvw_eq : v - w = (JN (γ t₁))⁻¹ *ᵥ res := by
        have hinv : (JN (γ t₁))⁻¹ * JN (γ t₁) = 1 :=
          Matrix.nonsing_inv_mul (JN (γ t₁)) (isUnit_iff_ne_zero.mpr hdet1_ne)
        ext j
        have hres_eq : res = JN (γ t₁) *ᵥ v + (t₂ - t₁) • bN (γ t₁) := by
          ext i; simp [res, mul_comm]
        rw [hres_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
          Matrix.mulVec_smul]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
        ring
      have hres_norm : ∑ i : Fin k, |res i| ≤ Cγ * (t₂ - t₁) ^ 2 := by
        have h1 := hdiffγ
        have h2 : ∀ i : Fin k, res i =
            ((Matrix.of fun i' j' => aeval (expLiftRing (mExp (M := N)) n (γ t₁))
              (expPDerivRing n (dep j') (QN i'))) *ᵥ v) i +
            aeval (expLiftRing (mExp (M := N)) n (γ t₁)) (expPDerivRing n l (QN i)) * (t₂ - t₁) := by
          intro i; simp [res, hJN_eq, bN, QN, hev_eq, map_expPDerivRing]
        simp_rw [h2]
        exact h1
      have hvw_norm : ∑ j : Fin k, |v j - w j| ≤ M_inv_unif * (Cγ * (t₂ - t₁) ^ 2) := by
        have hinv_entry : ∀ j i : Fin k, |(JN (γ t₁))⁻¹ j i| ≤ Badj / (d₀ / 2) := fun j i => by
          rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', abs_mul, abs_inv]
          have h1 : |(JN (γ t₁)).adjugate j i| ≤ Badj := hBadj (γ t₁) (hγ_in_R t₁ ht₁₀) j i
          have h2 : |(JN (γ t₁)).det|⁻¹ ≤ (d₀ / 2)⁻¹ :=
            inv_anti₀ (by linarith) hdet1_lb
          rw [div_eq_mul_inv, mul_comm Badj _]
          exact mul_le_mul h2 h1 (abs_nonneg _) (inv_nonneg.mpr (by linarith))
        calc ∑ j : Fin k, |v j - w j|
            = ∑ j : Fin k, |((JN (γ t₁))⁻¹ *ᵥ res) j| := by
                refine Finset.sum_congr rfl fun j _ => by rw [← Pi.sub_apply, hvw_eq]
          _ ≤ ∑ j : Fin k, ∑ i : Fin k, |(JN (γ t₁))⁻¹ j i| * |res i| := by
                refine Finset.sum_le_sum fun j _ => ?_
                calc |∑ i : Fin k, (JN (γ t₁))⁻¹ j i * res i|
                    ≤ ∑ i : Fin k, |(JN (γ t₁))⁻¹ j i * res i| := Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ i : Fin k, |(JN (γ t₁))⁻¹ j i| * |res i| :=
                      Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ j : Fin k, ∑ i : Fin k, (Badj / (d₀ / 2)) * |res i| :=
                Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_right (hinv_entry j i) (abs_nonneg _)
          _ = M_inv_unif * ∑ i : Fin k, |res i| := by
                simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, M_inv_unif]; ring
          _ ≤ M_inv_unif * (Cγ * (t₂ - t₁) ^ 2) :=
                mul_le_mul_of_nonneg_left hres_norm hMinv_u_nn
      -- Combine Taylor remainder of `F` + `∑ ∂F/∂x_{dep j} * (v j - w j)`!
      have htayF := hTay1 (γ t₁) (γ t₂) (hγ_in_R t₁ ht₁₀) (hγ_in_R t₂ ht₂₀) hhalf
      rw [hlinF] at htayF
      have hterm1 : |ev (γ t₂) F - ev (γ t₁) F -
            ((∑ j : Fin k, ev (γ t₁) (expPDerivRing n (dep j) F) * v j) +
              ev (γ t₁) (expPDerivRing n l F) * (t₂ - t₁))| ≤
          C1 * (Lγ + 1) ^ 2 * (t₂ - t₁) ^ 2 := by
        calc _ ≤ C1 * (∑ m : Fin n, |γ t₂ m - γ t₁ m|) ^ 2 := htayF
          _ ≤ C1 * ((Lγ + 1) * |t₂ - t₁|) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hdist_γ 2) hC1_nn
          _ = C1 * (Lγ + 1) ^ 2 * (t₂ - t₁) ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hterm2 : |∑ j : Fin k, ev (γ t₁) (expPDerivRing n (dep j) F) * (v j - w j)| ≤
          Bgrad * M_inv_unif * Cγ * (t₂ - t₁) ^ 2 := by
        calc _ ≤ ∑ j : Fin k, |ev (γ t₁) (expPDerivRing n (dep j) F) * (v j - w j)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin k, Bgrad * |v j - w j| := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hBgrad (γ t₁) (hγ_in_R t₁ ht₁₀) j) (abs_nonneg _)
          _ = Bgrad * ∑ j : Fin k, |v j - w j| := (Finset.mul_sum _ _ _).symm
          _ ≤ Bgrad * (M_inv_unif * (Cγ * (t₂ - t₁) ^ 2)) :=
                mul_le_mul_of_nonneg_left hvw_norm hBgrad_nn
          _ = Bgrad * M_inv_unif * Cγ * (t₂ - t₁) ^ 2 := by ring
      have hsplit : ev (γ t₂) F - ev (γ t₁) F - (ev (γ t₁) (minorPoly F) / (JN (γ t₁)).det) * (t₂ - t₁) =
          (ev (γ t₂) F - ev (γ t₁) F -
            ((∑ j : Fin k, ev (γ t₁) (expPDerivRing n (dep j) F) * v j) +
              ev (γ t₁) (expPDerivRing n l F) * (t₂ - t₁))) +
          ∑ j : Fin k, ev (γ t₁) (expPDerivRing n (dep j) F) * (v j - w j) := by
        rw [hschur]
        have hsub : ∀ j : Fin k,
            ev (γ t₁) (expPDerivRing n (dep j) F) * (v j - w j) =
            ev (γ t₁) (expPDerivRing n (dep j) F) * v j -
            ev (γ t₁) (expPDerivRing n (dep j) F) * w j := fun j => by ring
        simp_rw [hsub, Finset.sum_sub_distrib]; ring
      rw [hsplit]
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ C1 * (Lγ + 1) ^ 2 * (t₂ - t₁) ^ 2 + Bgrad * M_inv_unif * Cγ * (t₂ - t₁) ^ 2 :=
            add_le_add hterm1 hterm2
        _ = (C1 * (Lγ + 1) ^ 2 + Bgrad * M_inv_unif * Cγ) * (t₂ - t₁) ^ 2 := by ring
  -- Step 10: Prove `G_j(γ t) = 0` for all `t ∈ [a₁ l - δ, a₁ l + δ]` via Gronwall (right & left)!
  -- Uniform bounds on `|ev (γ t) (H j m)|`, `|ev (γ t) (G j)|`, and `hcurve_deriv (G j)`
  have hG_deriv : ∀ j : Fin s, ∃ (LG CG : N), 0 ≤ LG ∧ 0 ≤ CG ∧
      ∀ t₁ t₂, |t₁ - a₁ l| ≤ δ → |t₂ - a₁ l| ≤ δ → |t₂ - t₁| ≤ (2 * (Lγ + 1))⁻¹ →
        |ev (γ t₂) (G j) - ev (γ t₁) (G j)| ≤ LG * |t₂ - t₁| ∧
        |ev (γ t₂) (G j) - ev (γ t₁) (G j) - (ev (γ t₁) (minorPoly (G j)) / (JN (γ t₁)).det) * (t₂ - t₁)| ≤
          CG * (t₂ - t₁) ^ 2 := fun j => hcurve_deriv (G j)
  choose LGj CGj hLGj_nn hCGj_nn hGj_d using hG_deriv
  -- Uniform bound `BH` on `|ev (γ t) (H j m)|` and `BG` on `|ev (γ t) (G j)|`
  let E := mExp R
  let R' := max R E
  have hR'_nn : 0 ≤ R' := le_trans hR_nn (le_max_left R E)
  have hlift_R' : ∀ x : Fin n → N, (∀ m, |x m| ≤ R) →
      ∀ m : Fin (n + n), |expLiftRing (mExp (M := N)) n x m| ≤ R' := by
    intro x hx m
    refine Fin.addCases (fun j => ?_) (fun j => ?_) m
    · simp only [expLiftRing, Fin.coe_castAdd, dif_pos j.2, Fin.eta]
      exact (hx j).trans (le_max_left R E)
    · simp only [expLiftRing, Fin.coe_natAdd, dif_neg (show ¬ n + j.1 < n by omega),
        Nat.add_sub_cancel_left, Fin.eta]
      rw [abs_of_pos (mw_exp_pos hN (x j))]
      exact (mExp_mono hN (abs_le.mp (hx j)).2).trans (le_max_right R E)
  have hBH_ex : ∃ BH : N, 0 ≤ BH ∧ ∀ (j m : Fin s) (t : N), |t - a₁ l| ≤ δ →
      |ev (γ t) (H j m)| ≤ BH := by
    have h1 : ∀ j m : Fin s, ∃ Bjm : N, 0 ≤ Bjm ∧ ∀ x : Fin n → N, (∀ idx, |x idx| ≤ R) →
        |ev x (H j m)| ≤ Bjm := fun j m => by
      obtain ⟨Bjm, _, _, hBjm_nn, _, _, hval, _, _⟩ :=
        mvPoly_bounds (MvPolynomial.map emb (H j m)) R' hR'_nn
      exact ⟨Bjm, hBjm_nn, fun x hx => hval _ (hlift_R' x hx)⟩
    choose Bjm hBjm_nn hBjm using h1
    refine ⟨∑ j : Fin s, ∑ m : Fin s, Bjm j m,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hBjm_nn _ _,
      fun j m t ht => (hBjm j m (γ t) (hγ_in_R t (le_trans ht hδ_le_δ₀))).trans ?_⟩
    calc Bjm j m ≤ ∑ m' : Fin s, Bjm j m' :=
          Finset.single_le_sum (fun m' _ => hBjm_nn j m') (Finset.mem_univ m)
      _ ≤ ∑ j' : Fin s, ∑ m' : Fin s, Bjm j' m' :=
          Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun m' _ => hBjm_nn j' m')
            (Finset.mem_univ j)
  obtain ⟨BH, hBH_nn, hBH⟩ := hBH_ex
  have hBG_ex : ∃ BG : N, 0 ≤ BG ∧ ∀ (j : Fin s) (t : N), |t - a₁ l| ≤ δ →
      |ev (γ t) (G j)| ≤ BG := by
    have h1 : ∀ j : Fin s, ∃ Bj : N, 0 ≤ Bj ∧ ∀ x : Fin n → N, (∀ idx, |x idx| ≤ R) →
        |ev x (G j)| ≤ Bj := fun j => by
      obtain ⟨Bj, _, _, hBj_nn, _, _, hval, _, _⟩ :=
        mvPoly_bounds (MvPolynomial.map emb (G j)) R' hR'_nn
      exact ⟨Bj, hBj_nn, fun x hx => hval _ (hlift_R' x hx)⟩
    choose Bj hBj_nn hBj using h1
    exact ⟨∑ j : Fin s, Bj j, Finset.sum_nonneg fun j _ => hBj_nn j,
      fun j t ht => (hBj j (γ t) (hγ_in_R t (le_trans ht hδ_le_δ₀))).trans
        (Finset.single_le_sum (fun j' _ => hBj_nn j') (Finset.mem_univ j))⟩
  obtain ⟨BG, hBG_nn, hBG⟩ := hBG_ex
  let Cgr : N := (s : N) * (BH / (d₀ / 2)) + 1
  have hCgr_pos : 0 < Cgr := by positivity
  -- Helper: bound on `|2 * ∑ j, g_j * (minorPoly (G j) / det J)| ≤ 2 * Cgr * ∑ j, g_j^2`
  have hgr_quad : ∀ t : N, |t - a₁ l| ≤ δ →
      |2 * ∑ j : Fin s, ev (γ t) (G j) * (ev (γ t) (minorPoly (G j)) / (JN (γ t)).det)| ≤
        2 * Cgr * ∑ j : Fin s, (ev (γ t) (G j)) ^ 2 := by
    intro t ht
    have hdet_t := hdet_lb t ht
    have hdet_ne : (JN (γ t)).det ≠ 0 := fun hz => by rw [hz, abs_zero] at hdet_t; linarith
    have hinv_le : |(JN (γ t)).det|⁻¹ ≤ (d₀ / 2)⁻¹ := inv_anti₀ (by linarith) hdet_t
    have hsum_le : |∑ j : Fin s, ev (γ t) (G j) * (ev (γ t) (minorPoly (G j)) / (JN (γ t)).det)| ≤
        (BH / (d₀ / 2)) * (∑ j : Fin s, |ev (γ t) (G j)|) ^ 2 := by
      have hminor_eq : ∀ j : Fin s, ev (γ t) (minorPoly (G j)) =
          ∑ m : Fin s, ev (γ t) (H j m) * ev (γ t) (G m) := fun j => by
        rw [hH j, map_sum]; refine Finset.sum_congr rfl fun m _ => map_mul _ _ _
      calc |∑ j : Fin s, ev (γ t) (G j) * (ev (γ t) (minorPoly (G j)) / (JN (γ t)).det)|
          ≤ ∑ j : Fin s, |ev (γ t) (G j) * (ev (γ t) (minorPoly (G j)) / (JN (γ t)).det)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin s, |ev (γ t) (G j)| * ((BH / (d₀ / 2)) * ∑ m : Fin s, |ev (γ t) (G m)|) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_div, hminor_eq j, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h1 : |∑ m : Fin s, ev (γ t) (H j m) * ev (γ t) (G m)| ≤
                BH * ∑ m : Fin s, |ev (γ t) (G m)| := by
              calc _ ≤ ∑ m : Fin s, |ev (γ t) (H j m) * ev (γ t) (G m)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ m : Fin s, BH * |ev (γ t) (G m)| := by
                    refine Finset.sum_le_sum fun m _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right (hBH j m t ht) (abs_nonneg _)
                _ = BH * ∑ m : Fin s, |ev (γ t) (G m)| := (Finset.mul_sum _ _ _).symm
            have h2 := mul_le_mul h1 hinv_le (inv_nonneg.mpr (abs_nonneg _))
              (mul_nonneg hBH_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            rw [div_eq_mul_inv]; linarith
        _ = (BH / (d₀ / 2)) * (∑ j : Fin s, |ev (γ t) (G j)|) ^ 2 := by
            simp only [← Finset.sum_mul, sq]; ring
    have hcs := sq_sum_abs_le_card_mul_sum_sq (fun j : Fin s => ev (γ t) (G j))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : N) < 2)]
    have h1 : (BH / (d₀ / 2)) * (∑ j : Fin s, |ev (γ t) (G j)|) ^ 2 ≤
        (s : N) * (BH / (d₀ / 2)) * ∑ j : Fin s, (ev (γ t) (G j)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ BH / (d₀ / 2))
      linarith
    have h2 : (s : N) * (BH / (d₀ / 2)) * ∑ j : Fin s, (ev (γ t) (G j)) ^ 2 ≤
        Cgr * ∑ j : Fin s, (ev (γ t) (G j)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [Cgr]; linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  -- Helper: `g(t) = ∑ j, (ev (γ t) (G j))^2` has `|g(t + h) - g(t) - g'(t) * h| ≤ K_g * h^2`
  let K_g : N := ∑ j : Fin s, (2 * BG * CGj j + LGj j ^ 2)
  have hKg_nn : 0 ≤ K_g := Finset.sum_nonneg fun j _ => by
    have := hCGj_nn j; positivity
  have hg_tay : ∀ t₁ t₂, |t₁ - a₁ l| ≤ δ → |t₂ - a₁ l| ≤ δ → |t₂ - t₁| ≤ (2 * (Lγ + 1))⁻¹ →
      |(∑ j : Fin s, (ev (γ t₂) (G j)) ^ 2) - (∑ j : Fin s, (ev (γ t₁) (G j)) ^ 2) -
        (2 * ∑ j : Fin s, ev (γ t₁) (G j) * (ev (γ t₁) (minorPoly (G j)) / (JN (γ t₁)).det)) * (t₂ - t₁)| ≤
      K_g * (t₂ - t₁) ^ 2 := by
    intro t₁ t₂ ht₁ ht₂ hdt
    have hsplit : (∑ j : Fin s, (ev (γ t₂) (G j)) ^ 2) - (∑ j : Fin s, (ev (γ t₁) (G j)) ^ 2) -
        (2 * ∑ j : Fin s, ev (γ t₁) (G j) * (ev (γ t₁) (minorPoly (G j)) / (JN (γ t₁)).det)) * (t₂ - t₁) =
        ∑ j : Fin s, (2 * ev (γ t₁) (G j) * (ev (γ t₂) (G j) - ev (γ t₁) (G j) -
          (ev (γ t₁) (minorPoly (G j)) / (JN (γ t₁)).det) * (t₂ - t₁)) +
          (ev (γ t₂) (G j) - ev (γ t₁) (G j)) ^ 2) := by
      have hterm : ∀ j : Fin s,
          2 * ev (γ t₁) (G j) * (ev (γ t₂) (G j) - ev (γ t₁) (G j) -
            (ev (γ t₁) (minorPoly (G j)) / (JN (γ t₁)).det) * (t₂ - t₁)) +
            (ev (γ t₂) (G j) - ev (γ t₁) (G j)) ^ 2 =
          (ev (γ t₂) (G j)) ^ 2 - (ev (γ t₁) (G j)) ^ 2 -
            2 * (ev (γ t₁) (G j) * (ev (γ t₁) (minorPoly (G j)) / (JN (γ t₁)).det)) * (t₂ - t₁) :=
        fun j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsplit]
    calc _ ≤ ∑ j : Fin s, |2 * ev (γ t₁) (G j) * (ev (γ t₂) (G j) - ev (γ t₁) (G j) -
              (ev (γ t₁) (minorPoly (G j)) / (JN (γ t₁)).det) * (t₂ - t₁)) +
              (ev (γ t₂) (G j) - ev (γ t₁) (G j)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin s, (2 * BG * CGj j + LGj j ^ 2) * (t₂ - t₁) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          obtain ⟨hlipj, htayj⟩ := hGj_d j t₁ t₂ ht₁ ht₂ hdt
          have h1 : |2 * ev (γ t₁) (G j) * (ev (γ t₂) (G j) - ev (γ t₁) (G j) -
                (ev (γ t₁) (minorPoly (G j)) / (JN (γ t₁)).det) * (t₂ - t₁))| ≤
              2 * BG * CGj j * (t₂ - t₁) ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : N) < 2)]
            have hA : 2 * |ev (γ t₁) (G j)| ≤ 2 * BG := by linarith [hBG j t₁ ht₁]
            have := mul_le_mul hA htayj (abs_nonneg _) (by positivity)
            linarith
          have h2 : |(ev (γ t₂) (G j) - ev (γ t₁) (G j)) ^ 2| ≤ LGj j ^ 2 * (t₂ - t₁) ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _)]
            have hpow := pow_le_pow_left₀ (abs_nonneg _) hlipj 2
            rw [sq_abs, mul_pow, sq_abs] at hpow
            exact hpow
          calc _ ≤ _ + _ := abs_add_le _ _
            _ ≤ 2 * BG * CGj j * (t₂ - t₁) ^ 2 + LGj j ^ 2 * (t₂ - t₁) ^ 2 := add_le_add h1 h2
            _ = (2 * BG * CGj j + LGj j ^ 2) * (t₂ - t₁) ^ 2 := by ring
      _ = K_g * (t₂ - t₁) ^ 2 := (Finset.sum_mul _ _ _).symm
  -- Apply `mw_gronwall_on_curve` on `[a₁ l, a₁ l + δ]`
  have hG_right : ∀ t, a₁ l ≤ t → t ≤ a₁ l + δ → ∀ j : Fin s, ev (γ t) (G j) = 0 := by
    have hgr := mw_gronwall_on_curve hN QN GN a₁ dep l r (a₁ l) (a₁ l + δ) Cgr γ
      (by linarith)
      (fun t ht0 ht1 => by
        have ht : |t - a₁ l| ≤ δ₀ := le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) hδ_le_δ₀
        obtain ⟨h1, h2, h3, h4, _, h6⟩ := hγ_prop t ht
        exact ⟨h1, h2, fun j => le_of_lt (h3 j), h4, h6⟩)
      (by
        dsimp only
        rw [hγ0, Finset.sum_eq_zero (fun j _ => by
          have : ev a₁ (G j) = 0 := ha₁_Zstar j
          change (ev a₁ (G j)) ^ 2 = 0; rw [this, zero_pow (by norm_num)]), zero_mul])
      ?_ ?_
    · exact hgr
    · -- Continuity of `v(t) = g(t) * mExp(-2 Cgr (t - a₁ l))` on `[a₁ l, a₁ l + δ]`
      intro t ht0 ht1 ε hε
      have ht : |t - a₁ l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      let L_g : N := ∑ j : Fin s, (2 * BG * LGj j + LGj j)
      have hLg_nn : 0 ≤ L_g := Finset.sum_nonneg fun j _ => by
        have := hLGj_nn j; positivity
      let Mv : N := (L_g + (s : N) * BG ^ 2 * (4 * Cgr) + 1) * (mExp (2 * Cgr * δ) + 1)
      have hMv_pos : 0 < Mv := by
        have h1 : 0 < mExp (2 * Cgr * δ) := mw_exp_pos hN _
        have h2 : 0 ≤ (s : N) * BG ^ 2 * (4 * Cgr) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (sq_nonneg BG)) (by linarith)
        exact mul_pos (by linarith) (by linarith)
      let δ' : N := min ((2 * (Lγ + 1))⁻¹) (min ((4 * Cgr)⁻¹) (min 1 (ε / Mv)))
      have hδ'_pos : 0 < δ' :=
        lt_min (inv_pos.mpr (by linarith)) (lt_min (inv_pos.mpr (by linarith)) (lt_min one_pos (div_pos hε hMv_pos)))
      refine ⟨δ', hδ'_pos, fun s' hs0 hs1 hst => ?_⟩
      have hs : |s' - a₁ l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hdt1 : |s' - t| ≤ (2 * (Lγ + 1))⁻¹ := le_trans hst (min_le_left _ _)
      have hdt2 : |s' - t| ≤ (4 * Cgr)⁻¹ := le_trans hst (le_trans (min_le_right _ _) (min_le_left _ _))
      have hdt3 : |s' - t| ≤ 1 := le_trans hst (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hdt4 : |s' - t| ≤ ε / Mv := le_trans hst (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      set gs := ∑ j : Fin s, (ev (γ s') (G j)) ^ 2
      set gt := ∑ j : Fin s, (ev (γ t) (G j)) ^ 2
      set es := mExp (-(2 * Cgr * (s' - a₁ l)))
      set et := mExp (-(2 * Cgr * (t - a₁ l)))
      have hgs_diff : |gs - gt| ≤ L_g * |s' - t| := by
        calc |gs - gt| = |∑ j : Fin s, ((ev (γ s') (G j)) ^ 2 - (ev (γ t) (G j)) ^ 2)| := by
              rw [Finset.sum_sub_distrib]
          _ ≤ ∑ j : Fin s, |(ev (γ s') (G j)) ^ 2 - (ev (γ t) (G j)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin s, (2 * BG * LGj j + LGj j) * |s' - t| := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hlipj := (hGj_d j t s' ht hs hdt1).1
              have hfac : (ev (γ s') (G j)) ^ 2 - (ev (γ t) (G j)) ^ 2 =
                  (ev (γ s') (G j) + ev (γ t) (G j)) * (ev (γ s') (G j) - ev (γ t) (G j)) := by ring
              rw [hfac, abs_mul]
              have hsum_B : |ev (γ s') (G j) + ev (γ t) (G j)| ≤ 2 * BG :=
                (abs_add_le _ _).trans (by linarith [hBG j s' hs, hBG j t ht])
              have h1 := mul_le_mul hsum_B hlipj (abs_nonneg _) (by positivity)
              have hnn : 0 ≤ LGj j * |s' - t| := mul_nonneg (hLGj_nn j) (abs_nonneg _)
              linarith
          _ = L_g * |s' - t| := (Finset.sum_mul _ _ _).symm
      have hgt_bdd : |gt| ≤ (s : N) * BG ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc gt ≤ ∑ _j : Fin s, BG ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBG j t ht) 2
          _ = (s : N) * BG ^ 2 := by simp
      have hes_bdd : |es| ≤ mExp (2 * Cgr * δ) := by
        rw [abs_of_pos (mw_exp_pos hN _)]
        refine mExp_mono hN ?_
        have h1 : 0 ≤ 2 * Cgr * (s' - a₁ l) := mul_nonneg (by positivity) (sub_nonneg.mpr hs0)
        have h2 : 0 ≤ 2 * Cgr * δ := by positivity
        linarith
      have het_bdd : |et| ≤ mExp (2 * Cgr * δ) := by
        rw [abs_of_pos (mw_exp_pos hN _)]
        refine mExp_mono hN ?_
        have h1 : 0 ≤ 2 * Cgr * (t - a₁ l) := mul_nonneg (by positivity) (sub_nonneg.mpr ht0)
        have h2 : 0 ≤ 2 * Cgr * δ := by positivity
        linarith
      have he_diff : |es - et| ≤ (4 * Cgr) * mExp (2 * Cgr * δ) * |s' - t| := by
        have hfac : es - et = et * (mExp (-(2 * Cgr * (s' - t))) - 1) := by
          have ha : mExp (-(2 * Cgr * (t - a₁ l)) + -(2 * Cgr * (s' - t))) =
              mExp (-(2 * Cgr * (t - a₁ l))) * mExp (-(2 * Cgr * (s' - t))) :=
            m_exp_add hN _ _
          have heq : -(2 * Cgr * (t - a₁ l)) + -(2 * Cgr * (s' - t)) = -(2 * Cgr * (s' - a₁ l)) := by ring
          rw [heq] at ha; change es = et * mExp (-(2 * Cgr * (s' - t))) at ha; rw [ha]; ring
        rw [hfac, abs_mul]
        have harg : |-(2 * Cgr * (s' - t))| ≤ (2 : N)⁻¹ := by
          have h2C_pos : 0 < 2 * Cgr := by linarith
          rw [abs_neg, abs_mul, abs_of_pos h2C_pos]
          have h1 := mul_le_mul_of_nonneg_left hdt2 (le_of_lt h2C_pos)
          have h2 : (2 * Cgr) * (4 * Cgr)⁻¹ = (2 : N)⁻¹ := by
            have : (4 * Cgr : N) = 2 * (2 * Cgr) := by ring
            rw [this, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2C_pos), one_mul]
          linarith
        have h1 := abs_mExp_sub_one_le hN harg
        rw [abs_neg, abs_mul, abs_of_pos (show 0 < 2 * Cgr by linarith)] at h1
        have h2 := mul_le_mul het_bdd h1 (abs_nonneg _) (le_of_lt (mw_exp_pos hN _))
        linarith
      have hident : gs * es - gt * et = (gs - gt) * es + gt * (es - et) := by ring
      change |gs * es - gt * et| ≤ ε
      rw [hident]
      calc |(gs - gt) * es + gt * (es - et)|
          ≤ |(gs - gt) * es| + |gt * (es - et)| := abs_add_le _ _
        _ = |gs - gt| * |es| + |gt| * |es - et| := by rw [abs_mul, abs_mul]
        _ ≤ (L_g * |s' - t|) * mExp (2 * Cgr * δ) +
            ((s : N) * BG ^ 2) * ((4 * Cgr) * mExp (2 * Cgr * δ) * |s' - t|) :=
            add_le_add
              (mul_le_mul hgs_diff hes_bdd (abs_nonneg _) (mul_nonneg hLg_nn (abs_nonneg _)))
              (mul_le_mul hgt_bdd he_diff (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg s) (sq_nonneg BG)))
        _ = (L_g + (s : N) * BG ^ 2 * (4 * Cgr)) * mExp (2 * Cgr * δ) * |s' - t| := by ring
        _ ≤ Mv * |s' - t| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hA : L_g + (s : N) * BG ^ 2 * (4 * Cgr) ≤ L_g + (s : N) * BG ^ 2 * (4 * Cgr) + 1 := by linarith
            have hB : mExp (2 * Cgr * δ) ≤ mExp (2 * Cgr * δ) + 1 := by linarith
            have hAnn : 0 ≤ L_g + (s : N) * BG ^ 2 * (4 * Cgr) + 1 := by
              have : 0 ≤ (s : N) * BG ^ 2 * (4 * Cgr) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (sq_nonneg BG)) (by linarith)
              linarith
            exact mul_le_mul hA hB (le_of_lt (mw_exp_pos hN _)) hAnn
        _ ≤ ε := by
            have := mul_le_mul_of_nonneg_left hdt4 (le_of_lt hMv_pos)
            rwa [mul_div_cancel₀ _ (ne_of_gt hMv_pos)] at this
    · -- Right derivative `≤ 0` on `[a₁ l, a₁ l + δ)`
      intro t ht0 ht1 η hη
      have ht : |t - a₁ l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      -- Bound second-order error `K_v * h^2 ≤ η * h`
      set gt := ∑ j : Fin s, (ev (γ t) (G j)) ^ 2
      set et := mExp (-(2 * Cgr * (t - a₁ l)))
      have het_pos : 0 < et := mw_exp_pos hN _
      let M_q : N := (K_g + 2 * Cgr * gt * (4 * Cgr) + 8 * Cgr ^ 2 * gt + 1) * et + 1
      have hMq_pos : 0 < M_q := by
        have hgt_nn : 0 ≤ gt := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 : 0 ≤ 2 * Cgr * gt * (4 * Cgr) :=
          mul_nonneg (mul_nonneg (by linarith) hgt_nn) (by linarith)
        have h2 : 0 ≤ 8 * Cgr ^ 2 * gt := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Cgr)) hgt_nn
        have h3 : 0 < (K_g + 2 * Cgr * gt * (4 * Cgr) + 8 * Cgr ^ 2 * gt + 1) * et :=
          mul_pos (by linarith) het_pos
        dsimp only [M_q]; linarith
      let h₀ : N := min (a₁ l + δ - t) (min ((2 * (Lγ + 1))⁻¹) (min ((4 * Cgr)⁻¹) (η / M_q)))
      have hh₀_pos : 0 < h₀ :=
        lt_min (sub_pos.mpr ht1)
          (lt_min (inv_pos.mpr (by linarith : 0 < 2 * (Lγ + 1)))
            (lt_min (inv_pos.mpr (by linarith : 0 < 4 * Cgr)) (div_pos hη hMq_pos)))
      have hh₀_le_d : h₀ ≤ a₁ l + δ - t := min_le_left _ _
      refine ⟨h₀, hh₀_pos, by linarith, fun h hh_pos hh_le => ?_⟩
      have htph : |t + h - a₁ l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hh_1 : |t + h - t| ≤ (2 * (Lγ + 1))⁻¹ := by
        rw [add_sub_cancel_left, abs_of_pos hh_pos]
        exact le_trans hh_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hh_2 : h ≤ (4 * Cgr)⁻¹ :=
        le_trans hh_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hh_3 : h ≤ η / M_q :=
        le_trans hh_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      set gth := ∑ j : Fin s, (ev (γ (t + h)) (G j)) ^ 2
      set gp := 2 * ∑ j : Fin s, ev (γ t) (G j) * (ev (γ t) (minorPoly (G j)) / (JN (γ t)).det)
      have hgtay := hg_tay t (t + h) ht htph hh_1
      rw [add_sub_cancel_left] at hgtay
      have hgp_le : gp ≤ 2 * Cgr * gt := (le_abs_self gp).trans (hgr_quad t ht)
      have h1_g : gth ≤ gt + gp * h + K_g * h ^ 2 := by
        linarith [(abs_le.mp hgtay).2]
      have h2_g : gth ≤ gt * (1 + 2 * Cgr * h) + K_g * h ^ 2 := by
        have := mul_le_mul_of_nonneg_right hgp_le (le_of_lt hh_pos)
        linarith
      -- Bound `mExp(-2 Cgr h) ≤ 1 - 2 Cgr h + 8 Cgr^2 h^2` via `abs_mExp_sub_linear_le`!
      have harg : |-(2 * Cgr * h)| ≤ (2 : N)⁻¹ := by
        have h2C_pos : 0 < 2 * Cgr := by linarith
        rw [abs_neg, abs_of_pos (mul_pos h2C_pos hh_pos)]
        have h1 := mul_le_mul_of_nonneg_left hh_2 (le_of_lt h2C_pos)
        have h2 : (2 * Cgr) * (4 * Cgr)⁻¹ = (2 : N)⁻¹ := by
          have : (4 * Cgr : N) = 2 * (2 * Cgr) := by ring
          rw [this, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2C_pos), one_mul]
        linarith
      have hexp0 : mExp (0 : N) = 1 := m_exp_zero hN
      have hexp_rem := abs_mExp_sub_linear_le hN 0 harg
      rw [zero_add, hexp0, one_mul, mul_one] at hexp_rem
      have hexp_le : mExp (-(2 * Cgr * h)) ≤ 1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2 := by
        have h1 := (abs_le.mp hexp_rem).2
        have h2 : 2 * (-(2 * Cgr * h) * -(2 * Cgr * h)) = 8 * Cgr ^ 2 * h ^ 2 := by ring
        linarith
      have hexp_le1 : mExp (-(2 * Cgr * h)) ≤ 1 := by
        have hneg : -(2 * Cgr * h) ≤ 0 := by
          have := mul_pos (show 0 < 2 * Cgr by linarith) hh_pos; linarith
        have := mExp_mono hN hneg
        rwa [hexp0] at this
      have hprod_eq : mExp (-(2 * Cgr * (t + h - a₁ l))) = et * mExp (-(2 * Cgr * h)) := by
        have ha : mExp (-(2 * Cgr * (t - a₁ l)) + -(2 * Cgr * h)) =
            mExp (-(2 * Cgr * (t - a₁ l))) * mExp (-(2 * Cgr * h)) := m_exp_add hN _ _
        have heq : -(2 * Cgr * (t - a₁ l)) + -(2 * Cgr * h) = -(2 * Cgr * (t + h - a₁ l)) := by ring
        rw [heq] at ha; exact ha
      change gth * mExp (-(2 * Cgr * (t + h - a₁ l))) - gt * et ≤ η * h
      rw [hprod_eq]
      have hgt_nn : 0 ≤ gt := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmul1 : gth * mExp (-(2 * Cgr * h)) ≤
          gt * (1 + 2 * Cgr * h) * (1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2) + K_g * h ^ 2 := by
        have hA : gth * mExp (-(2 * Cgr * h)) ≤
            (gt * (1 + 2 * Cgr * h) + K_g * h ^ 2) * mExp (-(2 * Cgr * h)) :=
          mul_le_mul_of_nonneg_right h2_g (le_of_lt (mw_exp_pos hN _))
        have hB : gt * (1 + 2 * Cgr * h) * mExp (-(2 * Cgr * h)) ≤
            gt * (1 + 2 * Cgr * h) * (1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg hgt_nn (by have := mul_pos (show 0 < 2 * Cgr by linarith) hh_pos; linarith))
        have hC : K_g * h ^ 2 * mExp (-(2 * Cgr * h)) ≤ K_g * h ^ 2 := by
          have := mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg hKg_nn (sq_nonneg h))
          linarith
        linarith
      have h2Ch_le : 2 * Cgr * h ≤ 1 := by
        have h2C_pos : 0 < 2 * Cgr := by linarith
        have h1 := mul_le_mul_of_nonneg_left hh_2 (le_of_lt h2C_pos)
        have h2 : (2 * Cgr) * (4 * Cgr)⁻¹ = (2 : N)⁻¹ := by
          have : (4 * Cgr : N) = 2 * (2 * Cgr) := by ring
          rw [this, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2C_pos), one_mul]
        have h3 : (2 : N)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; norm_num
        linarith
      have halg : (1 + 2 * Cgr * h) * (1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2) ≤
          1 + 8 * Cgr ^ 2 * h ^ 2 + 8 * Cgr ^ 2 * h ^ 2 := by
        have hident : (1 + 2 * Cgr * h) * (1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2) =
            1 + 4 * Cgr ^ 2 * h ^ 2 + (2 * Cgr * h) * (8 * Cgr ^ 2 * h ^ 2) := by ring
        rw [hident]
        have h1 : (2 * Cgr * h) * (8 * Cgr ^ 2 * h ^ 2) ≤ 1 * (8 * Cgr ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_right h2Ch_le
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Cgr)) (sq_nonneg h))
        have h2 : 4 * Cgr ^ 2 * h ^ 2 ≤ 8 * Cgr ^ 2 * h ^ 2 := by
          have : 0 ≤ Cgr ^ 2 * h ^ 2 := mul_nonneg (sq_nonneg Cgr) (sq_nonneg h)
          linarith
        linarith
      have hmul2 : gth * mExp (-(2 * Cgr * h)) - gt ≤ (K_g + 16 * Cgr ^ 2 * gt) * h ^ 2 := by
        have := mul_le_mul_of_nonneg_left halg hgt_nn
        linarith
      have hK_le : (K_g + 16 * Cgr ^ 2 * gt) * et ≤ M_q := by
        dsimp only [M_q]
        have : 16 * Cgr ^ 2 * gt = 2 * Cgr * gt * (4 * Cgr) + 8 * Cgr ^ 2 * gt := by ring
        have h1 : K_g + 16 * Cgr ^ 2 * gt ≤ K_g + 2 * Cgr * gt * (4 * Cgr) + 8 * Cgr ^ 2 * gt + 1 := by linarith
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt het_pos)
        linarith
      have hfin : gth * (et * mExp (-(2 * Cgr * h))) - gt * et ≤ M_q * h ^ 2 := by
        have h1 : gth * (et * mExp (-(2 * Cgr * h))) - gt * et =
            (gth * mExp (-(2 * Cgr * h)) - gt) * et := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right hmul2 (le_of_lt het_pos)
        have h3 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg h)
        linarith
      have hMq_h : M_q * h ^ 2 ≤ η * h := by
        have h1 : M_q * h ≤ η := by
          have := mul_le_mul_of_nonneg_left hh_3 (le_of_lt hMq_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hMq_pos)] at this
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
        linarith
      linarith
  -- Apply `mw_gronwall_on_curve_left` on `[a₁ l - δ, a₁ l]`!
  have hG_left : ∀ t, a₁ l - δ ≤ t → t ≤ a₁ l → ∀ j : Fin s, ev (γ t) (G j) = 0 := by
    have hgr := mw_gronwall_on_curve_left hN QN GN a₁ dep l r (a₁ l - δ) (a₁ l) Cgr γ
      (by linarith)
      (fun t ht1 ht0 => by
        have ht : |t - a₁ l| ≤ δ₀ := le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) hδ_le_δ₀
        obtain ⟨h1, h2, h3, h4, _, h6⟩ := hγ_prop t ht
        exact ⟨h1, h2, fun j => le_of_lt (h3 j), h4, h6⟩)
      (by
        dsimp only
        rw [hγ0, Finset.sum_eq_zero (fun j _ => by
          have : ev a₁ (G j) = 0 := ha₁_Zstar j
          change (ev a₁ (G j)) ^ 2 = 0; rw [this, zero_pow (by norm_num)]), zero_mul])
      ?_ ?_
    · exact hgr
    · -- Continuity of `v(t) = g(t) * mExp(-2 Cgr (a₁ l - t))` on `[a₁ l - δ, a₁ l]`
      intro t ht1 ht0 ε hε
      have ht : |t - a₁ l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      let L_g : N := ∑ j : Fin s, (2 * BG * LGj j + LGj j)
      have hLg_nn : 0 ≤ L_g := Finset.sum_nonneg fun j _ => by
        have := hLGj_nn j; positivity
      let Mv : N := (L_g + (s : N) * BG ^ 2 * (4 * Cgr) + 1) * (mExp (2 * Cgr * δ) + 1)
      have hMv_pos : 0 < Mv := by
        have h1 : 0 < mExp (2 * Cgr * δ) := mw_exp_pos hN _
        have h2 : 0 ≤ (s : N) * BG ^ 2 * (4 * Cgr) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (sq_nonneg BG)) (by linarith)
        exact mul_pos (by linarith) (by linarith)
      let δ' : N := min ((2 * (Lγ + 1))⁻¹) (min ((4 * Cgr)⁻¹) (min 1 (ε / Mv)))
      have hδ'_pos : 0 < δ' :=
        lt_min (inv_pos.mpr (by linarith)) (lt_min (inv_pos.mpr (by linarith)) (lt_min one_pos (div_pos hε hMv_pos)))
      refine ⟨δ', hδ'_pos, fun s' hs1 hs0 hst => ?_⟩
      have hs : |s' - a₁ l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hdt1 : |s' - t| ≤ (2 * (Lγ + 1))⁻¹ := le_trans hst (min_le_left _ _)
      have hdt2 : |s' - t| ≤ (4 * Cgr)⁻¹ := le_trans hst (le_trans (min_le_right _ _) (min_le_left _ _))
      have hdt4 : |s' - t| ≤ ε / Mv := le_trans hst (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      set gs := ∑ j : Fin s, (ev (γ s') (G j)) ^ 2
      set gt := ∑ j : Fin s, (ev (γ t) (G j)) ^ 2
      set es := mExp (-(2 * Cgr * (a₁ l - s')))
      set et := mExp (-(2 * Cgr * (a₁ l - t)))
      have hgs_diff : |gs - gt| ≤ L_g * |s' - t| := by
        calc |gs - gt| = |∑ j : Fin s, ((ev (γ s') (G j)) ^ 2 - (ev (γ t) (G j)) ^ 2)| := by
              rw [Finset.sum_sub_distrib]
          _ ≤ ∑ j : Fin s, |(ev (γ s') (G j)) ^ 2 - (ev (γ t) (G j)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin s, (2 * BG * LGj j + LGj j) * |s' - t| := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hlipj := (hGj_d j t s' ht hs hdt1).1
              have hfac : (ev (γ s') (G j)) ^ 2 - (ev (γ t) (G j)) ^ 2 =
                  (ev (γ s') (G j) + ev (γ t) (G j)) * (ev (γ s') (G j) - ev (γ t) (G j)) := by ring
              rw [hfac, abs_mul]
              have hsum_B : |ev (γ s') (G j) + ev (γ t) (G j)| ≤ 2 * BG :=
                (abs_add_le _ _).trans (by linarith [hBG j s' hs, hBG j t ht])
              have h1 := mul_le_mul hsum_B hlipj (abs_nonneg _) (by positivity)
              have hnn : 0 ≤ LGj j * |s' - t| := mul_nonneg (hLGj_nn j) (abs_nonneg _)
              linarith
          _ = L_g * |s' - t| := (Finset.sum_mul _ _ _).symm
      have hgt_bdd : |gt| ≤ (s : N) * BG ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc gt ≤ ∑ _j : Fin s, BG ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBG j t ht) 2
          _ = (s : N) * BG ^ 2 := by simp
      have hes_bdd : |es| ≤ mExp (2 * Cgr * δ) := by
        rw [abs_of_pos (mw_exp_pos hN _)]
        refine mExp_mono hN ?_
        have h1 : 0 ≤ 2 * Cgr * (a₁ l - s') := mul_nonneg (by linarith) (sub_nonneg.mpr hs0)
        have h2 : 0 ≤ 2 * Cgr * δ := mul_nonneg (by linarith) (le_of_lt hδ_pos)
        linarith
      have het_bdd : |et| ≤ mExp (2 * Cgr * δ) := by
        rw [abs_of_pos (mw_exp_pos hN _)]
        refine mExp_mono hN ?_
        have h1 : 0 ≤ 2 * Cgr * (a₁ l - t) := mul_nonneg (by linarith) (sub_nonneg.mpr ht0)
        have h2 : 0 ≤ 2 * Cgr * δ := mul_nonneg (by linarith) (le_of_lt hδ_pos)
        linarith
      have he_diff : |es - et| ≤ (4 * Cgr) * mExp (2 * Cgr * δ) * |s' - t| := by
        have hfac : es - et = et * (mExp (2 * Cgr * (s' - t)) - 1) := by
          have ha : mExp (-(2 * Cgr * (a₁ l - t)) + 2 * Cgr * (s' - t)) =
              mExp (-(2 * Cgr * (a₁ l - t))) * mExp (2 * Cgr * (s' - t)) := m_exp_add hN _ _
          have heq : -(2 * Cgr * (a₁ l - t)) + 2 * Cgr * (s' - t) = -(2 * Cgr * (a₁ l - s')) := by ring
          rw [heq] at ha; change es = et * mExp (2 * Cgr * (s' - t)) at ha; rw [ha]; ring
        rw [hfac, abs_mul]
        have harg : |2 * Cgr * (s' - t)| ≤ (2 : N)⁻¹ := by
          have h2C_pos : 0 < 2 * Cgr := by linarith
          rw [abs_mul, abs_of_pos h2C_pos]
          have h1 := mul_le_mul_of_nonneg_left hdt2 (le_of_lt h2C_pos)
          have h2 : (2 * Cgr) * (4 * Cgr)⁻¹ = (2 : N)⁻¹ := by
            have : (4 * Cgr : N) = 2 * (2 * Cgr) := by ring
            rw [this, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2C_pos), one_mul]
          linarith
        have h1 := abs_mExp_sub_one_le hN harg
        rw [abs_mul, abs_of_pos (show 0 < 2 * Cgr by linarith)] at h1
        have h2 := mul_le_mul het_bdd h1 (abs_nonneg _) (le_of_lt (mw_exp_pos hN _))
        linarith
      have hident : gs * es - gt * et = (gs - gt) * es + gt * (es - et) := by ring
      change |gs * es - gt * et| ≤ ε
      rw [hident]
      calc |(gs - gt) * es + gt * (es - et)|
          ≤ |(gs - gt) * es| + |gt * (es - et)| := abs_add_le _ _
        _ = |gs - gt| * |es| + |gt| * |es - et| := by rw [abs_mul, abs_mul]
        _ ≤ (L_g * |s' - t|) * mExp (2 * Cgr * δ) +
            ((s : N) * BG ^ 2) * ((4 * Cgr) * mExp (2 * Cgr * δ) * |s' - t|) :=
            add_le_add
              (mul_le_mul hgs_diff hes_bdd (abs_nonneg _) (mul_nonneg hLg_nn (abs_nonneg _)))
              (mul_le_mul hgt_bdd he_diff (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg s) (sq_nonneg BG)))
        _ = (L_g + (s : N) * BG ^ 2 * (4 * Cgr)) * mExp (2 * Cgr * δ) * |s' - t| := by ring
        _ ≤ Mv * |s' - t| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hA : L_g + (s : N) * BG ^ 2 * (4 * Cgr) ≤ L_g + (s : N) * BG ^ 2 * (4 * Cgr) + 1 := by linarith
            have hB : mExp (2 * Cgr * δ) ≤ mExp (2 * Cgr * δ) + 1 := by linarith
            have hAnn : 0 ≤ L_g + (s : N) * BG ^ 2 * (4 * Cgr) + 1 := by
              have : 0 ≤ (s : N) * BG ^ 2 * (4 * Cgr) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (sq_nonneg BG)) (by linarith)
              linarith
            exact mul_le_mul hA hB (le_of_lt (mw_exp_pos hN _)) hAnn
        _ ≤ ε := by
            have := mul_le_mul_of_nonneg_left hdt4 (le_of_lt hMv_pos)
            rwa [mul_div_cancel₀ _ (ne_of_gt hMv_pos)] at this
    · -- Left derivative: `v(t - h) - v(t) ≤ η * h` on `(a₁ l - δ, a₁ l]`
      intro t ht1 ht0 η hη
      have ht : |t - a₁ l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      set gt := ∑ j : Fin s, (ev (γ t) (G j)) ^ 2
      set et := mExp (-(2 * Cgr * (a₁ l - t)))
      have het_pos : 0 < et := mw_exp_pos hN _
      let M_q : N := (K_g + 2 * Cgr * gt * (4 * Cgr) + 8 * Cgr ^ 2 * gt + 1) * et + 1
      have hMq_pos : 0 < M_q := by
        have hgt_nn : 0 ≤ gt := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 : 0 ≤ 2 * Cgr * gt * (4 * Cgr) :=
          mul_nonneg (mul_nonneg (by linarith) hgt_nn) (by linarith)
        have h2 : 0 ≤ 8 * Cgr ^ 2 * gt := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Cgr)) hgt_nn
        have h3 : 0 < (K_g + 2 * Cgr * gt * (4 * Cgr) + 8 * Cgr ^ 2 * gt + 1) * et :=
          mul_pos (by linarith) het_pos
        dsimp only [M_q]; linarith
      let h₀ : N := min (t - (a₁ l - δ)) (min ((2 * (Lγ + 1))⁻¹) (min ((4 * Cgr)⁻¹) (η / M_q)))
      have hh₀_pos : 0 < h₀ :=
        lt_min (sub_pos.mpr ht1)
          (lt_min (inv_pos.mpr (by linarith : 0 < 2 * (Lγ + 1)))
            (lt_min (inv_pos.mpr (by linarith : 0 < 4 * Cgr)) (div_pos hη hMq_pos)))
      have hh₀_le_d : h₀ ≤ t - (a₁ l - δ) := min_le_left _ _
      refine ⟨h₀, hh₀_pos, by linarith, fun h hh_pos hh_le => ?_⟩
      have htmh : |t - h - a₁ l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hh_1 : |t - h - t| ≤ (2 * (Lγ + 1))⁻¹ := by
        rw [show t - h - t = -h by ring, abs_neg, abs_of_pos hh_pos]
        exact le_trans hh_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hh_2 : h ≤ (4 * Cgr)⁻¹ :=
        le_trans hh_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hh_3 : h ≤ η / M_q :=
        le_trans hh_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      set gtmh := ∑ j : Fin s, (ev (γ (t - h)) (G j)) ^ 2
      set gp := 2 * ∑ j : Fin s, ev (γ t) (G j) * (ev (γ t) (minorPoly (G j)) / (JN (γ t)).det)
      have hgtay := hg_tay t (t - h) ht htmh hh_1
      rw [show t - h - t = -h by ring, neg_sq] at hgtay
      have hneg_gp_le : -gp ≤ 2 * Cgr * gt := (neg_le_abs gp).trans (hgr_quad t ht)
      have h1_g : gtmh ≤ gt + (-gp) * h + K_g * h ^ 2 := by
        linarith [(abs_le.mp hgtay).2]
      have h2_g : gtmh ≤ gt * (1 + 2 * Cgr * h) + K_g * h ^ 2 := by
        have := mul_le_mul_of_nonneg_right hneg_gp_le (le_of_lt hh_pos)
        linarith
      have harg : |-(2 * Cgr * h)| ≤ (2 : N)⁻¹ := by
        have h2C_pos : 0 < 2 * Cgr := by linarith
        rw [abs_neg, abs_of_pos (mul_pos h2C_pos hh_pos)]
        have h1 := mul_le_mul_of_nonneg_left hh_2 (le_of_lt h2C_pos)
        have h2 : (2 * Cgr) * (4 * Cgr)⁻¹ = (2 : N)⁻¹ := by
          have : (4 * Cgr : N) = 2 * (2 * Cgr) := by ring
          rw [this, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2C_pos), one_mul]
        linarith
      have hexp0 : mExp (0 : N) = 1 := m_exp_zero hN
      have hexp_rem := abs_mExp_sub_linear_le hN 0 harg
      rw [zero_add, hexp0, one_mul, mul_one] at hexp_rem
      have hexp_le : mExp (-(2 * Cgr * h)) ≤ 1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2 := by
        have h1 := (abs_le.mp hexp_rem).2
        have h2 : 2 * (-(2 * Cgr * h) * -(2 * Cgr * h)) = 8 * Cgr ^ 2 * h ^ 2 := by ring
        linarith
      have hexp_le1 : mExp (-(2 * Cgr * h)) ≤ 1 := by
        have hneg : -(2 * Cgr * h) ≤ 0 := by
          have := mul_pos (show 0 < 2 * Cgr by linarith) hh_pos; linarith
        have := mExp_mono hN hneg
        rwa [hexp0] at this
      have hprod_eq : mExp (-(2 * Cgr * (a₁ l - (t - h)))) = et * mExp (-(2 * Cgr * h)) := by
        have ha : mExp (-(2 * Cgr * (a₁ l - t)) + -(2 * Cgr * h)) =
            mExp (-(2 * Cgr * (a₁ l - t))) * mExp (-(2 * Cgr * h)) := m_exp_add hN _ _
        have heq : -(2 * Cgr * (a₁ l - t)) + -(2 * Cgr * h) = -(2 * Cgr * (a₁ l - (t - h))) := by ring
        rw [heq] at ha; exact ha
      change gtmh * mExp (-(2 * Cgr * (a₁ l - (t - h)))) - gt * et ≤ η * h
      rw [hprod_eq]
      have hgt_nn : 0 ≤ gt := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmul1 : gtmh * mExp (-(2 * Cgr * h)) ≤
          gt * (1 + 2 * Cgr * h) * (1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2) + K_g * h ^ 2 := by
        have hA : gtmh * mExp (-(2 * Cgr * h)) ≤
            (gt * (1 + 2 * Cgr * h) + K_g * h ^ 2) * mExp (-(2 * Cgr * h)) :=
          mul_le_mul_of_nonneg_right h2_g (le_of_lt (mw_exp_pos hN _))
        have hB : gt * (1 + 2 * Cgr * h) * mExp (-(2 * Cgr * h)) ≤
            gt * (1 + 2 * Cgr * h) * (1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg hgt_nn (by have := mul_pos (show 0 < 2 * Cgr by linarith) hh_pos; linarith))
        have hC : K_g * h ^ 2 * mExp (-(2 * Cgr * h)) ≤ K_g * h ^ 2 := by
          have := mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg hKg_nn (sq_nonneg h))
          linarith
        linarith
      have h2Ch_le : 2 * Cgr * h ≤ 1 := by
        have h2C_pos : 0 < 2 * Cgr := by linarith
        have h1 := mul_le_mul_of_nonneg_left hh_2 (le_of_lt h2C_pos)
        have h2 : (2 * Cgr) * (4 * Cgr)⁻¹ = (2 : N)⁻¹ := by
          have : (4 * Cgr : N) = 2 * (2 * Cgr) := by ring
          rw [this, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2C_pos), one_mul]
        have h3 : (2 : N)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; norm_num
        linarith
      have halg : (1 + 2 * Cgr * h) * (1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2) ≤
          1 + 8 * Cgr ^ 2 * h ^ 2 + 8 * Cgr ^ 2 * h ^ 2 := by
        have hident : (1 + 2 * Cgr * h) * (1 - 2 * Cgr * h + 8 * Cgr ^ 2 * h ^ 2) =
            1 + 4 * Cgr ^ 2 * h ^ 2 + (2 * Cgr * h) * (8 * Cgr ^ 2 * h ^ 2) := by ring
        rw [hident]
        have h1 : (2 * Cgr * h) * (8 * Cgr ^ 2 * h ^ 2) ≤ 1 * (8 * Cgr ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_right h2Ch_le
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Cgr)) (sq_nonneg h))
        have h2 : 4 * Cgr ^ 2 * h ^ 2 ≤ 8 * Cgr ^ 2 * h ^ 2 := by
          have : 0 ≤ Cgr ^ 2 * h ^ 2 := mul_nonneg (sq_nonneg Cgr) (sq_nonneg h)
          linarith
        linarith
      have hmul2 : gtmh * mExp (-(2 * Cgr * h)) - gt ≤ (K_g + 16 * Cgr ^ 2 * gt) * h ^ 2 := by
        have := mul_le_mul_of_nonneg_left halg hgt_nn
        linarith
      have hK_le : (K_g + 16 * Cgr ^ 2 * gt) * et ≤ M_q := by
        dsimp only [M_q]
        have : 16 * Cgr ^ 2 * gt = 2 * Cgr * gt * (4 * Cgr) + 8 * Cgr ^ 2 * gt := by ring
        have h1 : K_g + 16 * Cgr ^ 2 * gt ≤ K_g + 2 * Cgr * gt * (4 * Cgr) + 8 * Cgr ^ 2 * gt + 1 := by linarith
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt het_pos)
        linarith
      have hfin : gtmh * (et * mExp (-(2 * Cgr * h))) - gt * et ≤ M_q * h ^ 2 := by
        have h1 : gtmh * (et * mExp (-(2 * Cgr * h))) - gt * et =
            (gtmh * mExp (-(2 * Cgr * h)) - gt) * et := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right hmul2 (le_of_lt het_pos)
        have h3 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg h)
        linarith
      have hMq_h : M_q * h ^ 2 ≤ η * h := by
        have h1 : M_q * h ≤ η := by
          have := mul_le_mul_of_nonneg_left hh_3 (le_of_lt hMq_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hMq_pos)] at this
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
        linarith
      linarith
  -- Step 11: Therefore `γ t ∈ Zstar` for ALL `t` with `|t - a₁ l| ≤ δ`!
  have hγ_Zstar : ∀ t, |t - a₁ l| ≤ δ → γ t ∈ Zstar := by
    intro t ht
    have ⟨hlo, hhi⟩ := abs_le.mp ht
    by_cases hle : a₁ l ≤ t
    · exact hG_right t hle (by linarith)
    · exact hG_left t (by linarith) (le_of_not_ge hle)
  -- Step 12: Differentiate `d_p(x) = ∑ m, (x m - emb (p m))^2` along `γ(t)` at `t = a₁ l`!
  -- Let `Dpoly := ∑ m : Fin n, (X (Fin.castAdd n m) - C (p m)) ^ 2`.
  let Dpoly : MvPolynomial (Fin (n + n)) M :=
    ∑ m : Fin n, (X (Fin.castAdd n m) - C (p m)) ^ 2
  have hev_Dpoly : ∀ x : Fin n → N, ev x Dpoly = ∑ m : Fin n, (x m - emb (p m)) ^ 2 := by
    intro x
    simp only [Dpoly, map_sum, map_pow, map_sub, hev_eq, aeval_X, MvPolynomial.map_X,
      MvPolynomial.map_C, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, expLiftRing]
    refine Finset.sum_congr rfl fun m _ => by simp [dif_pos m.2]
  have hDpoly_deriv : ∀ m : Fin n, expPDerivRing n m Dpoly =
      2 * (X (Fin.castAdd n m) - C (p m)) := by
    intro m
    simp only [Dpoly, expPDerivRing, map_sum]
    have h1 : ∀ m' : Fin n,
        pderiv (Fin.castAdd n m) ((X (Fin.castAdd n m') - C (p m')) ^ 2) =
        if m' = m then 2 * (X (Fin.castAdd n m) - C (p m)) else 0 := by
      intro m'
      rw [sq, Derivation.leibniz, map_sub, pderiv_X, pderiv_C, sub_zero, smul_eq_mul]
      by_cases hm : m' = m
      · subst hm; simp only [Pi.single_eq_same, mul_one, ite_true]; ring
      · have hne : Fin.castAdd n m' ≠ Fin.castAdd n m := fun h => hm (Fin.castAdd_injective n n h)
        simp only [Pi.single_eq_of_ne hne, mul_zero, add_zero, hm, ite_false]
    have h2 : ∀ m' : Fin n,
        pderiv (Fin.natAdd n m) ((X (Fin.castAdd n m') - C (p m')) ^ 2) = 0 := by
      intro m'
      rw [sq, Derivation.leibniz, map_sub, pderiv_X, pderiv_C, sub_zero, smul_eq_mul]
      have hne : Fin.castAdd n m' ≠ m.addNat n := by
        intro h; have := congr_arg Fin.val h; simp at this; omega
      simp [Pi.single_eq_of_ne hne]
    simp_rw [h1, h2, Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  -- So `minorPoly Dpoly = 2 * Rpoly p`!
  have hminor_Dpoly : ev a₁ (minorPoly Dpoly) = 2 * ev a₁ (Rpoly p) := by
    rw [hev_minor, hev_Rpoly]
    have hc : (fun j : Fin k => ev a₁ (expPDerivRing n (dep j) Dpoly)) =
        fun j : Fin k => 2 * (a₁ (dep j) - emb (p (dep j))) := by
      ext j; rw [hDpoly_deriv (dep j)]
      simp [hev_eq, expLiftRing, dif_pos (dep j).2]
    have hd : ev a₁ (expPDerivRing n l Dpoly) = 2 * (a₁ l - emb (p l)) := by
      rw [hDpoly_deriv l]; simp [hev_eq, expLiftRing, dif_pos l.2]
    rw [hc, hd, det_borderMat (JN a₁) hJ_a₁, det_borderMat (JN a₁) hJ_a₁]
    simp only [mul_assoc, ← Finset.mul_sum]; ring
  -- Apply `hcurve_deriv Dpoly` at `t₁ = a₁ l`!
  obtain ⟨_, CD, _, hCD_nn, hD_d⟩ := hcurve_deriv Dpoly
  -- Since `a₁ = γ (a₁ l)` minimizes `ev x Dpoly` on `Zstar`, for all `h` with `|h| ≤ min δ (2 * (Lγ + 1))⁻¹`:
  -- `0 ≤ ev (γ (a₁ l + h)) Dpoly - ev (γ (a₁ l)) Dpoly ≤ (2 * ev a₁ (Rpoly p) / (JN a₁).det) * h + CD * h^2`!
  have hRp_zero : ev a₁ (Rpoly p) = 0 := by
    by_contra hne
    set slope : N := 2 * ev a₁ (Rpoly p) / (JN a₁).det
    have hslope_ne : slope ≠ 0 := by
      intro hz
      have h1 : 2 * ev a₁ (Rpoly p) = 0 := (div_eq_zero_iff.mp hz).resolve_right hJ_a₁
      have h2 : (2 : N) ≠ 0 := by norm_num
      exact hne ((mul_eq_zero.mp h1).resolve_left h2)
    let h_abs : N := min δ (min ((2 * (Lγ + 1))⁻¹) (|slope| / (2 * (CD + 1))))
    have hh_pos : 0 < h_abs :=
      lt_min hδ_pos (lt_min (inv_pos.mpr (by linarith)) (div_pos (abs_pos.mpr hslope_ne) (by linarith)))
    let h : N := if 0 < slope then -h_abs else h_abs
    have hh_abs : |h| = h_abs := by
      dsimp only [h]; split_ifs
      · rw [abs_neg, abs_of_pos hh_pos]
      · rw [abs_of_pos hh_pos]
    have hsh : slope * h = -(|slope| * h_abs) := by
      dsimp only [h]; split_ifs with hsp
      · rw [abs_of_pos hsp]; ring
      · push Not at hsp
        rw [abs_of_neg (lt_of_le_of_ne hsp hslope_ne)]; ring
    have ht1 : |a₁ l - a₁ l| ≤ δ := by simp [le_of_lt hδ_pos]
    have ht2 : |a₁ l + h - a₁ l| ≤ δ := by
      rw [add_sub_cancel_left, hh_abs]; exact min_le_left _ _
    have hdt : |a₁ l + h - a₁ l| ≤ (2 * (Lγ + 1))⁻¹ := by
      rw [add_sub_cancel_left, hh_abs]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have htay := (hD_d (a₁ l) (a₁ l + h) ht1 ht2 hdt).2
    rw [hγ0, add_sub_cancel_left, hminor_Dpoly] at htay
    have hmin_ge : 0 ≤ ev (γ (a₁ l + h)) Dpoly - ev a₁ Dpoly := by
      rw [hev_Dpoly, hev_Dpoly]
      have := ha₁_min (γ (a₁ l + h)) (hγ_Zstar (a₁ l + h) ht2)
      linarith
    have hle : ev (γ (a₁ l + h)) Dpoly - ev a₁ Dpoly ≤ slope * h + CD * h ^ 2 := by
      linarith [(abs_le.mp htay).2]
    have hCD_h : CD * h ^ 2 ≤ (|slope| / 2) * h_abs := by
      have h1 : h_abs ≤ |slope| / (2 * (CD + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : (2 * (CD + 1)) * h_abs ≤ |slope| := by
        have hpos : 0 < 2 * (CD + 1) := by linarith
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at this
      have h3 : CD * h_abs ≤ |slope| / 2 := by linarith
      have h4 : h ^ 2 = h_abs * h_abs := by rw [← sq_abs, hh_abs, sq]
      rw [h4]
      have := mul_le_mul_of_nonneg_right h3 (le_of_lt hh_pos)
      linarith
    have hpos_sh : 0 < |slope| * h_abs := mul_pos (abs_pos.mpr hslope_ne) hh_pos
    linarith
  -- Contradiction: `Rpoly p ∈ vanishIdeal a₁ = Istar`, contradicting `hp_not`!
  have hRp_mem : Rpoly p ∈ Istar := by
    rw [← ha₁_ideal, hmem_vanish]
    exact hRp_zero
  exact hp_not hRp_mem

end KhovanskiiReduction

end FODecide.RealExp
