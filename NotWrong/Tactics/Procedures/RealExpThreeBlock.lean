/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpLinearAlign
public import NotWrong.Tactics.Procedures.RealExpBoundedNoInf

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Three-Block Coordinate Alignment for Khovanskii Points (`RealExpThreeBlock`)

Given an `n`-dimensional Khovanskii point `bstar : Fin n → N` over `M` that is `ℚ`-linearly
independent modulo `M` and not wholly in `V = convexHullSubring hM hN ι`, this module proves
**`khovanskii_align_three_blocks`**: after an invertible integer linear transformation and a
coordinate shift by `M`, `bstar` transforms into a Khovanskii point `zstar : Fin n → N` over `M`
partitioned into three blocks `(m, p, q)` with `m ≥ 1`, `m + p + q = n`:
1. Coordinates `0 .. m - 1` are `ℚ`-linearly independent modulo `V`.
2. Coordinates `m .. m + p - 1` lie in `V` and their residues in `ResField hM hN ι` are
   `ℚ`-linearly independent modulo `resEmb(M)`.
3. Coordinates `m + p .. n - 1` lie in `infinitesimalIdeal hM hN ι` and are `ℚ`-linearly
   independent over `ℚ`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section ThreeBlock

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Pure `ℚ`-linear algebra helper: given `m + k = n` and an invertible `k × k` rational matrix
`Bk`, produce an invertible `n × n` integer matrix `A` and `D > 0` such that
`(A.map Int.cast) * blockDiag(I_m, Bk) = D • 1`. -/
private lemma exists_int_block_ext {n m k : ℕ} (hmk : m + k = n)
    (Bk : Matrix (Fin k) (Fin k) ℚ) (hBk_det : Bk.det ≠ 0) :
    let B : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
      if hi : i.1 < m then if i = j then 1 else 0
      else if hj : j.1 < m then 0
      else Bk ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩
    ∃ (D : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      0 < D ∧ A.det ≠ 0 ∧ (A.map (Int.cast : ℤ → ℚ)) * B = (D : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  classical
  intro B
  let Ck : Matrix (Fin k) (Fin k) ℚ := Bk⁻¹
  have hCkBk : Ck * Bk = 1 :=
    Matrix.nonsing_inv_mul Bk ((isUnit_iff_ne_zero (a := Bk.det)).mpr hBk_det)
  let C : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
    if hi : i.1 < m then if i = j then 1 else 0
    else if hj : j.1 < m then 0
    else Ck ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩
  have hCB : C * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.1 < m
    · rw [Finset.sum_eq_single i]
      · simp [C, B, hi]
      · intro l _ hli
        simp only [C, Matrix.of_apply, hi, ↓reduceDIte, if_neg (Ne.symm hli), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · by_cases hj : j.1 < m
      · rw [if_neg (fun heq => hi (by rw [heq]; exact hj))]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l.1 < m
        · simp [C, hi, hl]
        · simp [B, hl, hj]
      · have hsum_k : ∑ l : Fin n, C i l * B l j =
            ∑ l' : Fin k, Ck ⟨i.1 - m, by omega⟩ l' * Bk l' ⟨j.1 - m, by omega⟩ := by
          let eqv : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
          rw [← Fintype.sum_equiv eqv (fun s => C i (eqv s) * B (eqv s) j)
              (fun l => C i l * B l j) (fun _ => rfl),
            Fintype.sum_sum_type]
          have hleft : ∑ a : Fin m, C i (eqv (Sum.inl a)) * B (eqv (Sum.inl a)) j = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            have ha : (eqv (Sum.inl a)).1 < m := by simp [eqv, a.2]
            simp [C, hi, ha]
          rw [hleft, zero_add]
          refine Finset.sum_congr rfl fun l' _ => ?_
          have hl : (eqv (Sum.inr l')).1 = m + l'.1 := by simp [eqv]
          have hnot : ¬ ((eqv (Sum.inr l')).1 < m) := by rw [hl]; omega
          simp only [C, B, Matrix.of_apply, hi, hj, hnot, ↓reduceDIte]
          congr 2 <;> exact Fin.ext (by simp [hl])
        rw [hsum_k]
        have h1 := congr_fun (congr_fun hCkBk ⟨i.1 - m, by omega⟩) ⟨j.1 - m, by omega⟩
        simp only [Matrix.mul_apply, Matrix.one_apply] at h1
        rw [h1]
        by_cases h1' : (⟨i.1 - m, by omega⟩ : Fin k) = ⟨j.1 - m, by omega⟩
        · have h2' : i = j := Fin.ext (by have := congr_arg Fin.val h1'; simp at this; omega)
          rw [if_pos h1', if_pos h2']
        · have h2' : i ≠ j := fun heq => h1' (Fin.ext (by simp [heq]))
          rw [if_neg h1', if_neg h2']
  let D : ℕ := Finset.univ.prod fun ij : Fin n × Fin n => (C ij.1 ij.2).den
  have hD_pos : 0 < D := Finset.prod_pos fun ij _ => (C ij.1 ij.2).pos
  have hD_ne_Q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (C i j).num * ((D / (C i j).den : ℕ) : ℤ)
  have hAQ : A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • C := by
    ext i j
    simp only [Matrix.map_apply, A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_mul, Int.cast_natCast]
    have hdvd : (C i j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    have hden_ne : ((C i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (C i j).pos)
    have hmul_den : ((D / (C i j).den : ℕ) : ℚ) * ((C i j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hC_eq : C i j = ((C i j).num : ℚ) / ((C i j).den : ℚ) := (Rat.num_div_den (C i j)).symm
    conv_rhs => rw [hC_eq]
    field_simp [hden_ne]
    linear_combination ((C i j).num : ℚ) * hmul_den
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hQ0 : (A.map (Int.cast : ℤ → ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix A).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    rw [hAQ, Matrix.det_smul, Fintype.card_fin] at hQ0
    have hCdet : C.det ≠ 0 := by
      intro hC0; have := congr_arg Matrix.det hCB
      rw [Matrix.det_mul, Matrix.det_one, hC0, zero_mul] at this
      exact one_ne_zero this.symm
    exact mul_ne_zero (pow_ne_zero n hD_ne_Q) hCdet hQ0
  exact ⟨D, A, hD_pos, hAdet, by rw [hAQ, Matrix.smul_mul, hCB]⟩

/-- Helper: if `zstar : Fin n → N` is `ℚ`-linearly independent mod `M` and `zstar = (A.map Int.cast) *ᵥ w`
with `A.det ≠ 0`, then `w` is also `ℚ`-linearly independent mod `M`. -/
lemma linIndep_mod_M_of_int_linTrans (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hAdet : A.det ≠ 0)
    (zstar w : Fin n → N)
    (hz_eq : letI := mwField hN; zstar = (A.map (Int.cast : ℤ → N)) *ᵥ w) :
    letI := mwField hM; letI := mwField hN
    (∀ q : Fin n → ℚ, (∃ c : M, ∑ i : Fin n, (q i : N) * zstar i = ι c) → q = 0) →
    (∀ q : Fin n → ℚ, (∃ c : M, ∑ i : Fin n, (q i : N) * w i = ι c) → q = 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  intro hz_lin q ⟨c, hc⟩
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hAQ_det : AQ.det ≠ 0 := by
    intro h0; apply hAdet
    have h1 : ((Int.castRingHom ℚ).mapMatrix A).det = 0 := h0
    rw [← RingHom.map_det] at h1
    exact Int.cast_eq_zero.mp h1
  let AQinv : Matrix (Fin n) (Fin n) ℚ := AQ⁻¹
  have hAQinv : AQinv * AQ = 1 :=
    Matrix.nonsing_inv_mul AQ ((isUnit_iff_ne_zero (a := AQ.det)).mpr hAQ_det)
  let q' : Fin n → ℚ := fun i => ∑ j : Fin n, q j * AQinv j i
  have hsum_eq : ∑ i : Fin n, (q' i : N) * zstar i = ∑ j : Fin n, (q j : N) * w j := by
    have hzw : ∀ i : Fin n, zstar i = ∑ k : Fin n, (AQ i k : N) * w k := fun i => by
      have hi := congr_fun hz_eq i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
      rw [hi]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((A i k : ℤ) : N) * w k = (((A i k : ℤ) : ℚ) : N) * w k
      rw [Rat.cast_intCast]
    simp_rw [hzw, q', Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (q j : N) * (AQinv j i : N) * ((AQ i k : N) * w k)
        = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, (q j : N) * (AQinv j i : N) * ((AQ i k : N) * w k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, (q j : N) * ((∑ i : Fin n, (AQinv j i : N) * (AQ i k : N)) * w k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin n, ∑ k : Fin n, (q j : N) * ((if j = k then (1 : N) else 0) * w k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hjk : ∑ i : Fin n, (AQinv j i : N) * (AQ i k : N) = if j = k then (1 : N) else 0 := by
            have h1 := congr_fun (congr_fun hAQinv j) k
            simp only [Matrix.mul_apply, Matrix.one_apply] at h1
            have h2 := congr_arg (Rat.cast : ℚ → N) h1
            rw [Rat.cast_sum] at h2
            convert h2 using 1
            · refine Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul]
            · split_ifs <;> simp
          rw [hjk]
      _ = ∑ j : Fin n, (q j : N) * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Ne.symm hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
  have hq'0 : q' = 0 := hz_lin q' ⟨c, hsum_eq.trans hc⟩
  ext k
  have hmul : ∑ i : Fin n, q' i * AQ i k = q k := by
    dsimp only [q']
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, q j * AQinv j i * AQ i k
        = ∑ j : Fin n, q j * (∑ i : Fin n, AQinv j i * AQ i k) := by
          refine Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin n, q j * (if j = k then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 := congr_fun (congr_fun hAQinv j) k
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
      _ = q k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro h; exact absurd (Finset.mem_univ k) h
  rw [hq'0] at hmul
  simpa using hmul.symm

/-- Pure `ℚ`-linear algebra helper: if `W` and `U` are complementary submodules of `Fin k → ℚ`
with bases `eU : Basis (Fin p) ℚ U` and `eW : Basis (Fin q) ℚ W`, then the `k × k` matrix whose
rows are `eU` followed by `eW` has nonzero determinant. -/
private lemma basis_block_det_ne_zero {k p q : ℕ} (hpq : p + q = k)
    (W U : Submodule ℚ (Fin k → ℚ)) (hWU : IsCompl W U)
    (eU : Module.Basis (Fin p) ℚ U) (eW : Module.Basis (Fin q) ℚ W) :
    (Matrix.of fun (i j : Fin k) =>
      if h : i.1 < p then (eU ⟨i.1, h⟩).1 j else (eW ⟨i.1 - p, by omega⟩).1 j).det ≠ 0 := by
  let Bk : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j =>
    if h : i.1 < p then (eU ⟨i.1, h⟩).1 j else (eW ⟨i.1 - p, by omega⟩).1 j
  have hli : LinearIndependent ℚ (fun i : Fin k => Bk i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let uSum : U := ∑ a : Fin p, g ⟨a.1, by omega⟩ • eU a
    let wSum : W := ∑ b : Fin q, g ⟨p + b.1, by omega⟩ • eW b
    have hsum : uSum.1 + wSum.1 = 0 := by
      ext j
      have hgj := congr_fun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgj
      have hsplit : ∑ i : Fin k, g i * Bk i j =
          (∑ a : Fin p, g ⟨a.1, by omega⟩ * (eU a).1 j) +
          (∑ b : Fin q, g ⟨p + b.1, by omega⟩ * (eW b).1 j) := by
        let eqv : Fin p ⊕ Fin q ≃ Fin k := finSumFinEquiv.trans (finCongr hpq)
        rw [← Fintype.sum_equiv eqv (fun s => g (eqv s) * Bk (eqv s) j)
            (fun i => g i * Bk i j) (fun _ => rfl),
          Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          have ha : (eqv (Sum.inl a)).1 = a.1 := by simp [eqv]
          have heq : eqv (Sum.inl a) = ⟨a.1, by omega⟩ := Fin.ext ha
          rw [heq]; dsimp only [Bk]; rw [Matrix.of_apply, dif_pos a.2]
        · refine Finset.sum_congr rfl fun b _ => ?_
          have hb : (eqv (Sum.inr b)).1 = p + b.1 := by simp [eqv]
          have heq : eqv (Sum.inr b) = ⟨p + b.1, by omega⟩ := Fin.ext hb
          rw [heq]; dsimp only [Bk]; rw [Matrix.of_apply, dif_neg (show ¬ (p + b.1 < p) by omega)]
          have hsub : (⟨p + b.1 - p, by omega⟩ : Fin q) = b := Fin.ext (Nat.add_sub_cancel_left p b.1)
          rw [hsub]
      rw [hsplit] at hgj
      simpa [uSum, wSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hgj
    have hu0 : uSum = 0 := by
      have hmem : uSum.1 ∈ W ⊓ U := ⟨by
        have : uSum.1 = -wSum.1 := eq_neg_of_add_eq_zero_left hsum
        rw [this]; exact W.neg_mem wSum.2, uSum.2⟩
      rw [hWU.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hw0 : wSum = 0 := by
      have h1 : uSum.1 = 0 := congr_arg Subtype.val hu0
      rw [h1, zero_add] at hsum; exact Subtype.ext hsum
    have hgu := Fintype.linearIndependent_iff.mp eU.linearIndependent (fun a : Fin p => g ⟨a.1, by omega⟩) hu0
    have hgw := Fintype.linearIndependent_iff.mp eW.linearIndependent (fun b : Fin q => g ⟨p + b.1, by omega⟩) hw0
    intro i
    by_cases hi : i.1 < p
    · exact hgu ⟨i.1, hi⟩
    · have heq : i = ⟨p + (i.1 - p), by omega⟩ := Fin.ext (by simp; omega)
      rw [heq]; exact hgw ⟨i.1 - p, by omega⟩
  intro h0
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc_ne; funext i
  exact Fintype.linearIndependent_iff.mp hli c (by
    ext j; simpa [Matrix.vecMul, dotProduct, Bk] using congr_fun hc0 j) i

/-- Helper: residue of a `ℚ`-linear combination in `V` equals the `ℚ`-linear combination of residues. -/
private lemma mkV_rat_sum (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {k : ℕ} (c : Fin k → ℚ) (w : Fin k → convexHullSubring hM hN ι)
    (hV : letI := mwField hN; (∑ l : Fin k, (c l : N) * (w l).1) ∈ convexHullSubring hM hN ι) :
    letI := mwField hN
    Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) ⟨∑ l : Fin k, (c l : N) * (w l).1, hV⟩ =
      ∑ l : Fin k, (c l : ResField hM hN ι) * Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) (w l) := by
  letI := mwField hM; letI := mwField hN
  haveI := resField_charZero hM hN ι
  let V := convexHullSubring hM hN ι
  let mkV : V →+* ResField hM hN ι := Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
  have hcV : ∀ l : Fin k, (c l : N) ∈ V := fun l => by
    have : (c l : N) = embRingHom hM hN ι (c l : M) := by rw [map_ratCast]
    rw [this]; exact emb_mem_convexHull hM hN ι _
  have hsub : (⟨∑ l : Fin k, (c l : N) * (w l).1, hV⟩ : V) =
      ∑ l : Fin k, ⟨(c l : N), hcV l⟩ * w l := by
    apply Subtype.ext
    change ∑ l : Fin k, (c l : N) * (w l).1 = V.subtype (∑ l : Fin k, ⟨(c l : N), hcV l⟩ * w l)
    rw [map_sum]; rfl
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  congr 1
  have hrat : (⟨(c l : N), hcV l⟩ : V) = ⟨ι (c l : M), emb_mem_convexHull hM hN ι (c l : M)⟩ := by
    apply Subtype.ext; change (c l : N) = embRingHom hM hN ι (c l : M); rw [map_ratCast]
  rw [hrat]
  change resEmb hM hN ι (c l : M) = _
  rw [map_ratCast]

/-- Helper: residue of `(D : N)⁻¹ * x` in `V` equals `resEmb (D : M)⁻¹ * mkV x`. -/
private lemma mkV_inv_nat_mul (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    (D : ℕ) (x : convexHullSubring hM hN ι)
    (hV : letI := mwField hN; (D : N)⁻¹ * x.1 ∈ convexHullSubring hM hN ι) :
    letI := mwField hM; letI := mwField hN
    Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) ⟨(D : N)⁻¹ * x.1, hV⟩ =
      resEmb hM hN ι (D : M)⁻¹ * Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) x := by
  letI := mwField hM; letI := mwField hN
  haveI := resField_charZero hM hN ι
  let V := convexHullSubring hM hN ι
  have hDV : (D : N)⁻¹ ∈ V := by
    have : (D : N)⁻¹ = embRingHom hM hN ι (D : M)⁻¹ := by rw [map_inv₀, map_natCast]
    rw [this]; exact emb_mem_convexHull hM hN ι _
  have hsub : (⟨(D : N)⁻¹ * x.1, hV⟩ : V) = ⟨(D : N)⁻¹, hDV⟩ * x := Subtype.ext rfl
  rw [hsub, map_mul]
  congr 1
  have h1 : (⟨(D : N)⁻¹, hDV⟩ : V) = ⟨ι (D : M)⁻¹, emb_mem_convexHull hM hN ι (D : M)⁻¹⟩ := by
    apply Subtype.ext; change (D : N)⁻¹ = embRingHom hM hN ι (D : M)⁻¹; rw [map_inv₀, map_natCast]
  rw [h1]; rfl

/-- **Three-Block Coordinate Alignment for Khovanskii Points**:
Given an `n`-dimensional Khovanskii point `bstar : Fin n → N` over `M` that is `ℚ`-linearly
independent mod `M` and not wholly in `V`, there exist `m ≥ 1, p, q : ℕ` with `m + p + q = n` and
a Khovanskii point `zstar : Fin n → N` over `M` such that:
1. `zstar 0 .. m - 1` are `ℚ`-linearly independent mod `V`,
2. `zstar m .. m + p - 1` lie in `V` and their residues are `ℚ`-linearly independent mod `resEmb(M)`,
3. `zstar (m + p) .. n - 1` lie in `infinitesimalIdeal hM hN ι` and are `ℚ`-linearly independent over `ℚ`. -/
theorem khovanskii_align_three_blocks (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ} (bstar : Fin n → N)
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) n
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    (∀ q : Fin n → ℚ, (∃ c : M, ∑ i : Fin n, (q i : N) * bstar i = ι c) → q = 0) →
    (∃ i : Fin n, bstar i ∉ convexHullSubring hM hN ι) →
    ∃ (m p q : ℕ) (hmpq : m + p + q = n) (_hm_pos : 0 < m)
      (zstar : Fin n → N)
      (Q' : Fin n → MvPolynomial (Fin (n + n)) M)
      (huV : ∀ j : Fin p, zstar ⟨m + j.1, by omega⟩ ∈ convexHullSubring hM hN ι)
      (hεV : ∀ j : Fin q, zstar ⟨m + p + j.1, by omega⟩ ∈ convexHullSubring hM hN ι),
      (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n zstar)
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) zstar).det ≠ 0 ∧
      (∀ r : Fin m → ℚ,
        (∑ j : Fin m, (r j : N) * zstar ⟨j.1, by omega⟩) ∈ convexHullSubring hM hN ι → r = 0) ∧
      (∀ r : Fin p → ℚ,
        (∃ c : M, ∑ j : Fin p, (r j : ResField hM hN ι) *
          Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
            ⟨zstar ⟨m + j.1, by omega⟩, huV j⟩ = resEmb hM hN ι c) → r = 0) ∧
      (∀ j : Fin q, (⟨zstar ⟨m + p + j.1, by omega⟩, hεV j⟩ : convexHullSubring hM hN ι) ∈
        infinitesimalIdeal hM hN ι) ∧
      (∀ r : Fin q → ℚ, (∑ j : Fin q, (r j : N) * zstar ⟨m + p + j.1, by omega⟩ = 0) → r = 0) := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  haveI := resField_charZero hM hN ι
  intro hQ0 hJdet hb_lin hb_unbdd
  let V := convexHullSubring hM hN ι
  let mId := infinitesimalIdeal hM hN ι
  let mkV : V →+* ResField hM hN ι := Ideal.Quotient.mk mId
  obtain ⟨m, hm_pos, hm_lt, A1, hA1det, z1, Q1, hb_eq1, hQ10, hQ1J, hz1_unb, hz1_bdd⟩ :=
    khovanskii_align_bounded hM hN ι bstar Q hQ0 hJdet hb_unbdd
  have hz1_lin : ∀ q : Fin n → ℚ, (∃ c : M, ∑ i : Fin n, (q i : N) * z1 i = ι c) → q = 0 :=
    linIndep_mod_M_of_int_linTrans hM hN ι A1 hA1det bstar z1 hb_eq1 hb_lin
  set k := n - m
  have hmk : m + k = n := by omega
  let w : Fin k → V := fun j => ⟨z1 ⟨m + j.1, by omega⟩, hz1_bdd ⟨m + j.1, by omega⟩ (by simp)⟩
  -- Opaquify `(p, q, Bk)` so `Module.finBasis`, `Ures`, `Wres` never leak into `z2`/`zstar`!
  have hBk_ex : ∃ (p q : ℕ) (hpq : p + q = k) (Bk : Matrix (Fin k) (Fin k) ℚ),
      Bk.det ≠ 0 ∧
      (∀ (r : Fin p → ℚ), (∃ c : M, ∑ j : Fin p, (r j : ResField hM hN ι) *
          (∑ l : Fin k, (Bk ⟨j.1, by omega⟩ l : ResField hM hN ι) * mkV (w l)) = resEmb hM hN ι c) →
        r = 0) ∧
      (∀ (j : Fin q), ∃ c0 : M,
        ∑ l : Fin k, (Bk ⟨p + j.1, by omega⟩ l : ResField hM hN ι) * mkV (w l) = resEmb hM hN ι c0) := by
    let Wres : Submodule ℚ (Fin k → ℚ) :=
      { carrier := { r : Fin k → ℚ | ∃ c : M, ∑ j : Fin k, (r j : ResField hM hN ι) * mkV (w j) = resEmb hM hN ι c }
        zero_mem' := ⟨0, by simp [map_zero]⟩
        add_mem' := fun {a b} ⟨ca, hca⟩ ⟨cb, hcb⟩ => ⟨ca + cb, by
          have hadd : ∑ j : Fin k, (((a + b) j : ℚ) : ResField hM hN ι) * mkV (w j) =
              (∑ j : Fin k, (a j : ResField hM hN ι) * mkV (w j)) +
              (∑ j : Fin k, (b j : ResField hM hN ι) * mkV (w j)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Rat.cast_add, add_mul]
          rw [hadd, hca, hcb, map_add]⟩
        smul_mem' := fun t {a} ⟨ca, hca⟩ => ⟨(t : M) * ca, by
          have hsm : ∑ j : Fin k, (((t • a) j : ℚ) : ResField hM hN ι) * mkV (w j) =
              (t : ResField hM hN ι) * ∑ j : Fin k, (a j : ResField hM hN ι) * mkV (w j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by
              simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc]
          rw [hsm, hca, map_mul, map_ratCast]⟩ }
    obtain ⟨Ures, hUres⟩ := Submodule.exists_isCompl Wres
    set q := Module.finrank ℚ Wres
    set p := Module.finrank ℚ Ures
    have hpq : p + q = k := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hUres
      have h2 : Module.finrank ℚ (Fin k → ℚ) = k := Module.finrank_fin_fun ℚ
      omega
    let eU : Module.Basis (Fin p) ℚ Ures := Module.finBasis ℚ Ures
    let eW : Module.Basis (Fin q) ℚ Wres := Module.finBasis ℚ Wres
    let Bk : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j =>
      if h : i.1 < p then (eU ⟨i.1, h⟩).1 j else (eW ⟨i.1 - p, by omega⟩).1 j
    refine ⟨p, q, hpq, Bk, basis_block_det_ne_zero hpq Wres Ures hUres eU eW, ?_, ?_⟩
    · intro r ⟨c, hc⟩
      let uComb : Ures := ∑ j : Fin p, r j • eU j
      have huW : uComb.1 ∈ Wres := by
        refine ⟨c, ?_⟩
        rw [← hc]
        have hrow : ∀ (j : Fin p) (l : Fin k), Bk ⟨j.1, by omega⟩ l = (eU j).1 l := fun j l => by
          dsimp only [Bk]; rw [Matrix.of_apply, dif_pos j.2]
        simp_rw [hrow, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [uComb, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hu0 : uComb = 0 := by
        have hmem : uComb.1 ∈ Wres ⊓ Ures := ⟨huW, uComb.2⟩
        rw [hUres.inf_eq_bot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      funext j
      exact Fintype.linearIndependent_iff.mp eU.linearIndependent r hu0 j
    · intro j
      obtain ⟨c0, hc0⟩ := (eW j).2
      refine ⟨c0, ?_⟩
      have hrow : ∀ l : Fin k, Bk ⟨p + j.1, by omega⟩ l = (eW j).1 l := fun l => by
        dsimp only [Bk]; rw [Matrix.of_apply, dif_neg (show ¬ (p + j.1 < p) by omega)]
        have hsub : (⟨p + j.1 - p, by omega⟩ : Fin q) = j := Fin.ext (Nat.add_sub_cancel_left p j.1)
        rw [hsub]
      simp_rw [hrow]; exact hc0
  obtain ⟨p, q, hpq, Bk, hBk_det, hBk_U, hBk_W⟩ := hBk_ex
  let B : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
    if hi : i.1 < m then if i = j then 1 else 0
    else if hj : j.1 < m then 0
    else Bk ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩
  obtain ⟨D, A2, hD_pos, hA2det, hA2B_Q⟩ := exists_int_block_ext hmk Bk hBk_det
  have hD_ne_N : (D : N) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let BN : Matrix (Fin n) (Fin n) N := B.map (Rat.cast : ℚ → N)
  let A2N : Matrix (Fin n) (Fin n) N := A2.map (Int.cast : ℤ → N)
  have hA2B_N : A2N * BN = (D : N) • (1 : Matrix (Fin n) (Fin n) N) := by
    have hA2B_Q' : (A2.map (Int.cast : ℤ → ℚ)) * B = (D : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := hA2B_Q
    ext i j
    have hij := congr_fun (congr_fun hA2B_Q' i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
    have hcast := congr_arg (Rat.cast : ℚ → N) hij
    rw [Rat.cast_sum] at hcast
    calc ∑ r : Fin n, A2N i r * BN r j
        = ∑ r : Fin n, (((A2 i r : ℚ) * B r j : ℚ) : N) := by
          refine Finset.sum_congr rfl fun r _ => by
            dsimp only [A2N, BN]; rw [Matrix.map_apply, Matrix.map_apply, Rat.cast_mul, Rat.cast_intCast]
      _ = (((D : ℚ) * if i = j then 1 else 0 : ℚ) : N) := hcast
      _ = (D : N) * if i = j then 1 else 0 := by
          rw [Rat.cast_mul, Rat.cast_natCast]; split_ifs <;> simp
  -- Opaquify `z2` too!
  have hz2_ex : ∃ z2 : Fin n → N,
      z1 = A2N *ᵥ z2 ∧
      (∀ j : Fin m, z2 ⟨j.1, by omega⟩ = (D : N)⁻¹ * z1 ⟨j.1, by omega⟩) ∧
      (∀ j : Fin k, z2 ⟨m + j.1, by omega⟩ = (D : N)⁻¹ * ∑ l : Fin k, (Bk j l : N) * (w l).1) := by
    let z2 : Fin n → N := fun i => (D : N)⁻¹ * (BN *ᵥ z1) i
    refine ⟨z2, ?_, ?_, ?_⟩
    · have h1 : A2N *ᵥ z2 = (D : N)⁻¹ • (A2N *ᵥ (BN *ᵥ z1)) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, z2]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Matrix.mulVec_mulVec, hA2B_N]
      ext i
      simp only [Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hD_ne_N, one_mul]
    · intro j
      dsimp only [z2, BN, Matrix.mulVec, dotProduct]
      congr 1
      rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
      · simp [B, j.2]
      · intro l _ hlj; simp [B, j.2, Ne.symm hlj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j
      dsimp only [z2, BN, Matrix.mulVec, dotProduct]
      congr 1
      simp only [Matrix.map_apply]
      let eqv : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
      rw [← Fintype.sum_equiv eqv (fun s => (B ⟨m + j.1, by omega⟩ (eqv s) : N) * z1 (eqv s))
          (fun i => (B ⟨m + j.1, by omega⟩ i : N) * z1 i) (fun _ => rfl),
        Fintype.sum_sum_type]
      have hleft : ∑ a : Fin m, (B ⟨m + j.1, by omega⟩ (eqv (Sum.inl a)) : N) * z1 (eqv (Sum.inl a)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have ha : (eqv (Sum.inl a)).1 < m := by simp [eqv, a.2]
        have hnot : ¬ (m + j.1 < m) := by omega
        simp [B, hnot, ha]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : (eqv (Sum.inr l)).1 = m + l.1 := by simp [eqv]
      have hnot1 : ¬ (m + j.1 < m) := by omega
      have hnot2 : ¬ ((eqv (Sum.inr l)).1 < m) := by rw [hl]; omega
      have hBj : B ⟨m + j.1, by omega⟩ (eqv (Sum.inr l)) = Bk j l := by
        simp only [B, Matrix.of_apply, hnot1, hnot2, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by simp [hl])
      rw [hBj]
      have heqv_l : eqv (Sum.inr l) = ⟨m + l.1, by omega⟩ := Fin.ext hl
      rw [heqv_l]
  obtain ⟨z2, hz1_eq, hz2_head, hz2_tail⟩ := hz2_ex
  obtain ⟨Q2, hQ20, hQ2J⟩ := khovanskii_int_linTrans hM hN ι A2 hA2det z2 z1 hz1_eq Q1 hQ10 hQ1J
  have hz2_lin : ∀ q : Fin n → ℚ, (∃ c : M, ∑ i : Fin n, (q i : N) * z2 i = ι c) → q = 0 :=
    linIndep_mod_M_of_int_linTrans hM hN ι A2 hA2det z1 z2 hz1_eq hz1_lin
  have hDinv_V : (D : N)⁻¹ ∈ V := by
    have : (D : N)⁻¹ = embRingHom hM hN ι ((D : M)⁻¹) := by rw [map_inv₀, map_natCast]
    rw [this]; exact emb_mem_convexHull hM hN ι _
  have hsum_bdd : ∀ j : Fin k, (∑ l : Fin k, (Bk j l : N) * (w l).1) ∈ V := fun j =>
    V.sum_mem fun l _ => V.mul_mem (by
      have : (Bk j l : N) = embRingHom hM hN ι (Bk j l : M) := by rw [map_ratCast]
      rw [this]; exact emb_mem_convexHull hM hN ι _) (w l).2
  have hz2_bdd : ∀ j : Fin k, z2 ⟨m + j.1, by omega⟩ ∈ V := fun j => by
    rw [hz2_tail j]; exact V.mul_mem hDinv_V (hsum_bdd j)
  have hz2_mkV : ∀ j : Fin k,
      mkV ⟨z2 ⟨m + j.1, by omega⟩, hz2_bdd j⟩ =
        resEmb hM hN ι (D : M)⁻¹ * ∑ l : Fin k, (Bk j l : ResField hM hN ι) * mkV (w l) := fun j => by
    have heq : (⟨z2 ⟨m + j.1, by omega⟩, hz2_bdd j⟩ : V) =
        ⟨(D : N)⁻¹ * (∑ l : Fin k, (Bk j l : N) * (w l).1), V.mul_mem hDinv_V (hsum_bdd j)⟩ :=
      Subtype.ext (hz2_tail j)
    rw [heq]
    have h1 := mkV_inv_nat_mul hM hN ι D ⟨∑ l : Fin k, (Bk j l : N) * (w l).1, hsum_bdd j⟩
      (V.mul_mem hDinv_V (hsum_bdd j))
    have h2 := mkV_rat_sum hM hN ι (fun l => Bk j l) w (hsum_bdd j)
    exact h1.trans (congr_arg _ h2)
  have hz2_bdd_tail : ∀ j : Fin q, z2 ⟨m + p + j.1, by omega⟩ ∈ V := fun j => by
    have hidx : (⟨m + p + j.1, by omega⟩ : Fin n) = ⟨m + (p + j.1), by omega⟩ :=
      Fin.ext (Nat.add_assoc m p j.1)
    rw [hidx]; exact hz2_bdd ⟨p + j.1, by omega⟩
  have hshift_ex : ∀ j : Fin q, ∃ c : M,
      mkV ⟨z2 ⟨m + p + j.1, by omega⟩, hz2_bdd_tail j⟩ = resEmb hM hN ι c := fun j => by
    obtain ⟨c0, hc0⟩ := hBk_W j
    refine ⟨(D : M)⁻¹ * c0, ?_⟩
    have hsub : (⟨z2 ⟨m + p + j.1, by omega⟩, hz2_bdd_tail j⟩ : V) =
        ⟨z2 ⟨m + (p + j.1), by omega⟩, hz2_bdd ⟨p + j.1, by omega⟩⟩ :=
      Subtype.ext (congr_arg z2 (Fin.ext (Nat.add_assoc m p j.1)))
    rw [hsub, hz2_mkV ⟨p + j.1, by omega⟩, map_mul, hc0]
  choose cShift hcShift using hshift_ex
  let cVec : Fin n → M := fun i =>
    if h : m + p ≤ i.1 then cShift ⟨i.1 - (m + p), by omega⟩ else 0
  let zstar : Fin n → N := fun i => z2 i - ι (cVec i)
  obtain ⟨Q', hQ'0, hQ'J⟩ := khovanskii_shift_coords hM hN ι z2 cVec Q2 hQ20 hQ2J
  have hzstar_head : ∀ j : Fin m, zstar ⟨j.1, by omega⟩ = z2 ⟨j.1, by omega⟩ := fun j => by
    simp [zstar, cVec, show ¬ (m + p ≤ j.1) by omega, emb_zero hM hN ι]
  have hzstar_mid : ∀ j : Fin p, zstar ⟨m + j.1, by omega⟩ = z2 ⟨m + j.1, by omega⟩ := fun j => by
    simp [zstar, cVec, show ¬ (m + p ≤ m + j.1) by omega, emb_zero hM hN ι]
  have hzstar_tail : ∀ j : Fin q, zstar ⟨m + p + j.1, by omega⟩ = z2 ⟨m + p + j.1, by omega⟩ - ι (cShift j) := fun j => by
    dsimp only [zstar, cVec]
    rw [dif_pos (show m + p ≤ m + p + j.1 by omega)]
    have hsub : (⟨m + p + j.1 - (m + p), by omega⟩ : Fin q) = j := Fin.ext (Nat.add_sub_cancel_left (m + p) j.1)
    rw [hsub]
  have huV : ∀ j : Fin p, zstar ⟨m + j.1, by omega⟩ ∈ V := fun j => by
    rw [hzstar_mid j]; exact hz2_bdd ⟨j.1, by omega⟩
  have hεV : ∀ j : Fin q, zstar ⟨m + p + j.1, by omega⟩ ∈ V := fun j => by
    rw [hzstar_tail j]; exact V.sub_mem (hz2_bdd_tail j) (emb_mem_convexHull hM hN ι (cShift j))
  have hblock1 : ∀ r : Fin m → ℚ,
      (∑ j : Fin m, (r j : N) * zstar ⟨j.1, by omega⟩) ∈ V → r = 0 := by
    intro r hrV
    have hD_V : (D : N) ∈ V := natCast_mem V D
    have hmulV : (D : N) * ∑ j : Fin m, (r j : N) * zstar ⟨j.1, by omega⟩ ∈ V := V.mul_mem hD_V hrV
    have hsum : (D : N) * ∑ j : Fin m, (r j : N) * zstar ⟨j.1, by omega⟩ =
        ∑ j : Fin m, (r j : N) * z1 ⟨j.1, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hzstar_head j, hz2_head j]
      rw [← mul_assoc, mul_comm (D : N) (r j : N), mul_assoc, ← mul_assoc (D : N),
        mul_inv_cancel₀ hD_ne_N, one_mul]
    exact hz1_unb r (hsum ▸ hmulV)
  have hblock2 : ∀ r : Fin p → ℚ,
      (∃ c : M, ∑ j : Fin p, (r j : ResField hM hN ι) *
        mkV ⟨zstar ⟨m + j.1, by omega⟩, huV j⟩ = resEmb hM hN ι c) → r = 0 := by
    intro r ⟨c, hc⟩
    apply hBk_U r
    refine ⟨(D : M) * c, ?_⟩
    have hmulD := congr_arg (fun x => resEmb hM hN ι (D : M) * x) hc
    rw [← map_mul, Finset.mul_sum] at hmulD
    rw [← hmulD]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (⟨zstar ⟨m + j.1, by omega⟩, huV j⟩ : V) =
        ⟨z2 ⟨m + j.1, by omega⟩, hz2_bdd ⟨j.1, by omega⟩⟩ := Subtype.ext (hzstar_mid j)
    rw [hsub, hz2_mkV ⟨j.1, by omega⟩, map_inv₀]
    have hresD_ne : resEmb hM hN ι (D : M) ≠ 0 := by
      intro h0; exact Nat.ne_of_gt hD_pos (by
        have h1 : (D : M) = 0 := (resEmb hM hN ι).injective (h0.trans (map_zero _).symm)
        exact Nat.cast_eq_zero.mp h1)
    rw [← mul_assoc, mul_comm (resEmb hM hN ι (D : M)) (r j : ResField hM hN ι), mul_assoc,
      ← mul_assoc (resEmb hM hN ι (D : M)), mul_inv_cancel₀ hresD_ne, one_mul]
  have hblock3a : ∀ j : Fin q,
      (⟨zstar ⟨m + p + j.1, by omega⟩, hεV j⟩ : V) ∈ mId := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hsub : (⟨zstar ⟨m + p + j.1, by omega⟩, hεV j⟩ : V) =
        ⟨z2 ⟨m + p + j.1, by omega⟩, hz2_bdd_tail j⟩ -
          ⟨ι (cShift j), emb_mem_convexHull hM hN ι (cShift j)⟩ :=
      Subtype.ext (hzstar_tail j)
    rw [hsub, map_sub]
    change mkV ⟨z2 ⟨m + p + j.1, by omega⟩, hz2_bdd_tail j⟩ - resEmb hM hN ι (cShift j) = 0
    rw [hcShift j, sub_self]
  have hblock3b : ∀ r : Fin q → ℚ,
      (∑ j : Fin q, (r j : N) * zstar ⟨m + p + j.1, by omega⟩ = 0) → r = 0 := by
    intro r hr0
    let rFull : Fin n → ℚ := fun i =>
      if h : m + p ≤ i.1 then r ⟨i.1 - (m + p), by omega⟩ else 0
    have hrFull0 : rFull = 0 := by
      apply hz2_lin rFull
      refine ⟨∑ j : Fin q, (r j : M) * cShift j, ?_⟩
      have hsum_tail : ∑ i : Fin n, (rFull i : N) * z2 i =
          ∑ j : Fin q, (r j : N) * z2 ⟨m + p + j.1, by omega⟩ := by
        let eqv : Fin (m + p) ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
        rw [← Fintype.sum_equiv eqv (fun s => (rFull (eqv s) : N) * z2 (eqv s))
            (fun i => (rFull i : N) * z2 i) (fun _ => rfl),
          Fintype.sum_sum_type]
        have hleft : ∑ a : Fin (m + p), (rFull (eqv (Sum.inl a)) : N) * z2 (eqv (Sum.inl a)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hnot : ¬ (m + p ≤ (eqv (Sum.inl a)).1) := by simp [eqv, a.2]
          simp [rFull, hnot]
        rw [hleft, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (eqv (Sum.inr j)).1 = m + p + j.1 := by simp [eqv]
        have heq : eqv (Sum.inr j) = ⟨m + p + j.1, by omega⟩ := Fin.ext hj
        rw [heq]
        simp only [rFull, show m + p ≤ m + p + j.1 by omega, ↓reduceDIte]
        congr 3; exact Fin.ext (by simp)
      rw [hsum_tail]
      have hι_sum : ι (∑ j : Fin q, (r j : M) * cShift j) =
          ∑ j : Fin q, (r j : N) * ι (cShift j) := by
        change embRingHom hM hN ι (∑ j : Fin q, (r j : M) * cShift j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_ratCast]; rfl
      rw [hι_sum]
      have hdiff : ∑ j : Fin q, (r j : N) * z2 ⟨m + p + j.1, by omega⟩ -
          ∑ j : Fin q, (r j : N) * ι (cShift j) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hcongr : ∑ j : Fin q, ((r j : N) * z2 ⟨m + p + j.1, by omega⟩ - (r j : N) * ι (cShift j)) =
            ∑ j : Fin q, (r j : N) * zstar ⟨m + p + j.1, by omega⟩ := by
          refine Finset.sum_congr rfl fun j _ => by rw [hzstar_tail j]; ring
        rw [hcongr, hr0]
      exact sub_eq_zero.mp hdiff
    ext j
    have h1 := congr_fun hrFull0 ⟨m + p + j.1, by omega⟩
    simp only [rFull, show m + p ≤ m + p + j.1 by omega, ↓reduceDIte, Pi.zero_apply] at h1
    have hj_eq : (⟨m + p + j.1 - (m + p), by omega⟩ : Fin q) = j := Fin.ext (by simp)
    rwa [hj_eq] at h1
  exact ⟨m, p, q, by omega, hm_pos, zstar, Q', huV, hεV, hQ'0, hQ'J, hblock1, hblock2, hblock3a, hblock3b⟩

end ThreeBlock

end FODecide.RealExp
