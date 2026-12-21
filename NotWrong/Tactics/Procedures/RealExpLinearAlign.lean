/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpBounded
public import NotWrong.Tactics.Procedures.RealExpCalculus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# General `n`-Dimensional Coordinate Alignment for Khovanskii Points (`RealExpLinearAlign`)

For any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms` and any `n : ℕ`, this module
proves:
1. **`khovanskii_shift_coords`**: Shifting an `n`-dimensional Khovanskii point `zstar : Fin n → N`
   by any `c : Fin n → M` preserves being a Khovanskii point over `M`.
2. **`khovanskii_int_linTrans`**: Given an integer matrix `A : Matrix (Fin n) (Fin n) ℤ` with
   `A.det ≠ 0` and `bstar = (A.map Int.cast) *ᵥ zstar`, if `bstar` is a Khovanskii point over `M`
   then `zstar` is also a Khovanskii point over `M`.
3. **`khovanskii_align_bounded`**: Any `n`-dimensional Khovanskii point `bstar : Fin n → N` over
   `M` that is not wholly in `V = convexHullSubring hM hN ι` can be transformed by an invertible
   integer matrix into an `n`-dimensional Khovanskii point `zstar` with `m ≥ 1` coordinates
   `ℚ`-linearly independent modulo `V` and `k = n - m ≥ 1` coordinates in `V`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section LinearAlign

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- **Coordinate shift** for `n`-dimensional Khovanskii points:
replacing `zstar` by `fun i => zstar i - ι (c i)` preserves being a Khovanskii point over `M`. -/
theorem khovanskii_shift_coords (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ} (zstar : Fin n → N) (c : Fin n → M)
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n zstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) n
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) zstar).det ≠ 0 →
    ∃ Q' : Fin n → MvPolynomial (Fin (n + n)) M,
      (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n (fun k => zstar k - ι (c k)))
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i))
        (fun k => zstar k - ι (c k))).det ≠ 0 := by
  letI := mwField hM; letI := mwField hN
  intro hQ0 hJdet
  let sub : Fin (n + n) → MvPolynomial (Fin (n + n)) M := fun k =>
    if h : k.1 < n then
      MvPolynomial.X k + MvPolynomial.C (c ⟨k.1, h⟩)
    else
      MvPolynomial.C (mExp (M := M) (c ⟨k.1 - n, by omega⟩)) * MvPolynomial.X k
  let Q' : Fin n → MvPolynomial (Fin (n + n)) M := fun i => MvPolynomial.bind₁ sub (Q i)
  let z' : Fin n → N := fun k => zstar k - ι (c k)
  have hmap_bind : ∀ P : MvPolynomial (Fin (n + n)) M,
      MvPolynomial.map (embRingHom hM hN ι) (MvPolynomial.bind₁ sub P) =
        MvPolynomial.bind₁ (fun k => MvPolynomial.map (embRingHom hM hN ι) (sub k))
          (MvPolynomial.map (embRingHom hM hN ι) P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X f₁ k ih₁ => simp [map_mul, ih₁]
  have hsub_eval : ∀ (x : Fin n → N),
      (fun k => aeval (expLiftRing (mExp (M := N)) n x)
        (MvPolynomial.map (embRingHom hM hN ι) (sub k))) =
      expLiftRing (mExp (M := N)) n (fun j => x j + ι (c j)) := by
    intro x
    funext k
    dsimp only [sub, expLiftRing]
    split_ifs with hk
    · simp only [map_add, MvPolynomial.map_X, MvPolynomial.map_C, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, expLiftRing, dif_pos hk]
      rfl
    · simp only [map_mul, MvPolynomial.map_X, MvPolynomial.map_C, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, expLiftRing, dif_neg hk]
      change (embRingHom hM hN ι) (mExp (c ⟨k.1 - n, _⟩)) * mExp (x ⟨k.1 - n, _⟩) =
        mExp (x ⟨k.1 - n, _⟩ + ι (c ⟨k.1 - n, _⟩))
      rw [show mExp (x ⟨k.1 - n, _⟩ + ι (c ⟨k.1 - n, _⟩)) =
            mExp (x ⟨k.1 - n, _⟩) * mExp (ι (c ⟨k.1 - n, _⟩)) from m_exp_add hN _ _,
          ← emb_exp ι (c ⟨k.1 - n, _⟩)]
      change ι (mExp (c ⟨k.1 - n, _⟩)) * mExp (x ⟨k.1 - n, _⟩) =
        mExp (x ⟨k.1 - n, _⟩) * ι (mExp (c ⟨k.1 - n, _⟩))
      ring
  have hev_id : ∀ (P : MvPolynomial (Fin (n + n)) M) (x : Fin n → N),
      aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map (embRingHom hM hN ι) (MvPolynomial.bind₁ sub P)) =
      aeval (expLiftRing (mExp (M := N)) n (fun j => x j + ι (c j)))
        (MvPolynomial.map (embRingHom hM hN ι) P) := fun P x => by
    rw [hmap_bind, MvPolynomial.aeval_bind₁, hsub_eval]
  have hz_eq : (fun j => z' j + ι (c j)) = zstar := by
    funext j; dsimp [z']; ring
  have hQ'0 : ∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n z')
      (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0 := fun i => by
    dsimp only [Q']; rw [hev_id, hz_eq, hQ0 i]
  -- Chain rule for `expPDerivRing n j (bind₁ sub P) = bind₁ sub (expPDerivRing n j P)`:
  have hpd : ∀ (j : Fin n) (P : MvPolynomial (Fin (n + n)) M),
      expPDerivRing n j (MvPolynomial.bind₁ sub P) = MvPolynomial.bind₁ sub (expPDerivRing n j P) := by
    intro j P
    induction P using MvPolynomial.induction_on with
    | C a => simp [expPDerivRing]
    | add f₁ f₂ ih₁ ih₂ =>
        simp only [expPDerivRing, map_add, mul_add] at ih₁ ih₂ ⊢
        linear_combination ih₁ + ih₂
    | mul_X f₁ k ih₁ =>
        have hleib : ∀ (A B : MvPolynomial (Fin (n + n)) M),
            expPDerivRing n j (A * B) = A * expPDerivRing n j B + B * expPDerivRing n j A := fun A B => by
          simp only [expPDerivRing, Derivation.leibniz, smul_eq_mul]; ring
        rw [map_mul, hleib, hleib, map_add, map_mul, map_mul, ih₁]
        congr 1; congr 1
        rw [MvPolynomial.bind₁_X_right]
        dsimp only [sub, expPDerivRing]
        split_ifs with hk
        · simp only [map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X, mul_zero]
          have hne_nat : Fin.natAdd n j ≠ k := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          simp only [Pi.single_apply, hne_nat.symm, ↓reduceIte, mul_zero, add_zero]
          by_cases hcast : k = Fin.castAdd n j
          · subst hcast; simp
          · simp [hcast]
        · simp only [map_mul, MvPolynomial.pderiv_C, zero_mul, add_zero, Derivation.leibniz,
            smul_eq_mul, MvPolynomial.pderiv_X]
          have hne_cast : Fin.castAdd n j ≠ k := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          simp only [Pi.single_apply, hne_cast.symm, ↓reduceIte, mul_zero, zero_add]
          by_cases hnat : k = Fin.natAdd n j
          · subst hnat
            simp only [↓reduceIte, mul_one, map_mul, MvPolynomial.bind₁_X_right]
            have hlt : ¬((Fin.natAdd n j).1 < n) := by simp
            simp only [sub, dif_neg hlt]
            ring
          · have hne_add : k ≠ j.addNat n := fun h =>
              hnat (h.trans (Fin.ext (by simp [Nat.add_comm])))
            simp [hne_add]
  have hmap_pd : ∀ (j : Fin n) (P : MvPolynomial (Fin (n + n)) M),
      expPDerivRing n j (MvPolynomial.map (embRingHom hM hN ι) P) =
        MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing n j P) := fun j P => by
    simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
  have hmat : expSysJacRing (mExp (M := N)) n (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) z' =
      expSysJacRing (mExp (M := N)) n (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) zstar := by
    ext i j
    simp only [expSysJacRing, Q', Matrix.of_apply]
    rw [hmap_pd, hmap_pd, hpd, hev_id, hz_eq]
  exact ⟨Q', hQ'0, hmat ▸ hJdet⟩

/-- **Integer linear change of coordinates** for `n`-dimensional Khovanskii points:
given `A : Matrix (Fin n) (Fin n) ℤ` with `A.det ≠ 0` and `bstar = (A.map Int.cast) *ᵥ zstar`,
if `bstar` is a Khovanskii point over `M` then `zstar` is also a Khovanskii point over `M`. -/
theorem khovanskii_int_linTrans (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hAdet : A.det ≠ 0)
    (zstar bstar : Fin n → N)
    (hb : letI := mwField hN; bstar = (A.map (Int.cast : ℤ → N)) *ᵥ zstar)
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) n
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    ∃ Q' : Fin n → MvPolynomial (Fin (n + n)) M,
      (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n zstar)
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) zstar).det ≠ 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet
  -- Exponent shift `K i j := (Q i).totalDegree * ∑ l, (A l j).natAbs` guarantees non-negative `Y_j` exponents!
  let K : Fin n → Fin n → ℕ := fun i j => (Q i).totalDegree * ∑ l : Fin n, (A l j).natAbs
  let expY : Fin n → (Fin (n + n) →₀ ℕ) → Fin n → ℤ := fun i α j =>
    (K i j : ℤ) + ∑ l : Fin n, (α (Fin.natAdd n l) : ℤ) * A l j
  have hexpY_nn : ∀ (i : Fin n) (α : Fin (n + n) →₀ ℕ) (_ : α ∈ (Q i).support) (j : Fin n),
      0 ≤ expY i α j := by
    intro i α hα j
    dsimp only [expY, K]
    have hsum_le : ∑ l : Fin n, (α (Fin.natAdd n l) : ℤ) * (A l j).natAbs ≤
        ((Q i).totalDegree : ℤ) * ∑ l : Fin n, ((A l j).natAbs : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      have hαl : α (Fin.natAdd n l) ≤ (Q i).totalDegree := by
        have h1 := MvPolynomial.le_totalDegree hα
        have h2 : α (Fin.natAdd n l) ≤ Finsupp.sum α (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        exact le_trans h2 h1
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hαl) (Int.natCast_nonneg _)
    have hneg_le : -(∑ l : Fin n, (α (Fin.natAdd n l) : ℤ) * (A l j).natAbs) ≤
        ∑ l : Fin n, (α (Fin.natAdd n l) : ℤ) * A l j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have hA : -((A l j).natAbs : ℤ) ≤ A l j := by
        have := neg_abs_le (A l j); rwa [Int.abs_eq_natAbs] at this
      have h1 := mul_le_mul_of_nonneg_left hA (Int.natCast_nonneg (α (Fin.natAdd n l)))
      linarith
    push_cast at hsum_le hneg_le ⊢
    linarith
  let linX : Fin n → MvPolynomial (Fin (n + n)) M := fun l =>
    ∑ j : Fin n, (A l j : MvPolynomial (Fin (n + n)) M) * MvPolynomial.X (Fin.castAdd n j)
  let Q' : Fin n → MvPolynomial (Fin (n + n)) M := fun i =>
    ∑ α ∈ (Q i).support,
      MvPolynomial.C ((Q i).coeff α) *
      (∏ l : Fin n, (linX l) ^ (α (Fin.castAdd n l))) *
      (∏ j : Fin n, (MvPolynomial.X (Fin.natAdd n j)) ^ (expY i α j).toNat)
  -- Universal evaluation identity: `Q'_i(x, e^x) = (∏_j (e^{x j})^{K i j}) * Q_i(A x, e^{A x})`!
  let AN : Matrix (Fin n) (Fin n) N := A.map (Int.cast : ℤ → N)
  have hev_id : ∀ (i : Fin n) (x : Fin n → N),
      aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) =
      (∏ j : Fin n, (mExp (x j)) ^ (K i j)) *
        aeval (expLiftRing (mExp (M := N)) n (AN *ᵥ x))
          (MvPolynomial.map (embRingHom hM hN ι) (Q i)) := by
    intro i x
    have hlin_eval : ∀ l : Fin n,
        aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map (embRingHom hM hN ι) (linX l)) =
          (AN *ᵥ x) l := fun l => by
      dsimp only [linX, AN, Matrix.mulVec, dotProduct]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_intCast, MvPolynomial.map_X, MvPolynomial.aeval_X,
        expLiftRing, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Matrix.map_apply]
    have hexp_lin : ∀ l : Fin n, mExp ((AN *ᵥ x) l) = ∏ j : Fin n, (mExp (x j)) ^ (A l j) := fun l => by
      dsimp only [AN, Matrix.mulVec, dotProduct]
      rw [mw_exp_finset_sum hN]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Matrix.map_apply]
      exact mw_exp_zsmul hN (A l j) (x j)
    dsimp only [Q']
    rw [map_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum (Q i), map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp only [map_mul, map_prod, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.map_monomial,
      MvPolynomial.aeval_monomial]
    simp_rw [hlin_eval]
    -- Split `Finsupp.prod` on `Fin (n + n)` into `Fin.castAdd n` and `Fin.natAdd n`!
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_add]
    have hzpow_sum : ∀ {ι' : Type} (s : Finset ι') (a : N) (f : ι' → ℤ), a ≠ 0 →
        ∏ l ∈ s, a ^ f l = a ^ ∑ l ∈ s, f l := by
      intro ι' s a f ha
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add₀ ha]
    have hcast_prod : ∏ l : Fin n, expLiftRing (mExp (M := N)) n (AN *ᵥ x) (Fin.castAdd n l) ^ α (Fin.castAdd n l) =
        ∏ l : Fin n, ((AN *ᵥ x) l) ^ α (Fin.castAdd n l) :=
      Finset.prod_congr rfl fun l _ => by
        simp only [expLiftRing, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte]
    have hnat_prod : ∏ l : Fin n, expLiftRing (mExp (M := N)) n (AN *ᵥ x) (Fin.natAdd n l) ^ α (Fin.natAdd n l) =
        ∏ j : Fin n, (mExp (x j)) ^ (∑ l : Fin n, (α (Fin.natAdd n l) : ℤ) * A l j) := by
      have h1 : ∏ l : Fin n, expLiftRing (mExp (M := N)) n (AN *ᵥ x) (Fin.natAdd n l) ^ α (Fin.natAdd n l) =
          ∏ l : Fin n, ∏ j : Fin n, (mExp (x j)) ^ ((α (Fin.natAdd n l) : ℤ) * A l j) := by
        refine Finset.prod_congr rfl fun l _ => ?_
        have hlt : ¬((Fin.natAdd n l).1 < n) := by simp
        simp only [expLiftRing, dif_neg hlt]
        have hidx : (⟨(Fin.natAdd n l).1 - n, by omega⟩ : Fin n) = l := by ext; simp
        rw [hidx, hexp_lin l, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_natCast ((mExp (x j)) ^ A l j) (α (Fin.natAdd n l)), ← _root_.zpow_mul, mul_comm]
      rw [h1, Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact hzpow_sum (Finset.univ : Finset (Fin n)) (mExp (x j)) _ (ne_of_gt (mw_exp_pos hN (x j)))
    have hY_prod : ∏ j : Fin n, expLiftRing (mExp (M := N)) n x (Fin.natAdd n j) ^ (expY i α j).toNat =
        (∏ j : Fin n, (mExp (x j)) ^ (K i j)) *
          ∏ j : Fin n, (mExp (x j)) ^ (∑ l : Fin n, (α (Fin.natAdd n l) : ℤ) * A l j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hlt : ¬((Fin.natAdd n j).1 < n) := by simp
      simp only [expLiftRing, dif_neg hlt]
      have hidx : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin n) = j := by ext; simp
      rw [hidx, ← zpow_natCast (mExp (x j)) (expY i α j).toNat,
        ← zpow_natCast (mExp (x j)) (K i j),
        Int.toNat_of_nonneg (hexpY_nn i α hα j),
        ← zpow_add₀ (ne_of_gt (mw_exp_pos hN (x j)))]
    rw [hcast_prod, hnat_prod, hY_prod]
    change (embRingHom hM hN ι) ((Q i).coeff α) * (∏ l : Fin n, (AN *ᵥ x) l ^ α (Fin.castAdd n l)) *
        ((∏ j : Fin n, mExp (x j) ^ K i j) *
          ∏ j : Fin n, mExp (x j) ^ ∑ l : Fin n, ↑(α (Fin.natAdd n l)) * A l j) =
      (∏ j : Fin n, mExp (x j) ^ K i j) *
        ((embRingHom hM hN ι) ((Q i).coeff α) *
          ((∏ l : Fin n, (AN *ᵥ x) l ^ α (Fin.castAdd n l)) *
            ∏ j : Fin n, mExp (x j) ^ ∑ l : Fin n, ↑(α (Fin.natAdd n l)) * A l j))
    ring
  have hQ'0 : ∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n zstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0 := fun i => by
    rw [hev_id i zstar, ← hb, hQ0 i, mul_zero]
  -- Chain rule for `J_{Q'}(zstar)`:
  -- `J_{Q'}(zstar) i j = (∏_r (e^{zstar r})^{K i r}) * ∑_l J_Q(bstar) i l * (A l j : N)`!
  -- Prove this algebraically via `expPDerivRing` on `Q' i`!
  have hjac_entry : ∀ (i j : Fin n),
      expSysJacRing (mExp (M := N)) n (fun r => MvPolynomial.map (embRingHom hM hN ι) (Q' r)) zstar i j =
        (∏ r : Fin n, (mExp (zstar r)) ^ (K i r)) *
          ∑ l : Fin n, expSysJacRing (mExp (M := N)) n
            (fun r => MvPolynomial.map (embRingHom hM hN ι) (Q r)) bstar i l * (A l j : N) := by
    intro i j
    -- Direct algebraic differentiation of `Q' i` using `expPDerivRing n j`!
    -- Wait: for ANY `P = ∑ α ∈ (Q i).support, C c_α * ∏_l (linX l)^{α_l} * ∏_r Y_r^{e_r}`:
    -- `expPDerivRing n j` is a derivation (sum of `pderiv (castAdd n j)` and `Y_j * pderiv (natAdd n j)`)!
    -- Apply `expPDerivRing n j` term-by-term and evaluate at `zstar` (where `Q_i(bstar) = 0`, so the `K i j` term drops out!)
    let D_j : MvPolynomial (Fin (n + n)) N →ₗ[N] MvPolynomial (Fin (n + n)) N :=
      (MvPolynomial.pderiv (Fin.castAdd n j)).toLinearMap +
        (LinearMap.mulLeft N (MvPolynomial.X (Fin.natAdd n j))).comp
          (MvPolynomial.pderiv (Fin.natAdd n j)).toLinearMap
    have hDj_eq : ∀ f : MvPolynomial (Fin (n + n)) N, D_j f = expPDerivRing n j f := fun f => rfl
    have hDj_leib : ∀ f g : MvPolynomial (Fin (n + n)) N,
        D_j (f * g) = f * D_j g + g * D_j f := fun f g => by
      simp only [hDj_eq, expPDerivRing, Derivation.leibniz, smul_eq_mul]; ring
    have hDj_pow : ∀ (f : MvPolynomial (Fin (n + n)) N) (m : ℕ),
        D_j (f ^ m) = (m : MvPolynomial (Fin (n + n)) N) * f ^ (m - 1) * D_j f := fun f m => by
      induction m with
      | zero => simp [hDj_eq, expPDerivRing]
      | succ m ihm =>
          rw [pow_succ, hDj_leib, ihm, Nat.add_sub_cancel]
          cases m with
          | zero => simp
          | succ m' => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
    have hDj_C : ∀ a : N, D_j (MvPolynomial.C a) = 0 := fun a => by simp [hDj_eq, expPDerivRing]
    have hDj_Xcast : ∀ r : Fin n, D_j (MvPolynomial.X (Fin.castAdd n r)) = if r = j then 1 else 0 := fun r => by
      simp only [hDj_eq, expPDerivRing, MvPolynomial.pderiv_X, Pi.single_apply]
      have hne : Fin.castAdd n r ≠ Fin.natAdd n j := by
        intro h; have := congr_arg Fin.val h; simp at this; omega
      rw [if_neg hne, mul_zero, add_zero]
      by_cases hrj : r = j
      · subst hrj; simp
      · have hne2 : Fin.castAdd n r ≠ Fin.castAdd n j := fun h => hrj (Fin.castAdd_injective n n h)
        simp [hrj, hne2]
    have hDj_Xnat : ∀ r : Fin n,
        D_j (MvPolynomial.X (Fin.natAdd n r)) = if r = j then MvPolynomial.X (Fin.natAdd n j) else 0 := fun r => by
      simp only [hDj_eq, expPDerivRing, MvPolynomial.pderiv_X, Pi.single_apply]
      have hne : Fin.natAdd n r ≠ Fin.castAdd n j := by
        intro h; have := congr_arg Fin.val h; simp at this; omega
      rw [if_neg hne, zero_add]
      by_cases hrj : r = j
      · subst hrj; simp
      · have hne2 : Fin.natAdd n r ≠ Fin.natAdd n j := fun h => hrj (Fin.natAdd_injective n n h)
        simp [hrj]
    have hDj_prod : ∀ {ι' : Type} [DecidableEq ι'] (s : Finset ι') (f : ι' → MvPolynomial (Fin (n + n)) N),
        D_j (∏ k ∈ s, f k) = ∑ k ∈ s, (∏ k' ∈ s.erase k, f k') * D_j (f k) := by
      intro ι' _ s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [hDj_eq, expPDerivRing]
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, hDj_leib, ih, Finset.sum_insert ha, Finset.erase_insert ha,
            Finset.mul_sum]
          rw [add_comm (∑ i ∈ s, _)]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hka : k ≠ a := fun h => ha (h ▸ hk)
          have her : (insert a s).erase k = insert a (s.erase k) := Finset.erase_insert_of_ne hka.symm
          have ha_not : a ∉ s.erase k := fun h => ha (Finset.mem_of_mem_erase h)
          rw [her, Finset.prod_insert ha_not]; ring
    have hDj_linX : ∀ l : Fin n,
        D_j (MvPolynomial.map (embRingHom hM hN ι) (linX l)) = MvPolynomial.C (A l j : N) := fun l => by
      dsimp only [linX]
      rw [map_sum, map_sum]
      rw [Finset.sum_eq_single j]
      · simp only [map_mul, map_intCast, MvPolynomial.map_X]
        rw [show (A l j : MvPolynomial (Fin (n + n)) N) = MvPolynomial.C (A l j : N) from
          (map_intCast (MvPolynomial.C : N →+* MvPolynomial (Fin (n + n)) N) _).symm]
        rw [hDj_leib, hDj_C, mul_zero, add_zero, hDj_Xcast, if_pos rfl, mul_one]
      · intro r _ hrj
        simp only [map_mul, map_intCast, MvPolynomial.map_X]
        rw [show (A l r : MvPolynomial (Fin (n + n)) N) = MvPolynomial.C (A l r : N) from
          (map_intCast (MvPolynomial.C : N →+* MvPolynomial (Fin (n + n)) N) _).symm]
        rw [hDj_leib, hDj_C, mul_zero, add_zero, hDj_Xcast, if_neg hrj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    -- Evaluate `D_j (map ι (Q' i))` at `zstar`!
    let evZ : MvPolynomial (Fin (n + n)) N →ₐ[N] N := aeval (expLiftRing (mExp (M := N)) n zstar)
    let evB : MvPolynomial (Fin (n + n)) N →ₐ[N] N := aeval (expLiftRing (mExp (M := N)) n bstar)
    have hlinZ : ∀ l : Fin n, evZ (MvPolynomial.map (embRingHom hM hN ι) (linX l)) = bstar l := fun l => by
      rw [hb]; dsimp only [evZ, linX, Matrix.mulVec, dotProduct]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_mul, map_intCast, MvPolynomial.map_X, MvPolynomial.aeval_X,
        expLiftRing, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Matrix.map_apply]
    have hexp_b : ∀ l : Fin n, mExp (bstar l) = ∏ r : Fin n, (mExp (zstar r)) ^ (A l r) := fun l => by
      rw [hb]; dsimp only [Matrix.mulVec, dotProduct]
      rw [mw_exp_finset_sum hN]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [Matrix.map_apply]; exact mw_exp_zsmul hN (A l r) (zstar r)
    have hterm_id : ∀ α ∈ (Q i).support,
        evZ (D_j (MvPolynomial.map (embRingHom hM hN ι)
          (MvPolynomial.C ((Q i).coeff α) *
            (∏ l : Fin n, (linX l) ^ (α (Fin.castAdd n l))) *
            (∏ r : Fin n, (MvPolynomial.X (Fin.natAdd n r)) ^ (expY i α r).toNat)))) =
        (∏ r : Fin n, (mExp (zstar r)) ^ (K i r)) *
          ((K i j : N) * evB (MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α))) +
           ∑ l : Fin n, (A l j : N) *
             evB (expPDerivRing n l (MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α))))) := by
      intro α hα
      simp only [map_mul, map_prod, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
      rw [hDj_leib, hDj_leib, hDj_C, mul_zero, add_zero]
      -- Now evaluate at `evZ`:
      simp only [map_add, map_mul, map_prod, map_pow, MvPolynomial.aeval_C]
      rw [hDj_prod, hDj_prod, map_sum, map_sum]
      have hexpLift_nat : ∀ (x : Fin n → N) (r : Fin n),
          expLiftRing (mExp (M := N)) n x (Fin.natAdd n r) = mExp (x r) := fun x r => by
        have hlt : ¬((Fin.natAdd n r).1 < n) := by simp
        have hidx : (⟨(Fin.natAdd n r).1 - n, by omega⟩ : Fin n) = r := by ext; simp
        simp only [expLiftRing, hlt, ↓reduceDIte, hidx]
      -- Simplify the `Y` product derivative (only `r = j` survives!):
      have hY_deriv :
          ∑ r : Fin n, evZ ((∏ r' ∈ Finset.univ.erase r,
              MvPolynomial.X (Fin.natAdd n r') ^ (expY i α r').toNat) *
            D_j (MvPolynomial.X (Fin.natAdd n r) ^ (expY i α r).toNat)) =
          ((expY i α j : ℤ) : N) * ∏ r : Fin n, (mExp (zstar r)) ^ (expY i α r) := by
        rw [Finset.sum_eq_single j]
        · rw [hDj_pow, hDj_Xnat, if_pos rfl]
          simp only [evZ, map_mul, map_prod, map_pow, map_natCast, MvPolynomial.aeval_X]
          simp_rw [hexpLift_nat]
          have hnn := hexpY_nn i α hα j
          have hcast : ((expY i α j).toNat : N) = ((expY i α j : ℤ) : N) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [hcast]
          have hprod_j : ∏ r : Fin n, (mExp (zstar r)) ^ (expY i α r) =
              (mExp (zstar j)) ^ (expY i α j) *
                ∏ r' ∈ Finset.univ.erase j, (mExp (zstar r')) ^ (expY i α r') :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
          have hprod_er : ∏ r' ∈ Finset.univ.erase j, (mExp (zstar r')) ^ (expY i α r').toNat =
              ∏ r' ∈ Finset.univ.erase j, (mExp (zstar r')) ^ (expY i α r') :=
            Finset.prod_congr rfl fun r' _ => by
              rw [← zpow_natCast, Int.toNat_of_nonneg (hexpY_nn i α hα r')]
          rw [hprod_er, hprod_j]
          cases he : (expY i α j).toNat with
          | zero =>
              have he0 : expY i α j = 0 := by omega
              rw [he0]; simp
          | succ m =>
              have he_eq : expY i α j = (m + 1 : ℕ) := by omega
              rw [Nat.add_sub_cancel, he_eq, zpow_natCast, pow_succ]
              ring
        · intro r _ hrj
          rw [hDj_pow, hDj_Xnat, if_neg hrj, mul_zero, mul_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      -- Simplify the `X` product derivative:
      have hX_deriv :
          ∑ l : Fin n, evZ ((∏ l' ∈ Finset.univ.erase l,
              MvPolynomial.map (embRingHom hM hN ι) (linX l') ^ α (Fin.castAdd n l')) *
            D_j (MvPolynomial.map (embRingHom hM hN ι) (linX l) ^ α (Fin.castAdd n l))) =
          ∑ l : Fin n, (A l j : N) * ((α (Fin.castAdd n l) : N) * (bstar l) ^ (α (Fin.castAdd n l) - 1) *
            ∏ l' ∈ Finset.univ.erase l, (bstar l') ^ (α (Fin.castAdd n l'))) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hDj_pow, hDj_linX]
        simp only [map_mul, map_prod, map_pow, map_natCast]
        have hC : evZ (MvPolynomial.C (A l j : N)) = (A l j : N) := by
          simp [evZ]
        rw [hC]
        simp_rw [hlinZ]
        ring
      have hY_val : ∏ r : Fin n, evZ (MvPolynomial.X (Fin.natAdd n r)) ^ (expY i α r).toNat =
          (∏ r : Fin n, (mExp (zstar r)) ^ (K i r)) *
            ∏ l : Fin n, (mExp (bstar l)) ^ (α (Fin.natAdd n l)) := by
        have hY_ev : ∀ r : Fin n, evZ (MvPolynomial.X (Fin.natAdd n r)) = mExp (zstar r) := fun r => by
          simp only [evZ, MvPolynomial.aeval_X]; exact hexpLift_nat zstar r
        simp_rw [hY_ev]
        have h1 : ∏ r : Fin n, (mExp (zstar r)) ^ (expY i α r).toNat =
            (∏ r : Fin n, (mExp (zstar r)) ^ (K i r)) *
              ∏ r : Fin n, (mExp (zstar r)) ^ (∑ l : Fin n, (α (Fin.natAdd n l) : ℤ) * A l r) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← zpow_natCast (mExp (zstar r)) (expY i α r).toNat, Int.toNat_of_nonneg (hexpY_nn i α hα r),
            ← zpow_natCast (mExp (zstar r)) (K i r), ← zpow_add₀ (ne_of_gt (mw_exp_pos hN (zstar r)))]
        rw [h1]; congr 1
        have h2 : ∏ l : Fin n, (mExp (bstar l)) ^ (α (Fin.natAdd n l)) =
            ∏ l : Fin n, ∏ r : Fin n, (mExp (zstar r)) ^ ((α (Fin.natAdd n l) : ℤ) * A l r) := by
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [hexp_b l, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← zpow_natCast ((mExp (zstar r)) ^ A l r), ← _root_.zpow_mul, mul_comm]
        rw [h2, Finset.prod_comm]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hzpow_sum : ∀ (s : Finset (Fin n)) (a : N) (f : Fin n → ℤ), a ≠ 0 →
            ∏ l ∈ s, a ^ f l = a ^ ∑ l ∈ s, f l := by
          intro s a f ha
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add₀ ha]
        exact (hzpow_sum Finset.univ (mExp (zstar r)) _ (ne_of_gt (mw_exp_pos hN (zstar r)))).symm
      have hY_val2 : ∏ r : Fin n, (mExp (zstar r)) ^ (expY i α r) =
          (∏ r : Fin n, (mExp (zstar r)) ^ (K i r)) *
            ∏ l : Fin n, (mExp (bstar l)) ^ (α (Fin.natAdd n l)) := by
        rw [← hY_val]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hY_ev : evZ (MvPolynomial.X (Fin.natAdd n r)) = mExp (zstar r) := by
          simp only [evZ, MvPolynomial.aeval_X]; exact hexpLift_nat zstar r
        rw [hY_ev, ← zpow_natCast, Int.toNat_of_nonneg (hexpY_nn i α hα r)]
      have hmon_B : evB (MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α))) =
          embRingHom hM hN ι ((Q i).coeff α) *
            (∏ l : Fin n, (bstar l) ^ (α (Fin.castAdd n l))) *
            (∏ l : Fin n, (mExp (bstar l)) ^ (α (Fin.natAdd n l))) := by
        dsimp only [evB]
        rw [MvPolynomial.aeval_monomial,
          Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_add]
        have h1 : ∏ l : Fin n, expLiftRing (mExp (M := N)) n bstar (Fin.castAdd n l) ^ α (Fin.castAdd n l) =
            ∏ l : Fin n, (bstar l) ^ α (Fin.castAdd n l) :=
          Finset.prod_congr rfl fun l _ => by simp [expLiftRing]
        have h2 : ∏ l : Fin n, expLiftRing (mExp (M := N)) n bstar (Fin.natAdd n l) ^ α (Fin.natAdd n l) =
            ∏ l : Fin n, (mExp (bstar l)) ^ α (Fin.natAdd n l) :=
          Finset.prod_congr rfl fun l _ => by rw [hexpLift_nat]
        rw [h1, h2]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
      have hpd_mon_B : ∀ l : Fin n,
          evB (expPDerivRing n l (MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α)))) =
          embRingHom hM hN ι ((Q i).coeff α) * (
            ((α (Fin.castAdd n l) : N) * (bstar l) ^ (α (Fin.castAdd n l) - 1) *
              ∏ l' ∈ Finset.univ.erase l, (bstar l') ^ (α (Fin.castAdd n l'))) *
              (∏ r : Fin n, (mExp (bstar r)) ^ (α (Fin.natAdd n r))) +
            ((α (Fin.natAdd n l) : N) *
              (∏ r : Fin n, (bstar r) ^ (α (Fin.castAdd n r))) *
              (∏ r : Fin n, (mExp (bstar r)) ^ (α (Fin.natAdd n r))))) := fun l => by
        dsimp only [evB, expPDerivRing]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_monomial,
          MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
        rw [hexpLift_nat]
        -- Term 1: `pderiv (castAdd n l)`:
        have ht1 : Finsupp.prod (α - Finsupp.single (Fin.castAdd n l) 1)
            (fun k e => expLiftRing (mExp (M := N)) n bstar k ^ e) =
            ((bstar l) ^ (α (Fin.castAdd n l) - 1) *
              ∏ l' ∈ Finset.univ.erase l, (bstar l') ^ (α (Fin.castAdd n l'))) *
            (∏ r : Fin n, (mExp (bstar r)) ^ (α (Fin.natAdd n r))) := by
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_add]
          congr 1
          · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
            congr 1
            · simp [expLiftRing]
            · refine Finset.prod_congr rfl fun l' hl' => ?_
              have hne : Fin.castAdd n l' ≠ Fin.castAdd n l :=
                fun h => (Finset.mem_erase.mp hl').1 (Fin.castAdd_injective n n h)
              simp [expLiftRing, Finsupp.single_apply, hne.symm]
          · refine Finset.prod_congr rfl fun r _ => ?_
            have hne : Fin.natAdd n r ≠ Fin.castAdd n l := by
              intro h; have := congr_arg Fin.val h; simp at this; omega
            rw [hexpLift_nat]
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hne.symm, Nat.sub_zero]
        -- Term 2: `mExp (bstar l) * pderiv (natAdd n l)`:
        have ht2 : mExp (bstar l) * (embRingHom hM hN ι ((Q i).coeff α) * (α (Fin.natAdd n l) : N) *
            Finsupp.prod (α - Finsupp.single (Fin.natAdd n l) 1)
              (fun k e => expLiftRing (mExp (M := N)) n bstar k ^ e)) =
            embRingHom hM hN ι ((Q i).coeff α) * (α (Fin.natAdd n l) : N) *
              (∏ r : Fin n, (bstar r) ^ (α (Fin.castAdd n r))) *
              (∏ r : Fin n, (mExp (bstar r)) ^ (α (Fin.natAdd n r))) := by
          cases hαl : α (Fin.natAdd n l) with
          | zero => simp
          | succ m =>
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_add]
              have h1 : ∏ r : Fin n, expLiftRing (mExp (M := N)) n bstar (Fin.castAdd n r) ^
                  ((α - Finsupp.single (Fin.natAdd n l) 1 : Fin (n + n) →₀ ℕ) (Fin.castAdd n r)) =
                  ∏ r : Fin n, (bstar r) ^ (α (Fin.castAdd n r)) :=
                Finset.prod_congr rfl fun r _ => by
                  have hne : l.addNat n ≠ Fin.castAdd n r := by
                    intro h; have := congr_arg Fin.val h; simp at this; omega
                  simp [expLiftRing, Finsupp.single_apply, hne]
              have h2 : mExp (bstar l) * ∏ r : Fin n, expLiftRing (mExp (M := N)) n bstar (Fin.natAdd n r) ^
                  ((α - Finsupp.single (Fin.natAdd n l) 1 : Fin (n + n) →₀ ℕ) (Fin.natAdd n r)) =
                  ∏ r : Fin n, (mExp (bstar r)) ^ (α (Fin.natAdd n r)) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
                  ← Finset.mul_prod_erase Finset.univ (fun r => (mExp (bstar r)) ^ (α (Fin.natAdd n r)))
                    (Finset.mem_univ l), ← mul_assoc]
                congr 1
                · rw [hexpLift_nat]
                  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hαl, Nat.add_sub_cancel]
                  rw [pow_succ']
                · refine Finset.prod_congr rfl fun r hr => ?_
                  have hne : Fin.natAdd n r ≠ Fin.natAdd n l :=
                    fun h => (Finset.mem_erase.mp hr).1 (Fin.natAdd_injective n n h)
                  rw [hexpLift_nat]
                  simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hne.symm, Nat.sub_zero]
              rw [h1]
              calc mExp (bstar l) * (embRingHom hM hN ι ((Q i).coeff α) * ((m + 1 : ℕ) : N) *
                    ((∏ r : Fin n, bstar r ^ α (Fin.castAdd n r)) *
                      ∏ r : Fin n, expLiftRing (mExp (M := N)) n bstar (Fin.natAdd n r) ^
                        ((α - Finsupp.single (Fin.natAdd n l) 1 : Fin (n + n) →₀ ℕ) (Fin.natAdd n r))))
                  = embRingHom hM hN ι ((Q i).coeff α) * ((m + 1 : ℕ) : N) *
                      (∏ r : Fin n, bstar r ^ α (Fin.castAdd n r)) *
                      (mExp (bstar l) * ∏ r : Fin n, expLiftRing (mExp (M := N)) n bstar (Fin.natAdd n r) ^
                        ((α - Finsupp.single (Fin.natAdd n l) 1 : Fin (n + n) →₀ ℕ) (Fin.natAdd n r))) := by ring
                _ = _ := by rw [h2]
        rw [ht1, ht2]; ring
      have hC_ev : evZ (MvPolynomial.C (embRingHom hM hN ι ((Q i).coeff α))) =
          embRingHom hM hN ι ((Q i).coeff α) := by simp [evZ]
      rw [hY_deriv, hX_deriv, hY_val, hY_val2, hmon_B, hC_ev]
      simp_rw [hlinZ, hpd_mon_B]
      have hexpY_cast : ((expY i α j : ℤ) : N) =
          (K i j : N) + ∑ l : Fin n, (α (Fin.natAdd n l) : N) * (A l j : N) := by
        dsimp only [expY]; push_cast; rfl
      rw [hexpY_cast]
      set Cα : N := embRingHom hM hN ι ((Q i).coeff α)
      set Xα : N := ∏ l : Fin n, (bstar l) ^ (α (Fin.castAdd n l))
      set Yα : N := ∏ l : Fin n, (mExp (bstar l)) ^ (α (Fin.natAdd n l))
      set SK : N := ∏ r : Fin n, (mExp (zstar r)) ^ (K i r)
      have h1 : (Cα * Xα) * (((K i j : N) + ∑ l : Fin n, (α (Fin.natAdd n l) : N) * (A l j : N)) * (SK * Yα)) =
          SK * (K i j : N) * (Cα * Xα * Yα) +
            ∑ l : Fin n, SK * ((A l j : N) * (Cα * ((α (Fin.natAdd n l) : N) * Xα * Yα))) := by
        rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ => by ring
      have h2 : (SK * Yα) * (Cα * ∑ l : Fin n, (A l j : N) * ((α (Fin.castAdd n l) : N) *
            (bstar l) ^ (α (Fin.castAdd n l) - 1) * ∏ l' ∈ Finset.univ.erase l, (bstar l') ^ (α (Fin.castAdd n l')))) =
          ∑ l : Fin n, SK * ((A l j : N) * (Cα * (((α (Fin.castAdd n l) : N) *
            (bstar l) ^ (α (Fin.castAdd n l) - 1) * ∏ l' ∈ Finset.univ.erase l, (bstar l') ^ (α (Fin.castAdd n l'))) * Yα))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      have h3 : SK * ((K i j : N) * (Cα * Xα * Yα) +
            ∑ l : Fin n, (A l j : N) * (Cα * (((α (Fin.castAdd n l) : N) *
              (bstar l) ^ (α (Fin.castAdd n l) - 1) * ∏ l' ∈ Finset.univ.erase l, (bstar l') ^ (α (Fin.castAdd n l'))) * Yα +
              (α (Fin.natAdd n l) : N) * Xα * Yα))) =
          SK * (K i j : N) * (Cα * Xα * Yα) +
            (∑ l : Fin n, SK * ((A l j : N) * (Cα * (((α (Fin.castAdd n l) : N) *
              (bstar l) ^ (α (Fin.castAdd n l) - 1) * ∏ l' ∈ Finset.univ.erase l, (bstar l') ^ (α (Fin.castAdd n l'))) * Yα)))) +
            (∑ l : Fin n, SK * ((A l j : N) * (Cα * ((α (Fin.natAdd n l) : N) * Xα * Yα)))) := by
        rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ => by ring
      rw [h1, h2, h3]; ring
    -- Now sum `hterm_id` over `α ∈ (Q i).support` and use `Q_i(bstar) = 0`!
    simp only [expSysJacRing, Matrix.of_apply]
    change evZ (D_j (MvPolynomial.map (embRingHom hM hN ι) (Q' i))) = _
    dsimp only [Q']
    rw [map_sum, map_sum, map_sum]
    rw [Finset.sum_congr rfl hterm_id, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hQ0_sum : ∑ α ∈ (Q i).support, evB (MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α))) = 0 := by
      have h1 : MvPolynomial.map (embRingHom hM hN ι) (Q i) =
          ∑ α ∈ (Q i).support, MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α)) := by
        conv_lhs => rw [MvPolynomial.as_sum (Q i), map_sum]
        exact Finset.sum_congr rfl fun α _ => MvPolynomial.map_monomial _ _ _
      rw [← map_sum, ← h1]; exact hQ0 i
    rw [hQ0_sum, mul_zero, zero_add]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    congr 1
    have hmap_sum : MvPolynomial.map (embRingHom hM hN ι) (Q i) =
        ∑ α ∈ (Q i).support, MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α)) := by
      conv_lhs => rw [MvPolynomial.as_sum (Q i), map_sum]
      exact Finset.sum_congr rfl fun α _ => MvPolynomial.map_monomial _ _ _
    have hpd_sum : expPDerivRing n l (MvPolynomial.map (embRingHom hM hN ι) (Q i)) =
        ∑ α ∈ (Q i).support, expPDerivRing n l (MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α))) := by
      rw [hmap_sum]; simp only [expPDerivRing, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    change ∑ α ∈ (Q i).support, evB (expPDerivRing n l (MvPolynomial.monomial α (embRingHom hM hN ι ((Q i).coeff α)))) =
      evB (expPDerivRing n l (MvPolynomial.map (embRingHom hM hN ι) (Q i)))
    rw [hpd_sum, map_sum]
  -- `J_{Q'}(zstar) = diagonal(scale) * J_Q(bstar) * AN`, so `det ≠ 0`!
  let scale : Fin n → N := fun i => ∏ r : Fin n, (mExp (zstar r)) ^ (K i r)
  have hmat : expSysJacRing (mExp (M := N)) n (fun r => MvPolynomial.map (embRingHom hM hN ι) (Q' r)) zstar =
      Matrix.diagonal scale *
        (expSysJacRing (mExp (M := N)) n (fun r => MvPolynomial.map (embRingHom hM hN ι) (Q r)) bstar * AN) := by
    ext i j
    rw [hjac_entry i j, Matrix.diagonal_mul, Matrix.mul_apply]
    rfl
  refine ⟨Q', hQ'0, ?_⟩
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hscale_ne : ∏ i : Fin n, scale i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (ne_of_gt (mw_exp_pos hN (zstar r)))
  have hAN_det : AN.det ≠ 0 := by
    change ((Int.castRingHom N).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hAdet
  exact mul_ne_zero hscale_ne (mul_ne_zero hJdet hAN_det)

/-- **General `n`-dimensional boundedness alignment**:
Given an `n`-dimensional Khovanskii point `bstar : Fin n → N` over `M` with NOT all `bstar i ∈ V`,
there exist `m, k : ℕ` (`m + k = n`, `1 ≤ m`, `1 ≤ k`), an invertible integer matrix `A`, and an
`n`-dimensional Khovanskii point `zstar : Fin n → N` over `M` with `bstar = (A.map Int.cast) *ᵥ zstar`
such that:
- `zstar 0, ..., zstar (m-1)` are `ℚ`-linearly independent modulo `V`,
- `zstar m, ..., zstar (n-1) ∈ V`! -/
theorem khovanskii_align_bounded (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ} (bstar : Fin n → N)
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) n
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    (∃ i : Fin n, bstar i ∉ convexHullSubring hM hN ι) →
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m < n) (A : Matrix (Fin n) (Fin n) ℤ) (_ : A.det ≠ 0)
      (zstar : Fin n → N) (Q' : Fin n → MvPolynomial (Fin (n + n)) M),
      bstar = (A.map (Int.cast : ℤ → N)) *ᵥ zstar ∧
      (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n zstar)
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) zstar).det ≠ 0 ∧
      (∀ q : Fin m → ℚ, (∑ j : Fin m, (q j : N) * zstar ⟨j.1, by omega⟩) ∈ convexHullSubring hM hN ι → q = 0) ∧
      (∀ j : Fin n, m ≤ j.1 → zstar j ∈ convexHullSubring hM hN ι) := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet ⟨i₀, hi₀_notV⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i₀))
  -- Define the `ℚ`-subspace `W := { q : Fin n → ℚ | ∑ i, q i * bstar i ∈ V } ⊆ (Fin n → ℚ)`:
  let W : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { q : Fin n → ℚ | ∑ i : Fin n, (q i : N) * bstar i ∈ convexHullSubring hM hN ι }
      zero_mem' := by simp [(convexHullSubring hM hN ι).zero_mem]
      add_mem' := fun {q₁ q₂} h₁ h₂ => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
        exact (convexHullSubring hM hN ι).add_mem h₁ h₂
      smul_mem' := fun r {q} hq => by
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
        have hrV : (r : N) ∈ convexHullSubring hM hN ι := by
          have : (r : N) = embRingHom hM hN ι (r : M) := by rw [map_ratCast]
          rw [this]; exact emb_mem_convexHull hM hN ι _
        exact (convexHullSubring hM hN ι).mul_mem hrV hq }
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    apply khovanskii_not_all_unbounded hM hN ι hn_pos bstar Q hQ0 hJdet
    intro q hq
    have hmem : q ∈ W := hq
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    let e0 : Fin n → ℚ := Pi.single i₀ (1 : ℚ)
    have hmem : e0 ∈ W := htop ▸ Submodule.mem_top
    have hsum : ∑ i : Fin n, (e0 i : N) * bstar i = bstar i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [e0]
      · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    exact hi₀_notV (hsum ▸ hmem)
  let k : ℕ := Module.finrank ℚ W
  have hk_pos : 1 ≤ k := by
    have : 0 < Module.finrank ℚ W := Module.finrank_pos_iff_exists_ne_zero.mpr (by
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot with ⟨w, hw, hne⟩
      exact ⟨⟨w, hw⟩, fun h => hne (congr_arg Subtype.val h)⟩)
    omega
  have hk_lt : k < n := by
    have hle : k ≤ n := by
      have := Submodule.finrank_le W
      simpa [Module.finrank_fin_fun] using this
    by_contra hge
    have heq : Module.finrank ℚ W = Module.finrank ℚ (Fin n → ℚ) := by
      simp [Module.finrank_fin_fun]; omega
    exact hW_ne_top (Submodule.eq_top_of_finrank_eq heq)
  let m : ℕ := n - k
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < n := by omega
  -- Pick a `ℚ`-basis `bW` of `W` (`Fin k`) and extend it to a `ℚ`-basis `bAll` of `Fin n → ℚ`!
  -- Specifically, pick a complement `U` of `W` (`U ⊔ W = ⊤`, `U ⊓ W = ⊥`), with `finrank U = m`,
  -- basis `bU : Fin m → U` and `bW : Fin k → W`, and assemble `B : Matrix (Fin n) (Fin n) ℚ` whose
  -- rows `0..m-1` are `bU` and rows `m..n-1` are `bW`!
  obtain ⟨U, hUW⟩ := Submodule.exists_isCompl W
  have hU_dim : Module.finrank ℚ U = m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUW
    rw [Module.finrank_fin_fun] at hsum
    omega
  let eU : Module.Basis (Fin m) ℚ U := (Module.finBasis ℚ U).reindex (finCongr hU_dim)
  let eW : Module.Basis (Fin k) ℚ W := Module.finBasis ℚ W
  -- Rows of `B : Matrix (Fin n) (Fin n) ℚ`:
  let B : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i =>
    if h : i.1 < m then (eU ⟨i.1, h⟩).1 else (eW ⟨i.1 - m, by omega⟩).1
  have hB_li : LinearIndependent ℚ (fun i : Fin n => B i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ i : Fin m, c ⟨i.1, by omega⟩ • (eU i).1) +
        (∑ j : Fin k, c ⟨m + j.1, by omega⟩ • (eW j).1) = 0 := by
      rw [← hc]
      have h1 : ∑ i : Fin n, c i • B i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), c i • B i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.1 < m), c i • B i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.1 < m) _).symm
      rw [h1]
      congr 1
      · refine Finset.sum_nbij (fun i : Fin m => (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro i _
          have hrow : B ⟨i.1, by omega⟩ = (eU i).1 := by
            ext t; simp only [B, Matrix.of_apply, i.2, ↓reduceDIte]
          rw [hrow]
      · refine Finset.sum_nbij (fun j : Fin k => (⟨m + j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact ⟨⟨i.1 - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp; omega)⟩
        · intro j _
          have hnot : ¬(m + j.1 < m) := by omega
          have hfin : (⟨m + j.1 - m, by omega⟩ : Fin k) = j :=
            Fin.ext (Nat.add_sub_cancel_left m j.1)
          have hrow : B ⟨m + j.1, by omega⟩ = (eW j).1 := by
            ext t; simp only [B, Matrix.of_apply, hnot, ↓reduceDIte, hfin]
          rw [hrow]
    have hU_mem : ∑ i : Fin m, c ⟨i.1, by omega⟩ • (eU i).1 ∈ U :=
      U.sum_mem fun i _ => U.smul_mem _ (eU i).2
    have hW_mem : ∑ j : Fin k, c ⟨m + j.1, by omega⟩ • (eW j).1 ∈ W :=
      W.sum_mem fun j _ => W.smul_mem _ (eW j).2
    have hU0 : ∑ i : Fin m, c ⟨i.1, by omega⟩ • (eU i).1 = 0 := by
      have hneg : ∑ i : Fin m, c ⟨i.1, by omega⟩ • (eU i).1 = -(∑ j : Fin k, c ⟨m + j.1, by omega⟩ • (eW j).1) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hmemW : ∑ i : Fin m, c ⟨i.1, by omega⟩ • (eU i).1 ∈ W := hneg ▸ W.neg_mem hW_mem
      have hinf : ∑ i : Fin m, c ⟨i.1, by omega⟩ • (eU i).1 ∈ W ⊓ U := ⟨hmemW, hU_mem⟩
      rwa [hUW.inf_eq_bot, Submodule.mem_bot] at hinf
    have hW0 : ∑ j : Fin k, c ⟨m + j.1, by omega⟩ • (eW j).1 = 0 := by
      rw [hU0, zero_add] at hsplit; exact hsplit
    have hcU : ∀ i : Fin m, c ⟨i.1, by omega⟩ = 0 := by
      have h0 : ∑ i : Fin m, c ⟨i.1, by omega⟩ • eU i = 0 := Subtype.ext (by simpa using hU0)
      exact Fintype.linearIndependent_iff.mp eU.linearIndependent _ h0
    have hcW : ∀ j : Fin k, c ⟨m + j.1, by omega⟩ = 0 := by
      have h0 : ∑ j : Fin k, c ⟨m + j.1, by omega⟩ • eW j = 0 := Subtype.ext (by simpa using hW0)
      exact Fintype.linearIndependent_iff.mp eW.linearIndependent _ h0
    intro i
    by_cases hi : i.1 < m
    · exact hcU ⟨i.1, hi⟩
    · have := hcW ⟨i.1 - m, by omega⟩
      convert this using 2; ext; dsimp; omega
  have hBdet : B.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hc_ne; funext i
    exact Fintype.linearIndependent_iff.mp hB_li c (by
      ext j; simpa [Matrix.vecMul, dotProduct] using congr_fun hc0 j) i
  -- Invert `B` over `ℚ`: `C := B⁻¹` satisfies `B * C = 1`, `C.det ≠ 0`!
  -- Clear denominators of `C` by `D := ∏ i, ∏ j, (C i j).den` (`D ≥ 1`):
  -- Let `A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ((D : ℚ) * C i j).num`!
  -- Then `(A.map Int.cast : Matrix _ _ ℚ) = (D : ℚ) • C`, so `B * A = D • 1`, and setting
  -- `zstar := (1 / D) • (B.map Rat.cast *ᵥ bstar)` gives:
  -- 1. `(A.map Int.cast) *ᵥ zstar = (D • C) *ᵥ ((1/D) • B *ᵥ bstar) = (C * B) *ᵥ bstar = bstar`!
  -- 2. For `j ≥ m`: `zstar j = (1/D) * (B j ⬝ bstar) ∈ V` since `B j ∈ W`!
  -- 3. For `q : Fin m → ℚ`: `∑ j < m, q j * zstar j = (1/D) * ((∑ j < m, q j • eU j) ⬝ bstar) ∈ V`
  --    implies `∑ j < m, q j • eU j ∈ U ⊓ W = ⊥`, hence `q = 0`!
  let Cmat : Matrix (Fin n) (Fin n) ℚ := B⁻¹
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  have hBC : B * Cmat = 1 := Matrix.mul_nonsing_inv B hBunit
  have hCB : Cmat * B = 1 := Matrix.nonsing_inv_mul B hBunit
  let D : ℕ := ∏ i : Fin n, ∏ j : Fin n, (Cmat i j).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (Cmat i j).pos
  have hD_ne_Q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hD_ne_N : (D : N) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hdiv : ∀ i j : Fin n, (Cmat i j).den ∣ D := fun i j =>
    dvd_trans (Finset.dvd_prod_of_mem (fun j' => (Cmat i j').den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i' => ∏ j' : Fin n, (Cmat i' j').den) (Finset.mem_univ i))
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (Cmat i j).num * ((D / (Cmat i j).den : ℕ) : ℤ)
  have hAQ : A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • Cmat := by
    ext i j
    simp only [A, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hden_ne : ((Cmat i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Cmat i j).pos)
    have hmul : (((D / (Cmat i j).den : ℕ) : ℚ)) * ((Cmat i j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdiv i j)
    have hnum := Rat.num_div_den (Cmat i j)
    calc (((Cmat i j).num * ((D / (Cmat i j).den : ℕ) : ℤ) : ℤ) : ℚ)
        = ((Cmat i j).num : ℚ) * ((D / (Cmat i j).den : ℕ) : ℚ) := by push_cast; rfl
      _ = ((D / (Cmat i j).den : ℕ) : ℚ) * ((Cmat i j).den : ℚ) *
          (((Cmat i j).num : ℚ) / ((Cmat i j).den : ℚ)) := by field_simp
      _ = (D : ℚ) * Cmat i j := by rw [hmul, hnum]
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hQ0 : (A.map (Int.cast : ℤ → ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix A).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    rw [hAQ, Matrix.det_smul, Fintype.card_fin] at hQ0
    have hCdet : Cmat.det ≠ 0 := by
      intro hC0; have := congr_arg Matrix.det hBC
      rw [Matrix.det_mul, Matrix.det_one, hC0, mul_zero] at this
      exact one_ne_zero this.symm
    exact mul_ne_zero (pow_ne_zero n hD_ne_Q) hCdet hQ0
  let BN : Matrix (Fin n) (Fin n) N := B.map (Rat.cast : ℚ → N)
  let AN : Matrix (Fin n) (Fin n) N := A.map (Int.cast : ℤ → N)
  have hAB_N : AN * BN = (D : N) • (1 : Matrix (Fin n) (Fin n) N) := by
    have h1 : (A.map (Int.cast : ℤ → ℚ)) * B = (D : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      rw [hAQ, Matrix.smul_mul, hCB]
    have hmap := congr_arg (Matrix.map · (Rat.cast : ℚ → N)) h1
    ext i j
    have hij := congr_fun (congr_fun hmap i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
    convert hij using 1
    · rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [AN, BN]
    · split_ifs <;> simp
  let zstar : Fin n → N := fun i => (D : N)⁻¹ * (BN *ᵥ bstar) i
  have hb_eq : bstar = AN *ᵥ zstar := by
    have h1 : AN *ᵥ zstar = (D : N)⁻¹ • (AN *ᵥ (BN *ᵥ bstar)) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, zstar]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Matrix.mulVec_mulVec, hAB_N]
    ext i
    simp only [Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hD_ne_N, one_mul]
  obtain ⟨Q', hQ'0, hQ'J⟩ := khovanskii_int_linTrans hM hN ι A hAdet zstar bstar hb_eq Q hQ0 hJdet
  have hDinv_V : (D : N)⁻¹ ∈ convexHullSubring hM hN ι := by
    have : (D : N)⁻¹ = embRingHom hM hN ι ((D : M)⁻¹) := by rw [map_inv₀, map_natCast]
    rw [this]; exact emb_mem_convexHull hM hN ι _
  refine ⟨m, hm_pos, hm_lt, A, hAdet, zstar, Q', hb_eq, hQ'0, hQ'J, ?_, ?_⟩
  · -- `zstar 0..m-1` are `ℚ`-linearly independent mod `V`:
    intro q hqV
    have hD_V : (D : N) ∈ convexHullSubring hM hN ι := natCast_mem _ D
    have hmulV := (convexHullSubring hM hN ι).mul_mem hD_V hqV
    let v : Fin n → ℚ := ∑ j : Fin m, q j • (eU j).1
    have hvU : v ∈ U := U.sum_mem fun j _ => U.smul_mem _ (eU j).2
    have hv_sum : ∑ i : Fin n, (v i : N) * bstar i =
        (D : N) * ∑ j : Fin m, (q j : N) * zstar ⟨j.1, by omega⟩ := by
      rw [Finset.mul_sum]
      have hrhs : ∑ j : Fin m, (D : N) * ((q j : N) * zstar ⟨j.1, by omega⟩) =
          ∑ j : Fin m, (q j : N) * (BN *ᵥ bstar) ⟨j.1, by omega⟩ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [zstar]
        rw [← mul_assoc, mul_comm (D : N) (q j : N), mul_assoc, ← mul_assoc (D : N),
          mul_inv_cancel₀ hD_ne_N, one_mul]
      rw [hrhs]
      dsimp only [v, BN, Matrix.mulVec, dotProduct]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.map_apply, B, Matrix.of_apply, j.2, ↓reduceDIte]
      ring
    have hvW : v ∈ W := by
      change ∑ i : Fin n, (v i : N) * bstar i ∈ convexHullSubring hM hN ι
      rw [hv_sum]; exact hmulV
    have hv0 : v = 0 := by
      have hinf : v ∈ W ⊓ U := ⟨hvW, hvU⟩
      rwa [hUW.inf_eq_bot, Submodule.mem_bot] at hinf
    have hv0' : ∑ j : Fin m, q j • eU j = 0 := Subtype.ext (by simpa [v] using hv0)
    funext j
    exact Fintype.linearIndependent_iff.mp eU.linearIndependent q hv0' j
  · -- `zstar m..n-1 ∈ V`:
    intro j hj
    dsimp only [zstar]
    refine (convexHullSubring hM hN ι).mul_mem hDinv_V ?_
    have hBjW : B j ∈ W := by
      have hnot : ¬(j.1 < m) := by omega
      have hrow : B j = (eW ⟨j.1 - m, by omega⟩).1 := by
        ext i; simp only [B, Matrix.of_apply, hnot, ↓reduceDIte]
      rw [hrow]
      exact (eW ⟨j.1 - m, by omega⟩).2
    have hBjV : ∑ i : Fin n, (B j i : N) * bstar i ∈ convexHullSubring hM hN ι := hBjW
    simpa only [BN, Matrix.mulVec, dotProduct, Matrix.map_apply] using hBjV

end LinearAlign

end FODecide.RealExp
