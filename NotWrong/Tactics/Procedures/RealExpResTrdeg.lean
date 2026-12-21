/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpFieldDeriv
public import NotWrong.Tactics.Procedures.RealExpMultiAx
public import NotWrong.Tactics.Procedures.RealExpResLift
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

set_option maxHeartbeats 800000

/-!
# General-Dimension Residue Transcendence Theorem (`res_trdeg_of_no_bounded_khovanskii`)

Combining:
- `cofactor_deriv_on_field` (`RealExpFieldDeriv.lean`),
- `multi_ax_differential_schanuel` (`RealExpMultiAx.lean`), and
- `res_khovanskii_lift_to_V` (`RealExpResLift.lean`),

this module proves by strong induction on `k ≥ 1`:
for any `ι : M ↪[ringUnaryLang] N` between models of `mwAxioms`, if no bounded Khovanskii point
`u' : Fin j → V` (`1 ≤ j ≤ k`) over `M` has residues `ℚ`-linearly independent modulo `resEmb(M)`,
then for every `u : Fin k → V` whose residues `ū : Fin k → ResField hM hN ι` are `ℚ`-linearly
independent modulo `resEmb(M)`, the subfield `F_res = C_res(ū, resExp ∘ ū)` of `ResField hM hN ι`
contains `k + 1` elements algebraically independent over `C_res = (resEmb hM hN ι).fieldRange`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section ResTrdeg

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- `resExp 0 = 1`. -/
lemma resExp_zero (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    resExp hM hN ι 0 = 1 := by
  letI := mwField hN
  change Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) ⟨mExp (0 : N), _⟩ =
    Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) 1
  congr 1; exact Subtype.ext (m_exp_zero hN)

/-- `resExp (x + y) = resExp x * resExp y`. -/
lemma resExp_add (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    (x y : ResField hM hN ι) :
    resExp hM hN ι (x + y) = resExp hM hN ι x * resExp hM hN ι y := by
  letI := mwField hN
  refine Quotient.inductionOn₂' x y fun a b => ?_
  change Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) ⟨mExp (a.1 + b.1), _⟩ =
    Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) ⟨mExp a.1 * mExp b.1, _⟩
  congr 1; exact Subtype.ext (m_exp_add hN a.1 b.1)

/-- `resExp (-x) = (resExp x)⁻¹`. -/
lemma resExp_neg (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    (x : ResField hM hN ι) :
    resExp hM hN ι (-x) = (resExp hM hN ι x)⁻¹ := by
  have hmul : resExp hM hN ι x * resExp hM hN ι (-x) = 1 := by
    rw [← resExp_add, add_neg_cancel, resExp_zero]
  exact eq_inv_of_mul_eq_one_right hmul

/-- `resExp x ≠ 0`. -/
lemma resExp_ne_zero (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    (x : ResField hM hN ι) :
    resExp hM hN ι x ≠ 0 := by
  intro h0
  have hmul : resExp hM hN ι x * resExp hM hN ι (-x) = 1 := by
    rw [← resExp_add, add_neg_cancel, resExp_zero]
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

/-- `resExp (z • x) = (resExp x) ^ z` for `z : ℤ`. -/
lemma resExp_zsmul (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    (z : ℤ) (x : ResField hM hN ι) :
    resExp hM hN ι (z • x) = (resExp hM hN ι x) ^ z := by
  have hnat : ∀ n : ℕ, resExp hM hN ι (n • x) = (resExp hM hN ι x) ^ n := fun n => by
    induction n with
    | zero => simp [resExp_zero]
    | succ n ih => rw [succ_nsmul, resExp_add, ih, pow_succ]
  cases z with
  | ofNat n => simpa using hnat n
  | negSucc n =>
      rw [negSucc_zsmul, resExp_neg, hnat (n + 1), zpow_negSucc]

/-- `ResField hM hN ι` has characteristic zero. -/
lemma resField_charZero (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    CharZero (ResField hM hN ι) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  refine ⟨fun a b h => ?_⟩
  have hM_eq : (a : M) = (b : M) :=
    (resEmb hM hN ι).injective (by simpa only [map_natCast] using h)
  exact_mod_cast hM_eq

/-- Transitivity of algebraic independence over a tower of subfields `C ≤ K₀ ≤ F`:
if `a : Fin p → F` lies in `K₀` and is `C`-algebraically independent, and `b : Fin q → F` is
`K₀`-algebraically independent, then `Sum.elim a b : Fin p ⊕ Fin q → F` is `C`-algebraically
independent. -/
private lemma algIndep_sum_tower {F : Type*} [Field F] {C K₀ : Subfield F} (hCK : C ≤ K₀)
    {p q : ℕ} (a : Fin p → F) (ha_mem : ∀ i, a i ∈ K₀)
    (ha_ind : AlgebraicIndependent C a)
    (b : Fin q → F) (hb_ind : AlgebraicIndependent K₀ b) :
    AlgebraicIndependent C (Sum.elim a b) := by
  rw [algebraicIndependent_iff] at ha_ind hb_ind ⊢
  intro P hP0
  -- Swap `Fin p ⊕ Fin q` to `Fin q ⊕ Fin p`, then apply `sumAlgEquiv C (Fin q) (Fin p)`!
  let swap := MvPolynomial.renameEquiv C (Equiv.sumComm (Fin p) (Fin q))
  let e := MvPolynomial.sumAlgEquiv C (Fin q) (Fin p)
  let Q : MvPolynomial (Fin q) (MvPolynomial (Fin p) C) := e (swap P)
  -- Evaluate the coefficients of `Q` at `a` into `K₀`!
  let evA_K0 : MvPolynomial (Fin p) C →+* K₀ :=
    { toFun := fun f => ⟨MvPolynomial.aeval a f, by
        induction f using MvPolynomial.induction_on with
        | C c => rw [MvPolynomial.aeval_C]; exact hCK c.2
        | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact K₀.add_mem ih₁ ih₂
        | mul_X f₁ i ih => rw [map_mul, MvPolynomial.aeval_X]; exact K₀.mul_mem ih (ha_mem i)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun f₁ f₂ => Subtype.ext (map_mul _ f₁ f₂)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun f₁ f₂ => Subtype.ext (map_add _ f₁ f₂) }
  have hQ_eval : MvPolynomial.aeval b (MvPolynomial.map evA_K0 Q) = MvPolynomial.aeval (Sum.elim a b) P := by
    have hgen : ∀ R : MvPolynomial (Fin p ⊕ Fin q) C,
        MvPolynomial.aeval b (MvPolynomial.map evA_K0 (e (swap R))) = MvPolynomial.aeval (Sum.elim a b) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp [e, swap, evA_K0, MvPolynomial.algebraMap_eq]; rfl
      | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X r₁ s ih =>
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, ih]
          congr 1
          rcases s with i | j
          · simp [e, swap, evA_K0]; rfl
          · simp [e, swap]
    exact hgen P
  have hQ0 : MvPolynomial.map evA_K0 Q = 0 := hb_ind (MvPolynomial.map evA_K0 Q) (hQ_eval.trans hP0)
  have hQ_zero : Q = 0 := by
    ext β
    rw [MvPolynomial.coeff_zero]
    have hβ : evA_K0 (Q.coeff β) = 0 := by
      have := congr_arg (fun f : MvPolynomial (Fin q) K₀ => f.coeff β) hQ0
      simpa [MvPolynomial.coeff_map] using this
    have ha0 : MvPolynomial.aeval a (Q.coeff β) = 0 := congr_arg Subtype.val hβ
    have hcoeff0 : Q.coeff β = 0 := ha_ind (Q.coeff β) ha0
    rw [hcoeff0]; simp
  have hsw0 : swap P = 0 := e.injective (hQ_zero.trans (map_zero e).symm)
  exact swap.injective (hsw0.trans (map_zero swap).symm)

/-- Ring homomorphism embedding `M` into `convexHullSubring hM hN ι`. -/
private noncomputable def embToV (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwField hN
    M →+* convexHullSubring hM hN ι :=
  letI := mwField hM; letI := mwField hN
  { toFun := fun a => ⟨ι a, emb_mem_convexHull hM hN ι a⟩
    map_one' := Subtype.ext (emb_one hM hN ι)
    map_mul' := fun a b => Subtype.ext (emb_mul hM hN ι a b)
    map_zero' := Subtype.ext (emb_zero hM hN ι)
    map_add' := fun a b => Subtype.ext (emb_add hM hN ι a b) }

/-- Lift a polynomial over `f.fieldRange` to a polynomial over the domain `R`. -/
private lemma lift_mvPoly_from_fieldRange_gen {R S : Type*} [Field R] [Field S] (f : R →+* S)
    {k : ℕ} (P : MvPolynomial (Fin k) f.fieldRange) :
    ∃ PR : MvPolynomial (Fin k) R,
      MvPolynomial.map f PR = MvPolynomial.map f.fieldRange.subtype P := by
  classical
  choose coeffR hcoeffR using fun α : Fin k →₀ ℕ => (P.coeff α).2
  let PR : MvPolynomial (Fin k) R := ∑ α ∈ P.support, MvPolynomial.monomial α (coeffR α)
  refine ⟨PR, ?_⟩
  ext α
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  dsimp only [PR]
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      exact hcoeffR α
    · intro β _ hβα; rw [MvPolynomial.coeff_monomial, if_neg hβα]
    · intro h; exact absurd hα h
  · rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
    have h0 : ∑ x ∈ P.support, (MvPolynomial.monomial x (coeffR x)).coeff α = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        rw [MvPolynomial.coeff_monomial, if_neg (show β ≠ α from fun h => hα (h ▸ hβ))]
    rw [h0, map_zero]

/-- Quotient map `mkV : V →+* ResField` commutes with `aeval (expLiftRing ...)`. -/
private lemma mkV_aeval_expLift (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {k : ℕ} (u : Fin k → convexHullSubring hM hN ι)
    (P : letI := mwField hM; MvPolynomial (Fin (k + k)) M) :
    letI := mwField hM; letI := mwField hN
    let V := convexHullSubring hM hN ι
    let mkV : V →+* ResField hM hN ι := Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
    let ū : Fin k → ResField hM hN ι := fun j => mkV (u j)
    let uV : Fin (k + k) → V := fun l =>
      if h : l.1 < k then u ⟨l.1, h⟩
      else ⟨mExp (u ⟨l.1 - k, by omega⟩).1, mExp_mem_convexHull hM hN ι (u ⟨l.1 - k, by omega⟩).2⟩
    let PV : MvPolynomial (Fin (k + k)) V := MvPolynomial.map (embToV hM hN ι) P
    mkV (MvPolynomial.aeval uV PV) =
      MvPolynomial.aeval (expLiftRing (resExp hM hN ι) k ū) (MvPolynomial.map (resEmb hM hN ι) P) := by
  letI := mwField hM; letI := mwField hN
  intro V mkV ū uV PV
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [PV, MvPolynomial.map_C, MvPolynomial.aeval_C]
      rfl
  | add p q ihp ihq =>
      simp only [PV, map_add, ihp, ihq]
  | mul_X p l ih =>
      simp only [PV, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, ih]
      congr 1
      dsimp only [uV, expLiftRing, ū]
      split_ifs with hl
      · rfl
      · exact (resExp_mk hM hN ι (u ⟨l.1 - k, by omega⟩)).symm

/-- Subtype coercion `V → N` commutes with `aeval (expLiftRing ...)`. -/
private lemma subtype_aeval_expLift (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {k : ℕ} (u : Fin k → convexHullSubring hM hN ι)
    (P : letI := mwField hM; MvPolynomial (Fin (k + k)) M) :
    letI := mwField hM; letI := mwField hN
    let V := convexHullSubring hM hN ι
    let uV : Fin (k + k) → V := fun l =>
      if h : l.1 < k then u ⟨l.1, h⟩
      else ⟨mExp (u ⟨l.1 - k, by omega⟩).1, mExp_mem_convexHull hM hN ι (u ⟨l.1 - k, by omega⟩).2⟩
    let PV : MvPolynomial (Fin (k + k)) V := MvPolynomial.map (embToV hM hN ι) P
    (MvPolynomial.aeval uV PV).1 =
      MvPolynomial.aeval (expLiftRing (mExp (M := N)) k (fun j => (u j).1))
        (MvPolynomial.map (embRingHom hM hN ι) P) := by
  letI := mwField hM; letI := mwField hN
  intro V uV PV
  induction P using MvPolynomial.induction_on with
  | C a => simp [PV]; rfl
  | add p q ihp ihq =>
      simp only [PV, map_add]
      change (aeval uV _).1 + (aeval uV _).1 = _
      rw [ihp, ihq]
  | mul_X p l ih =>
      simp only [PV, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
      change (aeval uV _).1 * (uV l).1 = _
      rw [ih]; congr 1
      dsimp only [uV, expLiftRing]
      split_ifs <;> rfl

/-- Helper: logarithmic derivative of `∏ j, (eF j) ^ (a j)` for integer exponents `a : Fin k → ℤ`. -/
private lemma fieldDeriv_prod_zpow {F : Type*} [Field F] {C : Subfield F} (D : FieldDeriv C)
    {k : ℕ} (u e : Fin k → F) (he_ne : ∀ j, e j ≠ 0) (hdiff : ∀ j, D (e j) = e j * D (u j))
    (a : Fin k → ℤ) (ha_const : ∀ j, D (a j : F) = 0) :
    D (∏ j : Fin k, (e j) ^ (a j)) =
      (∏ j : Fin k, (e j) ^ (a j)) * D (∑ j : Fin k, (a j : F) * u j) := by
  have hgen : ∀ s : Finset (Fin k),
      D (∏ j ∈ s, (e j) ^ (a j)) =
        (∏ j ∈ s, (e j) ^ (a j)) * D (∑ j ∈ s, (a j : F) * u j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [D.map_one, D.map_zero]
    | insert j s hj ihs =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, D.map_mul, D.map_add, ihs]
        have hpow : D ((e j) ^ (a j)) = (a j : F) * (e j) ^ (a j) * D (u j) := by
          have hnat : ∀ n : ℕ, D ((e j) ^ n) = (n : F) * (e j) ^ n * D (u j) := fun n => by
            induction n with
            | zero => simp [D.map_one]
            | succ n ihn =>
                rw [pow_succ, D.map_mul, ihn, hdiff j]; push_cast; ring
          cases hA : a j with
          | ofNat n => simpa using hnat n
          | negSucc n =>
              rw [zpow_negSucc, D.map_inv (pow_ne_zero _ (he_ne j)), hnat (n + 1)]
              have hne : (e j) ^ (n + 1) ≠ 0 := pow_ne_zero _ (he_ne j)
              push_cast; field_simp [hne]
        have hconst : D ((a j : F) * u j) = (a j : F) * D (u j) := by
          rw [D.map_mul, ha_const j, mul_zero, add_zero]
        rw [hpow, hconst]; ring
  exact hgen Finset.univ

/-- **General-Dimension Residue Transcendence Theorem**:
For any `k ≥ 1`, if there is no bounded Khovanskii point `u' : Fin j → V` (`1 ≤ j ≤ k`) over `M`
whose residues are `ℚ`-linearly independent modulo `resEmb(M)`, then for every `u : Fin k → V`
whose residues `ū : Fin k → ResField hM hN ι` are `ℚ`-linearly independent modulo `resEmb(M)`,
there exist `k + 1` elements in `F_res = C_res(ū, resExp ∘ ū)` that are algebraically independent
over `C_res = (resEmb hM hN ι).fieldRange`. -/
theorem res_trdeg_of_no_bounded_khovanskii (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) :
    ∀ k : ℕ, 1 ≤ k →
    (∀ (j : ℕ), 1 ≤ j → j ≤ k →
      ∀ (u' : Fin j → convexHullSubring hM hN ι),
        letI := mwField hM; letI := mwField hN
        let mkV : convexHullSubring hM hN ι →+* ResField hM hN ι :=
          Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
        (∀ q : Fin j → ℚ, (∑ i : Fin j, (q i : ResField hM hN ι) * mkV (u' i)) ∈ (resEmb hM hN ι).fieldRange → q = 0) →
        ¬ ∃ Q : Fin j → MvPolynomial (Fin (j + j)) M,
          (∀ i : Fin j, aeval (expLiftRing (mExp (M := N)) j (fun l => (u' l).1))
            (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) ∧
          (expSysJacRing (mExp (M := N)) j
            (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) (fun l => (u' l).1)).det ≠ 0) →
    ∀ (u : Fin k → convexHullSubring hM hN ι),
      letI := mwField hM; letI := mwField hN
      let mkV : convexHullSubring hM hN ι →+* ResField hM hN ι :=
        Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
      let ū : Fin k → ResField hM hN ι := fun j => mkV (u j)
      let C_res : Subfield (ResField hM hN ι) := (resEmb hM hN ι).fieldRange
      let F_res : Subfield (ResField hM hN ι) :=
        Subfield.closure (C_res.carrier ∪ Set.range ū ∪ Set.range (resExp hM hN ι ∘ ū))
      (∀ q : Fin k → ℚ, (∑ i : Fin k, (q i : ResField hM hN ι) * ū i) ∈ C_res → q = 0) →
      ∃ w : Fin (k + 1) → F_res, AlgebraicIndependent (C_res.comap F_res.subtype) w := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  haveI : CharZero (ResField hM hN ι) := resField_charZero hM hN ι
  let V := convexHullSubring hM hN ι
  let mId := infinitesimalIdeal hM hN ι
  let mkV : V →+* ResField hM hN ι := Ideal.Quotient.mk mId
  let C_res : Subfield (ResField hM hN ι) := (resEmb hM hN ι).fieldRange
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hno u _ _ _ _ hlin_u
    let ū : Fin k → ResField hM hN ι := fun j => mkV (u j)
    let F_res : Subfield (ResField hM hN ι) :=
      Subfield.closure (C_res.carrier ∪ Set.range ū ∪ Set.range (resExp hM hN ι ∘ ū))
    rcases cofactor_deriv_on_field C_res (resExp hM hN ι) ū with
      ⟨Q_C, hQ_0, hQ_det⟩ | ⟨d, hd_lt, dep, hderiv⟩
    · -- **Case 1**: `ū` is a `k`-dim Khovanskii point in `ResField` → lift via `res_khovanskii_lift_to_V`!
      exfalso
      choose Q_M hQ_M using fun i : Fin k => lift_mvPoly_from_fieldRange_gen (resEmb hM hN ι) (Q_C i)
      let embV : M →+* V := embToV hM hN ι
      let uV : Fin (k + k) → V := fun l =>
        if h : l.1 < k then u ⟨l.1, h⟩
        else ⟨mExp (u ⟨l.1 - k, by omega⟩).1, mExp_mem_convexHull hM hN ι (u ⟨l.1 - k, by omega⟩).2⟩
      -- Each `Q_M i (u, e^u)` is infinitesimal!
      have hQ_inf : ∀ (i : Fin k) (m : M), 0 < m →
          |aeval (expLiftRing (mExp (M := N)) k (fun j => (u j).1))
            (MvPolynomial.map (embRingHom hM hN ι) (Q_M i))| < ι m := by
        intro i m hm
        have hmk0 : mkV (aeval uV (MvPolynomial.map embV (Q_M i))) = 0 := by
          rw [mkV_aeval_expLift hM hN ι u (Q_M i), hQ_M i]
          -- `aeval (expLiftRing ...) (map C_res.subtype (Q_C i)) = aeval (expLiftRing ...) (Q_C i) = 0`
          have hsub : ∀ P : MvPolynomial (Fin (k + k)) C_res,
              aeval (expLiftRing (resExp hM hN ι) k ū) (MvPolynomial.map C_res.subtype P) =
              aeval (expLiftRing (resExp hM hN ι) k ū) P := fun P => by
            induction P using MvPolynomial.induction_on with
            | C a => simp [MvPolynomial.algebraMap_eq]; rfl
            | add p q ihp ihq => simp [map_add, ihp, ihq]
            | mul_X p l ih => simp [map_mul, ih]
          rw [hsub (Q_C i)]; exact hQ_0 i
        have hmem_m : aeval uV (MvPolynomial.map embV (Q_M i)) ∈ mId :=
          Ideal.Quotient.eq_zero_iff_mem.mp hmk0
        have hlt := hmem_m m hm
        rwa [subtype_aeval_expLift hM hN ι u (Q_M i)] at hlt
      -- `det J_{Q_M}(u)` is NOT infinitesimal!
      have hJ_not_inf : ∃ c₀ : M, 0 < c₀ ∧
          ι c₀ ≤ |(expSysJacRing (mExp (M := N)) k
            (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q_M i)) (fun j => (u j).1)).det| := by
        let J_V : Matrix (Fin k) (Fin k) V :=
          Matrix.of fun i j => aeval uV (MvPolynomial.map embV (expPDerivRing k j (Q_M i)))
        have hJ_val : J_V.det.1 = (expSysJacRing (mExp (M := N)) k
            (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q_M i)) (fun j => (u j).1)).det := by
          change V.subtype J_V.det = _
          rw [RingHom.map_det]
          congr 1; ext i j
          dsimp only [J_V, Matrix.map_apply, Matrix.of_apply, expSysJacRing]
          change (aeval uV (MvPolynomial.map embV (expPDerivRing k j (Q_M i)))).1 = _
          rw [subtype_aeval_expLift hM hN ι u (expPDerivRing k j (Q_M i))]
          simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
        have hJ_mk : mkV J_V.det ≠ 0 := by
          rw [RingHom.map_det]
          have hmat : J_V.map mkV = Matrix.of fun i j : Fin k =>
              aeval (expLiftRing (resExp hM hN ι) k ū) (expPDerivRing k j (Q_C i)) := by
            ext i j
            dsimp only [J_V, Matrix.map_apply, Matrix.of_apply]
            rw [mkV_aeval_expLift hM hN ι u (expPDerivRing k j (Q_M i))]
            have hmap_pd : MvPolynomial.map (resEmb hM hN ι) (expPDerivRing k j (Q_M i)) =
                expPDerivRing k j (MvPolynomial.map (resEmb hM hN ι) (Q_M i)) := by
              simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
            rw [hmap_pd, hQ_M i]
            have hmap_sub : expPDerivRing k j (MvPolynomial.map C_res.subtype (Q_C i)) =
                MvPolynomial.map C_res.subtype (expPDerivRing k j (Q_C i)) := by
              simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
            rw [hmap_sub]
            have hsub : ∀ P : MvPolynomial (Fin (k + k)) C_res,
                aeval (expLiftRing (resExp hM hN ι) k ū) (MvPolynomial.map C_res.subtype P) =
                aeval (expLiftRing (resExp hM hN ι) k ū) P := fun P => by
              induction P using MvPolynomial.induction_on with
              | C a => simp [MvPolynomial.algebraMap_eq]; rfl
              | add p q ihp ihq => simp [map_add, ihp, ihq]
              | mul_X p l ih => simp [map_mul, ih]
            exact hsub _
          change (J_V.map mkV).det ≠ 0
          rw [hmat]; exact hQ_det
        have hnot_mem : J_V.det ∉ mId := fun hmem => hJ_mk (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
        change ¬(∀ m : M, 0 < m → |J_V.det.1| < ι m) at hnot_mem
        push Not at hnot_mem
        obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hnot_mem
        exact ⟨c₀, hc₀_pos, hJ_val ▸ hc₀_le⟩
      obtain ⟨u', hu'_inf, hu'_0, hu'_det⟩ :=
        res_khovanskii_lift_to_V hM hN ι u Q_M hQ_inf hJ_not_inf
      have hu'_res : ∀ j : Fin k, mkV (u' j) = ū j := fun j =>
        Ideal.Quotient.eq.mpr (hu'_inf j)
      have hlin_u' : ∀ q : Fin k → ℚ,
          (∑ i : Fin k, (q i : ResField hM hN ι) * mkV (u' i)) ∈ C_res → q = 0 := fun q hq => by
        simp_rw [hu'_res] at hq
        exact hlin_u q hq
      exact hno k hk (le_refl k) u' hlin_u' ⟨Q_M, hu'_0, hu'_det⟩
    · -- **Case 2 (`d < k`)**: we have `s := k - d ≥ 1` derivations on `F_res`!
      let freeSet : Finset (Fin k) := Finset.univ.filter fun l => l ∉ Set.range dep
      have hfree_card : freeSet.card = k - d := by
        have hcompl : freeSet = Finset.univ \ (Finset.univ.image dep) := by
          ext l; simp [freeSet]
        rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ dep.injective, Finset.card_univ, Fintype.card_fin]
      let s : ℕ := freeSet.card
      have hs_pos : 0 < s := by dsimp only [s]; rw [hfree_card]; omega
      let efree : Fin s ≃ freeSet :=
        (finCongr (Fintype.card_coe freeSet).symm).trans (Fintype.equivFin freeSet).symm
      choose D_raw hD_exp hD_self hD_other using fun α : Fin s =>
        hderiv (efree α).1 (Finset.mem_filter.mp (efree α).2).2
      -- Common constant subfield `K₀ ⊆ F_res` of `D_raw : Fin s → FieldDeriv (C_res.comap F_res.subtype)`!
      let C_F : Subfield F_res := C_res.comap F_res.subtype
      let K₀ : Subfield F_res :=
        { carrier := { a : F_res | ∀ α : Fin s, D_raw α a = 0 }
          zero_mem' := fun α => (D_raw α).map_zero
          one_mem' := fun α => (D_raw α).map_one
          add_mem' := fun {a b} ha hb α => by
            simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [(D_raw α).map_add, ha α, hb α, add_zero]
          neg_mem' := fun {a} ha α => by
            simp only [Set.mem_setOf_eq] at ha ⊢; rw [(D_raw α).map_neg, ha α, neg_zero]
          mul_mem' := fun {a b} ha hb α => by
            simp only [Set.mem_setOf_eq] at ha hb ⊢
            rw [(D_raw α).map_mul, ha α, hb α, mul_zero, mul_zero, add_zero]
          inv_mem' := fun {a} ha α => by
            simp only [Set.mem_setOf_eq] at ha ⊢
            by_cases h0 : a = 0
            · rw [h0, _root_.inv_zero, (D_raw α).map_zero]
            · rw [(D_raw α).map_inv h0, ha α, neg_zero, zero_div] }
      have hCK : C_F ≤ K₀ := fun c hc α => (D_raw α).map_const hc
      let uF : Fin k → F_res := fun j => ⟨ū j, Subfield.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))⟩
      let eF : Fin k → F_res := fun j => ⟨resExp hM hN ι (ū j), Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩
      -- Subspace `U_lin ⊆ (Fin k → ℚ)` of relations `∑ q_j uF_j ∈ K₀`!
      let U_lin : Submodule ℚ (Fin k → ℚ) :=
        { carrier := { q : Fin k → ℚ | (∑ j : Fin k, (q j : F_res) * uF j) ∈ K₀ }
          zero_mem' := by simp [K₀.zero_mem]
          add_mem' := fun {q₁ q₂} h₁ h₂ => by
            simp only [Set.mem_setOf_eq, Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
            exact K₀.add_mem h₁ h₂
          smul_mem' := fun c {q} hq => by
            simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
            have hcK : (c : F_res) ∈ K₀ := hCK (by
              change ((c : F_res).1) ∈ C_res
              have hrat : ((c : F_res).1) = (c : ResField hM hN ι) := map_ratCast F_res.subtype c
              rw [hrat]
              exact ⟨(c : M), map_ratCast (resEmb hM hN ι) c⟩)
            exact K₀.mul_mem hcK hq }
      -- The projection `U_lin → (Fin d → ℚ)`, `q ↦ q ∘ dep`, is injective, so `p := finrank ℚ U_lin ≤ d < k`!
      let projDep : U_lin →ₗ[ℚ] (Fin d → ℚ) :=
        { toFun := fun q i => q.1 (dep i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hproj_inj : Function.Injective projDep := by
        intro q₁ q₂ hq
        apply Subtype.ext; ext j
        have hdiff_mem : q₁.1 - q₂.1 ∈ U_lin := U_lin.sub_mem q₁.2 q₂.2
        have hdep0 : ∀ i : Fin d, (q₁.1 - q₂.1) (dep i) = 0 := fun i => by
          have := congr_fun hq i; exact sub_eq_zero.mpr this
        by_cases hj : j ∈ Set.range dep
        · obtain ⟨i, rfl⟩ := hj; exact sub_eq_zero.mp (hdep0 i)
        · have hj_free : j ∈ freeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          let α : Fin s := efree.symm ⟨j, hj_free⟩
          have hα_eq : (efree α).1 = j := by simp [α]
          have hD0 : D_raw α (∑ l : Fin k, ((q₁.1 - q₂.1) l : F_res) * uF l) = 0 := hdiff_mem α
          rw [(D_raw α).map_sum] at hD0
          have hterm : ∀ l : Fin k,
              D_raw α (((q₁.1 - q₂.1) l : F_res) * uF l) =
                ((q₁.1 - q₂.1) l : F_res) * D_raw α (uF l) := fun l => by
            rw [(D_raw α).map_mul]
            have hconst : D_raw α ((q₁.1 - q₂.1) l : F_res) = 0 := (D_raw α).map_const (by
              change F_res.subtype ((q₁.1 - q₂.1) l : F_res) ∈ C_res
              rw [map_ratCast]
              exact ⟨((q₁.1 - q₂.1) l : M), map_ratCast (resEmb hM hN ι) _⟩)
            rw [hconst, mul_zero, add_zero]
          simp_rw [hterm] at hD0
          rw [Finset.sum_eq_single j] at hD0
          · have hDne : D_raw α (uF j) ≠ 0 := by
              have := hD_self α; rwa [hα_eq] at this
            have hq0 : ((q₁.1 - q₂.1) j : F_res) = 0 := (mul_eq_zero.mp hD0).resolve_right hDne
            have hq0' : (q₁.1 - q₂.1) j = 0 := by exact_mod_cast hq0
            exact sub_eq_zero.mp hq0'
          · intro l _ hlj
            by_cases hl_dep : l ∈ Set.range dep
            · obtain ⟨i, rfl⟩ := hl_dep; rw [hdep0 i, Rat.cast_zero, zero_mul]
            · have hDl0 : D_raw α (uF l) = 0 := hD_other α l hl_dep (by rwa [hα_eq])
              rw [hDl0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
      let p : ℕ := Module.finrank ℚ U_lin
      have hp_le_d : p ≤ d := by
        have h1 := LinearMap.finrank_le_finrank_of_injective hproj_inj
        simpa [Module.finrank_fin_fun] using h1
      have hp_lt_k : p < k := lt_of_le_of_lt hp_le_d hd_lt
      -- Choose a complementary subspace `W_lin` to `U_lin` in `Fin k → ℚ`!
      obtain ⟨W_lin, hUW⟩ := Submodule.exists_isCompl U_lin
      have hW_dim : Module.finrank ℚ W_lin = k - p := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hUW
        rw [Module.finrank_fin_fun] at hsum; omega
      let r : ℕ := k - p
      have hr_pos : 1 ≤ r := by omega
      let bU : Module.Basis (Fin p) ℚ U_lin :=
        (Module.finBasis ℚ U_lin).reindex (finCongr rfl)
      let bW : Module.Basis (Fin r) ℚ W_lin :=
        (Module.finBasis ℚ W_lin).reindex (finCongr hW_dim)
      -- Clear denominators of `bU` and `bW` to get integer coefficient rows `AU : Fin p → Fin k → ℤ`, `AW : Fin r → Fin k → ℤ`!
      have hclear : ∀ (v : Fin k → ℚ), ∃ (D : ℕ), 0 < D ∧ ∀ j : Fin k, ∃ z : ℤ, (D : ℚ) * v j = z := fun v => by
        let D : ℕ := ∏ j : Fin k, (v j).den
        have hD_pos : 0 < D := Finset.prod_pos fun j _ => (v j).pos
        refine ⟨D, hD_pos, fun j => ?_⟩
        have hdvd : (v j).den ∣ D := Finset.dvd_prod_of_mem (fun l => (v l).den) (Finset.mem_univ j)
        obtain ⟨c, hc⟩ := hdvd
        refine ⟨(c : ℤ) * (v j).num, ?_⟩
        rw [hc, Nat.cast_mul]
        calc (((v j).den : ℚ) * (c : ℚ)) * v j = (c : ℚ) * (((v j).den : ℚ) * v j) := by ring
          _ = (c : ℚ) * ((v j).num : ℚ) := by rw [Rat.den_mul_eq_num]
          _ = (((c : ℤ) * (v j).num : ℤ) : ℚ) := by push_cast; ring
      choose DU hDU_pos hAU_ex using fun i : Fin p => hclear (bU i).1
      choose AU hAU using fun i : Fin p => fun j : Fin k => hAU_ex i j
      choose DW hDW_pos hAW_ex using fun i : Fin r => hclear (bW i).1
      choose AW hAW using fun i : Fin r => fun j : Fin k => hAW_ex i j
      -- Define the integer-transformed tuples `zU : Fin p → V` and `zW : Fin r → V`!
      let zU : Fin p → V := fun i => ∑ j : Fin k, AU i j • u j
      let zUF : Fin p → F_res := fun i => ∑ j : Fin k, (AU i j : F_res) * uF j
      let eUF : Fin p → F_res := fun i => ∏ j : Fin k, (eF j) ^ (AU i j)
      let zWF : Fin r → F_res := fun i => ∑ j : Fin k, (AW i j : F_res) * uF j
      let eWF : Fin r → F_res := fun i => ∏ j : Fin k, (eF j) ^ (AW i j)
      have hzUF_val : ∀ i : Fin p, (zUF i).1 = mkV (zU i) := fun i => by
        change F_res.subtype (zUF i) = mkV (zU i)
        simp only [zUF, zU, map_sum, map_mul, map_intCast, map_zsmul, zsmul_eq_mul]
        rfl
      have heUF_val : ∀ i : Fin p, (eUF i).1 = resExp hM hN ι (mkV (zU i)) := fun i => by
        rw [← hzUF_val i]
        change F_res.subtype (eUF i) = resExp hM hN ι (F_res.subtype (zUF i))
        simp only [eUF, zUF, map_prod, map_zpow₀, map_sum, map_mul, map_intCast]
        have hsum : ∀ s : Finset (Fin k),
            ∏ j ∈ s, (resExp hM hN ι (ū j)) ^ (AU i j) =
              resExp hM hN ι (∑ j ∈ s, (AU i j : ResField hM hN ι) * ū j) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [resExp_zero]
          | insert a s ha ihs =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, resExp_add, ihs, ← resExp_zsmul, zsmul_eq_mul]
        exact hsum Finset.univ
      -- Every `zUF i` and `eUF i` lies in `K₀`!
      have hzUF_K0 : ∀ i : Fin p, zUF i ∈ K₀ := fun i => by
        have hmem : ((DU i : ℚ) • (bU i).1) ∈ U_lin := U_lin.smul_mem _ (bU i).2
        have heq : (fun j : Fin k => ((DU i : ℚ) • (bU i).1) j) = fun j => (AU i j : ℚ) := by
          ext j; simp only [Pi.smul_apply, smul_eq_mul]; exact hAU i j
        have hmem' : (fun j : Fin k => (AU i j : ℚ)) ∈ U_lin := heq ▸ hmem
        simpa [U_lin, zUF] using hmem'
      have heUF_K0 : ∀ i : Fin p, eUF i ∈ K₀ := fun i α => by
        have hdiff : D_raw α (eUF i) = eUF i * D_raw α (zUF i) :=
          fieldDeriv_prod_zpow (D_raw α) uF eF
            (fun j h0 => resExp_ne_zero hM hN ι (ū j) (congr_arg Subtype.val h0))
            (hD_exp α) (AU i) (fun j => (D_raw α).map_const (by
              change F_res.subtype (AU i j : F_res) ∈ C_res
              rw [map_intCast]
              exact ⟨(AU i j : M), map_intCast (resEmb hM hN ι) _⟩))
        rw [hdiff, hzUF_K0 i α, mul_zero]
      -- Apply `multi_ax_differential_schanuel` to `(zWF, eWF)` over `K₀`!
      have heWF_ne : ∀ i : Fin r, eWF i ≠ 0 := fun i =>
        Finset.prod_ne_zero_iff.mpr fun j _ =>
          zpow_ne_zero _ (fun h0 => resExp_ne_zero hM hN ι (ū j) (congr_arg Subtype.val h0))
      have heWF_diff : ∀ (α : Fin s) (i : Fin r), D_raw α (eWF i) = eWF i * D_raw α (zWF i) := fun α i =>
        fieldDeriv_prod_zpow (D_raw α) uF eF
          (fun j h0 => resExp_ne_zero hM hN ι (ū j) (congr_arg Subtype.val h0))
          (hD_exp α) (AW i) (fun j => (D_raw α).map_const (by
            change F_res.subtype (AW i j : F_res) ∈ C_res
            rw [map_intCast]
            exact ⟨(AW i j : M), map_intCast (resEmb hM hN ι) _⟩))
      have hzWF_lin : ∀ q : Fin r → ℚ,
          (∀ α : Fin s, ∑ i : Fin r, (q i : F_res) * D_raw α (zWF i) = 0) → q = 0 := by
        intro q hq
        let v : Fin k → ℚ := ∑ i : Fin r, (q i * (DW i : ℚ)) • (bW i).1
        have hv_W : v ∈ W_lin := W_lin.sum_mem fun i _ => W_lin.smul_mem _ (bW i).2
        have hv_U : v ∈ U_lin := fun α => by
          have hsum_eq : ∑ j : Fin k, (v j : F_res) * uF j = ∑ i : Fin r, (q i : F_res) * zWF i := by
            simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zWF, Finset.mul_sum,
              Rat.cast_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have h1 : (DW i : ℚ) * (bW i).1 j = (AW i j : ℚ) := hAW i j
            have hrow : (((q i * (DW i : ℚ)) * (bW i).1 j : ℚ) : F_res) =
                (q i : F_res) * (AW i j : F_res) := by
              rw [mul_assoc, h1]; push_cast; rfl
            rw [hrow, mul_assoc]
          rw [hsum_eq, (D_raw α).map_sum]
          have hterm : ∀ i : Fin r, D_raw α ((q i : F_res) * zWF i) = (q i : F_res) * D_raw α (zWF i) := fun i => by
            rw [(D_raw α).map_mul]
            have hc0 : D_raw α (q i : F_res) = 0 := (D_raw α).map_const (by
              change F_res.subtype (q i : F_res) ∈ C_res
              rw [map_ratCast]
              exact ⟨(q i : M), map_ratCast (resEmb hM hN ι) _⟩)
            rw [hc0, mul_zero, add_zero]
          simp_rw [hterm]; exact hq α
        have hv0 : v = 0 := (Submodule.disjoint_def.mp hUW.disjoint) v hv_U hv_W
        have hli := bW.linearIndependent
        have hsum_bW : ∑ i : Fin r, (q i * (DW i : ℚ)) • (bW i) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum]; simp only [SetLike.val_smul, ZeroMemClass.coe_zero]
          exact hv0
        ext i
        have h0 := Fintype.linearIndependent_iff.mp hli (fun i => q i * (DW i : ℚ)) hsum_bW i
        have hDW_ne : (DW i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hDW_pos i))
        exact (mul_eq_zero.mp h0).resolve_right hDW_ne
      obtain ⟨Sw, hSw_card, hSw_ind⟩ :=
        multi_ax_differential_schanuel D_raw hr_pos zWF eWF heWF_ne heWF_diff hzWF_lin
      -- Pick `r + 1` elements `b : Fin (r + 1) → F_res` from `Sw` that are `K₀`-algebraically independent!
      let eSw : Fin Sw.card ≃ Sw :=
        (finCongr (Fintype.card_coe Sw).symm).trans (Fintype.equivFin Sw).symm
      let b : Fin (r + 1) → F_res := fun i =>
        Sum.elim zWF eWF (eSw ⟨i.1, lt_of_lt_of_le i.2 hSw_card⟩).1
      have hb_ind : AlgebraicIndependent K₀ b := by
        have hinj : Function.Injective (fun i : Fin (r + 1) => eSw ⟨i.1, lt_of_lt_of_le i.2 hSw_card⟩) := by
          intro i₁ i₂ h
          exact Fin.ext (Fin.mk.inj (eSw.injective h))
        exact hSw_ind.comp (fun i : Fin (r + 1) => eSw ⟨i.1, lt_of_lt_of_le i.2 hSw_card⟩) hinj
      by_cases hp0 : p = 0
      · -- `p = 0`: `r = k`, so `b : Fin (k + 1) → F_res` is already `K₀`-alg indep, hence `C_F`-alg indep!
        have hrk : r = k := by omega
        refine ⟨fun i => b (finCongr (by omega) i), ?_⟩
        have hb_C : AlgebraicIndependent C_F b := by
          rw [algebraicIndependent_iff] at hb_ind ⊢
          intro P hP0
          let incl : C_F →+* K₀ := Subfield.inclusion hCK
          have hmap0 : MvPolynomial.aeval b (MvPolynomial.map incl P) = 0 := by
            have hgen : ∀ Q : MvPolynomial (Fin (r + 1)) C_F,
                MvPolynomial.aeval b (MvPolynomial.map incl Q) = MvPolynomial.aeval b Q := fun Q => by
              induction Q using MvPolynomial.induction_on with
              | C c => simp [incl, MvPolynomial.algebraMap_eq]; rfl
              | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
              | mul_X q₁ j ih => simp [map_mul, ih]
            exact (hgen P).trans hP0
          exact MvPolynomial.map_injective incl (RingHom.injective incl) ((hb_ind _ hmap0).trans (map_zero _).symm)
        exact hb_C.comp (finCongr (by omega)) (finCongr (by omega)).injective
      · -- `p ≥ 1`: apply IH to `zU : Fin p → V` to get `p` (in fact `p + 1`) `C_F`-alg indep elements in `K₀`!
        have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp0
        have hzU_lin : ∀ q : Fin p → ℚ,
            (∑ i : Fin p, (q i : ResField hM hN ι) * mkV (zU i)) ∈ C_res → q = 0 := by
          intro q hq
          let v : Fin k → ℚ := ∑ i : Fin p, (q i * (DU i : ℚ)) • (bU i).1
          have hsum_eq : ∑ j : Fin k, (v j : ResField hM hN ι) * ū j =
              ∑ i : Fin p, (q i : ResField hM hN ι) * mkV (zU i) := by
            simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hzUF_val, zUF]
            have hcoe : ∀ i : Fin p, (∑ j : Fin k, (AU i j : F_res) * uF j).1 =
                ∑ j : Fin k, (AU i j : ResField hM hN ι) * ū j := fun i => by
              change F_res.subtype _ = _
              simp [uF]
            simp_rw [hcoe, Finset.mul_sum, Rat.cast_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have h1 : (DU i : ℚ) * (bU i).1 j = (AU i j : ℚ) := hAU i j
            have hrow : (((q i * (DU i : ℚ)) * (bU i).1 j : ℚ) : ResField hM hN ι) =
                (q i : ResField hM hN ι) * (AU i j : ResField hM hN ι) := by
              rw [mul_assoc, h1]; push_cast; rfl
            rw [hrow, mul_assoc]
          rw [← hsum_eq] at hq
          have hv0 : v = 0 := hlin_u v hq
          have hli := bU.linearIndependent
          have hsum_bU : ∑ i : Fin p, (q i * (DU i : ℚ)) • (bU i) = 0 := by
            apply Subtype.ext
            rw [Submodule.coe_sum]; simp only [SetLike.val_smul, ZeroMemClass.coe_zero]
            exact hv0
          ext i
          have h0 := Fintype.linearIndependent_iff.mp hli (fun i => q i * (DU i : ℚ)) hsum_bU i
          have hDU_ne : (DU i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hDU_pos i))
          exact (mul_eq_zero.mp h0).resolve_right hDU_ne
        have hno_p : ∀ (j : ℕ), 1 ≤ j → j ≤ p →
            ∀ (u' : Fin j → V),
              (∀ q : Fin j → ℚ, (∑ i : Fin j, (q i : ResField hM hN ι) * mkV (u' i)) ∈ C_res → q = 0) →
              ¬ ∃ Q : Fin j → MvPolynomial (Fin (j + j)) M,
                (∀ i : Fin j, aeval (expLiftRing (mExp (M := N)) j (fun l => (u' l).1))
                  (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) ∧
                (expSysJacRing (mExp (M := N)) j
                  (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) (fun l => (u' l).1)).det ≠ 0 :=
          fun j hj1 hjp => hno j hj1 (le_trans hjp (le_of_lt hp_lt_k))
        obtain ⟨wU, hwU_ind⟩ := ih p hp_lt_k hp_pos hno_p zU hzU_lin
        -- Every element of `F_U := C_res(mkV ∘ zU, resExp ∘ mkV ∘ zU)` lies in `K₀` (as a subfield of `F_res`)!
        let F_U : Subfield (ResField hM hN ι) :=
          Subfield.closure (C_res.carrier ∪ Set.range (fun i => mkV (zU i)) ∪
            Set.range (resExp hM hN ι ∘ fun i => mkV (zU i)))
        have hFU_le_Fres : F_U ≤ F_res := Subfield.closure_le.mpr fun x hx => by
          rcases hx with (hxC | ⟨i, rfl⟩) | ⟨i, rfl⟩
          · exact Subfield.subset_closure (Or.inl (Or.inl hxC))
          · dsimp only; rw [← hzUF_val i]; exact (zUF i).2
          · dsimp only [Function.comp_apply]; rw [← heUF_val i]; exact (eUF i).2
        have hFU_in_K0 : ∀ x : F_U, (⟨x.1, hFU_le_Fres x.2⟩ : F_res) ∈ K₀ := by
          intro x
          have hsub : F_U ≤ K₀.map F_res.subtype := Subfield.closure_le.mpr fun y hy => by
            rcases hy with (hyC | ⟨i, rfl⟩) | ⟨i, rfl⟩
            · exact ⟨⟨y, Subfield.subset_closure (Or.inl (Or.inl hyC))⟩, hCK hyC, rfl⟩
            · exact ⟨zUF i, hzUF_K0 i, hzUF_val i⟩
            · exact ⟨eUF i, heUF_K0 i, heUF_val i⟩
          obtain ⟨z, hzK0, hzy⟩ := hsub x.2
          have hzeq : z = ⟨x.1, hFU_le_Fres x.2⟩ := Subtype.ext hzy
          rwa [← hzeq]
        -- Take the first `p` elements `a : Fin p → F_res` from `wU`!
        let a : Fin p → F_res := fun i => ⟨(wU (Fin.castSucc i)).1, hFU_le_Fres (wU (Fin.castSucc i)).2⟩
        have ha_mem : ∀ i : Fin p, a i ∈ K₀ := fun i => hFU_in_K0 (wU (Fin.castSucc i))
        have ha_ind : AlgebraicIndependent C_F a := by
          rw [algebraicIndependent_iff] at hwU_ind ⊢
          intro P hP0
          let eCF : C_F →+* C_res.comap F_U.subtype :=
            { toFun := fun c => ⟨⟨c.1.1, Subfield.subset_closure (Or.inl (Or.inl c.2))⟩, c.2⟩
              map_one' := rfl
              map_mul' := fun _ _ => rfl
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          let P' : MvPolynomial (Fin (p + 1)) (C_res.comap F_U.subtype) :=
            MvPolynomial.rename Fin.castSucc (MvPolynomial.map eCF P)
          have hP'0 : MvPolynomial.aeval wU P' = 0 := by
            apply Subtype.ext
            have hgen : ∀ Q : MvPolynomial (Fin p) C_F,
                (MvPolynomial.aeval wU (MvPolynomial.rename Fin.castSucc (MvPolynomial.map eCF Q))).1 =
                  (MvPolynomial.aeval a Q).1 := fun Q => by
              induction Q using MvPolynomial.induction_on with
              | C c => simp only [MvPolynomial.map_C, MvPolynomial.rename_C, MvPolynomial.aeval_C]; rfl
              | add q₁ q₂ ih₁ ih₂ =>
                  simp only [map_add]
                  change (aeval wU _).1 + (aeval wU _).1 = (aeval a _).1 + (aeval a _).1
                  rw [ih₁, ih₂]
              | mul_X q₁ i ih =>
                  simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.aeval_X]
                  change (aeval wU _).1 * (wU (Fin.castSucc i)).1 = (aeval a _).1 * (a i).1
                  rw [ih]
            rw [hgen P, hP0]; rfl
          have hP'zero : P' = 0 := hwU_ind P' hP'0
          have hmap0 : MvPolynomial.map eCF P = 0 :=
            MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective p) (hP'zero.trans (map_zero _).symm)
          have heCF_inj : Function.Injective eCF := fun c₁ c₂ hc =>
            Subtype.ext (Subtype.ext (congr_arg (fun x => x.1.1) hc))
          exact MvPolynomial.map_injective eCF heCF_inj (hmap0.trans (map_zero _).symm)
        -- Combine `a : Fin p → F_res` (in `K₀`, `C_F`-alg indep) and `b : Fin (r + 1) → F_res` (`K₀`-alg indep)!
        have hab_ind : AlgebraicIndependent C_F (Sum.elim a b) :=
          algIndep_sum_tower hCK a ha_mem ha_ind b hb_ind
        let eqv : Fin (k + 1) ≃ Fin p ⊕ Fin (r + 1) :=
          (finCongr (by omega : k + 1 = p + (r + 1))).trans finSumFinEquiv.symm
        exact ⟨Sum.elim a b ∘ eqv, hab_ind.comp eqv eqv.injective⟩

end ResTrdeg

end FODecide.RealExp
