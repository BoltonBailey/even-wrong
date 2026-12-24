/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsCurveUpperMain
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Stepanov's Elementary Upper Bound for Plane Curves over `𝔽_q`

Combines `FinFieldsCurveUpper` and `FinFieldsCurveUpperMain` to prove `stepanov_curve_upper_bound`:
for any finite field `k` with `stepanovThreshold n d < Fintype.card k` and any geometrically
irreducible, `Y`-monic, `Y`-separable polynomial `f(X, Y) ∈ k[X][Y]` of `Y`-degree `n ≥ 1` and
`X`-degree `≤ d`:
`2 * n * #{(a, b) ∈ k × k | f(a, b) = 0 ∧ f_Y(a, b) ≠ 0} ≤ (2 * n + 1) * Fintype.card k`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial PowerSeries Matrix

/-- Explicit computable threshold for Stepanov's upper bound on a curve of `Y`-degree `n`
and `X`-degree `≤ d`. -/
def stepanovThreshold (n d : ℕ) : ℕ :=
  let D := n * d
  let M := 12 * n ^ 2 * D
  let A₂ := 12 * n * D + 2 * D
  let A₁ := 6 * n * (A₂ + 2 * M * D + 2 * D + 1) + 1
  n * (A₁ + 2 * D) + 1

noncomputable section

/-- For a finite field `k` of cardinality `q = p^e` and any power series `F ∈ k⟦t⟧`,
`coeff 0 (F ^ q) = coeff 0 F` and `coeff ν (F ^ q) = 0` for all `1 ≤ ν < q`! -/
lemma coeff_pow_card_finField {k : Type*} [Field k] [Fintype k]
    (F : PowerSeries k) :
    PowerSeries.coeff 0 (F ^ Fintype.card k) = PowerSeries.coeff 0 F ∧
    ∀ ν, 1 ≤ ν → ν < Fintype.card k → PowerSeries.coeff ν (F ^ Fintype.card k) = 0 := by
  classical
  rcases FiniteField.card k (ringChar k) with ⟨e, he_pos, hcard⟩
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  haveI : Fact (ringChar k).Prime := ⟨hp⟩
  haveI : CharP k (ringChar k) := ringChar.charP k
  haveI : CharP (PowerSeries k) (ringChar k) :=
    charP_of_injective_ringHom (f := PowerSeries.C (R := k)) PowerSeries.C_injective (ringChar k)
  -- Write `F = C (coeff 0 F) + X * G`
  let c0 := PowerSeries.coeff 0 F
  let G : PowerSeries k := PowerSeries.mk fun j => PowerSeries.coeff (j + 1) F
  have hF : F = PowerSeries.C c0 + PowerSeries.X * G := by
    ext m
    cases m with
    | zero => simp [c0]
    | succ m =>
      rw [map_add, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m), zero_add,
        PowerSeries.coeff_succ_X_mul]
      simp [G]
  have hFq : F ^ Fintype.card k =
      PowerSeries.C c0 + PowerSeries.X ^ Fintype.card k * G ^ Fintype.card k := by
    rw [hF, hcard, add_pow_char_pow, ← map_pow, mul_pow, ← hcard, FiniteField.pow_card]
  rw [hFq]
  constructor
  · simp [c0, PowerSeries.coeff_zero_eq_constantCoeff, (Fintype.card_pos (α := k)).ne']
  · intro ν h1 hlt
    simp [PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul', show ν ≠ 0 by omega,
      show ¬ Fintype.card k ≤ ν by omega]

/-- Polynomial representative of `(ι fy)^(2*ν) * coeff ν (evalXY (X^i Y^j) (C x + t) β_univ)`
with explicit weighted degree bound `i + j * d + 2 * ν * n * d`! -/
lemma universal_hasse_monomial_rep {k : Type*} [Field k]
    (f : k[X][X]) {n d : ℕ} (hd : 1 ≤ d)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) (hf_x : hasXDegLe f d) :
    let fy : k[X][X] := Polynomial.derivative f
    let S := Localization.Away fy
    let ι : k[X][X] →ₐ[k] S := (Algebra.ofId k[X][X] S).restrictScalars k
    let inv_fy : S := IsLocalization.Away.invSelf (S := S) fy
    let β := henselSeries f (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X) inv_fy
    ∀ (i j ν : ℕ), ∃ num : k[X][X],
      hasWtLe d num (i + j * d + 2 * ν * (n * d)) ∧
      (ι fy) ^ (2 * ν) * PowerSeries.coeff ν
        (evalXY (Polynomial.C (Polynomial.X ^ i) * Polynomial.X ^ j : k[X][X])
          (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β) = ι num := by
  intro fy S ι inv_fy β i j ν
  have hfy_wt : hasWtLe d fy (n * d) := by
    intro r hr
    rw [Polynomial.coeff_derivative] at hr ⊢
    have hr1 : f.coeff (r + 1) ≠ 0 := fun h => by simp [h] at hr
    have h1 := hasWtLe_of_monic_hasXDegLe hf_mon hf_deg hf_x (r + 1) hr1
    have h2 : (f.coeff (r + 1) * ((r + 1 : ℕ) : k[X])).natDegree ≤ (f.coeff (r + 1)).natDegree :=
      le_trans natDegree_mul_le (by simp)
    nlinarith
  -- Step 1: `(ι fy)^(2*s) * coeff s (β ^ j) = ι num` with `hasWtLe d num (j * d + 2 * s * (n * d))`
  have hβ_pow : ∀ (j s : ℕ), ∃ num : k[X][X],
      hasWtLe d num (j * d + 2 * s * (n * d)) ∧
      (ι fy) ^ (2 * s) * PowerSeries.coeff s (β ^ j) = ι num := by
    intro j
    induction j with
    | zero =>
      intro s
      rw [pow_zero]
      cases s with
      | zero =>
        refine ⟨1, ?_, by simp⟩
        intro r hr; rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · simp [Polynomial.coeff_one, hr0] at hr
      | succ s' =>
        refine ⟨0, hasWtLe_zero d _, by simp [PowerSeries.coeff_one]⟩
    | succ j ihj =>
      intro s
      rw [pow_succ, PowerSeries.coeff_mul, Finset.mul_sum]
      have hpair : ∀ p ∈ Finset.antidiagonal s, ∃ num : k[X][X],
          hasWtLe d num ((j + 1) * d + 2 * s * (n * d)) ∧
          (ι fy) ^ (2 * s) * (PowerSeries.coeff p.1 (β ^ j) * PowerSeries.coeff p.2 β) = ι num := by
        intro p hp
        have hsum : p.1 + p.2 = s := Finset.mem_antidiagonal.mp hp
        rcases ihj p.1 with ⟨num1, hwt1, heq1⟩
        rcases henselCoeff_poly_rep f hd hf_mon hf_deg hf_x p.2 with ⟨num2, hwt2, heq2⟩
        refine ⟨num1 * num2, ?_, ?_⟩
        · refine hasWtLe_mono (hasWtLe_mul hwt1 hwt2) ?_
          have : (j * d + 2 * p.1 * (n * d)) + (2 * p.2 * n * d + d) =
              (j + 1) * d + 2 * (p.1 + p.2) * (n * d) := by ring
          rw [this, hsum]
        · have hexp : 2 * s = 2 * p.1 + 2 * p.2 := by omega
          rw [hexp, pow_add]
          calc (ι fy) ^ (2 * p.1) * (ι fy) ^ (2 * p.2) *
                  (PowerSeries.coeff p.1 (β ^ j) * PowerSeries.coeff p.2 β)
              = ((ι fy) ^ (2 * p.1) * PowerSeries.coeff p.1 (β ^ j)) *
                  ((ι fy) ^ (2 * p.2) * PowerSeries.coeff p.2 β) := by ring
            _ = ι num1 * ι num2 := by rw [heq1, heq2]
            _ = ι (num1 * num2) := (map_mul ι _ _).symm
      choose num_p hwt_p heq_p using hpair
      refine ⟨∑ p ∈ Finset.antidiagonal s, if h : p ∈ Finset.antidiagonal s then num_p p h else 0,
        hasWtLe_sum _ _ _ _ (fun p hp => by simp only [hp, ↓reduceDIte]; exact hwt_p p hp), ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [hp, ↓reduceDIte]; exact heq_p p hp
  -- Step 2: `coeff r ((C x + t)^i) = ι (C (C (i.choose r) * X^(i - r)))`
  have hx_pow : ∀ r : ℕ,
      PowerSeries.coeff r ((PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) ^ i) =
        ι (Polynomial.C (Polynomial.C (i.choose r : k) * Polynomial.X ^ (i - r))) := by
    intro r
    have hbin : (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) ^ i =
        ∑ m ∈ Finset.range (i + 1),
          PowerSeries.C (ι (Polynomial.C (Polynomial.C (i.choose m : k) * Polynomial.X ^ (i - m)))) *
            PowerSeries.X ^ m := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : PowerSeries.C (ι (Polynomial.C Polynomial.X)) ^ (i - m) =
          PowerSeries.C (ι (Polynomial.C (Polynomial.X ^ (i - m)))) := by simp only [← map_pow]
      have hcast : ((i.choose m : ℕ) : PowerSeries S) =
          PowerSeries.C (ι (Polynomial.C (Polynomial.C (i.choose m : k)))) := by
        simp [PowerSeries.C_eq_algebraMap]
      rw [h1, hcast, mul_comm (PowerSeries.X ^ m), mul_assoc, mul_comm (PowerSeries.X ^ m),
        ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, mul_comm (Polynomial.X ^ (i - m))]
    rw [hbin, map_sum]
    by_cases hr : r ≤ i
    · rw [Finset.sum_eq_single r]
      · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
      · intro m _ hne; rw [PowerSeries.coeff_C_mul_X_pow, if_neg hne.symm]
      · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) habs
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)]
      simp only [Nat.cast_zero, map_zero, zero_mul]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_le : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]
  -- Step 3: Combine via `PowerSeries.coeff_mul`!
  have hev_eq : evalXY (Polynomial.C (Polynomial.X ^ i) * Polynomial.X ^ j : k[X][X])
      (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β =
      (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) ^ i * β ^ j := by
    rw [evalXY_mul, evalXY_C, Polynomial.aeval_X_pow]
    congr 1
    induction j with
    | zero => simp [evalXY]
    | succ j ih => rw [pow_succ, evalXY_mul, evalXY_X, ih, pow_succ]
  rw [hev_eq, PowerSeries.coeff_mul, Finset.mul_sum]
  have hpair : ∀ p ∈ Finset.antidiagonal ν, ∃ num : k[X][X],
      hasWtLe d num (i + j * d + 2 * ν * (n * d)) ∧
      (ι fy) ^ (2 * ν) *
        (PowerSeries.coeff p.1 ((PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) ^ i) *
         PowerSeries.coeff p.2 (β ^ j)) = ι num := by
    intro p hp
    have hsum : p.1 + p.2 = ν := Finset.mem_antidiagonal.mp hp
    rcases hβ_pow j p.2 with ⟨num_s, hwt_s, heq_s⟩
    let rem := 2 * p.1
    let a_r : k[X] := Polynomial.C (i.choose p.1 : k) * Polynomial.X ^ (i - p.1)
    refine ⟨fy ^ rem * Polynomial.C a_r * num_s, ?_, ?_⟩
    · have ha_deg : a_r.natDegree ≤ i :=
        le_trans (natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
      have h1 := hasWtLe_mul (hasWtLe_mul (hasWtLe_pow hfy_wt rem) (hasWtLe_C (d := d) a_r)) hwt_s
      refine hasWtLe_mono h1 ?_
      have hcalc : rem * (n * d) + a_r.natDegree + (j * d + 2 * p.2 * (n * d)) =
          a_r.natDegree + j * d + 2 * (p.1 + p.2) * (n * d) := by dsimp only [rem]; ring
      rw [hcalc, hsum]
      omega
    · have hexp : 2 * ν = rem + 2 * p.2 := by dsimp only [rem]; omega
      rw [hexp, pow_add, hx_pow p.1]
      calc (ι fy) ^ rem * (ι fy) ^ (2 * p.2) * (ι (Polynomial.C a_r) * PowerSeries.coeff p.2 (β ^ j))
          = (ι fy) ^ rem * ι (Polynomial.C a_r) * ((ι fy) ^ (2 * p.2) * PowerSeries.coeff p.2 (β ^ j)) := by ring
        _ = (ι fy) ^ rem * ι (Polynomial.C a_r) * ι num_s := by rw [heq_s]
        _ = ι (fy ^ rem * Polynomial.C a_r * num_s) := by simp [map_mul, map_pow]
  choose num_p hwt_p heq_p using hpair
  refine ⟨∑ p ∈ Finset.antidiagonal ν, if h : p ∈ Finset.antidiagonal ν then num_p p h else 0,
    hasWtLe_sum _ _ _ _ (fun p hp => by simp only [hp, ↓reduceDIte]; exact hwt_p p hp), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [hp, ↓reduceDIte]; exact heq_p p hp

/-- **Stepanov's Elementary Upper Bound for Geometrically Irreducible Plane Curves over `𝔽_q`**:
If `k` is a finite field with `stepanovThreshold n d < Fintype.card k`, and `f(X, Y) ∈ k[X][Y]` is
geometrically irreducible, `Y`-monic of degree `n ≥ 1`, `X`-degree `≤ d` (`d ≥ 1`), and `Y`-separable,
then the number `N` of smooth `k`-rational points `(a, b) ∈ k × k` satisfies:
`2 * n * N ≤ (2 * n + 1) * Fintype.card k`! -/
theorem stepanov_curve_upper_bound {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (f : k[X][X]) (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) (hf_x : hasXDegLe f d)
    (hf_irred : Irreducible (f.map (Polynomial.mapRingHom (algebraMap k (AlgebraicClosure k)))))
    (hf_sep : ¬ f ∣ Polynomial.derivative f)
    (hq : stepanovThreshold n d < Fintype.card k) :
    2 * n * (Finset.univ.filter fun p : k × k =>
        evalXY f p.1 p.2 = 0 ∧ evalXY (Polynomial.derivative f) p.1 p.2 ≠ 0).card ≤
      (2 * n + 1) * Fintype.card k := by
  classical
  let q := Fintype.card k
  let D := n * d
  let M := 12 * n ^ 2 * D
  let A₂ := 12 * n * D + 2 * D
  let A₁ := 6 * n * (A₂ + 2 * M * D + 2 * D + 1) + 1
  have hq_gt : n * (A₁ + 2 * D) + 1 < q := hq
  have hD_pos : 1 ≤ D := Nat.mul_pos hn hd
  have hM_pos : 1 ≤ M := by dsimp only [M]; nlinarith
  have hM_lt_q : M < q := by
    have h1 : M ≤ A₁ := by
      have hMD : M ≤ 2 * M * D := by nlinarith
      have h6 : 2 * M * D ≤ 6 * n * (A₂ + 2 * M * D + 2 * D + 1) := by nlinarith
      dsimp only [A₁]; omega
    have h2 : A₁ ≤ n * (A₁ + 2 * D) := by nlinarith
    omega
  -- Step 1: Set up the universal Hasse–Schmidt representatives `H (i, j) ν`!
  let fy : k[X][X] := Polynomial.derivative f
  let S_loc := Localization.Away fy
  let ι : k[X][X] →ₐ[k] S_loc := (Algebra.ofId k[X][X] S_loc).restrictScalars k
  let inv_fy : S_loc := IsLocalization.Away.invSelf (S := S_loc) fy
  let β_univ := henselSeries f (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X) inv_fy
  have hrep := fun (i : Fin A₁) (j : Fin n) (ν : Fin M) =>
    universal_hasse_monomial_rep f hd hf_mon hf_deg hf_x i.1 j.1 ν.1
  choose H hH_wt hH_eq using hrep
  -- Step 2: Set up the linear map `L : (Fin A₁ × Fin n × Fin A₂ × Fin n → k) → (Fin M × Fin n × Fin B → k)`
  -- where `B = A₁ + A₂ + 2 * M * D + 2 * D + 1`!
  let B := A₁ + A₂ + 2 * M * D + 2 * D + 1
  let polyOfCoeff : (Fin A₂ × Fin n → k) → k[X][X] := fun c =>
    ∑ u : Fin A₂, ∑ v : Fin n,
      Polynomial.C (Polynomial.C (c (u, v)) * Polynomial.X ^ (u : ℕ)) * Polynomial.X ^ (v : ℕ)
  have hpoly_wt : ∀ c : Fin A₂ × Fin n → k, hasWtLe d (polyOfCoeff c) (A₂ + D) := by
    intro c
    refine hasWtLe_sum _ _ _ _ fun u _ => hasWtLe_sum _ _ _ _ fun v _ => ?_
    have h1 : hasWtLe d (Polynomial.C (Polynomial.C (c (u, v)) * Polynomial.X ^ (u : ℕ))) A₂ :=
      hasWtLe_mono (hasWtLe_C _) (le_trans (natDegree_C_mul_le _ _)
        (by rw [Polynomial.natDegree_X_pow]; exact u.2.le))
    have h2 : hasWtLe d (Polynomial.X ^ (v : ℕ) : k[X][X]) D :=
      hasWtLe_mono (hasWtLe_pow (hasWtLe_X d) v.1) (by have := v.2; dsimp only [D]; nlinarith)
    exact hasWtLe_mul h1 h2
  -- For a tuple of coefficients `C : (Fin A₁ × Fin n) → (Fin A₂ × Fin n → k)` and `ν : Fin M`,
  -- define `E_poly C ν := (∑ r : Fin A₁ × Fin n, polyOfCoeff (C r) * H r.1 r.2 ν) %ₘ f`!
  let E_poly : ((Fin A₁ × Fin n) → (Fin A₂ × Fin n → k)) → Fin M → k[X][X] := fun C ν =>
    (∑ r : Fin A₁ × Fin n, polyOfCoeff (C r) * H r.1 r.2 ν) %ₘ f
  have hE_wt : ∀ C ν, hasWtLe d (E_poly C ν) (B - 1) := by
    intro C ν
    refine hasWtLe_modByMonic hf_mon hf_deg hf_x (hasWtLe_sum _ _ _ _ fun r _ => ?_)
    have h1 := hasWtLe_mul (hpoly_wt (C r)) (hH_wt r.1 r.2 ν)
    refine hasWtLe_mono h1 ?_
    have hr1 : r.1.1 ≤ A₁ := r.1.2.le
    have hr2 : r.2.1 * d ≤ D := by have := r.2.2; dsimp only [D]; nlinarith
    have hν : 2 * ν.1 * (n * d) ≤ 2 * M * D := by
      change 2 * ν.1 * D ≤ 2 * M * D
      exact Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 ν.2.le)
    have hB1 : B - 1 = A₁ + A₂ + 2 * M * D + 2 * D := by dsimp only [B]; omega
    omega
  -- Linear map extracting the `(ν, l, m)`-th coefficient (`ν < M, l < n, m < B`) of `E_poly C ν`:
  let L_map : ((Fin A₁ × Fin n) → (Fin A₂ × Fin n → k)) →ₗ[k] (Fin M × Fin n × Fin B → k) :=
    { toFun := fun C idx => ((E_poly C idx.1).coeff idx.2.1.1).coeff idx.2.2.1
      map_add' := fun C₁ C₂ => by
        funext idx
        have hpoly_add : ∀ a b : Fin A₂ × Fin n → k,
            polyOfCoeff (a + b) = polyOfCoeff a + polyOfCoeff b := fun a b => by
          simp only [polyOfCoeff, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        have hE_add : E_poly (C₁ + C₂) idx.1 = E_poly C₁ idx.1 + E_poly C₂ idx.1 := by
          simp only [E_poly, Pi.add_apply, hpoly_add, add_mul, Finset.sum_add_distrib,
            Polynomial.add_modByMonic]
        simp [hE_add]
      map_smul' := fun a C => by
        funext idx
        have hpoly_smul : ∀ c : Fin A₂ × Fin n → k,
            polyOfCoeff (a • c) = Polynomial.C (Polynomial.C a) * polyOfCoeff c := fun c => by
          simp only [polyOfCoeff, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        have hC_mod : ∀ P : k[X][X],
            (Polynomial.C (Polynomial.C a) * P) %ₘ f =
              Polynomial.C (Polynomial.C a) * (P %ₘ f) := fun P => by
          have hdiv := (Polynomial.modByMonic_add_div P f).symm
          have hmul0 : (Polynomial.C (Polynomial.C a) * (f * (P /ₘ f))) %ₘ f = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mpr
              ⟨Polynomial.C (Polynomial.C a) * (P /ₘ f), by ring⟩
          conv_lhs => rw [hdiv, mul_add, Polynomial.add_modByMonic, hmul0, add_zero]
          apply (Polynomial.modByMonic_eq_self_iff hf_mon).mpr
          refine lt_of_le_of_lt (le_trans (Polynomial.degree_mul_le _ _) ?_)
            (Polynomial.degree_modByMonic_lt P hf_mon)
          calc Polynomial.degree (Polynomial.C (Polynomial.C a)) + Polynomial.degree (P %ₘ f)
              ≤ 0 + Polynomial.degree (P %ₘ f) := add_le_add_left Polynomial.degree_C_le _
            _ = Polynomial.degree (P %ₘ f) := zero_add _
        have hE_smul : E_poly (a • C) idx.1 = Polynomial.C (Polynomial.C a) * E_poly C idx.1 := by
          simp only [E_poly, Pi.smul_apply, hpoly_smul, mul_assoc, ← Finset.mul_sum, hC_mod]
        simp [hE_smul] }
  -- Step 3: Dimension count ⇒ `∃ C ≠ 0` in `ker L_map`!
  have hdim_lt : Module.finrank k (Fin M × Fin n × Fin B → k) <
      Module.finrank k ((Fin A₁ × Fin n) → (Fin A₂ × Fin n → k)) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
    -- Goal: `M * (n * B) < A₁ * n * (A₂ * n)`!
    have hA₂_sub : n * A₂ = M + 2 * n * D := by dsimp only [A₂, M]; ring
    have hcore : M * B < n * A₁ * A₂ := by
      have h1 : n * A₁ * A₂ = M * A₁ + 2 * n * D * A₁ := by
        calc n * A₁ * A₂ = A₁ * (n * A₂) := by ring
          _ = A₁ * (M + 2 * n * D) := by rw [hA₂_sub]
          _ = M * A₁ + 2 * n * D * A₁ := by ring
      have hM_eq : M = 2 * n * D * (6 * n) := by dsimp only [M]; ring
      have hA₁_lt : 6 * n * (A₂ + 2 * M * D + 2 * D + 1) < A₁ := by dsimp only [A₁]; omega
      have h2 : M * (A₂ + 2 * M * D + 2 * D + 1) < 2 * n * D * A₁ := by
        calc M * (A₂ + 2 * M * D + 2 * D + 1)
            = (2 * n * D) * (6 * n * (A₂ + 2 * M * D + 2 * D + 1)) := by
              conv_lhs => rw [hM_eq]
              ring
          _ < (2 * n * D) * A₁ := Nat.mul_lt_mul_of_pos_left hA₁_lt (by positivity)
      have hB_eq : M * B = M * A₁ + M * (A₂ + 2 * M * D + 2 * D + 1) := by dsimp only [B]; ring
      omega
    have hlhs : M * (n * B) = n * (M * B) := by ring
    have hrhs : A₁ * n * (A₂ * n) = n * (n * A₁ * A₂) := by ring
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul_of_pos_left hcore (by omega : 0 < n)
  have hker_ne : LinearMap.ker L_map ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L_map := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨C, hC_ker, hC_ne⟩
  -- So `E_poly C ν = 0` for ALL `ν : Fin M`!
  have hE_zero : ∀ ν : Fin M, E_poly C ν = 0 := by
    intro ν
    apply Polynomial.ext; intro l
    apply Polynomial.ext; intro m
    simp only [Polynomial.coeff_zero]
    by_cases hl : l < n
    · by_cases hm : m < B
      · have h0 := congr_fun (LinearMap.mem_ker.mp hC_ker) (ν, ⟨l, hl⟩, ⟨m, hm⟩)
        simpa [L_map] using h0
      · -- `m ≥ B`: by `hE_wt`, `((E_poly C ν).coeff l).natDegree ≤ B - 1 < m`!
        by_cases hcl0 : (E_poly C ν).coeff l = 0
        · simp [hcl0]
        · have hdeg := hE_wt C ν l hcl0
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · -- `l ≥ n`: `(E_poly C ν).degree < n`!
      have hdeg_lt : (E_poly C ν).degree < (n : WithBot ℕ) := by
        have hlt := Polynomial.degree_modByMonic_lt
          (∑ r : Fin A₁ × Fin n, polyOfCoeff (C r) * H r.1 r.2 ν) hf_mon
        rwa [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg] at hlt
      rw [(Polynomial.degree_lt_iff_coeff_zero _ n).mp hdeg_lt l (by omega), Polynomial.coeff_zero]
  -- Step 4: Construct the auxiliary polynomial `Φ := ∑ r : Fin A₁ × Fin n, (polyOfCoeff (C r)) ^ q * (X^r.1 * Y^r.2)`!
  let monG : Fin A₁ × Fin n → k[X][X] := fun r =>
    Polynomial.C (Polynomial.X ^ (r.1 : ℕ)) * Polynomial.X ^ (r.2 : ℕ)
  let Φ : k[X][X] := ∑ r : Fin A₁ × Fin n, (polyOfCoeff (C r)) ^ q * monG r
  -- Step 5: Show `(multMatrix f n Φ).det ≠ 0` using `sum_pow_q_mul_ne_zero` over `K̄ = AlgebraicClosure k`!
  have hdet_ne : (multMatrix f n Φ).det ≠ 0 := by
    let K := AlgebraicClosure k
    let φK : k →+* K := algebraMap k K
    let φX : k[X] →+* K[X] := Polynomial.mapRingHom φK
    let fK : K[X][X] := f.map φX
    have hfK_mon : fK.Monic := hf_mon.map φX
    have hfK_deg : fK.natDegree = n := by rw [hf_mon.natDegree_map, hf_deg]
    have hfK_x : hasXDegLe fK d := fun j => by
      dsimp only [fK]; rw [Polynomial.coeff_map]
      exact le_trans Polynomial.natDegree_map_le (hf_x j)
    have hfK_sep : ¬ fK ∣ Polynomial.derivative fK := by
      intro ⟨Q, hQ⟩
      -- If `fK ∣ fK.derivative`, then `fK.derivative %ₘ fK = 0`, so `(f.derivative %ₘ f).map φX = 0`!
      have hmodK : Polynomial.derivative fK %ₘ fK = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hfK_mon).mpr ⟨Q, hQ⟩
      have hder_map : Polynomial.derivative fK = (Polynomial.derivative f).map φX :=
        Polynomial.derivative_map f φX
      rw [hder_map, ← Polynomial.map_modByMonic φX hf_mon] at hmodK
      have hφX_inj : Function.Injective φX := Polynomial.map_injective φK φK.injective
      have hmod0 : Polynomial.derivative f %ₘ f = 0 :=
        Polynomial.map_injective φX hφX_inj (by simpa using hmodK)
      exact hf_sep ((Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mp hmod0)
    -- Pick a smooth `K`-point `(a₀, b₀)` of `fK = 0`!
    rcases exists_smooth_point_algClosed hn hfK_mon hfK_deg hf_irred hfK_sep with ⟨a₀, b₀, hfa₀, hfy₀⟩
    let β₀ : PowerSeries K := henselSeries fK a₀ b₀ (evalXY (Polynomial.derivative fK) a₀ b₀)⁻¹
    have hβ₀_root : evalXY fK (PowerSeries.C a₀ + PowerSeries.X) β₀ = 0 :=
      henselSeries_eval_eq_zero fK a₀ b₀ _ hfa₀ (mul_inv_cancel₀ hfy₀)
    -- Define the `K`-algebra hom `ψ : K[X][Y] →ₐ[K] K⟦t⟧` by `P ↦ evalXY P (C a₀ + t) β₀`!
    let evPS : K[X][X] → PowerSeries K := fun P => evalXY P (PowerSeries.C a₀ + PowerSeries.X) β₀
    have hevPS_add : ∀ P Q, evPS (P + Q) = evPS P + evPS Q := fun P Q => evalXY_add P Q _ _
    have hevPS_mul : ∀ P Q, evPS (P * Q) = evPS P * evPS Q := fun P Q => evalXY_mul P Q _ _
    have hevPS_sum : ∀ (s : Finset (Fin A₁ × Fin n)) (g : Fin A₁ × Fin n → K[X][X]),
        evPS (∑ i ∈ s, g i) = ∑ i ∈ s, evPS (g i) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [evPS, evalXY]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hevPS_add, ih]
    have hevPS_pow : ∀ (P : K[X][X]) (m : ℕ), evPS (P ^ m) = (evPS P) ^ m := by
      intro P m; induction m with
      | zero => simp [evPS, evalXY]
      | succ m ih => rw [pow_succ, pow_succ, hevPS_mul, ih]
    -- Key order bound: for any `h ∈ K[X][Y]` with `hasWtLe d h W` and `¬ fK ∣ h`,
    -- `order (evPS h) ≤ n * (W + (n - 1) * d)`!
    have hord_bound : ∀ (h : K[X][X]) (W : ℕ), hasWtLe d h W → ¬ fK ∣ h →
        PowerSeries.order (evPS h) ≤ ((n * (W + (n - 1) * d) : ℕ) : ENat) := by
      intro h W hh hndvd
      rcases dvd_mul_sub_det_multMatrix hn hfK_mon hfK_deg (h := h) with ⟨q_h, r, hr⟩
      have hev_det : evPS (h * q_h) = evPS (Polynomial.C (multMatrix fK n h).det) := by
        have h1 := congr_arg evPS hr
        have hsub : evPS (h * q_h - Polynomial.C (multMatrix fK n h).det) =
            evPS (h * q_h) - evPS (Polynomial.C (multMatrix fK n h).det) := by
          apply eq_sub_of_add_eq
          rw [← hevPS_add, sub_add_cancel]
        rw [hsub, hevPS_mul, hevPS_mul] at h1
        have hfK0 : evPS fK = 0 := hβ₀_root
        rw [hfK0, zero_mul] at h1
        rw [hevPS_mul]
        exact sub_eq_zero.mp h1
      have hdetK_ne : (multMatrix fK n h).det ≠ 0 :=
        det_multMatrix_ne_zero_of_not_dvd hn hfK_mon hfK_deg hf_irred hndvd
      have hdet_deg : (multMatrix fK n h).det.natDegree ≤ n * (W + (n - 1) * d) :=
        matrix_det_natDegree_le _ _ (multMatrix_natDegree_le hfK_mon hfK_deg hfK_x hh)
      -- `evPS (C P)` is `(P.comp (X + C a₀) : K⟦t⟧)`, which has `order ≤ P.natDegree`!
      have hdet_ps : evPS (Polynomial.C (multMatrix fK n h).det) =
          (((multMatrix fK n h).det.comp (Polynomial.X + Polynomial.C a₀) : K[X]) : PowerSeries K) := by
        dsimp only [evPS]
        rw [evalXY_C]
        set P := (multMatrix fK n h).det
        clear hdetK_ne hdet_deg hev_det hr
        induction P using Polynomial.induction_on' with
        | add u v ihu ihv => simp [Polynomial.add_comp, map_add, ihu, ihv]
        | monomial m c =>
          simp [Polynomial.monomial_comp, Polynomial.aeval_monomial,
            PowerSeries.algebraMap_apply, Polynomial.coe_mul, Polynomial.coe_pow,
            Polynomial.coe_C, Polynomial.coe_add, Polynomial.coe_X, add_comm]
      let Q_det : K[X] := (multMatrix fK n h).det.comp (Polynomial.X + Polynomial.C a₀)
      have hQ_ne : Q_det ≠ 0 := by
        intro hz
        have hcomp := congr_arg (fun p : K[X] => p.comp (Polynomial.X - Polynomial.C a₀)) hz
        simp only [Q_det, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
          Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at hcomp
        exact hdetK_ne hcomp
      have hQ_deg : Q_det.natDegree ≤ n * (W + (n - 1) * d) := by
        have h1 : Q_det.natDegree = (multMatrix fK n h).det.natDegree := by
          dsimp only [Q_det]
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        omega
      have hord_Q : PowerSeries.order (Q_det : PowerSeries K) ≤ ((n * (W + (n - 1) * d) : ℕ) : ENat) := by
        have hnz : PowerSeries.coeff Q_det.natDegree (Q_det : PowerSeries K) ≠ 0 := by
          rw [Polynomial.coeff_coe]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
        have hle1 : PowerSeries.order (Q_det : PowerSeries K) ≤ (Q_det.natDegree : ENat) :=
          PowerSeries.order_le _ hnz
        exact le_trans hle1 (Nat.cast_le.mpr hQ_deg)
      have hle_mul : PowerSeries.order (evPS h) ≤ PowerSeries.order (evPS h * evPS q_h) := by
        rw [PowerSeries.order_mul]; exact le_self_add
      rw [← hevPS_mul, hev_det, hdet_ps] at hle_mul
      exact le_trans hle_mul hord_Q
    -- Apply `sum_pow_q_mul_ne_zero` to `ψ r := evPS ((monG r).map φX)` and `F r := evPS ((polyOfCoeff (C r)).map φX)`!
    rcases FiniteField.card k (ringChar k) with ⟨e, _, hcard_k⟩
    have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
    haveI : Fact (ringChar k).Prime := ⟨hp⟩
    haveI : CharP k (ringChar k) := ringChar.charP k
    haveI : CharP K (ringChar k) := charP_of_injective_ringHom φK.injective (ringChar k)
    have hψ_ord : ∀ c : Fin A₁ × Fin n → K, c ≠ 0 →
        PowerSeries.order (∑ r : Fin A₁ × Fin n,
          PowerSeries.C (c r) * evPS ((monG r).map φX)) < ((ringChar k ^ (e : ℕ) : ℕ) : ENat) := by
      intro c hc_ne
      let g_c : K[X][X] := ∑ r : Fin A₁ × Fin n,
        Polynomial.C (Polynomial.C (c r) * Polynomial.X ^ (r.1 : ℕ)) * Polynomial.X ^ (r.2 : ℕ)
      have hg_ev : ∑ r : Fin A₁ × Fin n, PowerSeries.C (c r) * evPS ((monG r).map φX) = evPS g_c := by
        dsimp only [g_c]
        rw [hevPS_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : (monG r).map φX =
            Polynomial.C (Polynomial.X ^ (r.1 : ℕ)) * Polynomial.X ^ (r.2 : ℕ) := by
          dsimp only [monG, φX]
          simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        rw [h1]
        have h2 : Polynomial.C (Polynomial.C (c r) * Polynomial.X ^ (r.1 : ℕ)) * Polynomial.X ^ (r.2 : ℕ) =
            Polynomial.C (Polynomial.C (c r)) * (Polynomial.C (Polynomial.X ^ (r.1 : ℕ)) * Polynomial.X ^ (r.2 : ℕ)) := by
          rw [map_mul, mul_assoc]
        rw [h2, hevPS_mul]
        congr 1
        simp [evPS, evalXY, PowerSeries.C_eq_algebraMap]
      rw [hg_ev]
      -- `g_c ≠ 0` and `g_c.natDegree < n` ⇒ `¬ fK ∣ g_c`!
      have hg_coeff : ∀ r : Fin A₁ × Fin n, ((g_c.coeff r.2.1).coeff r.1.1) = c r := by
        intro r
        have hcsum : ∀ (s : Finset (Fin A₁ × Fin n)) (P : Fin A₁ × Fin n → K[X][X]) (m : ℕ),
            (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
          intro s P m; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
        have hcsum1 : ∀ (s : Finset (Fin A₁ × Fin n)) (P : Fin A₁ × Fin n → K[X]) (m : ℕ),
            (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
          intro s P m; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
        dsimp only [g_c]
        rw [hcsum, hcsum1]
        rw [Finset.sum_eq_single r]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
        · intro x _ hne
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          by_cases h2 : r.2.1 = x.2.1
          · rw [if_pos h2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              if_neg (fun h1 => hne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))), mul_zero]
          · rw [if_neg h2, Polynomial.coeff_zero]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      have hg_ne : g_c ≠ 0 := by
        intro hz; apply hc_ne; funext r
        rw [← hg_coeff r, hz, Polynomial.coeff_zero, Polynomial.coeff_zero, Pi.zero_apply]
      have hg_ndvd : ¬ fK ∣ g_c := by
        rintro ⟨Q, hQ⟩
        have hQ_ne : Q ≠ 0 := fun hz => hg_ne (by simp [hQ, hz])
        have hdeg_ge : n ≤ g_c.natDegree := by
          rw [hQ, Polynomial.natDegree_mul hfK_mon.ne_zero hQ_ne, hfK_deg]; omega
        have hdeg_lt : g_c.degree < (n : WithBot ℕ) := by
          refine (Polynomial.degree_lt_iff_coeff_zero g_c n).mpr fun l hl => ?_
          have hcsum : ∀ (s : Finset (Fin A₁ × Fin n)) (P : Fin A₁ × Fin n → K[X][X]) (m : ℕ),
              (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
            intro s P m; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
          dsimp only [g_c]; rw [hcsum]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by have := x.2.2; omega), mul_zero]
        have hlt_n : g_c.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hg_ne).mpr hdeg_lt
        omega
      have hg_wt : hasWtLe d g_c (A₁ + D) := by
        refine hasWtLe_sum _ _ _ _ fun r _ => ?_
        have h1 : hasWtLe d (Polynomial.C (Polynomial.C (c r) * Polynomial.X ^ (r.1 : ℕ))) A₁ :=
          hasWtLe_mono (hasWtLe_C _) (le_trans (natDegree_C_mul_le _ _)
            (by rw [Polynomial.natDegree_X_pow]; exact r.1.2.le))
        have h2 : hasWtLe d (Polynomial.X ^ (r.2 : ℕ) : K[X][X]) D :=
          hasWtLe_mono (hasWtLe_pow (hasWtLe_X d) r.2.1) (by have := r.2.2; dsimp only [D]; nlinarith)
        exact hasWtLe_mul h1 h2
      have hord_le := hord_bound g_c (A₁ + D) hg_wt hg_ndvd
      refine lt_of_le_of_lt hord_le ?_
      rw [← hcard_k]
      have hnd : (n - 1) * d ≤ D := Nat.mul_le_mul_right d (Nat.sub_le n 1)
      have hlt_q : n * (A₁ + D + (n - 1) * d) < q := by
        have h1 : n * (A₁ + D + (n - 1) * d) ≤ n * (A₁ + 2 * D) :=
          Nat.mul_le_mul_left n (by omega)
        omega
      exact_mod_cast hlt_q
    -- Show `F r := evPS ((polyOfCoeff (C r)).map φX)` is nonzero!
    let F_K : Fin A₁ × Fin n → PowerSeries K := fun r => evPS ((polyOfCoeff (C r)).map φX)
    have hF_ne : F_K ≠ 0 := by
      intro hF0
      apply hC_ne
      funext r uv
      -- If `F_K r = 0`, then `fK ∣ (polyOfCoeff (C r)).map φX`, so `(polyOfCoeff (C r)).map φX = 0`!
      have hFr0 : evPS ((polyOfCoeff (C r)).map φX) = 0 := congr_fun hF0 r
      have hP_dvd : fK ∣ (polyOfCoeff (C r)).map φX := by
        by_contra hndvd
        have hwtK : hasWtLe d ((polyOfCoeff (C r)).map φX) (A₂ + D) := by
          intro j hj
          rw [Polynomial.coeff_map] at hj ⊢
          have hj0 : (polyOfCoeff (C r)).coeff j ≠ 0 := fun hz => hj (by simp [hz])
          exact le_trans (Nat.add_le_add_right Polynomial.natDegree_map_le _) (hpoly_wt (C r) j hj0)
        have hle := hord_bound _ (A₂ + D) hwtK hndvd
        rw [hFr0, PowerSeries.order_zero] at hle
        exact absurd (top_le_iff.mp hle) (ENat.coe_ne_top _)
      have hP_zero : polyOfCoeff (C r) = 0 := by
        by_contra hPne
        have hPK_ne : (polyOfCoeff (C r)).map φX ≠ 0 := fun hz =>
          hPne (Polynomial.map_injective φX (Polynomial.map_injective φK φK.injective) (by simpa using hz))
        rcases hP_dvd with ⟨Q, hQ⟩
        have hQ_ne : Q ≠ 0 := fun hz => hPK_ne (by simp [hQ, hz])
        have hdeg_ge : n ≤ ((polyOfCoeff (C r)).map φX).natDegree := by
          rw [hQ, Polynomial.natDegree_mul hfK_mon.ne_zero hQ_ne, hfK_deg]; omega
        have hdeg_lt : (polyOfCoeff (C r)).degree < (n : WithBot ℕ) := by
          refine (Polynomial.degree_lt_iff_coeff_zero _ n).mpr fun l hl => ?_
          have hcsumA : ∀ (s : Finset (Fin A₂)) (P : Fin A₂ → k[X][X]) (m : ℕ),
              (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
            intro s P m; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
          have hcsumn : ∀ (s : Finset (Fin n)) (P : Fin n → k[X][X]) (m : ℕ),
              (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
            intro s P m; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
          dsimp only [polyOfCoeff]; rw [hcsumA]
          refine Finset.sum_eq_zero fun u _ => by
            rw [hcsumn]; refine Finset.sum_eq_zero fun v _ => ?_
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by have := v.2; omega), mul_zero]
        have hlt_n : ((polyOfCoeff (C r)).map φX).natDegree < n := by
          refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
          exact (Polynomial.natDegree_lt_iff_degree_lt hPne).mpr hdeg_lt
        omega
      -- Extract `C r uv = 0` from `polyOfCoeff (C r) = 0`!
      have hcoeff0 : ((polyOfCoeff (C r)).coeff uv.2.1).coeff uv.1.1 = 0 := by simp [hP_zero]
      have hcoeff_eq : ((polyOfCoeff (C r)).coeff uv.2.1).coeff uv.1.1 = C r uv := by
        have hcsumA : ∀ (s : Finset (Fin A₂)) (P : Fin A₂ → k[X][X]) (m : ℕ),
            (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
          intro s P m; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
        have hcsumn : ∀ (s : Finset (Fin n)) (P : Fin n → k[X][X]) (m : ℕ),
            (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
          intro s P m; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
        have hcsumA1 : ∀ (s : Finset (Fin A₂)) (P : Fin A₂ → k[X]) (m : ℕ),
            (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
          intro s P m; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
        have hcsumn1 : ∀ (s : Finset (Fin n)) (P : Fin n → k[X]) (m : ℕ),
            (∑ x ∈ s, P x).coeff m = ∑ x ∈ s, (P x).coeff m := by
          intro s P m; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
        dsimp only [polyOfCoeff]
        rw [hcsumA, hcsumA1]
        rw [Finset.sum_eq_single uv.1]
        · rw [hcsumn, hcsumn1, Finset.sum_eq_single uv.2]
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
          · intro v _ hv
            simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
            rw [if_neg (fun h => hv (Fin.ext h.symm)), Polynomial.coeff_zero]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · intro u _ hu
          rw [hcsumn, hcsumn1]
          refine Finset.sum_eq_zero fun v _ => ?_
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          split_ifs
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              if_neg (fun h => hu (Fin.ext h.symm)), mul_zero]
          · exact Polynomial.coeff_zero _
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hcoeff_eq] at hcoeff0
      exact hcoeff0
    -- By `sum_pow_q_mul_ne_zero`, `evPS (Φ.map φX) ≠ 0`!
    have hΦ_ev_ne : evPS (Φ.map φX) ≠ 0 := by
      have hmap : Φ.map φX =
          ∑ r : Fin A₁ × Fin n, ((polyOfCoeff (C r)).map φX) ^ (ringChar k ^ (e : ℕ)) * (monG r).map φX := by
        dsimp only [Φ, q]
        rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun r _ => by
          rw [Polynomial.map_mul, Polynomial.map_pow, hcard_k]
      rw [hmap, hevPS_sum]
      simp_rw [hevPS_mul, hevPS_pow]
      exact sum_pow_q_mul_ne_zero (fun r => evPS ((monG r).map φX)) hψ_ord F_K hF_ne
    -- Therefore `¬ fK ∣ Φ.map φX`, so `(multMatrix fK n (Φ.map φX)).det ≠ 0`, hence `(multMatrix f n Φ).det ≠ 0`!
    have hΦK_ndvd : ¬ fK ∣ Φ.map φX := by
      rintro ⟨Q, hQ⟩
      apply hΦ_ev_ne
      rw [hQ, hevPS_mul, show evPS fK = 0 from hβ₀_root, zero_mul]
    have hdetK_ne := det_multMatrix_ne_zero_of_not_dvd hn hfK_mon hfK_deg hf_irred hΦK_ndvd
    intro hdet0
    apply hdetK_ne
    have hM_map : multMatrix fK n (Φ.map φX) = (multMatrix f n Φ).map φX := by
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, multMatrix, Matrix.of_apply, fK]
      rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φX hf_mon, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X]
    rw [hM_map]
    change (φX.mapMatrix (multMatrix f n Φ)).det ≠ 0 |> fun _ => _
    have h1 : ((multMatrix f n Φ).map φX).det = φX ((multMatrix f n Φ).det) :=
      (φX.map_det (multMatrix f n Φ)).symm
    rw [h1, hdet0, map_zero]
  -- Step 6: Show `PowerSeries.X ^ M ∣ evalXY Φ (C a + t) β_ab` at every smooth `k`-point `(a, b)`!
  have hvanish : ∀ (a b : k), evalXY f a b = 0 → evalXY fy a b ≠ 0 →
      (PowerSeries.X : PowerSeries k) ^ M ∣
        evalXY Φ (PowerSeries.C a + PowerSeries.X) (henselSeries f a b (evalXY fy a b)⁻¹) := by
    intro a b hfab hfyab
    let β_ab := henselSeries f a b (evalXY fy a b)⁻¹
    -- Algebra hom `ev_ab : S_loc →ₐ[k] k` sending `X ↦ a, Y ↦ b, inv_fy ↦ (evalXY fy a b)⁻¹`!
    let ev0 : k[X][X] →ₐ[k] k :=
      { toFun := fun P => evalXY P a b
        map_one' := by simp [evalXY]
        map_mul' := fun P Q => evalXY_mul P Q a b
        map_zero' := by simp [evalXY]
        map_add' := fun P Q => evalXY_add P Q a b
        commutes' := fun c => by simp [evalXY] }
    have hev0_unit : IsUnit (ev0 fy) := isUnit_iff_ne_zero.mpr hfyab
    let evS : S_loc →ₐ[k] k :=
      { IsLocalization.Away.lift fy hev0_unit with
        commutes' := fun c => by
          change IsLocalization.Away.lift fy hev0_unit (algebraMap k[X][X] S_loc (algebraMap k k[X][X] c)) = c
          rw [IsLocalization.Away.lift_eq]
          exact ev0.commutes c }
    have hevS_comp : ∀ P : k[X][X], evS (ι P) = evalXY P a b := fun P => by
      change IsLocalization.Away.lift fy hev0_unit (algebraMap k[X][X] S_loc P) = evalXY P a b
      rw [IsLocalization.Away.lift_eq]; rfl
    have hevS_inv : evS inv_fy = (evalXY fy a b)⁻¹ := by
      have h1 : evS (ι fy) * evS inv_fy = 1 := by
        rw [← map_mul]; change evS (algebraMap k[X][X] S_loc fy * IsLocalization.Away.invSelf fy) = 1
        rw [IsLocalization.Away.mul_invSelf, map_one]
      rw [hevS_comp] at h1
      exact (eq_inv_of_mul_eq_one_right h1)
    -- By functoriality `map_henselCoeff`, `evS` maps `β_univ` to `β_ab`!
    have hmap_β : ∀ m, evS (PowerSeries.coeff m β_univ) = PowerSeries.coeff m β_ab := fun m => by
      simp only [β_univ, β_ab, henselSeries, PowerSeries.coeff_mk]
      rw [map_henselCoeff evS f, hevS_comp, hevS_comp, hevS_inv]
      simp [evalXY]
    let evSPS : PowerSeries S_loc →ₐ[k] PowerSeries k :=
      { PowerSeries.map evS.toRingHom with
        commutes' := fun c => by
          ext m; simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
            MonoidHom.toOneHom_coe, MonoidHom.coe_coe, PowerSeries.coeff_map,
            PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
          split_ifs <;> simp [evS.commutes] }
    have hβ_map : evSPS β_univ = β_ab := by
      ext m; exact hmap_β m
    -- Show `coeff ν (evalXY Φ (C a + t) β_ab) = 0` for all `ν < M`!
    have hcoeff_zero : ∀ ν : Fin M,
        PowerSeries.coeff ν.1 (evalXY Φ (PowerSeries.C a + PowerSeries.X) β_ab) = 0 := by
      intro ν
      -- Expand `evalXY Φ ... = ∑ r, (evalXY (polyOfCoeff (C r)) ...)^q * evalXY (monG r) ...`
      have hΦ_ev : evalXY Φ (PowerSeries.C a + PowerSeries.X) β_ab =
          ∑ r : Fin A₁ × Fin n,
            (evalXY (polyOfCoeff (C r)) (PowerSeries.C a + PowerSeries.X) β_ab) ^ q *
              evalXY (monG r) (PowerSeries.C a + PowerSeries.X) β_ab := by
        have hsum : ∀ (s : Finset (Fin A₁ × Fin n)) (P : Fin A₁ × Fin n → k[X][X]),
            evalXY (∑ r ∈ s, P r) (PowerSeries.C a + PowerSeries.X) β_ab =
              ∑ r ∈ s, evalXY (P r) (PowerSeries.C a + PowerSeries.X) β_ab := by
          intro s P; induction s using Finset.induction_on with
          | empty => simp [evalXY]
          | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evalXY_add, ih]
        have hpow : ∀ (P : k[X][X]) (m : ℕ),
            evalXY (P ^ m) (PowerSeries.C a + PowerSeries.X) β_ab =
              (evalXY P (PowerSeries.C a + PowerSeries.X) β_ab) ^ m := by
          intro P m; induction m with
          | zero => simp [evalXY]
          | succ m ih => rw [pow_succ, pow_succ, evalXY_mul, ih]
        dsimp only [Φ]; rw [hsum]
        refine Finset.sum_congr rfl fun r _ => by rw [evalXY_mul, hpow]
      rw [hΦ_ev, map_sum]
      -- In each term, `coeff j (F^q) = 0` for `1 ≤ j < q`, so only `(0, ν)` survives!
      have hterm_eq : ∀ r : Fin A₁ × Fin n,
          PowerSeries.coeff ν.1
            ((evalXY (polyOfCoeff (C r)) (PowerSeries.C a + PowerSeries.X) β_ab) ^ q *
              evalXY (monG r) (PowerSeries.C a + PowerSeries.X) β_ab) =
          evalXY (polyOfCoeff (C r)) a b *
            PowerSeries.coeff ν.1 (evalXY (monG r) (PowerSeries.C a + PowerSeries.X) β_ab) := by
        intro r
        rw [PowerSeries.coeff_mul]
        rw [Finset.sum_eq_single (0, ν.1)]
        · have hc0 := (coeff_pow_card_finField
            (evalXY (polyOfCoeff (C r)) (PowerSeries.C a + PowerSeries.X) β_ab)).1
          rw [hc0]
          congr 1
          -- `coeff 0 (evalXY P (C a + t) β_ab) = evalXY P a b`!
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          have hconst : ∀ P : k[X][X],
              PowerSeries.constantCoeff (evalXY P (PowerSeries.C a + PowerSeries.X) β_ab) =
                evalXY P a b := by
            intro P
            induction P using Polynomial.induction_on' with
            | add u v ihu ihv => simp [evalXY_add, map_add, ihu, ihv]
            | monomial m p =>
              simp only [evalXY, Polynomial.eval₂_monomial, map_mul, map_pow,
                Polynomial.coe_eval₂RingHom]
              have hβ0 : PowerSeries.constantCoeff β_ab = b := by
                rw [← PowerSeries.coeff_zero_eq_constantCoeff]
                simp [β_ab, henselSeries, henselCoeff_zero]
              rw [hβ0]; congr 1
              induction p using Polynomial.induction_on' with
              | add u v ihu ihv => simp only [Polynomial.eval₂_add, map_add, ihu, ihv]
              | monomial l c =>
                simp [Polynomial.eval₂_monomial, PowerSeries.constantCoeff_C,
                  PowerSeries.constantCoeff_X]
          exact hconst (polyOfCoeff (C r))
        · intro p hp hne
          have hsum := Finset.mem_antidiagonal.mp hp
          have hp1_pos : 1 ≤ p.1 := by
            by_contra h0; push_neg at h0
            have hp1 : p.1 = 0 := by omega
            exact hne (Prod.ext hp1 (by omega))
          have hp1_lt : p.1 < q := lt_of_le_of_lt (by omega) (lt_trans ν.2 hM_lt_q)
          rw [(coeff_pow_card_finField _).2 p.1 hp1_pos hp1_lt, zero_mul]
        · intro habs; exact absurd (Finset.mem_antidiagonal.mpr (zero_add ν.1)) habs
      simp_rw [hterm_eq]
      -- Multiply by `(evalXY fy a b) ^ (2 * ν.1) ≠ 0` and use `hE_zero ν`!
      have hfy_pow_ne : (evalXY fy a b) ^ (2 * ν.1) ≠ 0 := pow_ne_zero _ hfyab
      apply (mul_eq_zero.mp ?_).resolve_left hfy_pow_ne
      rw [Finset.mul_sum]
      have hterm_H : ∀ r : Fin A₁ × Fin n,
          (evalXY fy a b) ^ (2 * ν.1) *
            (evalXY (polyOfCoeff (C r)) a b *
              PowerSeries.coeff ν.1 (evalXY (monG r) (PowerSeries.C a + PowerSeries.X) β_ab)) =
          evalXY (polyOfCoeff (C r) * H r.1 r.2 ν) a b := by
        intro r
        have h1 := congr_arg evS (hH_eq r.1 r.2 ν)
        rw [map_mul, map_pow, hevS_comp, hevS_comp] at h1
        have hmap_ev : evS (PowerSeries.coeff ν.1
            (evalXY (monG r) (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β_univ)) =
            PowerSeries.coeff ν.1 (evalXY (monG r) (PowerSeries.C a + PowerSeries.X) β_ab) := by
          have h2 : evS (PowerSeries.coeff ν.1 (evalXY (monG r)
              (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β_univ)) =
              PowerSeries.coeff ν.1 (evSPS (evalXY (monG r)
                (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) β_univ)) := rfl
          rw [h2, evalXY_map_ringHom evSPS, hβ_map]
          have hx_map : evSPS (PowerSeries.C (ι (Polynomial.C Polynomial.X)) + PowerSeries.X) =
              PowerSeries.C a + PowerSeries.X := by
            ext m
            simp only [evSPS, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              PowerSeries.coeff_map, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
            split_ifs <;> simp [hevS_comp, evalXY]
          rw [hx_map]
        rw [hmap_ev] at h1
        have h1' : evalXY fy a b ^ (2 * ν.1) *
            PowerSeries.coeff ν.1 (evalXY (monG r) (PowerSeries.C a + PowerSeries.X) β_ab) =
            evalXY (H r.1 r.2 ν) a b := h1
        conv_rhs => rw [evalXY_mul, ← h1']
        ring
      simp_rw [hterm_H]
      -- `∑ r, evalXY (polyOfCoeff (C r) * H r.1 r.2 ν) a b = evalXY (E_poly C ν) a b = 0`!
      have hsum_ev : ∑ r : Fin A₁ × Fin n, evalXY (polyOfCoeff (C r) * H r.1 r.2 ν) a b =
          evalXY (∑ r : Fin A₁ × Fin n, polyOfCoeff (C r) * H r.1 r.2 ν) a b := by
        have hsum : ∀ (s : Finset (Fin A₁ × Fin n)) (P : Fin A₁ × Fin n → k[X][X]),
            evalXY (∑ r ∈ s, P r) a b = ∑ r ∈ s, evalXY (P r) a b := by
          intro s P; induction s using Finset.induction_on with
          | empty => simp [evalXY]
          | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evalXY_add, ih]
        exact (hsum _ _).symm
      rw [hsum_ev]
      have hdiv := (Polynomial.modByMonic_add_div (∑ r : Fin A₁ × Fin n, polyOfCoeff (C r) * H r.1 r.2 ν) f).symm
      rw [hdiv, evalXY_add, evalXY_mul, hfab, zero_mul, add_zero]
      change evalXY (E_poly C ν) a b = 0
      rw [hE_zero ν]; simp [evalXY]
    -- `coeff ν = 0` for all `ν < M` ⇒ `X ^ M ∣ ...`!
    refine ⟨PowerSeries.mk fun j =>
        PowerSeries.coeff (j + M) (evalXY Φ (PowerSeries.C a + PowerSeries.X) β_ab), ?_⟩
    ext m
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hm : M ≤ m
    · rw [if_pos hm, PowerSeries.coeff_mk, Nat.sub_add_cancel hm]
    · rw [if_neg hm]; exact hcoeff_zero ⟨m, by omega⟩
  -- Step 7: For every `a : k`, `(X - C a) ^ (r_a * M) ∣ (multMatrix f n Φ).det`,
  -- where `r_a = #{b : k | evalXY f a b = 0 ∧ evalXY fy a b ≠ 0}`!
  let S_pts : Finset (k × k) := Finset.univ.filter fun p : k × k =>
    evalXY f p.1 p.2 = 0 ∧ evalXY fy p.1 p.2 ≠ 0
  let fiber : k → Finset k := fun a => Finset.univ.filter fun b : k =>
    evalXY f a b = 0 ∧ evalXY fy a b ≠ 0
  have hdvd_a : ∀ a : k, (Polynomial.X - Polynomial.C a) ^ ((fiber a).card * M) ∣
      (multMatrix f n Φ).det := by
    intro a
    apply X_sub_C_pow_dvd_of_powerSeries_dvd
    let ev : k[X] →+* PowerSeries k :=
      Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X)
    have hdet_ev : ev ((multMatrix f n Φ).det) =
        (multMatrixR (f.map ev) n (Φ.map ev)).det := by
      rw [← multMatrix_map_eq ev hf_mon]
      exact ev.map_det (multMatrix f n Φ)
    rw [hdet_ev]
    let β_of : k → PowerSeries k := fun b => henselSeries f a b (evalXY fy a b)⁻¹
    have hprod_dvd : (∏ b ∈ fiber a, (Φ.map ev).eval (β_of b)) ∣
        (multMatrixR (f.map ev) n (Φ.map ev)).det := by
      refine prod_eval_dvd_det_multMatrixR (fiber a) β_of ?_ (f.map ev) (Φ.map ev) n
        (hf_mon.map ev) (by rw [hf_mon.natDegree_map, hf_deg]) ?_
      · intro b₁ _ b₂ _ hne
        rw [PowerSeries.isUnit_iff_constantCoeff, map_sub]
        have hc : ∀ b, PowerSeries.constantCoeff (β_of b) = b := fun b => by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [β_of, henselSeries, henselCoeff_zero]
        rw [hc b₁, hc b₂]
        exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
      · intro b hb
        have ⟨hfab, hfyab⟩ := (Finset.mem_filter.mp hb).2
        have h1 := henselSeries_eval_eq_zero f a b (evalXY fy a b)⁻¹ hfab (mul_inv_cancel₀ hfyab)
        simpa [evalXY, Polynomial.eval_map, ev, β_of] using h1
    have hpow_dvd_prod : (PowerSeries.X : PowerSeries k) ^ ((fiber a).card * M) ∣
        ∏ b ∈ fiber a, (Φ.map ev).eval (β_of b) := by
      have h1 : (PowerSeries.X : PowerSeries k) ^ ((fiber a).card * M) =
          ∏ _b ∈ fiber a, (PowerSeries.X : PowerSeries k) ^ M := by
        rw [Finset.prod_const, ← pow_mul, mul_comm]
      rw [h1]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun b hb => ?_
      have ⟨hfab, hfyab⟩ := (Finset.mem_filter.mp hb).2
      have h2 := hvanish a b hfab hfyab
      simpa [evalXY, Polynomial.eval_map, ev, β_of] using h2
    exact dvd_trans hpow_dvd_prod hprod_dvd
  -- Step 8: Since `(X - C a)^e_a` are pairwise coprime for distinct `a : k`, their product divides `det`!
  have hprod_dvd_det : (∏ a : k, (Polynomial.X - Polynomial.C a) ^ ((fiber a).card * M)) ∣
      (multMatrix f n Φ).det := by
    refine Finset.prod_dvd_of_coprime ?_ (fun a _ => hdvd_a a)
    intro a₁ _ a₂ _ hne
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow
  -- Step 9: Compare `natDegree`s!
  have hdeg_prod : (∏ a : k, (Polynomial.X - Polynomial.C a) ^ ((fiber a).card * M)).natDegree =
      S_pts.card * M := by
    have hmon_prod : ∀ a : k, ((Polynomial.X - Polynomial.C a) ^ ((fiber a).card * M)).Monic :=
      fun a => (Polynomial.monic_X_sub_C a).pow _
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => hmon_prod a)]
    simp_rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, ← Finset.sum_mul]
    congr 1
    -- `∑ a : k, (fiber a).card = S_pts.card`!
    have hbij : S_pts.card = ∑ a : k, (fiber a).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
        (fun p hp => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩)
        (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simpa using h)
        (fun q hq => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
    exact hbij.symm
  have hdeg_le_det : S_pts.card * M ≤ (multMatrix f n Φ).det.natDegree := by
    rw [← hdeg_prod]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd_det hdet_ne
  -- Upper bound on `(multMatrix f n Φ).det.natDegree` from `det_multMatrix_sum_pow_mul_natDegree_le`!
  have hdet_ub : (multMatrix f n Φ).det.natDegree ≤
      n * (q * (A₂ + 2 * D) + (A₁ + 2 * D)) := by
    have h1 := det_multMatrix_sum_pow_mul_natDegree_le Finset.univ
      (Fintype.card_pos (α := k)) hf_mon hf_deg hf_x
      (fun r : Fin A₁ × Fin n => polyOfCoeff (C r)) monG
      (fun r _ => hpoly_wt (C r))
      (fun r _ => by
        have h1' : hasWtLe d (Polynomial.C (Polynomial.X ^ (r.1 : ℕ)) : k[X][X]) A₁ :=
          hasWtLe_mono (hasWtLe_C _) (by rw [Polynomial.natDegree_X_pow]; exact r.1.2.le)
        have h2' : hasWtLe d (Polynomial.X ^ (r.2 : ℕ) : k[X][X]) D :=
          hasWtLe_mono (hasWtLe_pow (hasWtLe_X d) r.2.1) (by have := r.2.2; dsimp only [D]; nlinarith)
        exact hasWtLe_mul h1' h2')
    refine le_trans h1 ?_
    have hnd : (n - 1) * d ≤ D := Nat.mul_le_mul_right d (Nat.sub_le n 1)
    exact Nat.mul_le_mul_left n (Nat.add_le_add (Nat.mul_le_mul_left q (by omega)) (by omega))
  -- Step 10: Conclude `2 * n * S_pts.card ≤ (2 * n + 1) * q`!
  have hmain : 2 * n * S_pts.card * M ≤ (2 * n + 1) * q * M := by
    have h1 : 2 * n * S_pts.card * M ≤ 2 * n * (n * (q * (A₂ + 2 * D) + (A₁ + 2 * D))) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left (2 * n) (le_trans hdeg_le_det hdet_ub)
    have h2 : 2 * n * (n * (q * (A₂ + 2 * D) + (A₁ + 2 * D))) =
        (24 * n ^ 3 * D + 8 * n ^ 2 * D) * q + 2 * n ^ 2 * (A₁ + 2 * D) := by
      dsimp only [A₂]; ring
    have h3 : 2 * n ^ 2 * (A₁ + 2 * D) ≤ 4 * n ^ 2 * D * q := by
      have hq1 : n * (A₁ + 2 * D) ≤ q := by omega
      have hq2 : 2 * n ^ 2 * (A₁ + 2 * D) ≤ 2 * n * q := by
        calc 2 * n ^ 2 * (A₁ + 2 * D) = 2 * n * (n * (A₁ + 2 * D)) := by ring
          _ ≤ 2 * n * q := Nat.mul_le_mul_left (2 * n) hq1
      have hq3 : 2 * n * q ≤ 4 * n ^ 2 * D * q := by
        refine Nat.mul_le_mul_right q ?_
        have : 1 ≤ 2 * n * D := by nlinarith
        calc 2 * n = 2 * n * 1 := (mul_one _).symm
          _ ≤ 2 * n * (2 * n * D) := Nat.mul_le_mul_left (2 * n) this
          _ = 4 * n ^ 2 * D := by ring
      exact le_trans hq2 hq3
    have h4 : (24 * n ^ 3 * D + 8 * n ^ 2 * D) * q + 4 * n ^ 2 * D * q =
        (2 * n + 1) * q * M := by
      dsimp only [M]; ring
    calc 2 * n * S_pts.card * M
        ≤ (24 * n ^ 3 * D + 8 * n ^ 2 * D) * q + 2 * n ^ 2 * (A₁ + 2 * D) := h2 ▸ h1
      _ ≤ (24 * n ^ 3 * D + 8 * n ^ 2 * D) * q + 4 * n ^ 2 * D * q := Nat.add_le_add_left h3 _
      _ = (2 * n + 1) * q * M := h4
  exact Nat.le_of_mul_le_mul_right hmain hM_pos

end

end FODecide.FinFields
