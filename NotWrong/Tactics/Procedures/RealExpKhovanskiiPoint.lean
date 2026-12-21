module

public import NotWrong.Tactics.Procedures.RealExpCalculus
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

set_option maxHeartbeats 2400000

/-!
# Definable 1D Implicit Function Theorem, Gronwall Uniqueness, and Khovanskii Point Reduction

In any model `M ⊨ mwAxioms`, this module proves:
1. `mw_ift_1d`: 1-parameter definable Implicit Function Theorem for exponential polynomial systems
   `Q_1(x, e^x) = ... = Q_k(x, e^x) = 0` around a regular point `a₀` with invertible `k × k`
   Jacobian block, giving existence, uniqueness in a box, Lipschitz continuity, and explicit
   `O(h^2)` differentiability with `J(γ(t)) · γ_dep'(t) = -∂Q/∂x_l(γ(t))`.
2. `mw_gronwall_zero`: definable Gronwall uniqueness along the implicit curve `γ(t)` via
   `mw_dedekind`.
3. `exists_khovanskii_point_in_variety`: for any `M ↪ N` models of `mwAxioms` and any nonempty
   `M`-definable exponential variety `Z ⊆ N^n`, `Z` contains a Khovanskii point `b*` over `M`.
-/

namespace FODecide.RealExp

open FirstOrder Language MvPolynomial Theories Matrix

/-! ## Section 1: Linear Algebra & Box-Update Helpers -/

section Helpers

/-- Update coordinates `dep j` of `a₀` to `y j` and coordinate `l` to `t`. -/
noncomputable def updateCoords {K : Type*} {n k : ℕ} (a₀ : Fin n → K) (dep : Fin k ↪ Fin n)
    (l : Fin n) (y : Fin k → K) (t : K) : Fin n → K :=
  fun m =>
    if hm : m = l then t
    else if hdep : ∃ j : Fin k, dep j = m then y (Classical.choose hdep)
    else a₀ m

lemma updateCoords_l {K : Type*} {n k : ℕ} (a₀ : Fin n → K) (dep : Fin k ↪ Fin n)
    (l : Fin n) (y : Fin k → K) (t : K) :
    updateCoords a₀ dep l y t l = t := by
  simp [updateCoords]

lemma updateCoords_dep {K : Type*} {n k : ℕ} (a₀ : Fin n → K) (dep : Fin k ↪ Fin n)
    (l : Fin n) (hl : l ∉ Set.range dep) (y : Fin k → K) (t : K) (j : Fin k) :
    updateCoords a₀ dep l y t (dep j) = y j := by
  have hne : dep j ≠ l := fun h => hl ⟨j, h⟩
  have hex : ∃ j' : Fin k, dep j' = dep j := ⟨j, rfl⟩
  simp only [updateCoords, dif_neg hne, dif_pos hex]
  exact congr_arg y (dep.injective (Classical.choose_spec hex))

lemma updateCoords_other {K : Type*} {n k : ℕ} (a₀ : Fin n → K) (dep : Fin k ↪ Fin n)
    (l : Fin n) (y : Fin k → K) (t : K) {m : Fin n}
    (hml : m ≠ l) (hmdep : m ∉ Set.range dep) :
    updateCoords a₀ dep l y t m = a₀ m := by
  have hno : ¬ ∃ j : Fin k, dep j = m := fun ⟨j, hj⟩ => hmdep ⟨j, hj⟩
  simp [updateCoords, dif_neg hml, dif_neg hno]

lemma updateCoords_self {K : Type*} {n k : ℕ} (a₀ : Fin n → K) (dep : Fin k ↪ Fin n)
    (l : Fin n) (hl : l ∉ Set.range dep) :
    updateCoords a₀ dep l (fun j => a₀ (dep j)) (a₀ l) = a₀ := by
  ext m
  by_cases hml : m = l
  · subst hml; exact updateCoords_l _ _ _ _ _
  · by_cases hdep : m ∈ Set.range dep
    · obtain ⟨j, rfl⟩ := hdep
      exact updateCoords_dep _ _ _ hl _ _ j
    · exact updateCoords_other _ _ _ _ _ hml hdep

lemma sum_abs_updateCoords_sub {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n k : ℕ} (a₀ : Fin n → K) (dep : Fin k ↪ Fin n) (l : Fin n) (hl : l ∉ Set.range dep)
    (y₁ y₂ : Fin k → K) (t₁ t₂ : K) :
    ∑ m : Fin n, |updateCoords a₀ dep l y₂ t₂ m - updateCoords a₀ dep l y₁ t₁ m| =
      (∑ j : Fin k, |y₂ j - y₁ j|) + |t₂ - t₁| := by
  let S : Finset (Fin n) := Finset.univ.image dep
  have hl_not : l ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨j, hj⟩ => hl ⟨j, hj⟩
  have hsplit : ∑ m : Fin n, |updateCoords a₀ dep l y₂ t₂ m - updateCoords a₀ dep l y₁ t₁ m| =
      ∑ m ∈ insert l S, |updateCoords a₀ dep l y₂ t₂ m - updateCoords a₀ dep l y₁ t₁ m| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
    simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hm
    rw [updateCoords_other _ _ _ _ _ hm.1 (fun ⟨j, hj⟩ => hm.2 ⟨j, hj⟩),
        updateCoords_other _ _ _ _ _ hm.1 (fun ⟨j, hj⟩ => hm.2 ⟨j, hj⟩), sub_self, abs_zero]
  rw [hsplit, Finset.sum_insert hl_not, updateCoords_l, updateCoords_l,
    Finset.sum_image (fun a _ b _ h => dep.injective h)]
  have hS : ∑ j : Fin k, |updateCoords a₀ dep l y₂ t₂ (dep j) - updateCoords a₀ dep l y₁ t₁ (dep j)| =
      ∑ j : Fin k, |y₂ j - y₁ j| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [updateCoords_dep _ _ _ hl, updateCoords_dep _ _ _ hl]
  rw [hS, add_comm]

lemma sum_linear_updateCoords_sub {K : Type*} [CommRing K]
    {n k : ℕ} (a₀ : Fin n → K) (dep : Fin k ↪ Fin n) (l : Fin n) (hl : l ∉ Set.range dep)
    (y₁ y₂ : Fin k → K) (t₁ t₂ : K) (g : Fin n → K) :
    ∑ m : Fin n, g m * (updateCoords a₀ dep l y₂ t₂ m - updateCoords a₀ dep l y₁ t₁ m) =
      (∑ j : Fin k, g (dep j) * (y₂ j - y₁ j)) + g l * (t₂ - t₁) := by
  let S : Finset (Fin n) := Finset.univ.image dep
  have hl_not : l ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨j, hj⟩ => hl ⟨j, hj⟩
  have hsplit : ∑ m : Fin n, g m * (updateCoords a₀ dep l y₂ t₂ m - updateCoords a₀ dep l y₁ t₁ m) =
      ∑ m ∈ insert l S, g m * (updateCoords a₀ dep l y₂ t₂ m - updateCoords a₀ dep l y₁ t₁ m) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
    simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hm
    rw [updateCoords_other _ _ _ _ _ hm.1 (fun ⟨j, hj⟩ => hm.2 ⟨j, hj⟩),
        updateCoords_other _ _ _ _ _ hm.1 (fun ⟨j, hj⟩ => hm.2 ⟨j, hj⟩), sub_self, mul_zero]
  rw [hsplit, Finset.sum_insert hl_not, updateCoords_l, updateCoords_l,
    Finset.sum_image (fun a _ b _ h => dep.injective h)]
  have hS : ∑ j : Fin k, g (dep j) *
      (updateCoords a₀ dep l y₂ t₂ (dep j) - updateCoords a₀ dep l y₁ t₁ (dep j)) =
      ∑ j : Fin k, g (dep j) * (y₂ j - y₁ j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [updateCoords_dep _ _ _ hl, updateCoords_dep _ _ _ hl]
  rw [hS, add_comm]

/-- `l1`-norm lower bound for an invertible matrix `A` over a linearly ordered field:
`∑ j, |v j| ≤ (∑ j, ∑ i, |A⁻¹ j i| + 1) * ∑ i, |(A *ᵥ v) i|`. -/
lemma l1_norm_le_of_mulVec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} (A : Matrix (Fin k) (Fin k) K) (hA : A.det ≠ 0) (v : Fin k → K) :
    ∑ j : Fin k, |v j| ≤ (∑ j : Fin k, ∑ i : Fin k, |A⁻¹ j i| + 1) * ∑ i : Fin k, |(A *ᵥ v) i| := by
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hv : v = A⁻¹ *ᵥ (A *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  calc ∑ j : Fin k, |v j|
      = ∑ j : Fin k, |(A⁻¹ *ᵥ (A *ᵥ v)) j| := by conv_lhs => rw [hv]
    _ = ∑ j : Fin k, |∑ i : Fin k, A⁻¹ j i * (A *ᵥ v) i| := rfl
    _ ≤ ∑ j : Fin k, ∑ i : Fin k, |A⁻¹ j i| * |(A *ᵥ v) i| := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |∑ i : Fin k, A⁻¹ j i * (A *ᵥ v) i|
            ≤ ∑ i : Fin k, |A⁻¹ j i * (A *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin k, |A⁻¹ j i| * |(A *ᵥ v) i| := by
              refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ j : Fin k, ∑ i : Fin k, |A⁻¹ j i| * (∑ r : Fin k, |(A *ᵥ v) r|) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun r _ => abs_nonneg ((A *ᵥ v) r)) (Finset.mem_univ i))
          (abs_nonneg _)
    _ = (∑ j : Fin k, ∑ i : Fin k, |A⁻¹ j i|) * ∑ r : Fin k, |(A *ᵥ v) r| := by
        simp_rw [← Finset.sum_mul]
    _ ≤ (∑ j : Fin k, ∑ i : Fin k, |A⁻¹ j i| + 1) * ∑ r : Fin k, |(A *ᵥ v) r| := by
        have hnn : 0 ≤ ∑ r : Fin k, |(A *ᵥ v) r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith

/-- Cauchy-Schwarz for `l1` vs `l2`: `(∑ i : Fin k, |u i|)^2 ≤ k * ∑ i : Fin k, (u i)^2`. -/
lemma sq_sum_abs_le_card_mul_sum_sq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} (u : Fin k → K) :
    (∑ i : Fin k, |u i|) ^ 2 ≤ (k : K) * ∑ i : Fin k, (u i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (|u i| - |u j|) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin k, ∑ j : Fin k, (|u i| - |u j|) ^ 2 =
      2 * ((k : K) * ∑ i : Fin k, (u i) ^ 2 - (∑ i : Fin k, |u i|) ^ 2) := by
    have h1 : ∀ i j : Fin k, (|u i| - |u j|) ^ 2 = (u i) ^ 2 + (u j) ^ 2 - 2 * (|u i| * |u j|) := by
      intro i j; rw [sub_sq, sq_abs, sq_abs]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

end Helpers

/-! ## Section 2: Definable 1-Parameter Implicit Function Theorem -/

section IFT1D

variable {M : Type*} [ringUnaryLang.Structure M]

/-- 1-parameter Definable Implicit Function Theorem in any model `M ⊨ mwAxioms`. -/
theorem mw_ift_1d (hM : ModelsMW M) {n k : ℕ}
    (Q : letI := mwField hM; Fin k → MvPolynomial (Fin (n + n)) M)
    (a₀ : Fin n → M) (dep : Fin k ↪ Fin n) (l : Fin n) (hl : l ∉ Set.range dep) :
    letI := mwField hM; letI := mwLinearOrder hM
    let J : (Fin n → M) → Matrix (Fin k) (Fin k) M := fun x =>
      Matrix.of fun i j => aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n (dep j) (Q i))
    (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n a₀) (Q i) = 0) →
    (J a₀).det ≠ 0 →
    ∃ (r δ Lγ Cγ : M) (γ : M → (Fin n → M)),
      0 < r ∧ 0 < δ ∧ 0 ≤ Lγ ∧ 0 ≤ Cγ ∧
      γ (a₀ l) = a₀ ∧
      (∀ t : M, |t - a₀ l| ≤ δ →
        (γ t) l = t ∧
        (∀ m : Fin n, m ≠ l → m ∉ Set.range dep → (γ t) m = a₀ m) ∧
        (∀ j : Fin k, |(γ t) (dep j) - a₀ (dep j)| < r) ∧
        (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n (γ t)) (Q i) = 0) ∧
        (J (γ t)).det ≠ 0 ∧
        (∀ x : Fin n → M,
          x l = t →
          (∀ m : Fin n, m ≠ l → m ∉ Set.range dep → x m = a₀ m) →
          (∀ j : Fin k, |x (dep j) - a₀ (dep j)| ≤ r) →
          (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n x) (Q i) = 0) →
          x = γ t)) ∧
      (∀ t₁ t₂ : M, |t₁ - a₀ l| ≤ δ → |t₂ - a₀ l| ≤ δ →
        ∑ j : Fin k, |(γ t₂) (dep j) - (γ t₁) (dep j)| ≤ Lγ * |t₂ - t₁| ∧
        ∑ i : Fin k, |(J (γ t₁) *ᵥ (fun j => (γ t₂) (dep j) - (γ t₁) (dep j))) i +
          aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i)) * (t₂ - t₁)| ≤
          Cγ * (t₂ - t₁) ^ 2) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro J hQ0 hJ0
  let R : M := (∑ m : Fin n, |a₀ m|) + 2
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ ∑ m : Fin n, |a₀ m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  -- Uniform Lipschitz and Taylor bounds for `Q i` on `[-R, R]^n`
  have hQb : ∀ i : Fin k, ∃ L C : M, 0 ≤ L ∧ 0 ≤ C ∧
      (∀ x y : Fin n → M, (∀ m, |x m| ≤ R) → (∀ m, |y m| ≤ R) → (∀ m, |y m - x m| ≤ (2 : M)⁻¹) →
        |aeval (expLiftRing (mExp (M := M)) n y) (Q i) -
          aeval (expLiftRing (mExp (M := M)) n x) (Q i)| ≤ L * ∑ m : Fin n, |y m - x m|) ∧
      (∀ x y : Fin n → M, (∀ m, |x m| ≤ R) → (∀ m, |y m| ≤ R) → (∀ m, |y m - x m| ≤ (2 : M)⁻¹) →
        |aeval (expLiftRing (mExp (M := M)) n y) (Q i) -
          aeval (expLiftRing (mExp (M := M)) n x) (Q i) -
          ∑ m : Fin n, aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n m (Q i)) *
            (y m - x m)| ≤ C * (∑ m : Fin n, |y m - x m|) ^ 2) :=
    fun i => expPoly_taylor_bound hM (Q i) R hR_nn
  choose LQi CQi hLQi_nn hCQi_nn hLQi hCQi using hQb
  let LQ : M := ∑ i : Fin k, LQi i
  let CQ : M := ∑ i : Fin k, CQi i
  have hLQ_nn : 0 ≤ LQ := Finset.sum_nonneg fun i _ => hLQi_nn i
  have hCQ_nn : 0 ≤ CQ := Finset.sum_nonneg fun i _ => hCQi_nn i
  -- Uniform Lipschitz bounds for entries of `J(x)` on `[-R, R]^n`
  have hJb : ∀ (i j : Fin k), ∃ L : M, 0 ≤ L ∧
      ∀ x y : Fin n → M, (∀ m, |x m| ≤ R) → (∀ m, |y m| ≤ R) → (∀ m, |y m - x m| ≤ (2 : M)⁻¹) →
        |J y i j - J x i j| ≤ L * ∑ m : Fin n, |y m - x m| := fun i j => by
    obtain ⟨L, _, hL_nn, _, hLip, _⟩ := expPoly_taylor_bound hM (expPDerivRing n (dep j) (Q i)) R hR_nn
    exact ⟨L, hL_nn, hLip⟩
  choose LJij hLJij_nn hLJij using hJb
  let LJ : M := ∑ i : Fin k, ∑ j : Fin k, LJij i j
  have hLJ_nn : 0 ≤ LJ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hLJij_nn i j
  -- Inverse norm bound for `J a₀`
  let Minv : M := ∑ j : Fin k, ∑ i : Fin k, |(J a₀)⁻¹ j i| + 1
  have hMinv_pos : 0 < Minv := by
    have : 0 ≤ ∑ j : Fin k, ∑ i : Fin k, |(J a₀)⁻¹ j i| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hJ0_lb : ∀ v : Fin k → M, ∑ j : Fin k, |v j| ≤ Minv * ∑ i : Fin k, |(J a₀ *ᵥ v) i| :=
    fun v => l1_norm_le_of_mulVec (J a₀) hJ0 v
  -- Choose `r > 0` and `δ > 0`
  let Kden : M := 8 * ((k : M) + 1) ^ 2 * (CQ + LJ + 1) * Minv
  have hKden_pos : 0 < Kden := by
    have : (0 : M) ≤ (k : M) := Nat.cast_nonneg k
    positivity
  let r : M := min ((4 : M)⁻¹) (1 / Kden)
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos one_pos hKden_pos)
  have hr_le_quarter : r ≤ (4 : M)⁻¹ := min_le_left _ _
  have hr_le_inv : r ≤ 1 / Kden := min_le_right _ _
  let δ : M := min r (r / (4 * ((k : M) + 1) * (LQ + 1) * Minv))
  have hδ_den_pos : 0 < 4 * ((k : M) + 1) * (LQ + 1) * Minv := by
    have : (0 : M) ≤ (k : M) := Nat.cast_nonneg k
    positivity
  have hδ_pos : 0 < δ := lt_min hr_pos (div_pos hr_pos hδ_den_pos)
  have hδ_le_r : δ ≤ r := min_le_left _ _
  -- Helper: any point `x` in the `(r, δ)`-box around `a₀` lies in `[-R, R]^n` and within `1/4` of `a₀`
  have hin_R : ∀ x : Fin n → M, (∀ m, |x m - a₀ m| ≤ r) → ∀ m, |x m| ≤ R := by
    intro x hx m
    have h1 : |x m| ≤ |x m - a₀ m| + |a₀ m| := by
      have := abs_add_le (x m - a₀ m) (a₀ m); rwa [sub_add_cancel] at this
    have h2 : |a₀ m| ≤ ∑ m' : Fin n, |a₀ m'| :=
      Finset.single_le_sum (fun m' _ => abs_nonneg (a₀ m')) (Finset.mem_univ m)
    have hq : (4 : M)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; norm_num
    linarith [hx m]
  have h2r_le_half : 2 * r ≤ (2 : M)⁻¹ := by
    have : (2 : M) * (4 : M)⁻¹ = (2 : M)⁻¹ := by norm_num
    linarith
  have hsum_box : ∀ x : Fin n → M,
      |x l - a₀ l| ≤ δ →
      (∀ m : Fin n, m ≠ l → m ∉ Set.range dep → x m = a₀ m) →
      (∀ j : Fin k, |x (dep j) - a₀ (dep j)| ≤ r) →
      (∀ m, |x m - a₀ m| ≤ r) ∧ ∑ m : Fin n, |x m - a₀ m| ≤ ((k : M) + 1) * r := by
    intro x hxl hxo hxd
    have hcoord : ∀ m, |x m - a₀ m| ≤ r := fun m => by
      by_cases hml : m = l
      · subst hml; exact le_trans hxl hδ_le_r
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; exact hxd j
        · rw [hxo m hml hdep, sub_self, abs_zero]; exact le_of_lt hr_pos
    refine ⟨hcoord, ?_⟩
    have hx_eq : x = updateCoords a₀ dep l (fun j => x (dep j)) (x l) := by
      ext m
      by_cases hml : m = l
      · subst hml; rw [updateCoords_l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
        · rw [updateCoords_other _ _ _ _ _ hml hdep, hxo m hml hdep]
    have ha_eq : a₀ = updateCoords a₀ dep l (fun j => a₀ (dep j)) (a₀ l) :=
      (updateCoords_self a₀ dep l hl).symm
    have hsub : ∀ m, |x m - a₀ m| = |updateCoords a₀ dep l (fun j => x (dep j)) (x l) m -
        updateCoords a₀ dep l (fun j => a₀ (dep j)) (a₀ l) m| := fun m => by
      rw [← hx_eq, ← ha_eq]
    simp_rw [hsub]
    rw [sum_abs_updateCoords_sub a₀ dep l hl]
    have h1 : ∑ j : Fin k, |x (dep j) - a₀ (dep j)| ≤ (k : M) * r := by
      calc ∑ j : Fin k, |x (dep j) - a₀ (dep j)| ≤ ∑ _j : Fin k, r := Finset.sum_le_sum fun j _ => hxd j
        _ = (k : M) * r := by simp
    linarith
  -- Helper: `J x` has uniform l1 lower bound `∑ j, |v j| ≤ 2 * Minv * ∑ i, |(J x *ᵥ v) i|`
  -- (and hence `(J x).det ≠ 0`) for any `x` in the `(r, δ)`-box!
  have hJ_lb : ∀ x : Fin n → M,
      |x l - a₀ l| ≤ δ →
      (∀ m : Fin n, m ≠ l → m ∉ Set.range dep → x m = a₀ m) →
      (∀ j : Fin k, |x (dep j) - a₀ (dep j)| ≤ r) →
      ∀ v : Fin k → M, ∑ j : Fin k, |v j| ≤ 2 * Minv * ∑ i : Fin k, |(J x *ᵥ v) i| := by
    intro x hxl hxo hxd v
    obtain ⟨hxc, hxs⟩ := hsum_box x hxl hxo hxd
    have hxR := hin_R x hxc
    have haR : ∀ m, |a₀ m| ≤ R := hin_R a₀ (fun m => by simp [le_of_lt hr_pos])
    have hxa_half : ∀ m, |x m - a₀ m| ≤ (2 : M)⁻¹ := fun m => by linarith [hxc m]
    have hJdiff : ∑ i : Fin k, |((J x - J a₀) *ᵥ v) i| ≤
        LJ * (∑ m : Fin n, |x m - a₀ m|) * (∑ j : Fin k, |v j|) := by
      calc ∑ i : Fin k, |((J x - J a₀) *ᵥ v) i|
          = ∑ i : Fin k, |∑ j : Fin k, (J x i j - J a₀ i j) * v j| := rfl
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, |J x i j - J a₀ i j| * |v j| := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc |∑ j : Fin k, (J x i j - J a₀ i j) * v j|
                ≤ ∑ j : Fin k, |(J x i j - J a₀ i j) * v j| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j : Fin k, |J x i j - J a₀ i j| * |v j| :=
                  Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, (LJij i j * ∑ m : Fin n, |x m - a₀ m|) * ∑ j' : Fin k, |v j'| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul (hLJij i j a₀ x haR hxR hxa_half)
              (Finset.single_le_sum (fun j' _ => abs_nonneg (v j')) (Finset.mem_univ j))
              (abs_nonneg _) (mul_nonneg (hLJij_nn i j) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        _ = LJ * (∑ m : Fin n, |x m - a₀ m|) * (∑ j : Fin k, |v j|) := by
            simp_rw [← Finset.sum_mul]; rfl
    have htri : ∑ i : Fin k, |(J a₀ *ᵥ v) i| ≤
        ∑ i : Fin k, |(J x *ᵥ v) i| + ∑ i : Fin k, |((J x - J a₀) *ᵥ v) i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : (J a₀ *ᵥ v) i = (J x *ᵥ v) i - ((J x - J a₀) *ᵥ v) i := by
        simp [Matrix.sub_mulVec]
      rw [h1]
      exact abs_sub _ _
    have h1 := hJ0_lb v
    -- Bound `Minv * LJ * (∑ |x m - a₀ m|) ≤ 1 / 2`
    have hsmall : Minv * (LJ * ∑ m : Fin n, |x m - a₀ m|) ≤ (2 : M)⁻¹ := by
      have hK_le : Minv * (LJ * (((k : M) + 1) * r)) ≤ (2 : M)⁻¹ := by
        have h1' : r * Kden ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hr_le_inv (le_of_lt hKden_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hKden_pos)] at this
        have hkp : (1 : M) ≤ (k : M) + 1 := by
          have : (0 : M) ≤ (k : M) := Nat.cast_nonneg k; linarith
        have hsq : (k : M) + 1 ≤ ((k : M) + 1) ^ 2 := by nlinarith
        have h2' : 2 * (Minv * (LJ * (((k : M) + 1) * r))) ≤ r * Kden := by
          have hsub : 2 * Minv * LJ * ((k : M) + 1) ≤ 8 * ((k : M) + 1) ^ 2 * (CQ + LJ + 1) * Minv := by
            have hA : 2 * ((k : M) + 1) ≤ 8 * ((k : M) + 1) ^ 2 := by nlinarith
            have hB : LJ ≤ CQ + LJ + 1 := by linarith
            have hAB : 2 * ((k : M) + 1) * LJ ≤ 8 * ((k : M) + 1) ^ 2 * (CQ + LJ + 1) :=
              mul_le_mul hA hB hLJ_nn (by nlinarith)
            nlinarith
          have := mul_le_mul_of_nonneg_left hsub (le_of_lt hr_pos)
          linarith
        have htwo : (2 : M) * (2 : M)⁻¹ = 1 := by norm_num
        linarith
      have hmul : LJ * ∑ m : Fin n, |x m - a₀ m| ≤ LJ * (((k : M) + 1) * r) :=
        mul_le_mul_of_nonneg_left hxs hLJ_nn
      have := mul_le_mul_of_nonneg_left hmul (le_of_lt hMinv_pos)
      linarith
    have hv_nn : 0 ≤ ∑ j : Fin k, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : Minv * ∑ i : Fin k, |((J x - J a₀) *ᵥ v) i| ≤ (2 : M)⁻¹ * ∑ j : Fin k, |v j| := by
      calc Minv * ∑ i : Fin k, |((J x - J a₀) *ᵥ v) i|
          ≤ Minv * (LJ * (∑ m : Fin n, |x m - a₀ m|) * ∑ j : Fin k, |v j|) :=
            mul_le_mul_of_nonneg_left hJdiff (le_of_lt hMinv_pos)
        _ = (Minv * (LJ * ∑ m : Fin n, |x m - a₀ m|)) * ∑ j : Fin k, |v j| := by ring
        _ ≤ (2 : M)⁻¹ * ∑ j : Fin k, |v j| := mul_le_mul_of_nonneg_right hsmall hv_nn
    have h3 : Minv * ∑ i : Fin k, |(J a₀ *ᵥ v) i| ≤
        Minv * ∑ i : Fin k, |(J x *ᵥ v) i| + Minv * ∑ i : Fin k, |((J x - J a₀) *ᵥ v) i| := by
      nlinarith
    have htwo : (2 : M) * (2 : M)⁻¹ = 1 := by norm_num
    linarith
  have hJ_det_ne : ∀ x : Fin n → M,
      |x l - a₀ l| ≤ δ →
      (∀ m : Fin n, m ≠ l → m ∉ Set.range dep → x m = a₀ m) →
      (∀ j : Fin k, |x (dep j) - a₀ (dep j)| ≤ r) →
      (J x).det ≠ 0 := by
    intro x hxl hxo hxd hdet
    obtain ⟨v, hv_ne, hJv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hlb := hJ_lb x hxl hxo hxd v
    rw [hJv] at hlb
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at hlb
    have hv_zero : v = 0 := by
      ext j
      have hj : |v j| ≤ 0 := (Finset.single_le_sum (fun j' _ => abs_nonneg (v j'))
        (Finset.mem_univ j)).trans hlb
      exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
    exact hv_ne hv_zero
  -- Step 1: Existence of a zero `x` in the interior of the `r`-box for every `t` with `|t - a₀ l| ≤ δ`
  have hex_sol : ∀ t : M, |t - a₀ l| ≤ δ →
      ∃ x : Fin n → M,
        x l = t ∧
        (∀ m : Fin n, m ≠ l → m ∉ Set.range dep → x m = a₀ m) ∧
        (∀ j : Fin k, |x (dep j) - a₀ (dep j)| < r) ∧
        (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n x) (Q i) = 0) := by
    intro t ht
    -- Define the closed box `[lo, hi]` with `lo l = hi l = t`, `lo m = hi m = a₀ m` for other `m`,
    -- and `lo (dep j) = a₀ (dep j) - r`, `hi (dep j) = a₀ (dep j) + r`.
    let lo : Fin n → M := updateCoords a₀ dep l (fun j => a₀ (dep j) - r) t
    let hi : Fin n → M := updateCoords a₀ dep l (fun j => a₀ (dep j) + r) t
    have hlohi : ∀ m : Fin n, lo m ≤ hi m := fun m => by
      by_cases hml : m = l
      · subst hml; simp [lo, hi, updateCoords_l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep
          simp only [lo, hi, updateCoords_dep _ _ _ hl]; linarith
        · simp [lo, hi, updateCoords_other _ _ _ _ _ hml hdep]
    obtain ⟨x, hx_mem, hx_min⟩ := mw_min_sum_sq_on_box hM Q lo hi hlohi
    have hxl : x l = t := by
      have ⟨h1, h2⟩ := hx_mem l
      simp only [lo, hi, updateCoords_l] at h1 h2; linarith
    have hxo : ∀ m : Fin n, m ≠ l → m ∉ Set.range dep → x m = a₀ m := by
      intro m hml hmdep
      have ⟨h1, h2⟩ := hx_mem m
      simp only [lo, hi, updateCoords_other _ _ _ _ _ hml hmdep] at h1 h2; linarith
    have hxd : ∀ j : Fin k, |x (dep j) - a₀ (dep j)| ≤ r := fun j => by
      have ⟨h1, h2⟩ := hx_mem (dep j)
      simp only [lo, hi, updateCoords_dep _ _ _ hl] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Compare `∑ Q_i(x)^2` with center `x₀ = updateCoords a₀ dep l (a₀ ∘ dep) t`
    let x₀ : Fin n → M := updateCoords a₀ dep l (fun j => a₀ (dep j)) t
    have hx₀_mem : ∀ m : Fin n, lo m ≤ x₀ m ∧ x₀ m ≤ hi m := fun m => by
      by_cases hml : m = l
      · subst hml; simp [lo, hi, x₀, updateCoords_l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep
          simp only [lo, hi, x₀, updateCoords_dep _ _ _ hl]; exact ⟨by linarith, by linarith⟩
        · simp [lo, hi, x₀, updateCoords_other _ _ _ _ _ hml hdep]
    have hx_le_x₀ : ∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2 ≤
        ∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)) ^ 2 :=
      hx_min x₀ hx₀_mem
    -- Bound `∑ |Q_i(x₀)| ≤ LQ * δ`
    have hx₀_sum : ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)| ≤ LQ * δ := by
      have hx₀c : ∀ m, |x₀ m - a₀ m| ≤ r := by
        intro m
        by_cases hml : m = l
        · subst hml; simp only [x₀, updateCoords_l]; exact le_trans ht hδ_le_r
        · by_cases hdep : m ∈ Set.range dep
          · obtain ⟨j, rfl⟩ := hdep; simp [x₀, updateCoords_dep _ _ _ hl, le_of_lt hr_pos]
          · simp [x₀, updateCoords_other _ _ _ _ _ hml hdep, le_of_lt hr_pos]
      have hx₀R := hin_R x₀ hx₀c
      have haR : ∀ m, |a₀ m| ≤ R := hin_R a₀ (fun m => by simp [le_of_lt hr_pos])
      have hdist : ∑ m : Fin n, |x₀ m - a₀ m| = |t - a₀ l| := by
        conv_lhs => rw [show a₀ = updateCoords a₀ dep l (fun j => a₀ (dep j)) (a₀ l) from
          (updateCoords_self a₀ dep l hl).symm]
        rw [sum_abs_updateCoords_sub a₀ dep l hl]
        simp
      calc ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)|
          = ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i) -
              aeval (expLiftRing (mExp (M := M)) n a₀) (Q i)| := by
              refine Finset.sum_congr rfl fun i _ => by rw [hQ0 i, sub_zero]
        _ ≤ ∑ i : Fin k, LQi i * ∑ m : Fin n, |x₀ m - a₀ m| := by
              refine Finset.sum_le_sum fun i _ =>
                hLQi i a₀ x₀ haR hx₀R fun m => by linarith [hx₀c m]
        _ = LQ * |t - a₀ l| := by rw [← Finset.sum_mul, hdist]
        _ ≤ LQ * δ := mul_le_mul_of_nonneg_left ht hLQ_nn
    have hx₀_sq : ∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)) ^ 2 ≤ (LQ * δ) ^ 2 := by
      have h1 : ∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)) ^ 2 ≤
          (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)|) ^ 2 := by
        have hle : ∀ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)) ^ 2 ≤
            |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)| *
              ∑ i' : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i')| := fun i => by
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i' : Fin k => |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i')|)
              (fun i' _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
        calc _ ≤ ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)| *
                ∑ i' : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i')| :=
              Finset.sum_le_sum fun i _ => hle i
          _ = _ := by rw [← Finset.sum_mul, sq]
      have hnn : 0 ≤ ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    -- Show `x` is strictly in the interior: `∀ j, |x (dep j) - a₀ (dep j)| < r`
    have hx_int : ∀ j : Fin k, |x (dep j) - a₀ (dep j)| < r := by
      intro j₀
      by_contra hge
      push_neg at hge
      have hsum_ge : r ≤ ∑ j : Fin k, |x (dep j) - a₀ (dep j)| :=
        le_trans hge (Finset.single_le_sum (f := fun j : Fin k => |x (dep j) - a₀ (dep j)|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ j₀))
      -- By Taylor at `a₀`, `Q_i(x) = (J a₀ *ᵥ (x_dep - a₀_dep))_i + (∂Q_i/∂x_l)(a₀)*(t - a₀ l) + rem_i`
      -- Even simpler: compare `Q_i(x) - Q_i(x₀)` using Taylor at `a₀`:
      -- `|Q_i(x) - (J a₀ *ᵥ v)_i| ≤ |Q_i(x) - Q_i(x₀) - (J a₀ *ᵥ v)_i| + |Q_i(x₀)|`?
      -- Actually expand `Q_i(x) = Q_i(x) - Q_i(a₀)` at `a₀` and subtract `(∂Q_i/∂x_l)(a₀)*(t - a₀ l)`,
      -- OR expand `Q_i(x) - Q_i(x₀)` at `x₀`! Expanding at `x₀` has `x l = x₀ l = t` so NO `∂/∂x_l` term!
      let v : Fin k → M := fun j => x (dep j) - a₀ (dep j)
      have hx₀_l : x₀ l = t := updateCoords_l _ _ _ _ _
      have hx₀_o : ∀ m : Fin n, m ≠ l → m ∉ Set.range dep → x₀ m = a₀ m :=
        fun m hml hmdep => updateCoords_other _ _ _ _ _ hml hmdep
      have hx₀_d : ∀ j : Fin k, |x₀ (dep j) - a₀ (dep j)| ≤ r := fun j => by
        dsimp only [x₀]; rw [updateCoords_dep _ _ _ hl, sub_self, abs_zero]; exact le_of_lt hr_pos
      have hJ_x₀ := hJ_lb x₀ (by rw [hx₀_l]; exact ht) hx₀_o hx₀_d v
      have hxx₀_dist : ∑ m : Fin n, |x m - x₀ m| = ∑ j : Fin k, |v j| := by
        have hx_eq : x = updateCoords a₀ dep l (fun j => x (dep j)) t := by
          ext m
          by_cases hml : m = l
          · subst hml; rw [updateCoords_l, hxl]
          · by_cases hdep : m ∈ Set.range dep
            · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
            · rw [updateCoords_other _ _ _ _ _ hml hdep, hxo m hml hdep]
        conv_lhs => rw [hx_eq]
        rw [sum_abs_updateCoords_sub a₀ dep l hl, sub_self, abs_zero, add_zero]
      have hxx₀_lin : ∀ i : Fin k,
          ∑ m : Fin n, aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n m (Q i)) *
            (x m - x₀ m) = (J x₀ *ᵥ v) i := by
        intro i
        have hx_eq : x = updateCoords a₀ dep l (fun j => x (dep j)) t := by
          ext m
          by_cases hml : m = l
          · subst hml; rw [updateCoords_l, hxl]
          · by_cases hdep : m ∈ Set.range dep
            · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
            · rw [updateCoords_other _ _ _ _ _ hml hdep, hxo m hml hdep]
        conv_lhs => rw [hx_eq]
        rw [sum_linear_updateCoords_sub a₀ dep l hl, sub_self, mul_zero, add_zero]
        rfl
      obtain ⟨hxc, _⟩ := hsum_box x (by rw [hxl]; exact ht) hxo hxd
      obtain ⟨hx₀c, _⟩ := hsum_box x₀ (by rw [hx₀_l]; exact ht) hx₀_o hx₀_d
      have hxx₀_half : ∀ m, |x m - x₀ m| ≤ (2 : M)⁻¹ := fun m => by
        have h1 : |x m - x₀ m| ≤ |x m - a₀ m| + |x₀ m - a₀ m| := by
          have := abs_sub_le (x m) (a₀ m) (x₀ m); rwa [abs_sub_comm (a₀ m) (x₀ m)] at this
        linarith [hxc m, hx₀c m]
      have htay : ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i) -
            aeval (expLiftRing (mExp (M := M)) n x₀) (Q i) - (J x₀ *ᵥ v) i| ≤
          CQ * (∑ j : Fin k, |v j|) ^ 2 := by
        calc _ = ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i) -
                aeval (expLiftRing (mExp (M := M)) n x₀) (Q i) -
                ∑ m : Fin n, aeval (expLiftRing (mExp (M := M)) n x₀) (expPDerivRing n m (Q i)) *
                  (x m - x₀ m)| := by
                refine Finset.sum_congr rfl fun i _ => by rw [hxx₀_lin i]
          _ ≤ ∑ i : Fin k, CQi i * (∑ m : Fin n, |x m - x₀ m|) ^ 2 :=
                Finset.sum_le_sum fun i _ => hCQi i x₀ x (hin_R x₀ hx₀c) (hin_R x hxc) hxx₀_half
          _ = CQ * (∑ j : Fin k, |v j|) ^ 2 := by rw [← Finset.sum_mul, hxx₀_dist]
      -- Lower bound `∑ |Q_i(x)|`
      have hQx_lb : ∑ i : Fin k, |(J x₀ *ᵥ v) i| ≤
          ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| +
          ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)| +
          CQ * (∑ j : Fin k, |v j|) ^ 2 := by
        have htri : ∑ i : Fin k, |(J x₀ *ᵥ v) i| ≤
            ∑ i : Fin k, (|aeval (expLiftRing (mExp (M := M)) n x) (Q i)| +
              |aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)| +
              |aeval (expLiftRing (mExp (M := M)) n x) (Q i) -
                aeval (expLiftRing (mExp (M := M)) n x₀) (Q i) - (J x₀ *ᵥ v) i|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          set a := aeval (expLiftRing (mExp (M := M)) n x) (Q i)
          set b := aeval (expLiftRing (mExp (M := M)) n x₀) (Q i)
          set c := (J x₀ *ᵥ v) i
          have hc : c = (a - b) - (a - b - c) := by ring
          calc |c| = |(a - b) - (a - b - c)| := congr_arg abs hc
            _ ≤ |a - b| + |a - b - c| := abs_sub _ _
            _ ≤ (|a| + |b|) + |a - b - c| := by linarith [abs_sub a b]
        simp only [Finset.sum_add_distrib] at htri
        linarith
      -- Bound `CQ * (∑ |v j|)^2 ≤ (1 / (4 * Minv)) * ∑ |v j|`
      have hv_le : ∑ j : Fin k, |v j| ≤ (k : M) * r := by
        calc ∑ j : Fin k, |v j| ≤ ∑ _j : Fin k, r := Finset.sum_le_sum fun j _ => hxd j
          _ = (k : M) * r := by simp
      have hCQ_small : CQ * (∑ j : Fin k, |v j|) * (4 * Minv) ≤ 1 := by
        have h1' : r * Kden ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hr_le_inv (le_of_lt hKden_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hKden_pos)] at this
        have hkp : (0 : M) ≤ (k : M) := Nat.cast_nonneg k
        have hle1 : CQ * (∑ j : Fin k, |v j|) ≤ CQ * ((k : M) * r) :=
          mul_le_mul_of_nonneg_left hv_le hCQ_nn
        have hle2 : 4 * Minv * (CQ * ((k : M) * r)) ≤ r * Kden := by
          have hk1 : (k : M) ≤ ((k : M) + 1) ^ 2 := by nlinarith
          have hA : 4 * (k : M) ≤ 8 * ((k : M) + 1) ^ 2 := by nlinarith
          have hB : CQ ≤ CQ + LJ + 1 := by linarith
          have hAB : 4 * (k : M) * CQ ≤ 8 * ((k : M) + 1) ^ 2 * (CQ + LJ + 1) :=
            mul_le_mul hA hB hCQ_nn (by nlinarith)
          have hABM : 4 * (k : M) * CQ * Minv ≤ Kden := by
            have := mul_le_mul_of_nonneg_right hAB (le_of_lt hMinv_pos); linarith
          have := mul_le_mul_of_nonneg_left hABM (le_of_lt hr_pos)
          linarith
        nlinarith
      have hv_nn : 0 ≤ ∑ j : Fin k, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hrem_bound : 4 * Minv * (CQ * (∑ j : Fin k, |v j|) ^ 2) ≤ ∑ j : Fin k, |v j| := by
        have : 4 * Minv * (CQ * (∑ j : Fin k, |v j|) ^ 2) =
            (CQ * (∑ j : Fin k, |v j|) * (4 * Minv)) * (∑ j : Fin k, |v j|) := by ring
        rw [this]
        nlinarith
      -- Therefore `∑ |v j| ≤ 4 * Minv * (∑ |Q_i(x)| + ∑ |Q_i(x₀)|)`
      have hsum_Qx : r ≤ 4 * Minv * (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| + LQ * δ) := by
        nlinarith
      -- Also `4 * Minv * ((k + 1) * (LQ * δ)) ≤ r`, so `4 * Minv * (LQ * δ) ≤ r / (k + 1) ≤ r / 2` (wait: `k ≥ 1`!)
      have hk_pos : (1 : M) ≤ (k : M) := by
        have : 0 < k := Fin.pos j₀
        exact_mod_cast this
      have hδ_bound : 4 * ((k : M) + 1) * (LQ + 1) * Minv * δ ≤ r := by
        have hle : δ ≤ r / (4 * ((k : M) + 1) * (LQ + 1) * Minv) := min_le_right _ _
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hδ_den_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hδ_den_pos)] at this
      have hLQδ_le : 4 * Minv * (LQ * δ) ≤ r / 2 := by
        have h1 : 2 * (4 * Minv * (LQ * δ)) ≤ 4 * ((k : M) + 1) * (LQ + 1) * Minv * δ := by
          have hA : 2 ≤ (k : M) + 1 := by linarith
          have hB : LQ ≤ LQ + 1 := by linarith
          have hAB : 2 * LQ ≤ ((k : M) + 1) * (LQ + 1) := mul_le_mul hA hB hLQ_nn (by linarith)
          nlinarith [mul_pos hMinv_pos hδ_pos]
        linarith
      have hQx_ge : r ≤ 8 * Minv * ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| := by
        linarith
      -- Now use Cauchy-Schwarz: `(∑ |Q_i(x)|)^2 ≤ k * ∑ Q_i(x)^2 ≤ k * (LQ * δ)^2`
      have hcs := sq_sum_abs_le_card_mul_sum_sq (fun i : Fin k => aeval (expLiftRing (mExp (M := M)) n x) (Q i))
      have hsq_le : (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)|) ^ 2 ≤
          (k : M) * (LQ * δ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (le_trans hx_le_x₀ hx₀_sq) (by linarith : (0 : M) ≤ (k : M))
        linarith
      -- Meanwhile `8 * Minv * (k * (LQ * δ))` vs `r`!
      -- Wait: `r^2 ≤ (8 * Minv)^2 * k * (LQ * δ)^2 ≤ (8 * Minv * (k + 1) * (LQ * δ))^2`?
      -- Wait: `4 * (k + 1) * (LQ + 1) * Minv * δ ≤ r`, so `8 * Minv * (k + 1) * (LQ * δ)` could be `2 * r`!
      -- Use `k ≤ ((k + 1) / 2)^2`? No, for `k = 1`, `k = 1`, `(8 Minv)^2 * 1 * (LQ δ)^2 = (8 Minv LQ δ)^2 ≤ (r)^2`!
      -- Check: `8 * Minv * (LQ * δ) ≤ r / ((k + 1)/2)`?
      -- `4 * (k + 1) * (LQ + 1) * Minv * δ ≤ r` gives:
      -- `8 * Minv * LQ * δ ≤ 2 * r / (k + 1)`!
      -- Then `(8 * Minv)^2 * k * (LQ * δ)^2 = k * (8 * Minv * LQ * δ)^2 ≤ k * (2 r / (k + 1))^2 = (4 k / (k + 1)^2) * r^2`!
      -- Wait: for `k = 1`, `4 * 1 / 4 = 1`, so `≤ r^2` (not strictly `<` unless `LQ * δ < (LQ + 1) * δ`, WHICH IS STRICT!!)!
      have hstrict : (8 * Minv * (LQ * δ)) * ((k : M) + 1) < 2 * r := by
        have h1 : LQ * δ < (LQ + 1) * δ := by linarith
        have hpos : 0 < 8 * Minv * ((k : M) + 1) := by positivity
        have h2 : (8 * Minv * ((k : M) + 1)) * (LQ * δ) <
            (8 * Minv * ((k : M) + 1)) * ((LQ + 1) * δ) := mul_lt_mul_of_pos_left h1 hpos
        have h3 : (8 * Minv * ((k : M) + 1)) * ((LQ + 1) * δ) =
            2 * (4 * ((k : M) + 1) * (LQ + 1) * Minv * δ) := by ring
        have h4 : (8 * Minv * (LQ * δ)) * ((k : M) + 1) =
            (8 * Minv * ((k : M) + 1)) * (LQ * δ) := by ring
        linarith
      have h4k : 4 * (k : M) ≤ ((k : M) + 1) ^ 2 := by
        have : ((k : M) + 1) ^ 2 - 4 * (k : M) = ((k : M) - 1) ^ 2 := by ring
        linarith [sq_nonneg ((k : M) - 1)]
      have hlhs : r ^ 2 * ((k : M) + 1) ^ 2 ≤
          (k : M) * ((8 * Minv * (LQ * δ)) * ((k : M) + 1)) ^ 2 := by
        have h1 : r ^ 2 ≤ (8 * Minv) ^ 2 * (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)|) ^ 2 := by
          have hpow : r ^ 2 ≤ (8 * Minv * ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)|) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hr_pos) hQx_ge 2
          rwa [mul_pow] at hpow
        have h2 : r ^ 2 ≤ (8 * Minv) ^ 2 * ((k : M) * (LQ * δ) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (8 * Minv))
          linarith
        have h3 : (8 * Minv) ^ 2 * ((k : M) * (LQ * δ) ^ 2) * ((k : M) + 1) ^ 2 =
            (k : M) * ((8 * Minv * (LQ * δ)) * ((k : M) + 1)) ^ 2 := by ring
        have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ((k : M) + 1))
        linarith
      have hrhs : (k : M) * ((8 * Minv * (LQ * δ)) * ((k : M) + 1)) ^ 2 <
          (k : M) * (2 * r) ^ 2 := by
        have hnn : 0 ≤ (8 * Minv * (LQ * δ)) * ((k : M) + 1) := by positivity
        have hsqlt : ((8 * Minv * (LQ * δ)) * ((k : M) + 1)) ^ 2 < (2 * r) ^ 2 :=
          pow_lt_pow_left₀ hstrict hnn (by norm_num)
        exact mul_lt_mul_of_pos_left hsqlt (by linarith)
      have hrhs2 : (k : M) * (2 * r) ^ 2 ≤ r ^ 2 * ((k : M) + 1) ^ 2 := by
        have : (k : M) * (2 * r) ^ 2 = (4 * (k : M)) * r ^ 2 := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right h4k (sq_nonneg r)
        linarith
      linarith
    -- Since `x` is in the interior of the box, first-order optimality gives `J(x)^T * Q(x) = 0`,
    -- and since `(J x).det ≠ 0`, `Q(x) = 0`!
    have hQx_zero : ∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n x) (Q i) = 0 := by
      -- First prove `(J x)ᵀ *ᵥ (fun i => Q_i(x)) = 0`
      have hgrad : (J x)ᵀ *ᵥ (fun i : Fin k => aeval (expLiftRing (mExp (M := M)) n x) (Q i)) = 0 := by
        ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        -- Perturb `x` along coordinate `dep j` by `h` with `|h|` small
        let g := ∑ i : Fin k, J x i j * aeval (expLiftRing (mExp (M := M)) n x) (Q i)
        by_contra hg_ne
        let margin := r - |x (dep j) - a₀ (dep j)|
        have hmargin_pos : 0 < margin := sub_pos.mpr (hx_int j)
        obtain ⟨hxc, _⟩ := hsum_box x (by rw [hxl]; exact ht) hxo hxd
        -- For any `h` with `|h| ≤ min margin (1/2)`:
        -- `x_h := Function.update x (dep j) (x (dep j) + h)` lies in the box `[lo, hi]`
        let M_err : M :=
          2 * (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)|) * CQ +
          (LQ + 1) ^ 2 + 1
        have hMerr_pos : 0 < M_err := by
          have : 0 ≤ ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          positivity
        let h_abs : M := min (min margin ((2 : M)⁻¹)) (|g| / M_err)
        have hh_pos : 0 < h_abs :=
          lt_min (lt_min hmargin_pos (by norm_num)) (div_pos (abs_pos.mpr hg_ne) hMerr_pos)
        let h : M := if 0 < g then -h_abs else h_abs
        have hh_abs : |h| = h_abs := by
          dsimp only [h]; split_ifs
          · rw [abs_neg, abs_of_pos hh_pos]
          · rw [abs_of_pos hh_pos]
        have hgh : g * h = -(|g| * h_abs) := by
          dsimp only [h]; split_ifs with hgp
          · rw [abs_of_pos hgp]; ring
          · push_neg at hgp
            have hgn : g < 0 := lt_of_le_of_ne hgp hg_ne
            rw [abs_of_neg hgn]; ring
        let xh : Fin n → M := Function.update x (dep j) (x (dep j) + h)
        have hxh_mem : ∀ m : Fin n, lo m ≤ xh m ∧ xh m ≤ hi m := fun m => by
          by_cases hm : m = dep j
          · subst hm
            simp only [xh, Function.update_self, lo, hi, updateCoords_dep _ _ _ hl]
            have h1 : |x (dep j) + h - a₀ (dep j)| ≤ r := by
              calc |x (dep j) + h - a₀ (dep j)|
                  = |(x (dep j) - a₀ (dep j)) + h| := by ring_nf
                _ ≤ |x (dep j) - a₀ (dep j)| + |h| := abs_add_le _ _
                _ ≤ |x (dep j) - a₀ (dep j)| + margin := by
                    rw [hh_abs]
                    have hle1 : h_abs ≤ min margin ((2 : M)⁻¹) := min_le_left _ _
                    have hle2 : min margin ((2 : M)⁻¹) ≤ margin := min_le_left _ _
                    linarith
                _ = r := by dsimp [margin]; ring
            have h2 := abs_le.mp h1
            exact ⟨by linarith, by linarith⟩
          · simp only [xh, Function.update_of_ne hm]; exact hx_mem m
        have hmin_h := hx_min xh hxh_mem
        -- Expand `∑ Q_i(xh)^2 - ∑ Q_i(x)^2`
        have hxh_c : ∀ m, |xh m - a₀ m| ≤ r := fun m => by
          by_cases hm : m = dep j
          · subst hm
            have ⟨h1, h2⟩ := hxh_mem (dep j)
            simp only [lo, hi, updateCoords_dep _ _ _ hl] at h1 h2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · simp only [xh, Function.update_of_ne hm]; exact hxc m
        have hxh_diff : ∀ m, xh m - x m = if m = dep j then h else 0 := fun m => by
          by_cases hm : m = dep j
          · subst hm; simp [xh]
          · simp [xh, hm]
        have hsum_d : ∑ m : Fin n, |xh m - x m| = |h| := by
          simp_rw [hxh_diff, apply_ite abs, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hxh_half : ∀ m, |xh m - x m| ≤ (2 : M)⁻¹ := fun m => by
          rw [hxh_diff]; split_ifs
          · rw [hh_abs]
            exact le_trans (min_le_left _ _) (min_le_right _ _)
          · rw [abs_zero]; norm_num
        have hdiff_sum : ∑ i : Fin k, ((aeval (expLiftRing (mExp (M := M)) n xh) (Q i)) ^ 2 -
              (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2) ≤
            2 * g * h + M_err * h_abs ^ 2 := by
          have hterm : ∀ i : Fin k,
              (aeval (expLiftRing (mExp (M := M)) n xh) (Q i)) ^ 2 -
              (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2 ≤
              2 * (J x i j * aeval (expLiftRing (mExp (M := M)) n x) (Q i)) * h +
              2 * |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| * CQi i * h_abs ^ 2 +
              (LQi i * h_abs) ^ 2 := by
            intro i
            set qi := aeval (expLiftRing (mExp (M := M)) n x) (Q i)
            set qih := aeval (expLiftRing (mExp (M := M)) n xh) (Q i)
            have hlin : ∑ m : Fin n, aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n m (Q i)) *
                (xh m - x m) = J x i j * h := by
              simp_rw [hxh_diff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rfl
            have htay_i := hCQi i x xh (hin_R x hxc) (hin_R xh hxh_c) hxh_half
            rw [hlin, hsum_d, hh_abs] at htay_i
            have hlip_i := hLQi i x xh (hin_R x hxc) (hin_R xh hxh_c) hxh_half
            rw [hsum_d, hh_abs] at hlip_i
            have hident : qih ^ 2 - qi ^ 2 =
                2 * (J x i j * qi) * h + 2 * qi * (qih - qi - J x i j * h) + (qih - qi) ^ 2 := by ring
            rw [hident]
            have h1 : 2 * qi * (qih - qi - J x i j * h) ≤ 2 * |qi| * (CQi i * h_abs ^ 2) := by
              calc 2 * qi * (qih - qi - J x i j * h)
                  ≤ |2 * qi * (qih - qi - J x i j * h)| := le_abs_self _
                _ = 2 * |qi| * |qih - qi - J x i j * h| := by
                    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : M) < 2)]
                _ ≤ 2 * |qi| * (CQi i * h_abs ^ 2) :=
                    mul_le_mul_of_nonneg_left htay_i (by positivity)
            have h2 : (qih - qi) ^ 2 ≤ (LQi i * h_abs) ^ 2 := by
              rw [← sq_abs]
              have hnn : 0 ≤ |qih - qi| := abs_nonneg _
              nlinarith
            linarith
          calc ∑ i : Fin k, ((aeval (expLiftRing (mExp (M := M)) n xh) (Q i)) ^ 2 -
                  (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2)
              ≤ ∑ i : Fin k, (2 * (J x i j * aeval (expLiftRing (mExp (M := M)) n x) (Q i)) * h +
                  2 * |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| * CQi i * h_abs ^ 2 +
                  (LQi i * h_abs) ^ 2) := Finset.sum_le_sum fun i _ => hterm i
            _ = 2 * g * h +
                (∑ i : Fin k, 2 * |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| * CQi i) * h_abs ^ 2 +
                (∑ i : Fin k, LQi i ^ 2) * h_abs ^ 2 := by
                simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_pow]
                ring
            _ ≤ 2 * g * h + M_err * h_abs ^ 2 := by
                have hA : ∑ i : Fin k, 2 * |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| * CQi i ≤
                    2 * (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)|) * CQ := by
                  calc ∑ i : Fin k, 2 * |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| * CQi i
                      ≤ ∑ i : Fin k, 2 * |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| * CQ := by
                        refine Finset.sum_le_sum fun i _ => ?_
                        exact mul_le_mul_of_nonneg_left
                          (Finset.single_le_sum (fun i' _ => hCQi_nn i') (Finset.mem_univ i))
                          (by positivity)
                    _ = 2 * (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (Q i)|) * CQ := by
                        rw [← Finset.sum_mul, ← Finset.mul_sum]
                have hB : ∑ i : Fin k, LQi i ^ 2 ≤ (LQ + 1) ^ 2 := by
                  have h1 : ∑ i : Fin k, LQi i ^ 2 ≤ LQ ^ 2 := by
                    have hle : ∀ i : Fin k, LQi i ^ 2 ≤ LQi i * LQ := fun i => by
                      rw [sq]
                      exact mul_le_mul_of_nonneg_left
                        (Finset.single_le_sum (fun i' _ => hLQi_nn i') (Finset.mem_univ i))
                        (hLQi_nn i)
                    calc _ ≤ ∑ i : Fin k, LQi i * LQ := Finset.sum_le_sum fun i _ => hle i
                      _ = LQ ^ 2 := by rw [← Finset.sum_mul, sq]
                  nlinarith
                have hAB : (∑ i : Fin k, 2 * |aeval (expLiftRing (mExp (M := M)) n x) (Q i)| * CQi i) +
                    ∑ i : Fin k, LQi i ^ 2 ≤ M_err := by linarith
                nlinarith [sq_nonneg h_abs]
        have hnonneg : 0 ≤ ∑ i : Fin k, ((aeval (expLiftRing (mExp (M := M)) n xh) (Q i)) ^ 2 -
            (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2) := by
          rw [Finset.sum_sub_distrib]; linarith
        have hMerr_h : M_err * h_abs ≤ |g| := by
          have hle : h_abs ≤ |g| / M_err := min_le_right _ _
          have := mul_le_mul_of_nonneg_left hle (le_of_lt hMerr_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hMerr_pos)] at this
        have hcontra : 2 * g * h + M_err * h_abs ^ 2 < 0 := by
          have h1 : 2 * g * h = -(2 * |g| * h_abs) := by
            calc 2 * g * h = 2 * (g * h) := by ring
              _ = 2 * -(|g| * h_abs) := by rw [hgh]
              _ = -(2 * |g| * h_abs) := by ring
          have h2 : M_err * h_abs ^ 2 ≤ |g| * h_abs := by
            have : M_err * h_abs ^ 2 = (M_err * h_abs) * h_abs := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hMerr_h (le_of_lt hh_pos)
          have hpos : 0 < |g| * h_abs := mul_pos (abs_pos.mpr hg_ne) hh_pos
          linarith
        linarith
      -- Since `(J x)ᵀ` is invertible (`det (J x)ᵀ = det (J x) ≠ 0`), `Q(x) = 0`!
      have hdetT : (J x)ᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose]
        exact hJ_det_ne x (by rw [hxl]; exact ht) hxo hxd
      have hinvT : (J x)ᵀ⁻¹ * (J x)ᵀ = 1 :=
        Matrix.nonsing_inv_mul (J x)ᵀ (isUnit_iff_ne_zero.mpr hdetT)
      have hzero_vec : (fun i : Fin k => aeval (expLiftRing (mExp (M := M)) n x) (Q i)) = 0 := by
        calc (fun i : Fin k => aeval (expLiftRing (mExp (M := M)) n x) (Q i))
            = 1 *ᵥ _ := (Matrix.one_mulVec _).symm
          _ = ((J x)ᵀ⁻¹ * (J x)ᵀ) *ᵥ _ := by rw [hinvT]
          _ = (J x)ᵀ⁻¹ *ᵥ ((J x)ᵀ *ᵥ _) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (J x)ᵀ⁻¹ *ᵥ 0 := by rw [hgrad]
          _ = 0 := Matrix.mulVec_zero _
      exact fun i => congr_fun hzero_vec i
    exact ⟨x, hxl, hxo, hx_int, hQx_zero⟩
  -- Step 2: Uniqueness in the `r`-box!
  have huniq : ∀ t : M, |t - a₀ l| ≤ δ → ∀ x₁ x₂ : Fin n → M,
      x₁ l = t → (∀ m, m ≠ l → m ∉ Set.range dep → x₁ m = a₀ m) →
      (∀ j, |x₁ (dep j) - a₀ (dep j)| ≤ r) → (∀ i, aeval (expLiftRing (mExp (M := M)) n x₁) (Q i) = 0) →
      x₂ l = t → (∀ m, m ≠ l → m ∉ Set.range dep → x₂ m = a₀ m) →
      (∀ j, |x₂ (dep j) - a₀ (dep j)| ≤ r) → (∀ i, aeval (expLiftRing (mExp (M := M)) n x₂) (Q i) = 0) →
      x₁ = x₂ := by
    intro t ht x₁ x₂ hx₁l hx₁o hx₁d hx₁Q hx₂l hx₂o hx₂d hx₂Q
    let v : Fin k → M := fun j => x₂ (dep j) - x₁ (dep j)
    have hx₁_eq : x₁ = updateCoords a₀ dep l (fun j => x₁ (dep j)) t := by
      ext m; by_cases hml : m = l
      · subst hml; rw [updateCoords_l, hx₁l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
        · rw [updateCoords_other _ _ _ _ _ hml hdep, hx₁o m hml hdep]
    have hx₂_eq : x₂ = updateCoords a₀ dep l (fun j => x₂ (dep j)) t := by
      ext m; by_cases hml : m = l
      · subst hml; rw [updateCoords_l, hx₂l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
        · rw [updateCoords_other _ _ _ _ _ hml hdep, hx₂o m hml hdep]
    have hdist : ∑ m : Fin n, |x₂ m - x₁ m| = ∑ j : Fin k, |v j| := by
      conv_lhs => rw [hx₁_eq, hx₂_eq]
      rw [sum_abs_updateCoords_sub a₀ dep l hl, sub_self, abs_zero, add_zero]
    have hlin : ∀ i : Fin k,
        ∑ m : Fin n, aeval (expLiftRing (mExp (M := M)) n x₁) (expPDerivRing n m (Q i)) *
          (x₂ m - x₁ m) = (J x₁ *ᵥ v) i := fun i => by
      have hsub : ∀ m, x₂ m - x₁ m =
          updateCoords a₀ dep l (fun j => x₂ (dep j)) t m -
          updateCoords a₀ dep l (fun j => x₁ (dep j)) t m := fun m => by rw [← hx₁_eq, ← hx₂_eq]
      simp_rw [hsub]
      rw [sum_linear_updateCoords_sub a₀ dep l hl, sub_self, mul_zero, add_zero]; rfl
    obtain ⟨hx₁c, _⟩ := hsum_box x₁ (by rw [hx₁l]; exact ht) hx₁o hx₁d
    obtain ⟨hx₂c, _⟩ := hsum_box x₂ (by rw [hx₂l]; exact ht) hx₂o hx₂d
    have hhalf : ∀ m, |x₂ m - x₁ m| ≤ (2 : M)⁻¹ := fun m => by
      have h1 : |x₂ m - x₁ m| ≤ |x₂ m - a₀ m| + |x₁ m - a₀ m| := by
        have := abs_sub_le (x₂ m) (a₀ m) (x₁ m); rwa [abs_sub_comm (a₀ m) (x₁ m)] at this
      linarith [hx₁c m, hx₂c m]
    have hJv_le : ∑ i : Fin k, |(J x₁ *ᵥ v) i| ≤ CQ * (∑ j : Fin k, |v j|) ^ 2 := by
      calc ∑ i : Fin k, |(J x₁ *ᵥ v) i|
          = ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x₂) (Q i) -
              aeval (expLiftRing (mExp (M := M)) n x₁) (Q i) -
              ∑ m : Fin n, aeval (expLiftRing (mExp (M := M)) n x₁) (expPDerivRing n m (Q i)) *
                (x₂ m - x₁ m)| := by
              refine Finset.sum_congr rfl fun i _ => by rw [hx₂Q i, hx₁Q i, hlin i, sub_self, zero_sub, abs_neg]
        _ ≤ ∑ i : Fin k, CQi i * (∑ m : Fin n, |x₂ m - x₁ m|) ^ 2 :=
              Finset.sum_le_sum fun i _ => hCQi i x₁ x₂ (hin_R x₁ hx₁c) (hin_R x₂ hx₂c) hhalf
        _ = CQ * (∑ j : Fin k, |v j|) ^ 2 := by rw [← Finset.sum_mul, hdist]
    have hlb := hJ_lb x₁ (by rw [hx₁l]; exact ht) hx₁o hx₁d v
    have hv_le : ∑ j : Fin k, |v j| ≤ 2 * (k : M) * r := by
      calc ∑ j : Fin k, |v j| ≤ ∑ _j : Fin k, (2 * r) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : |x₂ (dep j) - x₁ (dep j)| ≤ |x₂ (dep j) - a₀ (dep j)| + |x₁ (dep j) - a₀ (dep j)| := by
              have := abs_sub_le (x₂ (dep j)) (a₀ (dep j)) (x₁ (dep j))
              rwa [abs_sub_comm (a₀ (dep j)) (x₁ (dep j))] at this
            linarith [hx₁d j, hx₂d j]
        _ = 2 * (k : M) * r := by simp; ring
    -- `2 * Minv * CQ * (2 * k * r) ≤ 1 / 2`
    have hsmall : 2 * Minv * (CQ * (∑ j : Fin k, |v j|)) ≤ (2 : M)⁻¹ := by
      have h1' : r * Kden ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hr_le_inv (le_of_lt hKden_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hKden_pos)] at this
      have hkp : (0 : M) ≤ (k : M) := Nat.cast_nonneg k
      have hle1 : CQ * ∑ j : Fin k, |v j| ≤ CQ * (2 * (k : M) * r) :=
        mul_le_mul_of_nonneg_left hv_le hCQ_nn
      have hle2 : 2 * (2 * Minv * (CQ * (2 * (k : M) * r))) ≤ r * Kden := by
        have hk1 : (k : M) ≤ ((k : M) + 1) ^ 2 := by nlinarith
        have hA : 8 * (k : M) ≤ 8 * ((k : M) + 1) ^ 2 := by nlinarith
        have hB : CQ ≤ CQ + LJ + 1 := by linarith
        have hAB : 8 * (k : M) * CQ ≤ 8 * ((k : M) + 1) ^ 2 * (CQ + LJ + 1) :=
          mul_le_mul hA hB hCQ_nn (by nlinarith)
        have hABM : 8 * (k : M) * CQ * Minv ≤ Kden := by
          have := mul_le_mul_of_nonneg_right hAB (le_of_lt hMinv_pos); linarith
        have := mul_le_mul_of_nonneg_left hABM (le_of_lt hr_pos)
        linarith
      have htwo : (2 : M) * (2 : M)⁻¹ = 1 := by norm_num
      nlinarith
    have hv_nn : 0 ≤ ∑ j : Fin k, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hv_zero_sum : ∑ j : Fin k, |v j| = 0 := by
      have h1 : 2 * Minv * ∑ i : Fin k, |(J x₁ *ᵥ v) i| ≤ (2 : M)⁻¹ * ∑ j : Fin k, |v j| := by
        calc 2 * Minv * ∑ i : Fin k, |(J x₁ *ᵥ v) i|
            ≤ 2 * Minv * (CQ * (∑ j : Fin k, |v j|) ^ 2) :=
              mul_le_mul_of_nonneg_left hJv_le (by positivity)
          _ = (2 * Minv * (CQ * ∑ j : Fin k, |v j|)) * ∑ j : Fin k, |v j| := by ring
          _ ≤ (2 : M)⁻¹ * ∑ j : Fin k, |v j| := mul_le_mul_of_nonneg_right hsmall hv_nn
      have htwo : (2 : M) * (2 : M)⁻¹ = 1 := by norm_num
      linarith
    rw [hx₁_eq, hx₂_eq]
    congr 1
    ext j
    have hj : |v j| ≤ 0 := (Finset.single_le_sum (fun j' _ => abs_nonneg (v j'))
      (Finset.mem_univ j)).trans (le_of_eq hv_zero_sum)
    have hvj : v j = 0 := abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
    dsimp [v] at hvj; linarith
  -- Define `γ : M → (Fin n → M)` using `Classical.choose` on `hex_sol`
  let γ : M → (Fin n → M) := fun t =>
    if ht : |t - a₀ l| ≤ δ then Classical.choose (hex_sol t ht) else a₀
  have hγ_spec : ∀ t : M, (ht : |t - a₀ l| ≤ δ) →
      (γ t) l = t ∧
      (∀ m : Fin n, m ≠ l → m ∉ Set.range dep → (γ t) m = a₀ m) ∧
      (∀ j : Fin k, |(γ t) (dep j) - a₀ (dep j)| < r) ∧
      (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n (γ t)) (Q i) = 0) := by
    intro t ht
    simp only [γ, dif_pos ht]
    exact Classical.choose_spec (hex_sol t ht)
  have hγ0 : γ (a₀ l) = a₀ := by
    have ht0 : |a₀ l - a₀ l| ≤ δ := by simp [le_of_lt hδ_pos]
    obtain ⟨h1, h2, h3, h4⟩ := hγ_spec (a₀ l) ht0
    exact huniq (a₀ l) ht0 (γ (a₀ l)) a₀ h1 h2 (fun j => le_of_lt (h3 j)) h4
      rfl (fun _ _ _ => rfl) (fun j => by simp [le_of_lt hr_pos]) hQ0
  -- Step 3: Lipschitz & `O((t₂ - t₁)^2)` differentiability of `γ`
  -- Bound `∑ i, |∂Q_i/∂x_l(x)| ≤ B_l` on `[-R, R]^n`
  have hBl_ex : ∃ Bl : M, 0 ≤ Bl ∧ ∀ x : Fin n → M, (∀ m, |x m| ≤ R) →
      ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n l (Q i))| ≤ Bl := by
    have h1 : ∀ i : Fin k, ∃ Bi : M, 0 ≤ Bi ∧ ∀ x : Fin n → M, (∀ m, |x m| ≤ R) →
        |aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n l (Q i))| ≤ Bi := by
      intro i
      obtain ⟨Li, _, hLi_nn, _, hLip, _⟩ := expPoly_taylor_bound hM (expPDerivRing n l (Q i)) R hR_nn
      -- Actually `mvPoly_bounds` gives a direct value bound on `[-max R (mExp R), max R (mExp R)]^{2n}`!
      let E := mExp R
      let R' := max R E
      have hR'_nn : 0 ≤ R' := le_trans hR_nn (le_max_left R E)
      obtain ⟨Bi, _, _, hBi_nn, _, _, hval, _, _⟩ := mvPoly_bounds (expPDerivRing n l (Q i)) R' hR'_nn
      refine ⟨Bi, hBi_nn, fun x hx => hval _ fun m => ?_⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) m
      · simp only [expLiftRing, Fin.coe_castAdd, dif_pos j.2, Fin.eta]
        exact (hx j).trans (le_max_left R E)
      · simp only [expLiftRing, Fin.coe_natAdd, dif_neg (show ¬ n + j.1 < n by omega),
          Nat.add_sub_cancel_left, Fin.eta]
        rw [abs_of_pos (mw_exp_pos hM (x j))]
        exact (mExp_mono hM (abs_le.mp (hx j)).2).trans (le_max_right R E)
    choose Bi hBi_nn hBi using h1
    exact ⟨∑ i : Fin k, Bi i, Finset.sum_nonneg fun i _ => hBi_nn i,
      fun x hx => Finset.sum_le_sum fun i _ => hBi i x hx⟩
  obtain ⟨Bl, hBl_nn, hBl⟩ := hBl_ex
  let Lγ : M := 4 * Minv * (Bl + CQ * (2 * δ) + 1)
  let Cγ : M := CQ * (Lγ + 1) ^ 2
  have hLγ_nn : 0 ≤ Lγ := by positivity
  have hCγ_nn : 0 ≤ Cγ := by positivity
  refine ⟨r, δ, Lγ, Cγ, γ, hr_pos, hδ_pos, hLγ_nn, hCγ_nn, hγ0, ?_, ?_⟩
  · intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hγ_spec t ht
    exact ⟨h1, h2, h3, h4,
      hJ_det_ne (γ t) (by rw [h1]; exact ht) h2 (fun j => le_of_lt (h3 j)),
      fun x hxl hxo hxd hxQ =>
        huniq t ht x (γ t) hxl hxo hxd hxQ h1 h2 (fun j => le_of_lt (h3 j)) h4⟩
  · intro t₁ t₂ ht₁ ht₂
    obtain ⟨h1l, h1o, h1d, h1Q⟩ := hγ_spec t₁ ht₁
    obtain ⟨h2l, h2o, h2d, h2Q⟩ := hγ_spec t₂ ht₂
    let v : Fin k → M := fun j => (γ t₂) (dep j) - (γ t₁) (dep j)
    have hx₁_eq : γ t₁ = updateCoords a₀ dep l (fun j => (γ t₁) (dep j)) t₁ := by
      ext m; by_cases hml : m = l
      · subst hml; rw [updateCoords_l, h1l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
        · rw [updateCoords_other _ _ _ _ _ hml hdep, h1o m hml hdep]
    have hx₂_eq : γ t₂ = updateCoords a₀ dep l (fun j => (γ t₂) (dep j)) t₂ := by
      ext m; by_cases hml : m = l
      · subst hml; rw [updateCoords_l, h2l]
      · by_cases hdep : m ∈ Set.range dep
        · obtain ⟨j, rfl⟩ := hdep; rw [updateCoords_dep _ _ _ hl]
        · rw [updateCoords_other _ _ _ _ _ hml hdep, h2o m hml hdep]
    have hdist : ∑ m : Fin n, |(γ t₂) m - (γ t₁) m| = (∑ j : Fin k, |v j|) + |t₂ - t₁| := by
      conv_lhs => rw [hx₁_eq, hx₂_eq]
      exact sum_abs_updateCoords_sub a₀ dep l hl _ _ _ _
    have hlin : ∀ i : Fin k,
        ∑ m : Fin n, aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n m (Q i)) *
          ((γ t₂) m - (γ t₁) m) =
        (J (γ t₁) *ᵥ v) i +
          aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i)) * (t₂ - t₁) := by
      intro i
      have hsub : ∀ m, (γ t₂) m - (γ t₁) m =
          updateCoords a₀ dep l (fun j => (γ t₂) (dep j)) t₂ m -
          updateCoords a₀ dep l (fun j => (γ t₁) (dep j)) t₁ m := fun m => by rw [← hx₁_eq, ← hx₂_eq]
      simp_rw [hsub]
      rw [sum_linear_updateCoords_sub a₀ dep l hl]; rfl
    obtain ⟨h1c, _⟩ := hsum_box (γ t₁) (by rw [h1l]; exact ht₁) h1o (fun j => le_of_lt (h1d j))
    obtain ⟨h2c, _⟩ := hsum_box (γ t₂) (by rw [h2l]; exact ht₂) h2o (fun j => le_of_lt (h2d j))
    have hhalf : ∀ m, |(γ t₂) m - (γ t₁) m| ≤ (2 : M)⁻¹ := fun m => by
      have h1 : |(γ t₂) m - (γ t₁) m| ≤ |(γ t₂) m - a₀ m| + |(γ t₁) m - a₀ m| := by
        have := abs_sub_le ((γ t₂) m) (a₀ m) ((γ t₁) m)
        rwa [abs_sub_comm (a₀ m) ((γ t₁) m)] at this
      linarith [h1c m, h2c m]
    have htay : ∑ i : Fin k, |(J (γ t₁) *ᵥ v) i +
          aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i)) * (t₂ - t₁)| ≤
        CQ * ((∑ j : Fin k, |v j|) + |t₂ - t₁|) ^ 2 := by
      calc _ = ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n (γ t₂)) (Q i) -
              aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (Q i) -
              ∑ m : Fin n, aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n m (Q i)) *
                ((γ t₂) m - (γ t₁) m)| := by
              refine Finset.sum_congr rfl fun i _ => by
                rw [h2Q i, h1Q i, hlin i, sub_self, zero_sub, abs_neg]
        _ ≤ ∑ i : Fin k, CQi i * (∑ m : Fin n, |(γ t₂) m - (γ t₁) m|) ^ 2 :=
              Finset.sum_le_sum fun i _ => hCQi i (γ t₁) (γ t₂) (hin_R (γ t₁) h1c) (hin_R (γ t₂) h2c) hhalf
        _ = CQ * ((∑ j : Fin k, |v j|) + |t₂ - t₁|) ^ 2 := by rw [← Finset.sum_mul, hdist]
    -- First prove the Lipschitz bound `∑ |v j| ≤ Lγ * |t₂ - t₁|`
    have hlip : ∑ j : Fin k, |v j| ≤ Lγ * |t₂ - t₁| := by
      have hlb := hJ_lb (γ t₁) (by rw [h1l]; exact ht₁) h1o (fun j => le_of_lt (h1d j)) v
      have htri : ∑ i : Fin k, |(J (γ t₁) *ᵥ v) i| ≤
          (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i))|) * |t₂ - t₁| +
          CQ * ((∑ j : Fin k, |v j|) + |t₂ - t₁|) ^ 2 := by
        have h1 : ∑ i : Fin k, |(J (γ t₁) *ᵥ v) i| ≤
            ∑ i : Fin k, (|aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i))| * |t₂ - t₁| +
              |(J (γ t₁) *ᵥ v) i +
                aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i)) * (t₂ - t₁)|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          set a := (J (γ t₁) *ᵥ v) i
          set b := aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i)) * (t₂ - t₁)
          have h2 : |a| ≤ |a + b| + |b| := by
            have := abs_sub (a + b) b; rwa [add_sub_cancel_right] at this
          rw [abs_mul] at h2; linarith
        rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
        linarith
      have hBl1 := hBl (γ t₁) (hin_R (γ t₁) h1c)
      have hv_nn : 0 ≤ ∑ j : Fin k, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have ht_le : |t₂ - t₁| ≤ 2 * δ := by
        have := abs_sub_le t₂ (a₀ l) t₁
        rw [abs_sub_comm (a₀ l) t₁] at this; linarith
      have hv_le : ∑ j : Fin k, |v j| ≤ 2 * (k : M) * r := by
        calc ∑ j : Fin k, |v j| ≤ ∑ _j : Fin k, (2 * r) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h1 := abs_sub_le ((γ t₂) (dep j)) (a₀ (dep j)) ((γ t₁) (dep j))
              rw [abs_sub_comm (a₀ (dep j)) ((γ t₁) (dep j))] at h1
              linarith [h1d j, h2d j]
          _ = 2 * (k : M) * r := by simp; ring
      -- Bound `(∑ |v j| + |t₂ - t₁|)^2 ≤ 2 * (∑ |v j|)^2 + 2 * |t₂ - t₁|^2`
      have hsq2 : ((∑ j : Fin k, |v j|) + |t₂ - t₁|) ^ 2 ≤
          2 * (∑ j : Fin k, |v j|) ^ 2 + 2 * |t₂ - t₁| ^ 2 := by
        have hdiff : 2 * (∑ j : Fin k, |v j|) ^ 2 + 2 * |t₂ - t₁| ^ 2 -
            ((∑ j : Fin k, |v j|) + |t₂ - t₁|) ^ 2 = ((∑ j : Fin k, |v j|) - |t₂ - t₁|) ^ 2 := by ring
        linarith [sq_nonneg ((∑ j : Fin k, |v j|) - |t₂ - t₁|)]
      -- And `4 * Minv * (CQ * (∑ |v j|)) ≤ 1/2`
      have hsmall : 4 * Minv * (CQ * ∑ j : Fin k, |v j|) ≤ (2 : M)⁻¹ := by
        have h1' : r * Kden ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hr_le_inv (le_of_lt hKden_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hKden_pos)] at this
        have hkp : (0 : M) ≤ (k : M) := Nat.cast_nonneg k
        have hle1 : CQ * ∑ j : Fin k, |v j| ≤ CQ * (2 * (k : M) * r) :=
          mul_le_mul_of_nonneg_left hv_le hCQ_nn
        have hle2 : 2 * (4 * Minv * (CQ * (2 * (k : M) * r))) ≤ r * Kden := by
          have h4k : 4 * (k : M) ≤ ((k : M) + 1) ^ 2 := by
            have : ((k : M) + 1) ^ 2 - 4 * (k : M) = ((k : M) - 1) ^ 2 := by ring
            linarith [sq_nonneg ((k : M) - 1)]
          have hA' : 16 * (k : M) ≤ 8 * ((k : M) + 1) ^ 2 := by linarith
          have hB : CQ ≤ CQ + LJ + 1 := by linarith
          have hAB : 16 * (k : M) * CQ ≤ 8 * ((k : M) + 1) ^ 2 * (CQ + LJ + 1) :=
            mul_le_mul hA' hB hCQ_nn (by positivity)
          have hABM : 16 * (k : M) * CQ * Minv ≤ Kden := by
            have := mul_le_mul_of_nonneg_right hAB (le_of_lt hMinv_pos); linarith
          have h3 := mul_le_mul_of_nonneg_left hABM (le_of_lt hr_pos)
          have h4 : 2 * (4 * Minv * (CQ * (2 * (k : M) * r))) = r * (16 * (k : M) * CQ * Minv) := by ring
          linarith
        have hle3 : 2 * (4 * Minv * (CQ * ∑ j : Fin k, |v j|)) ≤
            2 * (4 * Minv * (CQ * (2 * (k : M) * r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (by linarith)) (by norm_num)
        have htwo : (2 : M) * (2 : M)⁻¹ = 1 := by norm_num
        linarith
      have hterm_v : 2 * Minv * (2 * CQ * (∑ j : Fin k, |v j|) ^ 2) ≤ (2 : M)⁻¹ * ∑ j : Fin k, |v j| := by
        have : 2 * Minv * (2 * CQ * (∑ j : Fin k, |v j|) ^ 2) =
            (4 * Minv * (CQ * ∑ j : Fin k, |v j|)) * ∑ j : Fin k, |v j| := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hsmall hv_nn
      have hCQδ : 4 * CQ * δ ≤ 1 := by
        have h1' : r * Kden ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hr_le_inv (le_of_lt hKden_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hKden_pos)] at this
        have hkp : (0 : M) ≤ (k : M) := Nat.cast_nonneg k
        have h1'' : 1 ≤ ((k : M) + 1) ^ 2 := by
          have : ((k : M) + 1) ^ 2 - 1 = (k : M) ^ 2 + 2 * (k : M) := by ring
          linarith [sq_nonneg (k : M)]
        have h3'' : 1 ≤ Minv := by
          have : 0 ≤ ∑ j : Fin k, ∑ i : Fin k, |(J a₀)⁻¹ j i| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
        have hA : 4 * CQ ≤ 8 * ((k : M) + 1) ^ 2 * (CQ + LJ + 1) := by
          have hB : 4 * CQ ≤ 8 * (CQ + LJ + 1) := by linarith
          have hC : 8 * (CQ + LJ + 1) * 1 ≤ 8 * (CQ + LJ + 1) * ((k : M) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left h1'' (by linarith)
          linarith
        have hle : 4 * CQ ≤ Kden := by
          have hC := mul_le_mul_of_nonneg_left h3'' (show 0 ≤ 8 * ((k : M) + 1) ^ 2 * (CQ + LJ + 1) by positivity)
          linarith
        have hmul1 : 4 * CQ * δ ≤ 4 * CQ * r := mul_le_mul_of_nonneg_left hδ_le_r (by linarith)
        have hmul2 : 4 * CQ * r ≤ Kden * r := mul_le_mul_of_nonneg_right hle (le_of_lt hr_pos)
        linarith
      have hterm_t2 : 2 * CQ * |t₂ - t₁| ^ 2 ≤ |t₂ - t₁| := by
        have h1 : |t₂ - t₁| ^ 2 ≤ (2 * δ) * |t₂ - t₁| := by
          rw [sq]; exact mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
        have h2 : 2 * CQ * |t₂ - t₁| ^ 2 ≤ (4 * CQ * δ) * |t₂ - t₁| := by
          have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * CQ)
          linarith
        have h3 : (4 * CQ * δ) * |t₂ - t₁| ≤ 1 * |t₂ - t₁| :=
          mul_le_mul_of_nonneg_right hCQδ (abs_nonneg _)
        linarith
      have htwo : (2 : M) * (2 : M)⁻¹ = 1 := by norm_num
      have hmid : ∑ j : Fin k, |v j| ≤
          2 * Minv * (Bl * |t₂ - t₁| + |t₂ - t₁|) + (2 : M)⁻¹ * ∑ j : Fin k, |v j| := by
        have h1 : CQ * ((∑ j : Fin k, |v j|) + |t₂ - t₁|) ^ 2 ≤
            2 * CQ * (∑ j : Fin k, |v j|) ^ 2 + |t₂ - t₁| := by
          have := mul_le_mul_of_nonneg_left hsq2 hCQ_nn
          linarith
        have hBl_mul : (∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i))|) * |t₂ - t₁| ≤
            Bl * |t₂ - t₁| := mul_le_mul_of_nonneg_right hBl1 (abs_nonneg _)
        have h2 : ∑ i : Fin k, |(J (γ t₁) *ᵥ v) i| ≤
            (Bl * |t₂ - t₁| + |t₂ - t₁|) + 2 * CQ * (∑ j : Fin k, |v j|) ^ 2 := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * Minv)
        linarith
      have h4 : ∑ j : Fin k, |v j| ≤ 4 * Minv * (Bl + 1) * |t₂ - t₁| := by linarith
      have h5 : 4 * Minv * (Bl + 1) ≤ Lγ := by
        dsimp only [Lγ]
        have hnn : 0 ≤ CQ * (2 * δ) := by positivity
        have := mul_le_mul_of_nonneg_left (show Bl + 1 ≤ Bl + CQ * (2 * δ) + 1 by linarith)
          (by linarith : 0 ≤ 4 * Minv)
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_right h5 (abs_nonneg _))
    -- Now plug `hlip` into `htay`!
    refine ⟨hlip, ?_⟩
    calc ∑ i : Fin k, |(J (γ t₁) *ᵥ v) i +
            aeval (expLiftRing (mExp (M := M)) n (γ t₁)) (expPDerivRing n l (Q i)) * (t₂ - t₁)|
        ≤ CQ * ((∑ j : Fin k, |v j|) + |t₂ - t₁|) ^ 2 := htay
      _ ≤ CQ * ((Lγ + 1) * |t₂ - t₁|) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hCQ_nn
          have hnn : 0 ≤ (∑ j : Fin k, |v j|) + |t₂ - t₁| :=
            add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
          have hle : (∑ j : Fin k, |v j|) + |t₂ - t₁| ≤ (Lγ + 1) * |t₂ - t₁| := by linarith
          exact pow_le_pow_left₀ hnn hle 2
      _ = Cγ * (t₂ - t₁) ^ 2 := by rw [mul_pow, sq_abs]; ring

end IFT1D

/-! ## Section 3: Definable Gronwall Uniqueness along an Implicit Curve -/

section Gronwall

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Definable Gronwall uniqueness on `[t₀, t₁]` along a curve `γ` uniquely determined in a box
by `Q(x, e^x) = 0`: if `v(t) = (∑ j, G_j(γ(t))^2) * mExp(-2 C (t - t₀))` satisfies `v(t₀) = 0`,
is continuous, and has right derivative `≤ 0` everywhere on `[t₀, t₁]`, then `G_j(γ(t)) = 0`
for all `t ∈ [t₀, t₁]`. -/
theorem mw_gronwall_on_curve (hM : ModelsMW M) {n k s : ℕ}
    (Q : letI := mwField hM; Fin k → MvPolynomial (Fin (n + n)) M)
    (G : letI := mwField hM; Fin s → MvPolynomial (Fin (n + n)) M)
    (a₀ : Fin n → M) (dep : Fin k ↪ Fin n) (l : Fin n)
    (r t₀ t₁ C : M) (γ : M → (Fin n → M)) :
    letI := mwField hM; letI := mwLinearOrder hM
    let v : M → M := fun t =>
      (∑ j : Fin s, (aeval (expLiftRing (mExp (M := M)) n (γ t)) (G j)) ^ 2) *
        mExp (-(2 * C * (t - t₀)))
    t₀ ≤ t₁ →
    (∀ t, t₀ ≤ t → t ≤ t₁ →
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
    (∀ t, t₀ ≤ t → t ≤ t₁ → ∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧
      ∀ s', t₀ ≤ s' → s' ≤ t₁ → |s' - t| ≤ δ → |v s' - v t| ≤ ε) →
    (∀ t, t₀ ≤ t → t < t₁ → ∀ η : M, 0 < η → ∃ h₀ : M, 0 < h₀ ∧ t + h₀ ≤ t₁ ∧
      ∀ h : M, 0 < h → h ≤ h₀ → v (t + h) - v t ≤ η * h) →
    ∀ t, t₀ ≤ t → t ≤ t₁ → ∀ j : Fin s,
      aeval (expLiftRing (mExp (M := M)) n (γ t)) (G j) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro v ht₀₁ hγ hv0 hv_cont hv_deriv
  -- Show `v t = 0` for all `t ∈ [t₀, t₁]`, by showing `v t₁' = 0` for every `t₁' ∈ [t₀, t₁]`.
  suffices hzero : ∀ t, t₀ ≤ t → t ≤ t₁ → v t = 0 by
    intro t ht0 ht1 j
    have hvt := hzero t ht0 ht1
    have hexp_pos : 0 < mExp (-(2 * C * (t - t₀))) := mw_exp_pos hM _
    have hsum_zero : ∑ i : Fin s, (aeval (expLiftRing (mExp (M := M)) n (γ t)) (G i)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hvt with h1 | h2
      · exact h1
      · exact absurd h2 (ne_of_gt hexp_pos)
    have hsq_le : (aeval (expLiftRing (mExp (M := M)) n (γ t)) (G j)) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i : Fin s => (aeval (expLiftRing (mExp (M := M)) n (γ t)) (G i)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans (le_of_eq hsum_zero)
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  -- For any `η > 0`, show `∀ t ∈ [t₀, t₁], v t ≤ η * (t - t₀)` via `mw_dedekind`!
  have hle_eta : ∀ η : M, 0 < η → ∀ t, t₀ ≤ t → t ≤ t₁ → v t ≤ η * (t - t₀) := by
    intro η hη
    -- Encode `Q` and `G` as `RETerm`s using `poly_family_to_reTerms`
    obtain ⟨dQ, cQ, hcQ⟩ := poly_family_to_reTerms hM Q
    obtain ⟨dG, cG, hcG⟩ := poly_family_to_reTerms hM G
    let MonQ := (monomialsList (n + n) dQ).length
    let MonG := (monomialsList (n + n) dG).length
    -- Parameters `zs`:
    --   `0..n-1`: `a₀`
    --   `n`: `r`
    --   `n+1`: `t₀`
    --   `n+2`: `t₁`
    --   `n+3`: `C`
    --   `n+4`: `η`
    --   `n+5 .. n+5+k*MonQ-1`: `cQ`
    --   `n+5+k*MonQ .. n+5+k*MonQ+s*MonG-1`: `cG`
    let m := n + 5 + k * MonQ + s * MonG
    let zs : Fin m → M := fun i =>
      if h1 : i.1 < n then a₀ ⟨i.1, h1⟩
      else if hn0 : i.1 = n then r
      else if hn1 : i.1 = n + 1 then t₀
      else if hn2 : i.1 = n + 2 then t₁
      else if hn3 : i.1 = n + 3 then C
      else if hn4 : i.1 = n + 4 then η
      else if h2 : i.1 < n + 5 + k * MonQ then
        cQ ⟨i.1 - (n + 5), by
          have h2' : i.1 < n + 5 + k * MonQ := h2
          dsimp only [MonQ] at h2' ⊢; omega⟩
      else
        cG ⟨i.1 - (n + 5 + k * MonQ), by have hi := i.2; dsimp only [m, MonQ, MonG] at hi h2 ⊢; omega⟩
    -- Build the formula `φ(t, zs)`:
    -- `t₀ ≤ t ∧ t ≤ t₁ ∧ ∀ s', (t₀ ≤ s' ∧ s' ≤ t) → ∀ y_0 ... y_{n-1}, (y in box(s') ∧ Q(y)=0) → v(y, s') ≤ η*(s' - t₀)`
    -- Under `∀ s', ∀ y_0 ... y_{n-1}`, benv is:
    -- `List.ofFn y ++ [s', t] ++ List.ofFn zs`
    -- Indices:
    --   `y_j`: `j` (0..n-1)
    --   `s'`: `n`
    --   `t`: `n + 1`
    --   `zs_idx`: `n + 2 + idx`
    --   Specifically: `a₀_m`: `n + 2 + m`, `r`: `2n + 2`, `t₀`: `2n + 3`, `t₁`: `2n + 4`,
    --                 `C`: `2n + 5`, `η`: `2n + 6`,
    --                 `cQ`: `2n + 7`, `cG`: `2n + 7 + k * MonQ`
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
    let expTerm : RETerm :=
      .exp (.neg (.mul (.add .one .one) (.mul (.bvar (2 * n + 5)) (.add (.bvar n) (.neg (.bvar (2 * n + 3)))))))
    let vTerm : RETerm := .mul sumGsq expTerm
    let rhsTerm : RETerm := .mul (.bvar (2 * n + 6)) (.add (.bvar n) (.neg (.bvar (2 * n + 3))))
    let inner : REForm :=
      .imp (.and (REForm.leForm (.bvar (2 * n + 3)) (.bvar n))
                 (REForm.leForm (.bvar n) (.bvar (n + 1))))
        (REForm.allN n (.imp (.and boxCond qCond) (REForm.leForm vTerm rhsTerm)))
    -- Wait: inside `REForm.all` (for `s'`), `s'` is bvar 0, `t` is bvar 1, `zs` starts at 2.
    -- Under `REForm.allN n` (for `y`), `y` is 0..n-1, `s'` is n, `t` is n+1, `zs` starts at n+2!
    -- So we should put the `t₀ ≤ s' ∧ s' ≤ t` guard INSIDE `REForm.allN n` so ALL indices are consistent!
    let φ : REForm :=
      .and (REForm.leForm (.bvar (1 + (n + 1))) (.bvar 0))
        (.and (REForm.leForm (.bvar 0) (.bvar (1 + (n + 2))))
          (.all (REForm.allN n
            (.imp (.and (REForm.leForm (.bvar (2 * n + 3)) (.bvar n))
                    (.and (REForm.leForm (.bvar n) (.bvar (n + 1)))
                      (.and boxCond qCond)))
              (REForm.leForm vTerm rhsTerm)))))
    -- Check `lcAt` and `maxFVar` of `φ`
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
          · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]; dsimp [m]; omega)
              (by simp [RETerm.lcAt]; omega)
          · apply REForm.lcAt_and
            · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]; omega)
                (by simp [RETerm.lcAt]; omega)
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
      simp only [REForm.and, REForm.not, REForm.leForm, REForm.ex, REForm.maxFVar,
        RETerm.maxFVar, RETerm.maxFVar_shift, hfv_box, hfv_q, hfv_v, hfv_rhs, Nat.max_zero]
    -- Helper: `List.ofFn zs` splits cleanly
    have hzs_get : ∀ i : Fin m, (List.ofFn zs).getD i.1 0 = zs i := fun i => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.2]
    have hzs_cQ : List.ofFn zs =
        (List.ofFn a₀ ++ [r, t₀, t₁, C, η]) ++ List.ofFn cQ ++ List.ofFn cG := by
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
    -- Semantic meaning of `φ(t, zs)`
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
        t₀ ≤ t ∧ t ≤ t₁ ∧ ∀ s', t₀ ≤ s' → s' ≤ t → v s' ≤ η * (s' - t₀) := by
      intro t
      have hget0 : (t :: List.ofFn zs).getD 0 0 = t := rfl
      have hget_t0 : (t :: List.ofFn zs).getD (1 + (n + 1)) 0 = t₀ := by
        rw [show 1 + (n + 1) = (n + 1) + 1 by omega]
        change (List.ofFn zs).getD (n + 1) 0 = t₀
        rw [hzs_get ⟨n + 1, by dsimp [m]; omega⟩]; simp [zs]
      have hget_t1 : (t :: List.ofFn zs).getD (1 + (n + 2)) 0 = t₁ := by
        rw [show 1 + (n + 2) = (n + 2) + 1 by omega]
        change (List.ofFn zs).getD (n + 2) 0 = t₁
        rw [hzs_get ⟨n + 2, by dsimp [m]; omega⟩]; simp [zs]
      simp only [φ, REForm.eval_and, eval_leForm_mw hM]
      have hbound : ((RETerm.bvar (1 + (n + 1))).eval (fun _ => 0) (t :: List.ofFn zs) ≤
          (RETerm.bvar 0).eval (fun _ => 0) (t :: List.ofFn zs) ∧
          (RETerm.bvar 0).eval (fun _ => 0) (t :: List.ofFn zs) ≤
          (RETerm.bvar (1 + (n + 2))).eval (fun _ => 0) (t :: List.ofFn zs)) ↔
          (t₀ ≤ t ∧ t ≤ t₁) := by
        change ((t :: List.ofFn zs).getD (1 + (n + 1)) 0 ≤ (t :: List.ofFn zs).getD 0 0 ∧
          (t :: List.ofFn zs).getD 0 0 ≤ (t :: List.ofFn zs).getD (1 + (n + 2)) 0) ↔ _
        rw [hget0, hget_t0, hget_t1]
      -- Simplify the inner quantifier
      have hall_iff : (t₀ ≤ t ∧ t ≤ t₁) →
          ((REForm.all (REForm.allN n
            (.imp (.and (REForm.leForm (.bvar (2 * n + 3)) (.bvar n))
                    (.and (REForm.leForm (.bvar n) (.bvar (n + 1)))
                      (.and boxCond qCond)))
              (REForm.leForm vTerm rhsTerm)))).eval (fun _ => 0) (t :: List.ofFn zs) ↔
            ∀ s', t₀ ≤ s' → s' ≤ t → v s' ≤ η * (s' - t₀)) := by
        rintro ⟨ht0, ht1⟩
        simp only [REForm.eval, REForm.eval_allN, REForm.eval_and, eval_leForm_mw hM]
        have hinner : ∀ (s' : M) (y : Fin n → M),
            let benv := List.ofFn y ++ s' :: t :: List.ofFn zs
            ((RETerm.bvar (2 * n + 3)).eval (fun _ => 0) benv ≤ (RETerm.bvar n).eval (fun _ => 0) benv ∧
             (RETerm.bvar n).eval (fun _ => 0) benv ≤ (RETerm.bvar (n + 1)).eval (fun _ => 0) benv ∧
             boxCond.eval (fun _ => 0) benv ∧ qCond.eval (fun _ => 0) benv →
             vTerm.eval (fun _ => 0) benv ≤ rhsTerm.eval (fun _ => 0) benv) ↔
            (t₀ ≤ s' ∧ s' ≤ t ∧
             (y l = s' ∧
              (∀ j : Fin k, |y (dep j) - a₀ (dep j)| ≤ r) ∧
              (∀ mi : Fin n, mi ≠ l → mi ∉ Set.range dep → y mi = a₀ mi)) ∧
             (∀ i : Fin k, aeval (expLiftRing (mExp (M := M)) n y) (Q i) = 0) →
             (∑ j : Fin s, (aeval (expLiftRing (mExp (M := M)) n y) (G j)) ^ 2) *
               mExp (-(2 * C * (s' - t₀))) ≤ η * (s' - t₀)) := by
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
          have hgt0 : benv.getD (2 * n + 3) 0 = t₀ := by
            have := hgz ⟨n + 1, by dsimp [m]; omega⟩
            rw [show n + 2 + (n + 1) = 2 * n + 3 by omega] at this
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
                · push_neg at hc
                  change benv.getD mi.1 0 = benv.getD (n + 2 + mi.1) 0
                  rw [hgy mi, hga0 mi]; exact h mi hc.1 hc.2
          -- Evaluate `qCond` and `vTerm` using `hcQ` and `hcG`
          have heval_eq : ∀ s1 s2 : ringUnaryLang.Structure M, s1 = s2 → ∀ (tm : RETerm),
              @RETerm.eval M s1 (fun _ => 0) benv tm = @RETerm.eval M s2 (fun _ => 0) benv tm := by
            intro s1 s2 hs tm; subst hs; rfl
          have hq_eval : ∀ i : Fin k,
              (genericExpPolyTerm n dQ (2 * n + 7) 0 i.1).eval (fun _ => 0) benv =
                aeval (expLiftRing (mExp (M := M)) n y) (Q i) := by
            intro i
            have h1 := hcQ i y (s' :: t :: (List.ofFn a₀ ++ [r, t₀, t₁, C, η]))
            -- Wait: `benv` has `List.ofFn cG` at the end too! `genericExpPolyTerm` only reads `0..n-1` and `2n+7 .. 2n+7+k*MonQ-1`.
            -- Easier: evaluate directly via `hstruct` + `eval_sumTerms` + `eval_monomialExpTerm`!
            have hprefix : List.ofFn y ++ (s' :: t :: (List.ofFn a₀ ++ [r, t₀, t₁, C, η])) ++ List.ofFn cQ =
                benv.take (n + (2 + (n + 5)) + k * MonQ) := by
              have hb : benv = (List.ofFn y ++ (s' :: t :: (List.ofFn a₀ ++ [r, t₀, t₁, C, η])) ++
                  List.ofFn cQ) ++ List.ofFn cG := by
                simp only [benv, hzs_cQ, List.append_assoc, List.cons_append]
              rw [hb, List.take_left' (by simp [List.length_ofFn, MonQ]; omega)]
            have hlen_extra : (s' :: t :: (List.ofFn a₀ ++ [r, t₀, t₁, C, η])).length = n + 7 := by
              simp [List.length_ofFn]
            rw [hlen_extra, show n + (n + 7) = 2 * n + 7 by omega] at h1
            have htake_eq : ∀ tm : RETerm, tm.lcAt (n + (2 + (n + 5)) + k * MonQ) = true →
                tm.eval (fun _ => 0) benv =
                tm.eval (fun _ => 0) (benv.take (n + (2 + (n + 5)) + k * MonQ)) := by
              intro tm htm
              induction tm with
              | bvar idx =>
                  simp only [RETerm.lcAt, decide_eq_true_eq] at htm
                  simp only [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_take,
                    if_pos htm]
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
            have h1 := hcG j y (s' :: t :: (List.ofFn a₀ ++ [r, t₀, t₁, C, η]) ++ List.ofFn cQ)
            have hlen_extra : (s' :: t :: (List.ofFn a₀ ++ [r, t₀, t₁, C, η]) ++ List.ofFn cQ).length =
                n + 7 + k * MonQ := by
              simp [List.length_ofFn, MonQ]; omega
            rw [hlen_extra, show n + (n + 7 + k * MonQ) = 2 * n + 7 + k * MonQ by omega] at h1
            have hb : List.ofFn y ++ (s' :: t :: (List.ofFn a₀ ++ [r, t₀, t₁, C, η]) ++ List.ofFn cQ) ++
                List.ofFn cG = benv := by
              simp only [benv, hzs_cQ, List.append_assoc, List.cons_append]
            rwa [hb] at h1
          have hv_eval : vTerm.eval (fun _ => 0) benv =
              (∑ j : Fin s, (aeval (expLiftRing (mExp (M := M)) n y) (G j)) ^ 2) *
                mExp (-(2 * C * (s' - t₀))) := by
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
            · change mExp (-((1 + 1) * (benv.getD (2 * n + 5) 0 * (benv.getD n 0 + -(benv.getD (2 * n + 3) 0))))) = _
              rw [hgC, hgs, hgt0]
              congr 1; ring
          have hrhs_eval : rhsTerm.eval (fun _ => 0) benv = η * (s' - t₀) := by
            change benv.getD (2 * n + 6) 0 * (benv.getD n 0 + -(benv.getD (2 * n + 3) 0)) = _
            rw [hgη, hgs, hgt0]; ring
          have ht0s : (RETerm.bvar (2 * n + 3)).eval (fun _ => 0) benv ≤
              (RETerm.bvar n).eval (fun _ => 0) benv ↔ t₀ ≤ s' := by
            change benv.getD (2 * n + 3) 0 ≤ benv.getD n 0 ↔ _; rw [hgt0, hgs]
          have hst : (RETerm.bvar n).eval (fun _ => 0) benv ≤
              (RETerm.bvar (n + 1)).eval (fun _ => 0) benv ↔ s' ≤ t := by
            change benv.getD n 0 ≤ benv.getD (n + 1) 0 ↔ _; rw [hgs, hgt]
          change _ ↔ _
          rw [ht0s, hst, hbox_iff, hq_iff, hv_eval, hrhs_eval]
        simp_rw [hinner]
        constructor
        · intro h s' hs0 hst
          obtain ⟨h1, h2, h3, h4, _⟩ := hγ s' hs0 (le_trans hst ht1)
          exact h s' (γ s') ⟨hs0, hst, ⟨h1, h3, h2⟩, h4⟩
        · intro h s' y ⟨hs0, hst, ⟨hy1, hy3, hy2⟩, hy4⟩
          obtain ⟨_, _, _, _, huniq⟩ := hγ s' hs0 (le_trans hst ht1)
          have hy_eq : y = γ s' := huniq y hy1 hy2 hy3 hy4
          rw [hy_eq]
          exact h s' hs0 hst
      constructor
      · intro h
        have hb := hbound.mp ⟨h.1, h.2.1⟩
        exact ⟨hb.1, hb.2, (hall_iff hb).mp h.2.2⟩
      · rintro ⟨ht0, ht1, hall⟩
        have hb := hbound.mpr ⟨ht0, ht1⟩
        exact ⟨hb.1, hb.2, (hall_iff ⟨ht0, ht1⟩).mpr hall⟩
    -- Apply `mw_dedekind` to `S = { t | φ(t, zs) }`!
    let S : Set M := { t : M | φ.eval (fun _ => 0) (t :: List.ofFn zs) }
    have hS_ne : S.Nonempty := by
      refine ⟨t₀, (hφ_eval t₀).mpr ⟨le_refl _, ht₀₁, fun s' hs0 hs1 => ?_⟩⟩
      have hseq : s' = t₀ := le_antisymm hs1 hs0
      subst hseq; rw [hv0, sub_self, mul_zero]
    have hS_bdd : BddAbove S := ⟨t₁, fun t ht => ((hφ_eval t).mp ht).2.1⟩
    obtain ⟨tstar, htstar_ub, htstar_lub⟩ := mw_dedekind hM m φ hlc_φ hfv_φ zs hS_ne hS_bdd
    have htstar_ge : t₀ ≤ tstar := htstar_ub hS_ne.choose_spec |> fun _ =>
      htstar_ub ((hφ_eval t₀).mpr ⟨le_refl _, ht₀₁, fun s' hs0 hs1 => by
        have hseq : s' = t₀ := le_antisymm hs1 hs0; subst hseq; rw [hv0, sub_self, mul_zero]⟩)
    have htstar_le : tstar ≤ t₁ := htstar_lub fun t ht => ((hφ_eval t).mp ht).2.1
    -- Show `tstar ∈ S` by continuity of `v` at `tstar`
    have htstar_mem : tstar ∈ S := by
      rw [show tstar ∈ S ↔ φ.eval (fun _ => 0) (tstar :: List.ofFn zs) from Iff.rfl, hφ_eval]
      refine ⟨htstar_ge, htstar_le, fun s' hs0 hs1 => ?_⟩
      by_cases hlt : s' < tstar
      · have hex : ∃ u ∈ S, s' < u := by
          by_contra hno; push_neg at hno
          have := htstar_lub hno; linarith
        obtain ⟨u, hu_mem, hu_gt⟩ := hex
        exact ((hφ_eval u).mp hu_mem).2.2 s' hs0 (le_of_lt hu_gt)
      · have heq : s' = tstar := le_antisymm hs1 (not_lt.mp hlt)
        rw [heq]
        by_contra hgt
        push_neg at hgt
        let ε := (v tstar - η * (tstar - t₀)) / 3
        have hε_pos : 0 < ε := by positivity
        obtain ⟨δ1, hδ1_pos, hδ1⟩ := hv_cont tstar htstar_ge htstar_le ε hε_pos
        let δ := min δ1 (ε / η)
        have hδ_pos : 0 < δ := lt_min hδ1_pos (div_pos hε_pos hη)
        have hex : ∃ u ∈ S, tstar - δ < u := by
          by_contra hno; push_neg at hno
          have := htstar_lub hno; linarith
        obtain ⟨u, hu_mem, hu_gt⟩ := hex
        have hu_le : u ≤ tstar := htstar_ub hu_mem
        have hu_ge : t₀ ≤ u := ((hφ_eval u).mp hu_mem).1
        have hu_v : v u ≤ η * (u - t₀) := ((hφ_eval u).mp hu_mem).2.2 u hu_ge (le_refl u)
        have hdiff := hδ1 u hu_ge (le_trans hu_le htstar_le)
          (abs_le.mpr ⟨by linarith [min_le_left δ1 (ε / η)], by linarith⟩)
        have hv_near := (abs_le.mp hdiff).1
        have h3ε : 3 * ε = v tstar - η * (tstar - t₀) := by simp only [ε]; ring
        have hηu : η * (u - t₀) ≤ η * (tstar - t₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hη)
        linarith
    -- Show `tstar = t₁` using `hv_deriv`!
    have htstar_eq : tstar = t₁ := by
      by_contra hne
      have hlt : tstar < t₁ := lt_of_le_of_ne htstar_le hne
      obtain ⟨h₀, hh₀_pos, hh₀_le, hh₀⟩ := hv_deriv tstar htstar_ge hlt η hη
      have hmem_plus : tstar + h₀ ∈ S := by
        rw [show tstar + h₀ ∈ S ↔ φ.eval (fun _ => 0) ((tstar + h₀) :: List.ofFn zs) from Iff.rfl, hφ_eval]
        refine ⟨by linarith, hh₀_le, fun s' hs0 hs1 => ?_⟩
        by_cases hle : s' ≤ tstar
        · exact ((hφ_eval tstar).mp htstar_mem).2.2 s' hs0 hle
        · push_neg at hle
          have hh_pos : 0 < s' - tstar := sub_pos.mpr hle
          have hh_le : s' - tstar ≤ h₀ := by linarith
          have hd := hh₀ (s' - tstar) hh_pos hh_le
          rw [add_sub_cancel] at hd
          have hvtstar := ((hφ_eval tstar).mp htstar_mem).2.2 tstar htstar_ge (le_refl _)
          linarith
      have := htstar_ub hmem_plus
      linarith
    rw [htstar_eq] at htstar_mem
    exact ((hφ_eval t₁).mp htstar_mem).2.2
  intro t ht0 ht1
  by_contra hne
  have hpos : 0 < v t := by
    have hv_nn : 0 ≤ v t := mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt (mw_exp_pos hM _))
    exact lt_of_le_of_ne hv_nn (Ne.symm hne)
  by_cases hteq : t = t₀
  · subst hteq; exact absurd hv0 hne
  · have htdiff : 0 < t - t₀ := sub_pos.mpr (lt_of_le_of_ne ht0 (Ne.symm hteq))
    have h1 := hle_eta (v t / (2 * (t - t₀))) (by positivity) t ht0 ht1
    have h2 : v t / (2 * (t - t₀)) * (t - t₀) = v t / 2 := by
      field_simp [ne_of_gt htdiff]
    linarith

end Gronwall

end FODecide.RealExp
