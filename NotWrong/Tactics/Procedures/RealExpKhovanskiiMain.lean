module

public import NotWrong.Tactics.Procedures.RealExpKhovanskiiRolle
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Main Khovanskii–Rolle Finiteness Theorem (`khovanskii_nondeg_zeros`)

Completes the inductive proof of Khovanskii's finiteness bound for non-degenerate real zeros of
exponential polynomial systems, using `RealExpKhovanskii`, `RealExpSard`, and
`RealExpKhovanskiiRolle`.
-/

@[expose] public section

namespace FODecide.RealExp

open MvPolynomial MeasureTheory

/-! ## Section 1: Polynomial Cofactors, Degree Bounds, and Non-Degeneracy Helpers -/

/-- Explicit computable Khovanskii bound (with `n * d + 1` for `Q` and `n * d + 4` for `R`). -/
def khovanskiiBound' : ℕ → ℕ → ℕ → ℕ
  | n, 0, d => (d + 1) ^ n
  | n, q + 1, d =>
      2 * khovanskiiBound' (n + 1) q (n * d + 1) + khovanskiiBound' (n + 1) q (n * d + 4)

lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (D : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (totalDegree_add _ _).trans
        (max_le (h a (Finset.mem_insert_self a s))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma totalDegree_finset_prod_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      calc (f a * ∏ i ∈ s, f i).totalDegree
          ≤ (f a).totalDegree + (∏ i ∈ s, f i).totalDegree := totalDegree_mul _ _
        _ ≤ d + s.card * d := Nat.add_le_add (h a (Finset.mem_insert_self a s))
            (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        _ = (s.card + 1) * d := by ring

lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = C (-1 : ℝ) * p := by simp
  rw [h]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add _ _).trans (max_le_max le_rfl (totalDegree_neg_le q))

lemma totalDegree_det_le {σ : Type*} {n d : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ))
    (hdeg : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  apply totalDegree_finset_sum_le
  intro π _
  have hsmul : Equiv.Perm.sign π • (∏ i : Fin n, M (π i) i) =
      C ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin n, M (π i) i := by
    rw [Units.smul_def, zsmul_eq_mul, map_intCast]
  rw [hsmul]
  calc (C ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin n, M (π i) i).totalDegree
      ≤ (C ((Equiv.Perm.sign π : ℤ) : ℝ)).totalDegree + (∏ i : Fin n, M (π i) i).totalDegree :=
        totalDegree_mul _ _
    _ ≤ 0 + Fintype.card (Fin n) * d := by
        rw [totalDegree_C]
        exact Nat.add_le_add_left (totalDegree_finset_prod_le _ _ d fun i _ => hdeg (π i) i) 0
    _ = n * d := by simp

/-- Polynomial cofactor vector of the Jacobian of `P : Fin n → ℝ[X_0..X_n, Y_0..Y_{q-1}]`. -/
noncomputable def expCofactorPoly (n q : ℕ)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ) (j : Fin (n + 1)) :
    MvPolynomial (Fin ((n + 1) + q)) ℝ :=
  C ((-1 : ℝ) ^ (n + j.1)) *
    (Matrix.of fun (i : Fin n) (k : Fin n) =>
      expPDeriv (n + 1) q (j.succAbove k) (P i)).det

lemma totalDegree_expCofactorPoly_le (n q d : ℕ)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ)
    (hdeg : ∀ i, (P i).totalDegree ≤ d) (j : Fin (n + 1)) :
    (expCofactorPoly n q P j).totalDegree ≤ n * d := by
  unfold expCofactorPoly
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin ((n + 1) + q)) ℝ) :=
    Matrix.of fun i k => expPDeriv (n + 1) q (j.succAbove k) (P i)
  change (C ((-1 : ℝ) ^ (n + j.1)) * M.det).totalDegree ≤ n * d
  calc (C ((-1 : ℝ) ^ (n + j.1)) * M.det).totalDegree
      ≤ (C ((-1 : ℝ) ^ (n + j.1))).totalDegree + M.det.totalDegree := totalDegree_mul _ _
    _ ≤ 0 + n * d := by
        rw [totalDegree_C]
        exact Nat.add_le_add_left (totalDegree_det_le M fun i k =>
          (totalDegree_expPDeriv_le _ _ _ _).trans (hdeg i)) 0
    _ = n * d := zero_add _

lemma evalExpPoly_expCofactorPoly (n q : ℕ) (hq : q ≤ n + 1)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ) (j : Fin (n + 1))
    (z : Fin (n + 1) → ℝ) :
    evalExpPoly (n + 1) q hq (expCofactorPoly n q P j) z =
      cofactorVec (expSysJac n (n + 1) q hq P z) j := by
  unfold evalExpPoly expCofactorPoly cofactorVec
  rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  change (aeval (expLift (n + 1) q hq z)).toRingHom _ = _
  rw [RingHom.map_det]
  rfl

/-- `Q_poly` for `h̃(x, y) = log y - x_q` (cleared of `1/y` by multiplying by `y = X_n`):
    evaluates to `y * ∑ j, ∇h̃(z)_j * cofactorVec (J z) j = cofactorVec (J z) (last n) - y * cofactorVec (J z) q`. -/
noncomputable def khovanskiiQPoly (n q : ℕ) (hq : q < n)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ) :
    MvPolynomial (Fin ((n + 1) + q)) ℝ :=
  expCofactorPoly n q P (Fin.last n) -
    X (Fin.castAdd q (Fin.last n)) * expCofactorPoly n q P ⟨q, by omega⟩

lemma totalDegree_khovanskiiQPoly_le (n q d : ℕ) (hq : q < n)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ)
    (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    (khovanskiiQPoly n q hq P).totalDegree ≤ n * d + 1 := by
  unfold khovanskiiQPoly
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_expCofactorPoly_le n q d P hdeg _).trans (Nat.le_succ _)
  · calc (X (Fin.castAdd q (Fin.last n)) * expCofactorPoly n q P ⟨q, by omega⟩).totalDegree
        ≤ (X (Fin.castAdd q (Fin.last n)) : MvPolynomial (Fin ((n + 1) + q)) ℝ).totalDegree +
            (expCofactorPoly n q P ⟨q, by omega⟩).totalDegree := totalDegree_mul _ _
      _ ≤ 1 + n * d := Nat.add_le_add (by simp [totalDegree_X])
            (totalDegree_expCofactorPoly_le n q d P hdeg _)
      _ = n * d + 1 := by omega

lemma evalExpPoly_khovanskiiQPoly (n q : ℕ) (hq : q < n)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ) (z : Fin (n + 1) → ℝ) :
    evalExpPoly (n + 1) q (by omega) (khovanskiiQPoly n q hq P) z =
      cofactorVec (expSysJac n (n + 1) q (by omega) P z) (Fin.last n) -
        z (Fin.last n) * cofactorVec (expSysJac n (n + 1) q (by omega) P z) ⟨q, by omega⟩ := by
  unfold khovanskiiQPoly
  have h1 := evalExpPoly_expCofactorPoly n q (by omega) P (Fin.last n) z
  have h2 := evalExpPoly_expCofactorPoly n q (by omega) P ⟨q, by omega⟩ z
  have hX : evalExpPoly (n + 1) q (by omega) (X (Fin.castAdd q (Fin.last n))) z = z (Fin.last n) := by
    simp [evalExpPoly, expLift]
  unfold evalExpPoly at h1 h2 hX ⊢
  rw [map_sub, map_mul, h1, h2, hX]

/-- `R_poly a` for the proper Morse function `φ_a(x, y) = ‖x‖² + y² + y⁻² - ⟨a, (x, y)⟩`
    (cleared of `y⁻³` by multiplying by `y^3`):
    evaluates to `y^3 * ∑ j, ∇φ_a(z)_j * cofactorVec (J z) j`. -/
noncomputable def khovanskiiRPoly (n q : ℕ)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ) (a : Fin (n + 1) → ℝ) :
    MvPolynomial (Fin ((n + 1) + q)) ℝ :=
  let Y : MvPolynomial (Fin ((n + 1) + q)) ℝ := X (Fin.castAdd q (Fin.last n))
  (∑ i : Fin n,
    (C (2 : ℝ) * X (Fin.castAdd q (Fin.castSucc i)) - C (a (Fin.castSucc i))) *
      Y ^ 3 * expCofactorPoly n q P (Fin.castSucc i)) +
  (C (2 : ℝ) * Y ^ 4 - C (2 : ℝ) - C (a (Fin.last n)) * Y ^ 3) *
    expCofactorPoly n q P (Fin.last n)

lemma totalDegree_khovanskiiRPoly_le (n q d : ℕ)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ)
    (hdeg : ∀ i, (P i).totalDegree ≤ d) (a : Fin (n + 1) → ℝ) :
    (khovanskiiRPoly n q P a).totalDegree ≤ n * d + 4 := by
  unfold khovanskiiRPoly
  dsimp only
  let Y : MvPolynomial (Fin ((n + 1) + q)) ℝ := X (Fin.castAdd q (Fin.last n))
  have hY1 : Y.totalDegree ≤ 1 := by simp [Y, totalDegree_X]
  have hY3 : (Y ^ 3).totalDegree ≤ 3 :=
    (totalDegree_pow Y 3).trans (by omega)
  have hY4 : (Y ^ 4).totalDegree ≤ 4 :=
    (totalDegree_pow Y 4).trans (by omega)
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · apply totalDegree_finset_sum_le
    intro i _
    have hlin : (C (2 : ℝ) * X (Fin.castAdd q (Fin.castSucc i)) - C (a (Fin.castSucc i))).totalDegree ≤ 1 := by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
      · rw [totalDegree_C]; exact Nat.zero_le 1
    calc ((C (2 : ℝ) * X (Fin.castAdd q (Fin.castSucc i)) - C (a (Fin.castSucc i))) *
            Y ^ 3 * expCofactorPoly n q P (Fin.castSucc i)).totalDegree
        ≤ ((C (2 : ℝ) * X (Fin.castAdd q (Fin.castSucc i)) - C (a (Fin.castSucc i))) *
            Y ^ 3).totalDegree + (expCofactorPoly n q P (Fin.castSucc i)).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (1 + 3) + n * d := Nat.add_le_add
            ((totalDegree_mul _ _).trans (Nat.add_le_add hlin hY3))
            (totalDegree_expCofactorPoly_le n q d P hdeg _)
      _ = n * d + 4 := by omega
  · have hlast : (C (2 : ℝ) * Y ^ 4 - C (2 : ℝ) - C (a (Fin.last n)) * Y ^ 3).totalDegree ≤ 4 := by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hY4)
        · rw [totalDegree_C]; exact Nat.zero_le 4
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
    calc ((C (2 : ℝ) * Y ^ 4 - C (2 : ℝ) - C (a (Fin.last n)) * Y ^ 3) *
            expCofactorPoly n q P (Fin.last n)).totalDegree
        ≤ 4 + n * d := (totalDegree_mul _ _).trans
            (Nat.add_le_add hlast (totalDegree_expCofactorPoly_le n q d P hdeg _))
      _ = n * d + 4 := by omega

/-! ## Section 2: Properness of the Morse Function on `U = ℝ^n × (0, ∞)` -/

/-- The unperturbed proper Morse function `φ₀(x, y) = ∑ x_i² + y² + y⁻²` on `ℝ^n × (0, ∞)`. -/
noncomputable def morsePhi0 {n : ℕ} (z : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i : Fin n, (z (Fin.castSucc i)) ^ 2) + (z (Fin.last n)) ^ 2 + ((z (Fin.last n)) ^ 2)⁻¹

/-- The linearly tilted proper Morse function `φ_a(z) = φ₀(z) - ∑ j, a j * z j`. -/
noncomputable def morsePhi {n : ℕ} (a : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  morsePhi0 z - ∑ j : Fin (n + 1), a j * z j

/-- Gradient of `morsePhi0` at `z` (for `z (Fin.last n) ≠ 0`). -/
noncomputable def gradMorsePhi0 {n : ℕ} (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j => Fin.lastCases
    (2 * z (Fin.last n) - 2 / (z (Fin.last n)) ^ 3)
    (fun i => 2 * z (Fin.castSucc i)) j

lemma evalExpPoly_khovanskiiRPoly (n q : ℕ) (hq : q ≤ n + 1)
    (P : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ) (a : Fin (n + 1) → ℝ)
    (z : Fin (n + 1) → ℝ) (hy : z (Fin.last n) ≠ 0) :
    evalExpPoly (n + 1) q hq (khovanskiiRPoly n q P a) z =
      (z (Fin.last n)) ^ 3 *
        ∑ j : Fin (n + 1), (gradMorsePhi0 z j - a j) *
          cofactorVec (expSysJac n (n + 1) q hq P z) j := by
  unfold khovanskiiRPoly
  dsimp only
  have hY : evalExpPoly (n + 1) q hq (X (Fin.castAdd q (Fin.last n))) z = z (Fin.last n) := by
    simp [evalExpPoly, expLift]
  have hX : ∀ i : Fin n,
      evalExpPoly (n + 1) q hq (X (Fin.castAdd q (Fin.castSucc i))) z = z (Fin.castSucc i) :=
    fun i => by simp [evalExpPoly, expLift]
  have hcof : ∀ j : Fin (n + 1),
      evalExpPoly (n + 1) q hq (expCofactorPoly n q P j) z =
        cofactorVec (expSysJac n (n + 1) q hq P z) j :=
    fun j => evalExpPoly_expCofactorPoly n q hq P j z
  rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  unfold evalExpPoly at hY hX hcof ⊢
  simp only [map_add, map_sum, map_mul, map_sub, map_pow, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, hY, hX, hcof]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    simp only [gradMorsePhi0, Fin.lastCases_castSucc]
    ring
  · simp only [gradMorsePhi0, Fin.lastCases_last]
    have hy3 : (z (Fin.last n)) ^ 3 ≠ 0 := pow_ne_zero 3 hy
    field_simp [hy3]

/-- Properness: for every `a : Fin (n + 1) → ℝ` and `M : ℝ`, the sublevel set
    `{z | 0 < z (Fin.last n) ∧ morsePhi a z ≤ M}` is compact in `ℝ^{n+1}`! -/
lemma isCompact_morsePhi_sublevel {n : ℕ} (a : Fin (n + 1) → ℝ) (M : ℝ) :
    IsCompact {z : Fin (n + 1) → ℝ | 0 < z (Fin.last n) ∧ morsePhi a z ≤ M} := by
  -- Show the sublevel set is contained in a compact box `Set.pi Set.univ (fun j => Set.Icc lo hi)`
  -- and is closed in `ℝ^{n+1}`!
  let C0 : ℝ := ∑ j : Fin (n + 1), (a j) ^ 2 / 4
  let B : ℝ := max (M + C0 + 1) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R : ℝ := ∑ j : Fin (n + 1), |a j| / 2 + Real.sqrt B + 1
  let ε : ℝ := (Real.sqrt B)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hB_pos)
  let Box : Set (Fin (n + 1) → ℝ) :=
    Set.pi Set.univ fun j =>
      if j = Fin.last n then Set.Icc ε R else Set.Icc (-R) R
  have hBox_comp : IsCompact Box := isCompact_univ_pi fun j => by split_ifs <;> exact isCompact_Icc
  have hsub : {z : Fin (n + 1) → ℝ | 0 < z (Fin.last n) ∧ morsePhi a z ≤ M} ⊆ Box := by
    intro z ⟨hy_pos, hle⟩ j _
    -- Complete the square: ∑_{j} (z j - a j / 2)² + y⁻² = morsePhi a z + C0 ≤ M + C0 < B!
    have hsq : (∑ i : Fin (n + 1), (z i - a i / 2) ^ 2) + ((z (Fin.last n)) ^ 2)⁻¹ =
        morsePhi a z + C0 := by
      unfold morsePhi morsePhi0
      have h1 : ∑ i : Fin (n + 1), (z i - a i / 2) ^ 2 =
          (∑ i : Fin (n + 1), (z i) ^ 2) - (∑ i : Fin (n + 1), a i * z i) +
            ∑ i : Fin (n + 1), (a i) ^ 2 / 4 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, Fin.sum_univ_castSucc]
      dsimp [C0]
      ring
    have hlt_B : (∑ i : Fin (n + 1), (z i - a i / 2) ^ 2) + ((z (Fin.last n)) ^ 2)⁻¹ ≤ B := by
      have : M + C0 + 1 ≤ B := le_max_left _ _
      linarith
    have hinv_nonneg : 0 ≤ ((z (Fin.last n)) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    have hterm_le : (z j - a j / 2) ^ 2 ≤ B := by
      have hsingle : (z j - a j / 2) ^ 2 ≤ ∑ i : Fin (n + 1), (z i - a i / 2) ^ 2 :=
        Finset.single_le_sum (f := fun i => (z i - a i / 2) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      linarith
    have habs_diff : |z j - a j / 2| ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hterm_le
    have haj_le : |a j| / 2 ≤ ∑ i : Fin (n + 1), |a i| / 2 :=
      Finset.single_le_sum (f := fun i => |a i| / 2)
        (fun i _ => by positivity) (Finset.mem_univ j)
    have hz_abs : |z j| ≤ R := by
      have htri : |z j| ≤ |z j - a j / 2| + |a j / 2| := by
        simpa [sub_add_cancel] using abs_add_le (z j - a j / 2) (a j / 2)
      have habs2 : |a j / 2| = |a j| / 2 := by rw [abs_div, abs_two]
      dsimp [R]
      linarith
    dsimp only
    split_ifs with hj
    · subst hj
      have hinv_le : ((z (Fin.last n)) ^ 2)⁻¹ ≤ B := by
        have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), (z i - a i / 2) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith
      have hy_ge : ε ≤ z (Fin.last n) := by
        have h1 : B⁻¹ ≤ (z (Fin.last n)) ^ 2 := by
          rw [inv_le_comm₀ hB_pos (sq_pos_of_pos hy_pos)]
          exact hinv_le
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_inv, Real.sqrt_sq (le_of_lt hy_pos)] at h2
        exact h2
      exact ⟨hy_ge, (abs_le.mp hz_abs).2⟩
    · exact abs_le.mp hz_abs
  -- Show the sublevel set is closed in Box (hence compact)!
  have hclosed : IsClosed {z : Fin (n + 1) → ℝ | 0 < z (Fin.last n) ∧ morsePhi a z ≤ M} := by
    have heq : {z : Fin (n + 1) → ℝ | 0 < z (Fin.last n) ∧ morsePhi a z ≤ M} =
        Box ∩ {z : Fin (n + 1) → ℝ | morsePhi a z ≤ M} := by
      ext z
      constructor
      · intro hz; exact ⟨hsub hz, hz.2⟩
      · intro ⟨hzB, hle⟩
        have hzlast : ε ≤ z (Fin.last n) := by
          have := hzB (Fin.last n) (Set.mem_univ _)
          simp only [↓reduceIte] at this
          exact this.1
        exact ⟨lt_of_lt_of_le hε_pos hzlast, hle⟩
    rw [heq]
    -- morsePhi a is continuous on Box (since z (Fin.last n) ≥ ε > 0 on Box!)
    have hcont : ContinuousOn (morsePhi a) Box := by
      unfold morsePhi morsePhi0
      refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_
      · have hsum_c : ∀ (s : Finset (Fin n)),
            ContinuousOn (fun z : Fin (n + 1) → ℝ => ∑ i ∈ s, (z (Fin.castSucc i)) ^ 2) Box := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert i s hi ih =>
              simp_rw [Finset.sum_insert hi]
              exact ((continuous_apply (Fin.castSucc i)).pow 2).continuousOn.add ih
        exact hsum_c Finset.univ
      · exact ((continuous_apply (Fin.last n)).pow 2).continuousOn
      · refine ContinuousOn.inv₀ ((continuous_apply (Fin.last n)).pow 2).continuousOn fun z hz => ?_
        have hzlast : ε ≤ z (Fin.last n) := by
          have := hz (Fin.last n) (Set.mem_univ _)
          simp only [↓reduceIte] at this
          exact this.1
        exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hε_pos hzlast))
      · have hsum_c : ∀ (s : Finset (Fin (n + 1))),
            ContinuousOn (fun z : Fin (n + 1) → ℝ => ∑ j ∈ s, a j * z j) Box := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert j s hj ih =>
              simp_rw [Finset.sum_insert hj]
              exact (continuous_const.mul (continuous_apply j)).continuousOn.add ih
        exact hsum_c Finset.univ
    exact hcont.preimage_isClosed_of_isClosed hBox_comp.isClosed isClosed_Iic
  exact hBox_comp.of_isClosed_subset hclosed hsub

lemma hasFDerivAt_morsePhi {n : ℕ} (a : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ)
    (hy : z (Fin.last n) ≠ 0) :
    HasFDerivAt (morsePhi a)
      (∑ j : Fin (n + 1), (gradMorsePhi0 z j - a j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) z := by
  unfold morsePhi morsePhi0
  -- Differentiate each term directly!
  have h1 : HasFDerivAt (fun w : Fin (n + 1) → ℝ => ∑ i : Fin n, (w (Fin.castSucc i)) ^ 2)
      (∑ i : Fin n, (2 * z (Fin.castSucc i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.castSucc i)) z := by
    have hsum : ∀ (s : Finset (Fin n)),
        HasFDerivAt (fun w : Fin (n + 1) → ℝ => ∑ i ∈ s, (w (Fin.castSucc i)) ^ 2)
          (∑ i ∈ s, (2 * z (Fin.castSucc i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.castSucc i)) z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasFDerivAt_const (0 : ℝ) z
      | @insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
            (Fin.castSucc i)).hasFDerivAt (x := z)
          have hsq : HasFDerivAt (fun w : Fin (n + 1) → ℝ => (w (Fin.castSucc i)) ^ 2)
              ((2 * z (Fin.castSucc i)) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.castSucc i)) z := by
            have := (hasDerivAt_pow 2 (z (Fin.castSucc i))).comp_hasFDerivAt z hp
            simpa [Function.comp_def] using this
          exact hsq.fun_add ih
    exact hsum Finset.univ
  have hp_last := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
    (Fin.last n)).hasFDerivAt (x := z)
  have h2 : HasFDerivAt (fun w : Fin (n + 1) → ℝ => (w (Fin.last n)) ^ 2)
      ((2 * z (Fin.last n)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n)) z := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (z (Fin.last n))).comp_hasFDerivAt z hp_last
  have h3 : HasFDerivAt (fun w : Fin (n + 1) → ℝ => ((w (Fin.last n)) ^ 2)⁻¹)
      ((-2 / (z (Fin.last n)) ^ 3) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n)) z := by
    have hinv : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 / (z (Fin.last n)) ^ 3) (z (Fin.last n)) := by
      have hd := (hasDerivAt_pow 2 (z (Fin.last n))).inv (pow_ne_zero 2 hy)
      convert hd using 1
      field_simp [hy]
      ring
    simpa [Function.comp_def] using hinv.comp_hasFDerivAt z hp_last
  have h4 : HasFDerivAt (fun w : Fin (n + 1) → ℝ => ∑ j : Fin (n + 1), a j * w j)
      (∑ j : Fin (n + 1), a j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) z := by
    have hsum : ∀ (s : Finset (Fin (n + 1))),
        HasFDerivAt (fun w : Fin (n + 1) → ℝ => ∑ j ∈ s, a j * w j)
          (∑ j ∈ s, a j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasFDerivAt_const (0 : ℝ) z
      | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
            j).hasFDerivAt (x := z)
          exact (hp.const_mul (a j)).fun_add ih
    exact hsum Finset.univ
  refine (((h1.fun_add h2).fun_add h3).fun_sub h4).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [gradMorsePhi0, Fin.lastCases_castSucc, Fin.lastCases_last, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-! ## Section 3: Morse Non-Degeneracy via Sard–Fubini and Main Khovanskii–Rolle Theorem -/

/-- Orthogonal complement of `cofactorVec M` equals the row space of `M` when `M` is surjective. -/
lemma exists_transpose_mulVec_of_dotProduct_cofactorVec_eq_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin (n + 1)) ℝ)
    (hsurj : Function.Surjective (Matrix.toLin' M))
    (u : Fin (n + 1) → ℝ)
    (hu : ∑ j : Fin (n + 1), u j * cofactorVec M j = 0) :
    ∃ μ : Fin n → ℝ, (Matrix.transpose M).mulVec μ = u := by
  let S_row : Submodule ℝ (Fin (n + 1) → ℝ) := LinearMap.range (Matrix.toLin' (Matrix.transpose M))
  let S_orth : Submodule ℝ (Fin (n + 1) → ℝ) :=
    LinearMap.ker
      ({ toFun := fun v : Fin (n + 1) → ℝ => ∑ j : Fin (n + 1), v j * cofactorVec M j
         map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
         map_smul' := fun r v => by
           simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           apply Finset.sum_congr rfl; intro j _; ring } : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)
  have hle : S_row ≤ S_orth := by
    rintro _ ⟨μ, rfl⟩
    change ∑ j : Fin (n + 1), ((Matrix.transpose M).mulVec μ) j * cofactorVec M j = 0
    have h1 : ∑ j : Fin (n + 1), ((Matrix.transpose M).mulVec μ) j * cofactorVec M j =
        ∑ i : Fin n, μ i * (M.mulVec (cofactorVec M)) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, mulVec_cofactorVec_eq_zero]
    simp
  have hrow_inj : Function.Injective (Matrix.toLin' (Matrix.transpose M)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro μ hμ
    ext i
    obtain ⟨v, hv⟩ := hsurj (Pi.single i 1)
    have h1 : ∑ r : Fin n, μ r * (M.mulVec v) r = 0 := by
      calc ∑ r : Fin n, μ r * (M.mulVec v) r
          = ∑ j : Fin (n + 1), ((Matrix.transpose M).mulVec μ) j * v j := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
                Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro r _
              apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by
              have h0 : (Matrix.transpose M).mulVec μ = 0 := hμ
              simp [h0]
    have hv' : M.mulVec v = Pi.single i 1 := hv
    rw [hv', Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro r _ hri; simp [Pi.single_eq_of_ne hri]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hrank_row : Module.finrank ℝ S_row = n := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Matrix.transpose M))
    rw [LinearMap.ker_eq_bot.mpr hrow_inj, finrank_bot, add_zero] at h
    simpa using h
  have hrank_orth : Module.finrank ℝ S_orth = n := by
    let φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ j : Fin (n + 1), v j * cofactorVec M j
        map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp [Finset.mul_sum, mul_assoc] }
    have hne : cofactorVec M ≠ 0 := cofactorVec_ne_zero_of_surjective M hsurj
    have hsurj_φ : Function.Surjective φ := by
      intro r
      have hex : ∃ j0 : Fin (n + 1), cofactorVec M j0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j0, hj0⟩ := hex
      refine ⟨Pi.single (M := fun _ : Fin (n + 1) => ℝ) j0 (r / cofactorVec M j0), ?_⟩
      change ∑ j : Fin (n + 1),
        Pi.single (M := fun _ : Fin (n + 1) => ℝ) j0 (r / cofactorVec M j0) j * cofactorVec M j = r
      rw [Finset.sum_eq_single j0]
      · simp [div_mul_cancel₀ _ hj0]
      · intro j _ hjj0; simp [Pi.single_eq_of_ne hjj0]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top] at h
    simp only [Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
    change Module.finrank ℝ (LinearMap.ker φ) = n
    omega
  have heq : S_row = S_orth :=
    Submodule.eq_of_le_of_finrank_eq hle (hrank_row.trans hrank_orth.symm)
  have hu_mem : u ∈ S_row := heq.symm ▸ (hu : u ∈ S_orth)
  exact hu_mem

/-- Fubini consequence for `Fin (m + k) → ℝ`: if a set `E ⊆ ℝ^{m + k}` has measure zero, then for
    almost every `x : Fin m → ℝ`, the slice `{y : Fin k → ℝ | Fin.append x y ∈ E}` has measure zero. -/
lemma ae_slice_measure_zero_append :
    ∀ (m k : ℕ) (E : Set (Fin (m + k) → ℝ)), volume E = 0 →
      ∀ᵐ (x : Fin m → ℝ) ∂volume, volume {y : Fin k → ℝ | Fin.append x y ∈ E} = 0 := by
  intro m
  induction m with
  | zero =>
      intro k E hE
      filter_upwards with x
      let e : (Fin k → ℝ) ≃ᵐ (Fin (0 + k) → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr (Nat.zero_add k).symm)
      have hmp : MeasurePreserving e volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finCongr (Nat.zero_add k).symm)
      have heq : {y : Fin k → ℝ | Fin.append x y ∈ E} = e ⁻¹' E := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_preimage]
        suffices h : Fin.append x y = e y by rw [h]
        ext i
        have hi : i = Fin.natAdd 0 ⟨i.1, by omega⟩ := Fin.ext (by simp)
        conv_lhs => rw [hi]
        rw [Fin.append_right]
        have hi2 : i = (finCongr (Nat.zero_add k).symm) ⟨i.1, by omega⟩ := Fin.ext rfl
        conv_rhs => rw [hi2]
        dsimp only [e]
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      rw [heq, hmp.measure_preimage_equiv E, hE]
  | succ m ih =>
      intro k E hE
      -- Cast (m + 1) + k = (m + k) + 1
      let eqv : Fin ((m + k) + 1) ≃ Fin ((m + 1) + k) := finCongr (by omega)
      let eCast : (Fin ((m + k) + 1) → ℝ) ≃ᵐ (Fin ((m + 1) + k) → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqv
      have hmpCast : MeasurePreserving eCast volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ => ℝ) eqv
      let E' : Set (Fin ((m + k) + 1) → ℝ) := eCast ⁻¹' E
      have hE' : volume E' = 0 := by rw [hmpCast.measure_preimage_equiv E, hE]
      let e1 : (Fin ((m + k) + 1) → ℝ) ≃ᵐ ℝ × (Fin (m + k) → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin ((m + k) + 1))
      have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
      have hpre1 : (volume.prod volume) (e1.symm ⁻¹' E') = 0 := by
        rw [hmp1.symm.measure_preimage_equiv E', hE']
      have hae1 : ∀ᵐ p : ℝ × (Fin (m + k) → ℝ) ∂(volume.prod volume), p ∉ e1.symm ⁻¹' E' :=
        measure_eq_zero_iff_ae_notMem.mp hpre1
      have hae_t : ∀ᵐ t : ℝ ∂volume, ∀ᵐ u : Fin (m + k) → ℝ ∂volume, (t, u) ∉ e1.symm ⁻¹' E' :=
        Measure.ae_ae_of_ae_prod hae1
      -- Push forward from ℝ × (Fin m → ℝ) to Fin (m + 1) → ℝ via e0.symm!
      let e0 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (m + 1))
      have hmp0 : MeasurePreserving e0 volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
      let E_m : Set (Fin ((m + 1) + k) → ℝ) := toMeasurable volume E
      have hEm_meas : MeasurableSet E_m := measurableSet_toMeasurable volume E
      have hEm_sub : E ⊆ E_m := subset_toMeasurable volume E
      have hEm_zero : volume E_m = 0 := by rw [measure_toMeasurable]; exact hE
      have hslice_meas : Measurable (fun x : Fin (m + 1) → ℝ =>
          volume {y : Fin k → ℝ | Fin.append x y ∈ E_m}) := by
        have happ_meas : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2) := by
          rw [measurable_pi_iff]
          intro i
          by_cases hi : i.1 < m + 1
          · have hi_eq : i = Fin.castAdd k ⟨i.1, hi⟩ := Fin.ext rfl
            have heq : (fun p : (Fin (m + 1) → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2 i) =
                fun p => p.1 ⟨i.1, hi⟩ := by
              funext p; conv_lhs => rw [hi_eq]; rw [Fin.append_left]
            rw [heq]; exact (measurable_pi_apply _).comp measurable_fst
          · have hi_eq : i = Fin.natAdd (m + 1) ⟨i.1 - (m + 1), by omega⟩ := Fin.ext (by simp; omega)
            have heq : (fun p : (Fin (m + 1) → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2 i) =
                fun p => p.2 ⟨i.1 - (m + 1), by omega⟩ := by
              funext p; conv_lhs => rw [hi_eq]; rw [Fin.append_right]
            rw [heq]; exact (measurable_pi_apply _).comp measurable_snd
        exact measurable_measure_prodMk_left (happ_meas hEm_meas)
      let Bad : Set (Fin (m + 1) → ℝ) := {x | volume {y : Fin k → ℝ | Fin.append x y ∈ E_m} ≠ 0}
      have hBad_meas : MeasurableSet Bad :=
        (measurableSet_singleton (0 : ENNReal)).compl.preimage hslice_meas
      have hBad_zero : volume Bad = 0 := by
        have heq : volume Bad = (volume.prod volume) (e0.symm ⁻¹' Bad) := by
          rw [← hmp0.measure_preimage (hBad_meas.preimage e0.symm.measurable).nullMeasurableSet]
          congr 1; ext x; simp
        rw [heq, Measure.prod_apply (hBad_meas.preimage e0.symm.measurable)]
        have hEm' : volume (eCast ⁻¹' E_m) = 0 := by rw [hmpCast.measure_preimage_equiv E_m, hEm_zero]
        have hpre1m : (volume.prod volume) (e1.symm ⁻¹' (eCast ⁻¹' E_m)) = 0 := by
          rw [hmp1.symm.measure_preimage_equiv _, hEm']
        have hae_tm := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hpre1m)
        have hlintegral0 : ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' (e0.symm ⁻¹' Bad)) ∂volume = 0 := by
          rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left (hBad_meas.preimage e0.symm.measurable))]
          filter_upwards [hae_tm] with t ht
          have ht0 : volume {u : Fin (m + k) → ℝ | (t, u) ∈ e1.symm ⁻¹' (eCast ⁻¹' E_m)} = 0 :=
            measure_eq_zero_iff_ae_notMem.mpr ht
          have hae_x' := ih k {u : Fin (m + k) → ℝ | (t, u) ∈ e1.symm ⁻¹' (eCast ⁻¹' E_m)} ht0
          apply measure_eq_zero_iff_ae_notMem.mpr
          filter_upwards [hae_x'] with x' hx'
          simp only [Set.mem_preimage, Bad, Set.mem_setOf_eq, not_not]
          convert hx' using 2
          ext y
          simp only [Set.mem_setOf_eq, Set.mem_preimage]
          suffices h : Fin.append (e0.symm (t, x')) y = eCast (e1.symm (t, Fin.append x' y)) by rw [h]
          ext i
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = Fin.castAdd k (0 : Fin (m + 1)) := Fin.ext (by simp [hi0])
            rw [hi_eq, Fin.append_left]
            have hfin' : Fin.castAdd k (0 : Fin (m + 1)) = eqv 0 := by ext; simp [eqv]
            dsimp only [eCast]
            rw [hfin', MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
            simp [e1, e0]
          · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
            by_cases him : i.1 < m + 1
            · have hi_eq : i = Fin.castAdd k (Fin.succ ⟨i.1 - 1, by omega⟩) :=
                Fin.ext (by simp; omega)
              conv_lhs => rw [hi_eq, Fin.append_left]
              have hfin : i = eqv (Fin.succ (Fin.castAdd k ⟨i.1 - 1, by omega⟩)) := by
                ext; simp [eqv]; omega
              conv_rhs => rw [hfin]
              dsimp only [eCast]
              rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
              simp only [e1, e0, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                Fin.insertNth_zero, Fin.cons_succ, Fin.append_left]
            · have hi_eq : i = Fin.natAdd (m + 1) ⟨i.1 - (m + 1), by omega⟩ :=
                Fin.ext (by simp; omega)
              conv_lhs => rw [hi_eq, Fin.append_right]
              have hfin : i = eqv (Fin.succ (Fin.natAdd m ⟨i.1 - (m + 1), by omega⟩)) := by
                ext; simp [eqv]; omega
              conv_rhs => rw [hfin]
              dsimp only [eCast]
              rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
              simp only [e1, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                Fin.insertNth_zero, Fin.cons_succ, Fin.append_right, cast_eq]
        exact hlintegral0
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hBad_zero] with x hx
      simp only [Bad, Set.mem_setOf_eq, not_not] at hx
      exact measure_mono_null (fun y hy => hEm_sub hy) hx

/-- Smoothness of `gradMorsePhi0` on `U = {z | 0 < z (Fin.last n)}`. -/
lemma contDiffOn_gradMorsePhi0 (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gradMorsePhi0 (n := n)) {z : Fin (n + 1) → ℝ | 0 < z (Fin.last n)} := by
  rw [contDiffOn_pi]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have heq : (fun z : Fin (n + 1) → ℝ => gradMorsePhi0 z (Fin.last n)) =
        fun z => 2 * z (Fin.last n) - 2 / (z (Fin.last n)) ^ 3 := by
      funext z; simp [gradMorsePhi0]
    rw [heq]
    refine (contDiffOn_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        (Fin.last n)).contDiff.contDiffOn).sub ?_
    refine contDiffOn_const.div
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        (Fin.last n)).contDiff.pow 3).contDiffOn) ?_
    intro z hz
    exact pow_ne_zero 3 (ne_of_gt hz)
  · have heq : (fun z : Fin (n + 1) → ℝ => gradMorsePhi0 z (Fin.castSucc i)) =
        fun z => 2 * z (Fin.castSucc i) := by
      funext z; simp [gradMorsePhi0]
    rw [heq]
    exact contDiffOn_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        (Fin.castSucc i)).contDiff.contDiffOn

set_option maxHeartbeats 800000 in
/-- **Khovanskii's Finiteness Theorem for Non-Degenerate Zeros**:
    Any system of `n` exponential polynomials `P : Fin n → ℝ[X_0..X_{n-1}, Y_0..Y_{q-1}]`
    of total degree `≤ d` with `q ≤ n` exponentials `e^{x_0}, …, e^{x_{q-1}}` has at most
    `khovanskiiBound' n q d` non-degenerate real zeros! -/
theorem khovanskii_nondeg_zeros :
    ∀ (q : ℕ) {n d : ℕ} (hq : q ≤ n)
      (P : Fin n → MvPolynomial (Fin (n + q)) ℝ)
      (hdeg : ∀ i, (P i).totalDegree ≤ d)
      (S : Finset (Fin n → ℝ))
      (hzeros : ∀ a ∈ S, ∀ i, evalExpPoly n q hq (P i) a = 0)
      (hnondeg : ∀ a ∈ S, (expSysJac n n q hq P a).det ≠ 0),
      S.card ≤ khovanskiiBound' n q d := by
  intro q
  induction q with
  | zero =>
      intro n d hq P hdeg S hzeros hnondeg
      -- Base case q = 0: directly `real_bezout_nondeg`!
      let e : Fin (n + 0) ≃ Fin n := finCongr (Nat.add_zero n)
      let P0 : Fin n → MvPolynomial (Fin n) ℝ := fun i => rename e (P i)
      have hdeg0 : ∀ i, (P0 i).totalDegree ≤ d := fun i =>
        (totalDegree_rename_le e (P i)).trans (hdeg i)
      have heval0 : ∀ (Q : MvPolynomial (Fin (n + 0)) ℝ) (x : Fin n → ℝ),
          evalExpPoly n 0 hq Q x = aeval x (rename e Q) := by
        intro Q x
        unfold evalExpPoly
        rw [aeval_rename]
        have hfun : expLift n 0 hq x = x ∘ e := by
          funext k
          simp only [Function.comp_apply, expLift, e, finCongr]
          have hk : k = Fin.castAdd 0 ⟨k.1, k.2⟩ := Fin.ext rfl
          conv_lhs => rw [hk]
          rw [Fin.append_left]
          rfl
        rw [hfun]
      have hpderiv0 : ∀ (Q : MvPolynomial (Fin (n + 0)) ℝ) (j : Fin n),
          rename e (expPDeriv n 0 j Q) = pderiv j (rename e Q) := by
        intro Q j
        have hnot : ¬ j.1 < 0 := by omega
        simp only [expPDeriv, hnot, ↓reduceDIte]
        have h1 := pderiv_rename (f := e) e.injective (Fin.castAdd 0 j) Q
        have hej : e (Fin.castAdd 0 j) = j := Fin.ext rfl
        rw [hej] at h1
        exact h1.symm
      have hzeros0 : ∀ a ∈ S, ∀ i, aeval a (P0 i) = 0 := fun a ha i => by
        rw [← heval0 (P i) a]; exact hzeros a ha i
      have hnondeg0 : ∀ a ∈ S,
          (Matrix.of fun i j : Fin n => aeval a (pderiv j (P0 i))).det ≠ 0 := by
        intro a ha
        have hmat : (Matrix.of fun i j : Fin n => aeval a (pderiv j (P0 i))) =
            expSysJac n n 0 hq P a := by
          ext i j
          simp only [Matrix.of_apply, expSysJac, P0, ← hpderiv0 (P i) j, ← heval0]
        rw [hmat]
        exact hnondeg a ha
      simpa [khovanskiiBound'] using real_bezout_nondeg P0 hdeg0 S hzeros0 hnondeg0
  | succ q ih =>
      intro n d hq P hdeg S hzeros hnondeg
      classical
      have hqn : q < n := Nat.lt_of_succ_le hq
      have hq_le : q ≤ n + 1 := by omega
      -- Step 1: Reindex variables of P from Fin (n + (q + 1)) to Fin ((n + 1) + q):
      --   x_0..x_{n-1} ↦ X_0..X_{n-1},  e^{x_0}..e^{x_{q-1}} ↦ Y_0..Y_{q-1},  e^{x_q} ↦ X_n (= y)!
      let reidx : Fin (n + (q + 1)) ≃ Fin ((n + 1) + q) :=
        { toFun := fun k =>
            if hk : k.1 < n then Fin.castAdd q (Fin.castSucc ⟨k.1, hk⟩)
            else if hkq : k.1 < n + q then Fin.natAdd (n + 1) ⟨k.1 - n, by omega⟩
            else Fin.castAdd q (Fin.last n)
          invFun := fun k =>
            if hk : k.1 < n then Fin.castAdd (q + 1) ⟨k.1, hk⟩
            else if hkeq : k.1 = n then Fin.natAdd n (Fin.last q)
            else Fin.natAdd n (Fin.castSucc ⟨k.1 - (n + 1), by omega⟩)
          left_inv := fun k => by
            ext; dsimp only
            by_cases h1 : k.1 < n
            · simp [h1]
            · by_cases h2 : k.1 < n + q
              · have hn1 : ¬ (n + 1 + (k.1 - n) < n) := by omega
                have hn2 : n + 1 + (k.1 - n) ≠ n := by omega
                simp [h1, h2, hn1, hn2]; omega
              · have hn1 : ¬ (n < n) := lt_irrefl n
                simp [h1, h2, hn1]; omega
          right_inv := fun k => by
            ext; dsimp only
            by_cases h1 : k.1 < n
            · simp [h1]
            · by_cases h2 : k.1 = n
              · have hn1 : ¬ (n + q < n) := by omega
                have hn2 : ¬ (n + q < n + q) := lt_irrefl _
                simp [h1, h2, hn1, hn2]
              · have hn1 : ¬ (n + (k.1 - (n + 1)) < n) := by omega
                have hn2 : n + (k.1 - (n + 1)) < n + q := by omega
                simp [h1, h2, hn1, hn2]; omega }
      let P' : Fin n → MvPolynomial (Fin ((n + 1) + q)) ℝ := fun i => rename reidx (P i)
      have hdeg' : ∀ i, (P' i).totalDegree ≤ d := fun i =>
        (totalDegree_rename_le reidx (P i)).trans (hdeg i)
      -- Define G : ℝ^{n+1} → ℝ^n (uses ONLY q exponentials!) and U = {z | 0 < z (Fin.last n)}
      let U : Set (Fin (n + 1) → ℝ) := {z | 0 < z (Fin.last n)}
      have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_apply (Fin.last n))
      let G : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := evalExpSys n (n + 1) q hq_le P'
      let J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ := expSysJac n (n + 1) q hq_le P'
      have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_evalExpSys n (n + 1) q hq_le P'
      have hJ_deriv : ∀ z, HasFDerivAt G (Matrix.toLin' (J z)).toContinuousLinearMap z :=
        hasFDerivAt_evalExpSys n (n + 1) q hq_le P'
      have hJ_cont : Continuous J :=
        continuous_pi fun i => continuous_pi fun j =>
          (contDiff_evalExpPoly (n + 1) q hq_le (expPDeriv (n + 1) q j (P' i))).continuous
      -- Define h̃(z) = log (z (Fin.last n)) - z ⟨q, _⟩ on U
      let qIdx : Fin (n + 1) := ⟨q, by omega⟩
      let htilde : (Fin (n + 1) → ℝ) → ℝ := fun z => Real.log (z (Fin.last n)) - z qIdx
      let ghtilde : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z j =>
        if j = Fin.last n then (z (Fin.last n))⁻¹
        else if j = qIdx then -1
        else 0
      have hhtilde_deriv : ∀ z ∈ U, HasFDerivAt htilde
          (∑ j : Fin (n + 1), ghtilde z j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) z := by
        intro z hz
        have hproj_last := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
          (Fin.last n)).hasFDerivAt (x := z)
        have hproj_q := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
          qIdx).hasFDerivAt (x := z)
        have hlog : HasFDerivAt (fun w : Fin (n + 1) → ℝ => Real.log (w (Fin.last n)))
            ((z (Fin.last n))⁻¹ •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n)) z := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_log (ne_of_gt hz)).comp_hasFDerivAt z hproj_last
        refine (hlog.fun_sub hproj_q).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.sub_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        have hq_ne_last : qIdx ≠ Fin.last n := by
          intro h; have := congr_arg Fin.val h; simp [qIdx] at this; omega
        rw [Fin.sum_univ_castSucc]
        simp only [ghtilde, ↓reduceIte]
        have hsum_q : ∑ i : Fin n,
            (if Fin.castSucc i = Fin.last n then (z (Fin.last n))⁻¹
             else if Fin.castSucc i = qIdx then -1 else 0) * v (Fin.castSucc i) = -v qIdx := by
          rw [Finset.sum_eq_single (⟨q, hqn⟩ : Fin n)]
          · have h1 : Fin.castSucc (⟨q, hqn⟩ : Fin n) ≠ Fin.last n := Fin.castSucc_ne_last _
            have h2 : Fin.castSucc (⟨q, hqn⟩ : Fin n) = qIdx := Fin.ext rfl
            rw [if_neg h1, if_pos h2, h2]; ring
          · intro i _ hi
            have h1 : Fin.castSucc i ≠ Fin.last n := Fin.castSucc_ne_last i
            have h2 : Fin.castSucc i ≠ qIdx := fun h => hi (Fin.ext (by
              have := congr_arg Fin.val h; simpa [qIdx] using this))
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_q]; ring
      -- Relation between `Q(z) = evalExpPoly (khovanskiiQPoly)` and `∑ j, ghtilde z j * cofactorVec (J z) j`!
      let Qpoly := khovanskiiQPoly n q hqn P'
      let Qfun : (Fin (n + 1) → ℝ) → ℝ := evalExpPoly (n + 1) q hq_le Qpoly
      have hQ_eq_dot : ∀ z ∈ U,
          Qfun z = z (Fin.last n) *
            ∑ j : Fin (n + 1), ghtilde z j * cofactorVec (J z) j := by
        intro z hz
        rw [show Qfun z = cofactorVec (J z) (Fin.last n) - z (Fin.last n) * cofactorVec (J z) qIdx
          from evalExpPoly_khovanskiiQPoly n q hqn P' z]
        rw [Fin.sum_univ_castSucc]
        have hsum_q : ∑ i : Fin n,
            ghtilde z (Fin.castSucc i) * cofactorVec (J z) (Fin.castSucc i) =
            -cofactorVec (J z) qIdx := by
          rw [Finset.sum_eq_single (⟨q, hqn⟩ : Fin n)]
          · have h1 : Fin.castSucc (⟨q, hqn⟩ : Fin n) ≠ Fin.last n := Fin.castSucc_ne_last _
            have h2 : Fin.castSucc (⟨q, hqn⟩ : Fin n) = qIdx := Fin.ext rfl
            dsimp only [ghtilde]
            rw [if_neg h1, if_pos h2, h2]; ring
          · intro i _ hi
            have h1 : Fin.castSucc i ≠ Fin.last n := Fin.castSucc_ne_last i
            have h2 : Fin.castSucc i ≠ qIdx := fun h => hi (Fin.ext (by
              have := congr_arg Fin.val h; simpa [qIdx] using this))
            dsimp only [ghtilde]
            rw [if_neg h1, if_neg h2, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_q]
        simp only [ghtilde, ↓reduceIte]
        have hyne : z (Fin.last n) ≠ 0 := ne_of_gt hz
        field_simp [hyne]
        ring
      -- Step 2: Lift each a ∈ S to â = Fin.snoc a (Real.exp (a ⟨q, hqn⟩)) ∈ U!
      let liftPt : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun a => Fin.snoc a (Real.exp (a ⟨q, hqn⟩))
      have hlift_U : ∀ a, liftPt a ∈ U := fun a => by
        simp [U, liftPt, Real.exp_pos]
      have hlift_htilde : ∀ a, htilde (liftPt a) = 0 := fun a => by
        have hq_cast : qIdx = Fin.castSucc ⟨q, hqn⟩ := Fin.ext rfl
        unfold htilde
        rw [hq_cast]
        simp only [liftPt, Fin.snoc_last, Fin.snoc_castSucc, Real.log_exp, sub_self]
      have hlift_eval : ∀ (R : MvPolynomial (Fin (n + (q + 1))) ℝ) (a : Fin n → ℝ),
          evalExpPoly (n + 1) q hq_le (rename reidx R) (liftPt a) =
            evalExpPoly n (q + 1) hq R a := by
        intro R a
        unfold evalExpPoly
        rw [aeval_rename]
        have hfun : expLift (n + 1) q hq_le (liftPt a) ∘ reidx = expLift n (q + 1) hq a := by
          funext k
          simp only [Function.comp_apply, expLift, reidx, Equiv.coe_fn_mk]
          by_cases hk : k.1 < n
          · simp only [hk, ↓reduceDIte]
            rw [Fin.append_left]
            have hk_eq : k = Fin.castAdd (q + 1) ⟨k.1, hk⟩ := Fin.ext rfl
            conv_rhs => rw [hk_eq]
            rw [Fin.append_left]
            dsimp only [liftPt]
            rw [Fin.snoc_castSucc]
          · by_cases hkq : k.1 < n + q
            · simp only [hk, ↓reduceDIte, hkq]
              rw [Fin.append_right]
              have hk_eq : k = Fin.natAdd n ⟨k.1 - n, by omega⟩ := Fin.ext (by simp; omega)
              conv_rhs => rw [hk_eq]
              rw [Fin.append_right]
              have hlt : (⟨k.1 - n, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨k.1 - n, by omega⟩ :=
                Fin.ext rfl
              dsimp only [liftPt]
              rw [hlt, Fin.snoc_castSucc]
            · simp only [hk, ↓reduceDIte, hkq]
              rw [Fin.append_left]
              have hk_eq : k = Fin.natAdd n ⟨q, Nat.lt_succ_self q⟩ := Fin.ext (by simp; omega)
              conv_rhs => rw [hk_eq]
              rw [Fin.append_right]
              simp [liftPt]
        rw [hfun]
      have hlift_G : ∀ a ∈ S, G (liftPt a) = 0 := fun a ha => by
        ext i
        simpa [G, evalExpSys, P', hlift_eval] using hzeros a ha i
      -- Jacobian of (G, htilde) at liftPt a has determinant = (e^{a_q})⁻¹ * det(expSysJac P a) ≠ 0!
      have hlift_det : ∀ a ∈ S,
          (stackRow (J (liftPt a)) (ghtilde (liftPt a))).det ≠ 0 := by
        intro a ha
        -- Differentiate x ↦ G (liftPt x) = evalExpSys n n (q+1) hq P x at x = a!
        have hcomp_eq : (fun x : Fin n → ℝ => G (liftPt x)) = evalExpSys n n (q + 1) hq P := by
          funext x; ext i; exact hlift_eval (P i) x
        have hlift_deriv : HasFDerivAt liftPt
            (ContinuousLinearMap.pi fun j : Fin (n + 1) =>
              Fin.lastCases
                (Real.exp (a ⟨q, hqn⟩) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨q, hqn⟩)
                (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) j) a := by
          rw [hasFDerivAt_pi]
          intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · have heq : (fun x : Fin n → ℝ => liftPt x (Fin.last n)) =
                fun x => Real.exp (x ⟨q, hqn⟩) := by funext x; simp [liftPt]
            rw [heq]
            have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
              ⟨q, hqn⟩).hasFDerivAt (x := a)
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (a ⟨q, hqn⟩)).comp_hasFDerivAt a hp
          · have heq : (fun x : Fin n → ℝ => liftPt x (Fin.castSucc i)) = fun x => x i := by
              funext x; simp [liftPt]
            rw [heq, Fin.lastCases_castSucc]
            exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
        have h1 : HasFDerivAt (𝕜 := ℝ) (evalExpSys n n (q + 1) hq P)
            ((Matrix.toLin' (J (liftPt a))).toContinuousLinearMap.comp
              (ContinuousLinearMap.pi fun j : Fin (n + 1) =>
                Fin.lastCases
                  (Real.exp (a ⟨q, hqn⟩) •
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨q, hqn⟩)
                  (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) j)) a := by
          rw [← hcomp_eq]
          exact (hJ_deriv (liftPt a)).comp a hlift_deriv
        have h2 := hasFDerivAt_evalExpSys n n (q + 1) hq P a
        have heq_lin := h1.unique h2
        -- Therefore J(liftPt a) * D(liftPt)(a) = expSysJac P a!
        -- Compare with stackRow (J (liftPt a)) (ghtilde (liftPt a)):
        -- By det_stackRow_eq_dotProduct, if det = 0, then there is a nonzero v ∈ ker (stackRow ...)!
        intro hdet0
        have hker_ne : ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧
            (stackRow (J (liftPt a)) (ghtilde (liftPt a))).mulVec v = 0 := by
          by_contra hall; push Not at hall
          have hinj : Function.Injective (Matrix.toLin' (stackRow (J (liftPt a)) (ghtilde (liftPt a)))) := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro v hv
            by_contra hv0
            exact hall v hv0 hv
          have hbij : Function.Bijective (Matrix.toLin' (stackRow (J (liftPt a)) (ghtilde (liftPt a)))) :=
            ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
          let eM := LinearEquiv.ofBijective _ hbij
          have hmul : LinearMap.det (Matrix.toLin' (stackRow (J (liftPt a)) (ghtilde (liftPt a)))) *
              LinearMap.det (eM.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) = 1 := by
            rw [← LinearMap.det_comp]
            have hc : (Matrix.toLin' (stackRow (J (liftPt a)) (ghtilde (liftPt a)))).comp
                (eM.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) = LinearMap.id := by
              apply LinearMap.ext; intro v; exact eM.apply_symm_apply v
            rw [hc, LinearMap.det_id]
          have hne' : LinearMap.det (Matrix.toLin' (stackRow (J (liftPt a)) (ghtilde (liftPt a)))) ≠ 0 :=
            left_ne_zero_of_mul_eq_one hmul
          rw [LinearMap.det_toLin'] at hne'
          exact hne' hdet0
        obtain ⟨v, hv_ne, hv_ker⟩ := hker_ne
        -- From the last row of stackRow: (e^{a_q})⁻¹ * v (last n) - v qIdx = 0, so v (last n) = e^{a_q} * v qIdx!
        have hv_last : v (Fin.last n) = Real.exp (a ⟨q, hqn⟩) * v qIdx := by
          have hlast := congr_fun hv_ker (Fin.last n)
          simp only [Matrix.mulVec, dotProduct, stackRow, Matrix.of_apply, Fin.lastCases_last,
            Pi.zero_apply] at hlast
          rw [Fin.sum_univ_castSucc] at hlast
          have hsum_q : ∑ i : Fin n, ghtilde (liftPt a) (Fin.castSucc i) * v (Fin.castSucc i) =
              -v qIdx := by
            rw [Finset.sum_eq_single (⟨q, hqn⟩ : Fin n)]
            · have h1 : Fin.castSucc (⟨q, hqn⟩ : Fin n) ≠ Fin.last n := Fin.castSucc_ne_last _
              have h2 : Fin.castSucc (⟨q, hqn⟩ : Fin n) = qIdx := Fin.ext rfl
              dsimp only [ghtilde]
              rw [if_neg h1, if_pos h2, h2]; ring
            · intro i _ hi
              have h1 : Fin.castSucc i ≠ Fin.last n := Fin.castSucc_ne_last i
              have h2 : Fin.castSucc i ≠ qIdx := fun h => hi (Fin.ext (by
                have := congr_arg Fin.val h; simpa [qIdx] using this))
              simp [ghtilde, h1, h2]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_q] at hlast
          simp only [ghtilde, ↓reduceIte, liftPt, Fin.snoc_last] at hlast
          have hexp_ne : Real.exp (a ⟨q, hqn⟩) ≠ 0 := ne_of_gt (Real.exp_pos _)
          field_simp [hexp_ne] at hlast
          linarith
        -- Let w : Fin n → ℝ := fun i => v (Fin.castSucc i). Then w ≠ 0 and (expSysJac P a).mulVec w = 0!
        let w : Fin n → ℝ := fun i => v (Fin.castSucc i)
        have hw_ne : w ≠ 0 := by
          intro hw0
          apply hv_ne; ext j
          refine Fin.lastCases ?_ (fun i => congr_fun hw0 i) j
          rw [hv_last]
          have hq0 : v qIdx = 0 := congr_fun hw0 ⟨q, hqn⟩
          simp [hq0]
        have hw_ker : (expSysJac n n (q + 1) hq P a).mulVec w = 0 := by
          have hveq : (ContinuousLinearMap.pi fun j : Fin (n + 1) =>
              Fin.lastCases
                (Real.exp (a ⟨q, hqn⟩) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨q, hqn⟩)
                (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) j) w = v := by
            ext j
            refine Fin.lastCases ?_ (fun i => by simp [w]) j
            simp [w, hv_last, qIdx]
          have happ := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L w) heq_lin
          simp only [ContinuousLinearMap.comp_apply, hveq,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at happ
          rw [← happ]
          ext i
          have hi := congr_fun hv_ker (Fin.castSucc i)
          simpa [Matrix.mulVec, dotProduct, stackRow] using hi
        -- Contradiction with (expSysJac P a).det ≠ 0!
        have hdet_zero : (expSysJac n n (q + 1) hq P a).det = 0 := by
          by_contra hne'
          have hunit : IsUnit (expSysJac n n (q + 1) hq P a).det := isUnit_iff_ne_zero.mpr hne'
          have h0 : w = 0 := by
            calc w = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec w := (Matrix.one_mulVec w).symm
              _ = ((expSysJac n n (q + 1) hq P a)⁻¹ * expSysJac n n (q + 1) hq P a).mulVec w := by
                  rw [Matrix.nonsing_inv_mul _ hunit]
              _ = (expSysJac n n (q + 1) hq P a)⁻¹.mulVec ((expSysJac n n (q + 1) hq P a).mulVec w) :=
                  (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hw_ker, Matrix.mulVec_zero]
          exact hw_ne h0
        exact hnondeg a ha hdet_zero
      -- Step 3: Perturbation persistence for (G - δ, htilde) near each liftPt a (a ∈ S)!
      -- Pick pairwise disjoint open balls B(liftPt a, r_sep) ⊆ U around {liftPt a | a ∈ S}
      have hsep : ∃ r_sep : ℝ, 0 < r_sep ∧
          (∀ a ∈ S, Metric.ball (liftPt a) r_sep ⊆ U) ∧
          (∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * r_sep ≤ dist (liftPt a) (liftPt b)) := by
        by_cases hS : S.Nonempty
        · have hdist_U : ∃ r1 : ℝ, 0 < r1 ∧ ∀ a ∈ S, Metric.ball (liftPt a) r1 ⊆ U := by
            obtain ⟨a0, ha0, ha0_min⟩ := Finset.exists_min_image S
              (fun a => Real.exp (a ⟨q, hqn⟩)) hS
            refine ⟨Real.exp (a0 ⟨q, hqn⟩) / 2, half_pos (Real.exp_pos _), fun a ha z hz => ?_⟩
            have h1 : |z (Fin.last n) - Real.exp (a ⟨q, hqn⟩)| < Real.exp (a0 ⟨q, hqn⟩) / 2 := by
              have hle := norm_le_pi_norm (z - liftPt a) (Fin.last n)
              rw [Metric.mem_ball, dist_eq_norm] at hz
              have h2 : ‖(z - liftPt a) (Fin.last n)‖ < Real.exp (a0 ⟨q, hqn⟩) / 2 :=
                lt_of_le_of_lt hle hz
              simpa [Real.norm_eq_abs, liftPt] using h2
            have hle_a : Real.exp (a0 ⟨q, hqn⟩) ≤ Real.exp (a ⟨q, hqn⟩) := ha0_min a ha
            have h3 := (abs_lt.mp h1).1
            change 0 < z (Fin.last n)
            linarith [Real.exp_pos (a0 ⟨q, hqn⟩)]
          obtain ⟨r1, hr1_pos, hr1_sub⟩ := hdist_U
          by_cases hle1 : S.card ≤ 1
          · refine ⟨r1, hr1_pos, hr1_sub, fun a ha b hb hab => ?_⟩
            exfalso; exact hab (Finset.card_le_one.mp hle1 a ha b hb)
          · let pairs := (S ×ˢ S).filter fun p => p.1 ≠ p.2
            have hp_ne : pairs.Nonempty := by
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
              exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
            obtain ⟨p0, hp0, hp0_min⟩ := Finset.exists_min_image pairs
              (fun p => dist (liftPt p.1) (liftPt p.2)) hp_ne
            have hlift_inj : Function.Injective liftPt := fun a b h => by
              ext i
              have := congr_fun h (Fin.castSucc i)
              simpa [liftPt] using this
            have hdist_pos : 0 < dist (liftPt p0.1) (liftPt p0.2) :=
              dist_pos.mpr fun h => (Finset.mem_filter.mp hp0).2 (hlift_inj h)
            refine ⟨min r1 (dist (liftPt p0.1) (liftPt p0.2) / 2),
              lt_min hr1_pos (half_pos hdist_pos),
              fun a ha => (Metric.ball_subset_ball (min_le_left _ _)).trans (hr1_sub a ha),
              fun a ha b hb hab => ?_⟩
            have hmem : (a, b) ∈ pairs :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
            have hmin1 : min r1 (dist (liftPt p0.1) (liftPt p0.2) / 2) ≤
                dist (liftPt p0.1) (liftPt p0.2) / 2 := min_le_right _ _
            linarith [hp0_min (a, b) hmem]
        · rw [Finset.not_nonempty_iff_eq_empty] at hS
          exact ⟨1, zero_lt_one, by simp [hS], by simp [hS]⟩
      obtain ⟨r_sep, hr_sep_pos, hr_sep_U, hr_sep_disj⟩ := hsep
      -- For each a ∈ S, apply IFT to Φ(z) = (G z, htilde z) at liftPt a to get ρ(a) > 0 such that
      -- ∀ δ ∈ ball 0 ρ(a), ∃ z ∈ ball (liftPt a) r_sep with G z = δ, htilde z = 0, and Qfun z ≠ 0!
      have hpert_all : ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ ∈ Metric.ball (0 : Fin n → ℝ) ρ,
          ∀ a ∈ S, ∃ z ∈ Metric.ball (liftPt a) r_sep, G z = δ ∧ htilde z = 0 ∧ Qfun z ≠ 0 := by
        have hpert_one : ∀ a ∈ S, ∃ ρa : ℝ, 0 < ρa ∧ ∀ δ ∈ Metric.ball (0 : Fin n → ℝ) ρa,
            ∃ z ∈ Metric.ball (liftPt a) r_sep, G z = δ ∧ htilde z = 0 ∧ Qfun z ≠ 0 := by
          intro a ha
          let Φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
            fun z i => Fin.lastCases (htilde z) (fun i' => G z i') i
          let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
            stackRow (J (liftPt a)) (ghtilde (liftPt a))
          have hM_det : M.det ≠ 0 := hlift_det a ha
          have hΦ_at : ContDiffAt ℝ 1 Φ (liftPt a) := by
            rw [contDiffAt_pi]
            intro i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · have heq : (fun z => Φ z (Fin.last n)) = htilde := by funext z; simp [Φ]
              rw [heq]
              have hlog : ContDiffAt ℝ 1 (fun z : Fin (n + 1) → ℝ => Real.log (z (Fin.last n)))
                  (liftPt a) := by
                have hp : ContDiffAt ℝ 1 (fun z : Fin (n + 1) → ℝ => z (Fin.last n)) (liftPt a) :=
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
                    (Fin.last n)).contDiff.contDiffAt
                exact (Real.contDiffAt_log.mpr (ne_of_gt (hlift_U a))).comp (liftPt a) hp
              exact hlog.sub ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
                qIdx).contDiff.contDiffAt)
            · have heq : (fun z => Φ z (Fin.castSucc i')) = fun z => G z i' := by
                funext z; simp [Φ]
              rw [heq]
              exact ((contDiff_pi.mp hG_cd i').contDiffAt).of_le (by simp)
          have hΦ_deriv : HasFDerivAt Φ (Matrix.toLin' M).toContinuousLinearMap (liftPt a) := by
            have hpi : HasFDerivAt Φ (ContinuousLinearMap.pi fun i : Fin (n + 1) =>
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i).comp
                  (Matrix.toLin' M).toContinuousLinearMap) (liftPt a) := by
              rw [hasFDerivAt_pi]
              intro i
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · have heq : (fun z => Φ z (Fin.last n)) = htilde := by funext z; simp [Φ]
                rw [heq]
                refine (hhtilde_deriv (liftPt a) (hlift_U a)).congr_fderiv ?_
                apply ContinuousLinearMap.ext; intro v
                simp [M, stackRow, Matrix.mulVec, dotProduct]
              · have heq : (fun z => Φ z (Fin.castSucc i')) = fun z => G z i' := by
                  funext z; simp [Φ]
                rw [heq]
                have hGi := hasFDerivAt_evalExpPoly (n + 1) q hq_le (P' i') (liftPt a)
                refine hGi.congr_fderiv ?_
                apply ContinuousLinearMap.ext; intro v
                simp [M, stackRow, J, expSysJac, Matrix.mulVec, dotProduct]
            refine hpi.congr_fderiv ?_
            apply ContinuousLinearMap.ext; intro v; ext i; simp
          have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
          let eM : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
            LinearEquiv.toContinuousLinearEquiv
              { toLinearMap := Matrix.toLin' M
                invFun := Matrix.toLin' M⁻¹
                left_inv := fun v => by
                  simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit]
                right_inv := fun v => by
                  simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit] }
          have hΦ_deriv' : HasFDerivAt Φ (eM : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (liftPt a) :=
            hΦ_deriv
          have hΦ_strict := hΦ_at.hasStrictFDerivAt hΦ_deriv' one_ne_zero
          let Ψ := hΦ_at.localInverse hΦ_deriv' one_ne_zero
          have hΦ0 : Φ (liftPt a) = 0 := by
            ext i; refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp [Φ, hlift_htilde]
            · simp [Φ, hlift_G a ha]
          have hri : ∀ᶠ y in nhds (0 : Fin (n + 1) → ℝ), Φ (Ψ y) = y := by
            rw [← hΦ0]; exact hΦ_strict.eventually_right_inverse
          have hΨ_cont : ContinuousAt Ψ (0 : Fin (n + 1) → ℝ) := by
            rw [← hΦ0]; exact (hΦ_at.to_localInverse hΦ_deriv' one_ne_zero).continuousAt
          have hΨ0 : Ψ (0 : Fin (n + 1) → ℝ) = liftPt a := by
            rw [← hΦ0]; exact hΦ_at.localInverse_apply_image hΦ_deriv' one_ne_zero
          have hQa_ne : Qfun (liftPt a) ≠ 0 := by
            rw [hQ_eq_dot (liftPt a) (hlift_U a)]
            have hdet_eq : ∑ j : Fin (n + 1),
                ghtilde (liftPt a) j * cofactorVec (J (liftPt a)) j = M.det :=
              (det_stackRow_eq_dotProduct _ _).symm
            rw [hdet_eq]
            exact mul_ne_zero (ne_of_gt (hlift_U a)) hM_det
          have hQ_cont : Continuous Qfun :=
            (contDiff_evalExpPoly (n + 1) q hq_le Qpoly).continuous
          have hball_nhds : ∀ᶠ y in nhds (0 : Fin (n + 1) → ℝ),
              Ψ y ∈ Metric.ball (liftPt a) r_sep ∧ Qfun (Ψ y) ≠ 0 := by
            have h1 : Metric.ball (liftPt a) r_sep ∈ nhds (Ψ 0) := by
              rw [hΨ0]; exact Metric.ball_mem_nhds _ hr_sep_pos
            have h2 : {z | Qfun z ≠ 0} ∈ nhds (Ψ 0) := by
              rw [hΨ0]
              have hopen_ne : IsOpen {z | Qfun z ≠ 0} :=
                (isClosed_eq hQ_cont continuous_const).isOpen_compl
              exact hopen_ne.mem_nhds hQa_ne
            exact (hΨ_cont.eventually h1).and (hΨ_cont.eventually h2)
          have hmap_cont : ContinuousAt (fun δ : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) δ (0 : ℝ)) 0 := by
            rw [continuousAt_pi]
            intro i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · have heq : (fun δ : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) δ (0 : ℝ) (Fin.last n)) = fun _ => 0 := by
                funext δ; simp
              rw [heq]; exact continuousAt_const
            · have heq : (fun δ : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) δ (0 : ℝ) (Fin.castSucc i')) = fun δ => δ i' := by
                funext δ; simp
              rw [heq]; exact (continuous_apply i').continuousAt
          have hmap0 : Fin.snoc (α := fun _ => ℝ) (0 : Fin n → ℝ) (0 : ℝ) = 0 := by
            ext i; refine Fin.lastCases (by simp) (fun i' => by simp) i
          have hev := hmap_cont.eventually (by dsimp only; rw [hmap0]; exact hri.and hball_nhds)
          rw [Metric.eventually_nhds_iff] at hev
          obtain ⟨ρa, hρa_pos, hρa_spec⟩ := hev
          refine ⟨ρa, hρa_pos, fun δ hδ => ?_⟩
          obtain ⟨hΦeq, hball_mem, hQne⟩ := hρa_spec (Metric.mem_ball.mp hδ)
          refine ⟨Ψ (Fin.snoc δ 0), hball_mem, ?_, ?_, hQne⟩
          · ext i'
            have hi' := congr_fun hΦeq (Fin.castSucc i')
            simpa [Φ] using hi'
          · have hlast := congr_fun hΦeq (Fin.last n)
            simpa [Φ] using hlast
        by_cases hS : S.Nonempty
        · choose ρf hρf_pos hρf_spec using fun a : S => hpert_one a.1 a.2
          obtain ⟨a0, _, ha0_min⟩ := Finset.exists_min_image (Finset.univ : Finset S) ρf
            (Finset.univ_nonempty_iff.mpr ⟨⟨hS.choose, hS.choose_spec⟩⟩)
          refine ⟨ρf a0, hρf_pos a0, fun δ hδ a ha => ?_⟩
          exact hρf_spec ⟨a, ha⟩ δ (Metric.ball_subset_ball (ha0_min ⟨a, ha⟩ (Finset.mem_univ _)) hδ)
        · rw [Finset.not_nonempty_iff_eq_empty] at hS
          exact ⟨1, zero_lt_one, by simp [hS]⟩
      obtain ⟨ρ, hρ_pos, hρ_spec⟩ := hpert_all
      -- Step 4: Apply Sard's Theorem + Fubini to pick:
      --   (1) δ ∈ Metric.ball 0 ρ that is a regular value of G on U,
      --   (2) a ∈ ℝ^{n+1} such that (δ, a) is a regular value of Ψ̃(z, λ) = (G z, ∇φ₀ z - (J z)ᵀ λ) on U_ext,
      --   (3) η ∈ (0, min_{p ∈ S_δ} |Q p|) such that (δ, η) and (δ, -η) are regular values of (G, Q) on U!
      -- Map 1: G on U (already have hG_cd)
      have hcritG : volume (critValOn G U) = 0 :=
        sard_measure_zero_on (n + 1) n U hU_open G hG_cd.contDiffOn
      -- Map 2: GQ(z) = Fin.append (G z) (fun _ : Fin 1 => Qfun z) on U
      let GQ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
        fun z => Fin.append (G z) (fun _ : Fin 1 => Qfun z)
      have hGQ_cd : ContDiff ℝ (⊤ : ℕ∞) GQ := by
        rw [contDiff_pi]
        intro k
        by_cases hk : k.1 < n
        · have heq : (fun z => GQ z k) = fun z => G z ⟨k.1, hk⟩ := by
            funext z
            have hk_eq : k = Fin.castAdd 1 ⟨k.1, hk⟩ := Fin.ext rfl
            dsimp [GQ]; conv_lhs => rw [hk_eq]; rw [Fin.append_left]
          rw [heq]; exact contDiff_pi.mp hG_cd ⟨k.1, hk⟩
        · have heq : (fun z => GQ z k) = Qfun := by
            funext z
            have hk_eq : k = Fin.natAdd n ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by simp; omega)
            dsimp [GQ]; conv_lhs => rw [hk_eq]; rw [Fin.append_right]
          rw [heq]; exact contDiff_evalExpPoly (n + 1) q hq_le Qpoly
      have hcritGQ : volume (critValOn GQ U) = 0 :=
        sard_measure_zero_on (n + 1) (n + 1) U hU_open GQ hGQ_cd.contDiffOn
      have hsliceGQ : ∀ᵐ (δ : Fin n → ℝ) ∂volume,
          volume {η : Fin 1 → ℝ | Fin.append δ η ∈ critValOn GQ U} = 0 :=
        ae_slice_measure_zero_append n 1 (critValOn GQ U) hcritGQ
      -- Map 3: Ψ̃(w) = Fin.append (G z) (gradMorsePhi0 z - (J z)ᵀ.mulVec λ) on U_ext ⊆ ℝ^{(n+1) + n}
      let U_ext : Set (Fin ((n + 1) + n) → ℝ) :=
        {w | 0 < w (Fin.castAdd n (Fin.last n))}
      have hU_ext_open : IsOpen U_ext :=
        isOpen_lt continuous_const (continuous_apply (Fin.castAdd n (Fin.last n)))
      let projZ : (Fin ((n + 1) + n) → ℝ) → (Fin (n + 1) → ℝ) := fun w j => w (Fin.castAdd n j)
      let projL : (Fin ((n + 1) + n) → ℝ) → (Fin n → ℝ) := fun w i => w (Fin.natAdd (n + 1) i)
      let Ψtilde : (Fin ((n + 1) + n) → ℝ) → (Fin (n + (n + 1)) → ℝ) := fun w =>
        Fin.append (G (projZ w)) (gradMorsePhi0 (projZ w) - (Matrix.transpose (J (projZ w))).mulVec (projL w))
      have hΨtilde_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψtilde U_ext := by
        have hprojZ_cd : ContDiff ℝ (⊤ : ℕ∞) projZ :=
          contDiff_pi.mpr fun j =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((n + 1) + n) => ℝ)
              (Fin.castAdd n j)).contDiff
        have hprojL_cd : ContDiff ℝ (⊤ : ℕ∞) projL :=
          contDiff_pi.mpr fun i =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((n + 1) + n) => ℝ)
              (Fin.natAdd (n + 1) i)).contDiff
        rw [contDiffOn_pi]
        intro k
        by_cases hk : k.1 < n
        · have heq : (fun w => Ψtilde w k) = fun w => G (projZ w) ⟨k.1, hk⟩ := by
            funext w
            have hk_eq : k = Fin.castAdd (n + 1) ⟨k.1, hk⟩ := Fin.ext rfl
            dsimp [Ψtilde]; conv_lhs => rw [hk_eq]; rw [Fin.append_left]
          rw [heq]
          exact ((contDiff_pi.mp hG_cd ⟨k.1, hk⟩).comp hprojZ_cd).contDiffOn
        · have hj_lt : k.1 - n < n + 1 := by omega
          let j : Fin (n + 1) := ⟨k.1 - n, hj_lt⟩
          have heq : (fun w => Ψtilde w k) =
              fun w => gradMorsePhi0 (projZ w) j -
                ∑ i : Fin n, J (projZ w) i j * projL w i := by
            funext w
            have hk_eq : k = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
            dsimp [Ψtilde]; conv_lhs => rw [hk_eq]; rw [Fin.append_right]
            simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [heq]
          refine ((contDiffOn_pi.mp (contDiffOn_gradMorsePhi0 n) j).comp hprojZ_cd.contDiffOn
            (fun w hw => hw)).sub ?_
          have hsum_cd : ∀ (s : Finset (Fin n)),
              ContDiff ℝ (⊤ : ℕ∞) (fun w => ∑ i ∈ s, J (projZ w) i j * projL w i) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using contDiff_const
            | @insert i s hi ihs =>
                simp_rw [Finset.sum_insert hi]
                have hJij : ContDiff ℝ (⊤ : ℕ∞) (fun w => J (projZ w) i j) :=
                  (contDiff_evalExpPoly (n + 1) q hq_le (expPDeriv (n + 1) q j (P' i))).comp hprojZ_cd
                exact (hJij.mul (contDiff_pi.mp hprojL_cd i)).add ihs
          exact (hsum_cd Finset.univ).contDiffOn
      have hcritΨ : volume (critValOn Ψtilde U_ext) = 0 :=
        sard_measure_zero_on ((n + 1) + n) (n + (n + 1)) U_ext hU_ext_open Ψtilde hΨtilde_cd
      have hsliceΨ : ∀ᵐ (δ : Fin n → ℝ) ∂volume,
          volume {a : Fin (n + 1) → ℝ | Fin.append δ a ∈ critValOn Ψtilde U_ext} = 0 :=
        ae_slice_measure_zero_append n (n + 1) (critValOn Ψtilde U_ext) hcritΨ
      -- Pick a single δ ∈ Metric.ball 0 ρ avoiding critValOn G U and both null slice sets!
      have hae_δ : ∀ᵐ (δ : Fin n → ℝ) ∂volume,
          δ ∉ critValOn G U ∧
          volume {η : Fin 1 → ℝ | Fin.append δ η ∈ critValOn GQ U} = 0 ∧
          volume {a : Fin (n + 1) → ℝ | Fin.append δ a ∈ critValOn Ψtilde U_ext} = 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcritG, hsliceGQ, hsliceΨ] with δ h1 h2 h3
        exact ⟨h1, h2, h3⟩
      have hex_δ : ∃ δ ∈ Metric.ball (0 : Fin n → ℝ) ρ,
          δ ∉ critValOn G U ∧
          volume {η : Fin 1 → ℝ | Fin.append δ η ∈ critValOn GQ U} = 0 ∧
          volume {a : Fin (n + 1) → ℝ | Fin.append δ a ∈ critValOn Ψtilde U_ext} = 0 := by
        by_contra hall; push Not at hall
        have hsub : Metric.ball (0 : Fin n → ℝ) ρ ⊆
            {δ | ¬ (δ ∉ critValOn G U ∧
              volume {η : Fin 1 → ℝ | Fin.append δ η ∈ critValOn GQ U} = 0 ∧
              volume {a : Fin (n + 1) → ℝ | Fin.append δ a ∈ critValOn Ψtilde U_ext} = 0)} := by
          intro δ hδ hgood
          exact absurd hgood.2.2 (hall δ hδ hgood.1 hgood.2.1)
        have h0 : volume (Metric.ball (0 : Fin n → ℝ) ρ) = 0 :=
          measure_mono_null hsub (measure_eq_zero_iff_ae_notMem.mpr (hae_δ.mono fun _ h hnot => hnot h))
        exact ne_of_gt (Metric.measure_ball_pos volume (0 : Fin n → ℝ) hρ_pos) h0
      obtain ⟨δ, hδ_ball, hδ_regG, hδ_sliceGQ, hδ_sliceΨ⟩ := hex_δ
      have hregG : ∀ z ∈ U, G z = δ → Function.Surjective (Matrix.toLin' (J z)) := by
        intro z hzU hzG
        by_contra hnot
        apply hδ_regG
        refine ⟨z, ⟨hzU, ?_⟩, hzG⟩
        unfold IsCriticalPoint
        rw [(hJ_deriv z).fderiv]
        exact hnot
      -- Step 5: Pick S_δ ⊆ Γ = {z ∈ U | G z = δ} of cardinality S.card with htilde = 0 and Qfun ≠ 0!
      choose sol hsol_ball hsol_G hsol_h hsol_Q using fun a : S => hρ_spec δ hδ_ball a.1 a.2
      have hsol_inj : Function.Injective sol := by
        intro a b hab
        by_contra hne
        have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
        have h1 : dist (sol a) (liftPt a.1) < r_sep := Metric.mem_ball.mp (hsol_ball a)
        have h2 : dist (sol b) (liftPt b.1) < r_sep := Metric.mem_ball.mp (hsol_ball b)
        have h3 : 2 * r_sep ≤ dist (liftPt a.1) (liftPt b.1) := hr_sep_disj a.1 a.2 b.1 b.2 hne'
        have htri : dist (liftPt a.1) (liftPt b.1) ≤ dist (sol a) (liftPt a.1) + dist (sol b) (liftPt b.1) := by
          rw [dist_comm (sol a) (liftPt a.1), ← hab]; exact dist_triangle _ _ _
        linarith
      let Γ : Set (Fin (n + 1) → ℝ) := {z ∈ U | G z = δ}
      have hsol_Γ : ∀ a : S, sol a ∈ Γ := fun a =>
        ⟨hr_sep_U a.1 a.2 (hsol_ball a), hsol_G a⟩
      -- Pick η > 0 smaller than min_{a : S} |Qfun (sol a)| such that BOTH (δ, η) and (δ, -η) are regular values of GQ!
      have hex_η : ∃ η : ℝ, 0 < η ∧ (∀ a : S, η < |Qfun (sol a)|) ∧
          Fin.append δ (fun _ : Fin 1 => η) ∉ critValOn GQ U ∧
          Fin.append δ (fun _ : Fin 1 => -η) ∉ critValOn GQ U := by
        have hε_pos_ex : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ a : S, ε0 ≤ |Qfun (sol a)| := by
          by_cases hS : S.Nonempty
          · obtain ⟨a0, _, ha0_min⟩ := Finset.exists_min_image (Finset.univ : Finset S)
              (fun a => |Qfun (sol a)|)
              (Finset.univ_nonempty_iff.mpr ⟨⟨hS.choose, hS.choose_spec⟩⟩)
            exact ⟨|Qfun (sol a0)|, abs_pos.mpr (hsol_Q a0), fun a => ha0_min a (Finset.mem_univ _)⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hS
            exact ⟨1, zero_lt_one, fun a => by simp [hS] at a; exact a.2.elim⟩
        obtain ⟨ε0, hε0_pos, hε0_le⟩ := hε_pos_ex
        let Bad1 : Set (Fin 1 → ℝ) := {y | Fin.append δ y ∈ critValOn GQ U}
        let Bad2 : Set (Fin 1 → ℝ) := (fun y : Fin 1 → ℝ => -y) ⁻¹' Bad1
        have hBad2_0 : volume Bad2 = 0 := by
          let eU : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
          have hmpU : MeasurePreserving eU volume volume :=
            volume_preserving_funUnique (Fin 1) ℝ
          have hBad1_R : volume (eU.symm ⁻¹' Bad1) = 0 := by
            rw [(hmpU.symm _).measure_preimage_equiv Bad1]
            exact hδ_sliceGQ
          have hneg_R : volume ((fun r : ℝ => -r) ⁻¹' (eU.symm ⁻¹' Bad1)) = 0 := by
            have hmul := Real.volume_preimage_mul_left (a := (-1 : ℝ)) (by norm_num) (eU.symm ⁻¹' Bad1)
            have heq_f : (fun r : ℝ => (-1 : ℝ) * r) = fun r => -r := by funext r; ring
            rw [heq_f] at hmul
            rw [hmul, hBad1_R, mul_zero]
          have hBad2_eq : Bad2 = eU ⁻¹' ((fun r : ℝ => -r) ⁻¹' (eU.symm ⁻¹' Bad1)) := by
            ext y
            simp only [Bad2, Set.mem_preimage]
            suffices h : -y = eU.symm (-(eU y)) by rw [h]
            ext i; fin_cases i; simp [eU]
          rw [hBad2_eq, hmpU.measure_preimage_equiv _, hneg_R]
        have hBad_0 : volume (Bad1 ∪ Bad2) = 0 := measure_union_null hδ_sliceGQ hBad2_0
        -- Ball centered at (ε0 / 2) with radius ε0 / 2 in (Fin 1 → ℝ) has positive measure!
        let c : Fin 1 → ℝ := fun _ => ε0 / 2
        have hball_pos : 0 < volume (Metric.ball c (ε0 / 2)) :=
          Metric.measure_ball_pos volume c (half_pos hε0_pos)
        have hex_y : ∃ y ∈ Metric.ball c (ε0 / 2), y ∉ Bad1 ∪ Bad2 := by
          by_contra hall; push Not at hall
          exact ne_of_gt hball_pos (measure_mono_null hall hBad_0)
        obtain ⟨y, hy_ball, hy_good⟩ := hex_y
        have hy_abs : |y 0 - ε0 / 2| < ε0 / 2 := by
          have h1 := Metric.mem_ball.mp hy_ball
          rw [dist_eq_norm] at h1
          have h2 := lt_of_le_of_lt (norm_le_pi_norm (y - c) 0) h1
          simpa [c, Real.norm_eq_abs] using h2
        have hy_pos : 0 < y 0 := by linarith [(abs_lt.mp hy_abs).1]
        have hy_lt : y 0 < ε0 := by linarith [(abs_lt.mp hy_abs).2]
        have hy_eq : (fun _ : Fin 1 => y 0) = y := funext fun i => by fin_cases i; rfl
        have hny_eq : (fun _ : Fin 1 => -y 0) = -y := funext fun i => by fin_cases i; rfl
        refine ⟨y 0, hy_pos, fun a => lt_of_lt_of_le hy_lt (hε0_le a), ?_, ?_⟩
        · rw [hy_eq]; exact fun h => hy_good (Or.inl h)
        · rw [hny_eq]; exact fun h => hy_good (Or.inr h)
      obtain ⟨η, hη_pos, hη_lt, hη_reg_pos, hη_reg_neg⟩ := hex_η
      -- Pick a_morse : Fin (n + 1) → ℝ such that Fin.append δ a_morse ∉ critValOn Ψtilde U_ext!
      have hex_a : ∃ a_morse : Fin (n + 1) → ℝ,
          Fin.append δ a_morse ∉ critValOn Ψtilde U_ext := by
        by_contra hall; push Not at hall
        have huniv : (Set.univ : Set (Fin (n + 1) → ℝ)) ⊆
            {a | Fin.append δ a ∈ critValOn Ψtilde U_ext} := fun a _ => hall a
        have h0 : volume (Set.univ : Set (Fin (n + 1) → ℝ)) = 0 :=
          measure_mono_null huniv hδ_sliceΨ
        have hpos : 0 < volume (Metric.ball (0 : Fin (n + 1) → ℝ) 1) :=
          Metric.measure_ball_pos volume 0 zero_lt_one
        exact ne_of_gt hpos (measure_mono_null (Set.subset_univ _) h0)
      obtain ⟨a_morse, ha_reg⟩ := hex_a
      -- Step 6: Bound the sizes of F_+ = {z ∈ Γ | Qfun z = η}, F_- = {z ∈ Γ | Qfun z = -η},
      --         and P_crit = {z ∈ Γ | R_a z = 0} using the induction hypothesis `ih`!
      -- Helper: any regular value (δ, η') of (G, Q_extra) gives a finite set of size ≤ khovanskiiBound' (n+1) q D!
      have hbound_sys : ∀ (D : ℕ) (Q_extra : MvPolynomial (Fin ((n + 1) + q)) ℝ)
          (hQ_deg : Q_extra.totalDegree ≤ D) (η' : ℝ)
          (hreg_sys : ∀ z ∈ U, G z = δ → evalExpPoly (n + 1) q hq_le Q_extra z = η' →
            (expSysJac (n + 1) (n + 1) q hq_le
              (fun i => Fin.lastCases (Q_extra - C η') (fun i' => P' i' - C (δ i')) i) z).det ≠ 0),
          ∃ Fset : Finset (Fin (n + 1) → ℝ),
            (Fset : Set (Fin (n + 1) → ℝ)) =
              {z ∈ Γ | evalExpPoly (n + 1) q hq_le Q_extra z = η'} ∧
            Fset.card ≤ khovanskiiBound' (n + 1) q (max d D) := by
        intro D Q_extra hQ_deg η' hreg_sys
        let Psys : Fin (n + 1) → MvPolynomial (Fin ((n + 1) + q)) ℝ :=
          fun i => Fin.lastCases (Q_extra - C η') (fun i' => P' i' - C (δ i')) i
        have hPsys_deg : ∀ i, (Psys i).totalDegree ≤ max d D := fun i => by
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [Psys, Fin.lastCases_last]
            exact (totalDegree_sub_le _ _).trans
              (max_le (hQ_deg.trans (le_max_right _ _)) (by rw [totalDegree_C]; exact Nat.zero_le _))
          · simp only [Psys, Fin.lastCases_castSucc]
            exact (totalDegree_sub_le _ _).trans
              (max_le ((hdeg' i').trans (le_max_left _ _)) (by rw [totalDegree_C]; exact Nat.zero_le _))
        let Zset : Set (Fin (n + 1) → ℝ) :=
          {z ∈ Γ | evalExpPoly (n + 1) q hq_le Q_extra z = η'}
        -- Every finite subset of Zset has card ≤ khovanskiiBound' (n+1) q (max d D)!
        have hfin_bound : ∀ T : Finset (Fin (n + 1) → ℝ), (T : Set (Fin (n + 1) → ℝ)) ⊆ Zset →
            T.card ≤ khovanskiiBound' (n + 1) q (max d D) := by
          intro T hT
          apply ih hq_le Psys hPsys_deg T
          · intro z hz i
            have hzZ := hT hz
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp only [Psys, Fin.lastCases_last, evalExpPoly, map_sub, aeval_C,
                Algebra.algebraMap_self, RingHom.id_apply]
              exact sub_eq_zero.mpr hzZ.2
            · simp only [Psys, Fin.lastCases_castSucc, evalExpPoly, map_sub, aeval_C,
                Algebra.algebraMap_self, RingHom.id_apply]
              exact sub_eq_zero.mpr (congr_fun hzZ.1.2 i')
          · intro z hz
            have hzZ := hT hz
            exact hreg_sys z hzZ.1.1 hzZ.1.2 hzZ.2
        -- Therefore Zset is finite (if infinite, we could extract a Finset of size B + 1)!
        have hZ_fin : Zset.Finite := by
          by_contra hinf
          have hinf' : Set.Infinite Zset := hinf
          obtain ⟨T, hTZ, hTcard⟩ := hinf'.exists_subset_card_eq (khovanskiiBound' (n + 1) q (max d D) + 1)
          have hle := hfin_bound T hTZ
          omega
        refine ⟨hZ_fin.toFinset, hZ_fin.coe_toFinset, hfin_bound hZ_fin.toFinset (by rw [hZ_fin.coe_toFinset])⟩
      -- Helper: for any η' with Fin.append δ (fun _ => η') ∉ critValOn GQ U, the system (G - δ, Q - η') is non-degenerate!
      have hreg_GQ_sys : ∀ (η' : ℝ), Fin.append δ (fun _ : Fin 1 => η') ∉ critValOn GQ U →
          ∀ z ∈ U, G z = δ → Qfun z = η' →
            (expSysJac (n + 1) (n + 1) q hq_le
              (fun i => Fin.lastCases (Qpoly - C η') (fun i' => P' i' - C (δ i')) i) z).det ≠ 0 := by
        intro η' hnot z hzU hzG hzQ
        have hsurj_GQ : Function.Surjective (fderiv ℝ GQ z) := by
          by_contra hcrit
          apply hnot
          refine ⟨z, ⟨hzU, hcrit⟩, ?_⟩
          ext k
          by_cases hk : k.1 < n
          · have hk_eq : k = Fin.castAdd 1 ⟨k.1, hk⟩ := Fin.ext rfl
            dsimp [GQ]; rw [hk_eq, Fin.append_left, Fin.append_left, hzG]
          · have hk_eq : k = Fin.natAdd n ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by simp; omega)
            dsimp [GQ]; rw [hk_eq, Fin.append_right, Fin.append_right, hzQ]
        -- Show fderiv ℝ GQ z = Matrix.toLin' (expSysJac ...)
        let Psys : Fin (n + 1) → MvPolynomial (Fin ((n + 1) + q)) ℝ :=
          fun i => Fin.lastCases (Qpoly - C η') (fun i' => P' i' - C (δ i')) i
        have hGQ_fderiv : HasFDerivAt GQ
            (Matrix.toLin' (expSysJac (n + 1) (n + 1) q hq_le Psys z)).toContinuousLinearMap z := by
          have h1 := hasFDerivAt_evalExpSys (n + 1) (n + 1) q hq_le Psys z
          have hdiff : (fun w => GQ w - Fin.append δ (fun _ : Fin 1 => η')) =
              evalExpSys (n + 1) (n + 1) q hq_le Psys := by
            funext w; ext k
            refine Fin.lastCases ?_ (fun i' => ?_) k
            · have hlast : Fin.last n = Fin.natAdd n ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by simp)
              simp only [Pi.sub_apply, GQ, hlast, Fin.append_right, evalExpSys, Psys, Qfun]
              have hsub_eq : evalExpPoly (n + 1) q hq_le (Qpoly - C η') w =
                  evalExpPoly (n + 1) q hq_le Qpoly w - η' := by
                simp [evalExpPoly]
              rw [← hlast, Fin.lastCases_last, hsub_eq]
            · have hcast : Fin.castSucc i' = Fin.castAdd 1 i' := Fin.ext rfl
              simp only [Pi.sub_apply, GQ, hcast, Fin.append_left, evalExpSys, Psys, G]
              have hsub_eq : evalExpPoly (n + 1) q hq_le (P' i' - C (δ i')) w =
                  evalExpPoly (n + 1) q hq_le (P' i') w - δ i' := by
                simp [evalExpPoly]
              rw [← hcast, Fin.lastCases_castSucc, hsub_eq]
          have h2 : HasFDerivAt (fun w => GQ w - Fin.append δ (fun _ : Fin 1 => η'))
              (Matrix.toLin' (expSysJac (n + 1) (n + 1) q hq_le Psys z)).toContinuousLinearMap z := by
            rw [hdiff]; exact h1
          simpa using h2.add_const (Fin.append δ (fun _ : Fin 1 => η'))
        rw [hGQ_fderiv.fderiv] at hsurj_GQ
        have hbij : Function.Bijective (Matrix.toLin' (expSysJac (n + 1) (n + 1) q hq_le Psys z)) :=
          ⟨LinearMap.injective_iff_surjective.mpr hsurj_GQ, hsurj_GQ⟩
        let eM := LinearEquiv.ofBijective _ hbij
        have hmul : LinearMap.det (Matrix.toLin' (expSysJac (n + 1) (n + 1) q hq_le Psys z)) *
            LinearMap.det (eM.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) = 1 := by
          rw [← LinearMap.det_comp]
          have hc : (Matrix.toLin' (expSysJac (n + 1) (n + 1) q hq_le Psys z)).comp
              (eM.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) = LinearMap.id := by
            apply LinearMap.ext; intro v; exact eM.apply_symm_apply v
          rw [hc, LinearMap.det_id]
        have hne' := left_ne_zero_of_mul_eq_one hmul
        rwa [LinearMap.det_toLin'] at hne'
      -- Apply hbound_sys to F_+ and F_-!
      have hmaxQ : max d (n * d + 1) = n * d + 1 := by
        have : 1 ≤ n := by omega
        have : d ≤ n * d := Nat.le_mul_of_pos_left d (by omega)
        exact max_eq_right (by omega)
      obtain ⟨F_pos, hF_pos_eq, hF_pos_card⟩ :=
        hbound_sys (n * d + 1) Qpoly (totalDegree_khovanskiiQPoly_le n q d hqn P' hdeg')
          η (hreg_GQ_sys η hη_reg_pos)
      obtain ⟨F_neg, hF_neg_eq, hF_neg_card⟩ :=
        hbound_sys (n * d + 1) Qpoly (totalDegree_khovanskiiQPoly_le n q d hqn P' hdeg')
          (-η) (hreg_GQ_sys (-η) hη_reg_neg)
      rw [hmaxQ] at hF_pos_card hF_neg_card
      -- Step 7: Show (G - δ, R_a) is non-degenerate at every z ∈ Γ with R_a z = 0 (product-rule proof)!
      let Rpoly := khovanskiiRPoly n q P' a_morse
      let Rfun : (Fin (n + 1) → ℝ) → ℝ := evalExpPoly (n + 1) q hq_le Rpoly
      have hreg_R_sys : ∀ z ∈ U, G z = δ → Rfun z = 0 →
          (expSysJac (n + 1) (n + 1) q hq_le
            (fun i => Fin.lastCases (Rpoly - C 0) (fun i' => P' i' - C (δ i')) i) z).det ≠ 0 := by
        intro z hzU hzG hzR
        let Psys : Fin (n + 1) → MvPolynomial (Fin ((n + 1) + q)) ℝ :=
          fun i => Fin.lastCases (Rpoly - C 0) (fun i' => P' i' - C (δ i')) i
        -- Notice expSysJac Psys z = stackRow (J z) (∇Rfun z)!
        let gR : Fin (n + 1) → ℝ := fun j => evalExpPoly (n + 1) q hq_le (expPDeriv (n + 1) q j Rpoly) z
        have hmat_eq : expSysJac (n + 1) (n + 1) q hq_le Psys z = stackRow (J z) gR := by
          ext i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [expSysJac, Matrix.of_apply, Psys, Fin.lastCases_last, stackRow, gR]
            unfold expPDeriv
            split_ifs <;> simp [map_sub, pderiv_C]
          · simp only [expSysJac, Matrix.of_apply, Psys, Fin.lastCases_castSucc, stackRow, J]
            unfold expPDeriv
            split_ifs <;> simp [map_sub, pderiv_C]
        rw [hmat_eq, det_stackRow_eq_dotProduct]
        intro hdot0
        -- Get an oriented chart C at z!
        obtain ⟨C, hC0, hCW_sub, hzW⟩ :=
          exists_oriented_chart U hU_open G hG_cd.contDiffOn J (fun x _ => hJ_deriv x)
            hJ_cont.continuousOn δ hregG z hzU hzG U hU_open hzU
        have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-C.eps) C.eps := ⟨neg_lt_zero.mpr C.heps, C.heps⟩
        obtain ⟨c0, hc0_pos, hc0_eq⟩ := C.horient 0 h0_Ioo
        rw [hC0] at hc0_eq
        -- Since hdot0 = 0 and γ'(0) = c0 • cofactorVec (J z), (Rfun ∘ C.γ)'(0) = 0!
        have hR_deriv : HasDerivAt (fun t => Rfun (C.γ t)) 0 0 := by
          have hRf : HasFDerivAt Rfun
              (∑ j : Fin (n + 1), gR j •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) (C.γ 0) := by
            rw [hC0]; exact hasFDerivAt_evalExpPoly (n + 1) q hq_le Rpoly z
          have hd := hRf.comp_hasDerivAt 0 (C.hderiv 0 h0_Ioo)
          have hval : (∑ j : Fin (n + 1), gR j •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) (C.γ' 0) = 0 := by
            simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hc0_eq,
              Pi.smul_apply]
            have h1 : ∑ j : Fin (n + 1), gR j * (c0 * cofactorVec (J z) j) =
                c0 * ∑ j : Fin (n + 1), gR j * cofactorVec (J z) j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            rw [h1, hdot0, mul_zero]
          simpa [Function.comp_def, Rfun, gR, hval] using hd
        -- Since Rfun z = 0 and z (Fin.last n) > 0, ∑ j, (gradMorsePhi0 z j - a_morse j) * cofactorVec (J z) j = 0!
        have hdot_phi : ∑ j : Fin (n + 1), (gradMorsePhi0 z j - a_morse j) * cofactorVec (J z) j = 0 := by
          have h1 := evalExpPoly_khovanskiiRPoly n q hq_le P' a_morse z (ne_of_gt hzU)
          change Rfun z = _ at h1
          rw [hzR] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 3 (ne_of_gt hzU))
        -- Therefore ∃ λ : Fin n → ℝ with (J z)ᵀ.mulVec λ = gradMorsePhi0 z - a_morse, i.e., Ψtilde (z, λ) = (δ, a_morse)!
        obtain ⟨lam, hlam⟩ :=
          exists_transpose_mulVec_of_dotProduct_cofactorVec_eq_zero (J z) (hregG z hzU hzG)
            (gradMorsePhi0 z - a_morse) hdot_phi
        -- Define f(t) = gradMorsePhi0 (C.γ t) - (J (C.γ t))ᵀ.mulVec lam - a_morse!
        -- Notice: f(0) = 0, AND for all t ∈ (-C.eps, C.eps),
        --   Rfun (C.γ t) = (C.γ t (Fin.last n))^3 * ∑ j, f t j * cofactorVec (J (C.γ t)) j!
        let f : ℝ → (Fin (n + 1) → ℝ) := fun t =>
          gradMorsePhi0 (C.γ t) - (Matrix.transpose (J (C.γ t))).mulVec lam - a_morse
        have hf0 : f 0 = 0 := by
          simp only [f, hC0, hlam]; ext j; simp
        have hR_eq_f : ∀ t ∈ Set.Ioo (-C.eps) C.eps,
            Rfun (C.γ t) = (C.γ t (Fin.last n)) ^ 3 *
              ∑ j : Fin (n + 1), f t j * cofactorVec (J (C.γ t)) j := by
          intro t ht
          have htU : C.γ t ∈ U := (C.hmaps t ht).1.1
          rw [show Rfun (C.γ t) = _ from evalExpPoly_khovanskiiRPoly n q hq_le P' a_morse (C.γ t) (ne_of_gt htU)]
          congr 1
          have horth : ∑ j : Fin (n + 1),
              ((Matrix.transpose (J (C.γ t))).mulVec lam) j * cofactorVec (J (C.γ t)) j = 0 := by
            have h1 : ∑ j : Fin (n + 1),
                ((Matrix.transpose (J (C.γ t))).mulVec lam) j * cofactorVec (J (C.γ t)) j =
                ∑ i : Fin n, lam i * ((J (C.γ t)).mulVec (cofactorVec (J (C.γ t)))) i := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
                Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _; ring
            rw [h1, mulVec_cofactorVec_eq_zero]; simp
          have hsub : ∑ j : Fin (n + 1), f t j * cofactorVec (J (C.γ t)) j =
              (∑ j : Fin (n + 1), (gradMorsePhi0 (C.γ t) j - a_morse j) * cofactorVec (J (C.γ t)) j) -
              ∑ j : Fin (n + 1), ((Matrix.transpose (J (C.γ t))).mulVec lam) j * cofactorVec (J (C.γ t)) j := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; simp [f]; ring
          rw [hsub, horth, sub_zero]
        -- Differentiate f at 0: f is differentiable at 0 because Ψtilde is C^∞ on U_ext!
        let w0 : Fin ((n + 1) + n) → ℝ := Fin.append z lam
        have hw0_U : w0 ∈ U_ext := by
          change 0 < Fin.append z lam (Fin.castAdd n (Fin.last n))
          rw [Fin.append_left]; exact hzU
        have hΨ_w0 : Ψtilde w0 = Fin.append δ a_morse := by
          ext k
          by_cases hk : k.1 < n
          · have hk_eq : k = Fin.castAdd (n + 1) ⟨k.1, hk⟩ := Fin.ext rfl
            have hpz : projZ w0 = z := funext fun j => by simp [projZ, w0]
            dsimp [Ψtilde]; rw [hk_eq, Fin.append_left, Fin.append_left, hpz, hzG]
          · have hj_lt : k.1 - n < n + 1 := by omega
            let j : Fin (n + 1) := ⟨k.1 - n, hj_lt⟩
            have hk_eq : k = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
            have hpz : projZ w0 = z := funext fun j => by simp [projZ, w0]
            have hpl : projL w0 = lam := funext fun i => by simp [projL, w0]
            dsimp [Ψtilde]; rw [hk_eq, Fin.append_right, Fin.append_right, hpz, hpl, hlam]
            simp
        have hΨ_diff : DifferentiableAt ℝ Ψtilde w0 :=
          (hΨtilde_cd.contDiffAt (hU_ext_open.mem_nhds hw0_U)).differentiableAt (by simp)
        -- Consider the curve α(t) = Fin.append (C.γ t) lam in U_ext, with α(0) = w0!
        let α : ℝ → (Fin ((n + 1) + n) → ℝ) := fun t => Fin.append (C.γ t) lam
        have hα0 : α 0 = w0 := by simp [α, w0, hC0]
        have hα_deriv : HasDerivAt α (Fin.append (C.γ' 0) (0 : Fin n → ℝ)) 0 := by
          rw [hasDerivAt_pi]
          intro k
          by_cases hk : k.1 < n + 1
          · have hk_eq : k = Fin.castAdd n ⟨k.1, hk⟩ := Fin.ext rfl
            have heq : (fun t => α t k) = fun t => C.γ t ⟨k.1, hk⟩ := by
              funext t; dsimp [α]; conv_lhs => rw [hk_eq]; rw [Fin.append_left]
            have hval : Fin.append (C.γ' 0) (0 : Fin n → ℝ) k = C.γ' 0 ⟨k.1, hk⟩ := by
              conv_lhs => rw [hk_eq]; rw [Fin.append_left]
            rw [heq, hval]
            exact (hasDerivAt_pi.mp (C.hderiv 0 h0_Ioo)) ⟨k.1, hk⟩
          · have hk_eq : k = Fin.natAdd (n + 1) ⟨k.1 - (n + 1), by omega⟩ := Fin.ext (by simp; omega)
            have heq : (fun t => α t k) = fun _ => lam ⟨k.1 - (n + 1), by omega⟩ := by
              funext t; dsimp [α]; conv_lhs => rw [hk_eq]; rw [Fin.append_right]
            have hval : Fin.append (C.γ' 0) (0 : Fin n → ℝ) k = 0 := by
              conv_lhs => rw [hk_eq, Fin.append_right]
              rfl
            rw [heq, hval]
            exact hasDerivAt_const (0 : ℝ) _
        -- Differentiate Ψtilde ∘ α at 0!
        have hΨ_diff0 : HasFDerivAt Ψtilde (fderiv ℝ Ψtilde w0) (α 0) := by
          rw [hα0]; exact hΨ_diff.hasFDerivAt
        have hΨα_deriv := hΨ_diff0.comp_hasDerivAt 0 hα_deriv
        let u : Fin (n + 1) → ℝ := fun j =>
          (fderiv ℝ Ψtilde w0 (Fin.append (C.γ' 0) 0)) (Fin.natAdd n j)
        have hf_deriv : HasDerivAt f u 0 := by
          rw [hasDerivAt_pi]
          intro j
          have hcomp_j : (fun t => Ψtilde (α t) (Fin.natAdd n j) - a_morse j) = fun t => f t j := by
            funext t
            have hpz : projZ (α t) = C.γ t := funext fun r => by simp [projZ, α]
            have hpl : projL (α t) = lam := funext fun r => by simp [projL, α]
            simp [Ψtilde, f, hpz, hpl]
          rw [← hcomp_j]
          exact ((hasDerivAt_pi.mp hΨα_deriv) (Fin.natAdd n j)).sub_const (a_morse j)
        -- Differentiate Rfun ∘ C.γ = (C.γ _ last)^3 * ∑ j, f _ j * cofactorVec (J (C.γ _)) j at 0!
        have hcof_cont : ContinuousAt (fun t => cofactorVec (J (C.γ t))) 0 := by
          rw [continuousAt_pi]
          intro j
          have hJ_γ : ContinuousAt (fun t => J (C.γ t)) 0 :=
            hJ_cont.continuousAt.comp (C.hderiv 0 h0_Ioo).continuousAt
          -- cofactorVec _ j is continuous in M
          have hdet_c : Continuous (fun M : Matrix (Fin n) (Fin (n + 1)) ℝ => cofactorVec M j) := by
            unfold cofactorVec
            refine continuous_const.mul ?_
            simp_rw [Matrix.det_apply]
            have hsum_c : ∀ (s : Finset (Equiv.Perm (Fin n))),
                Continuous (fun M : Matrix (Fin n) (Fin (n + 1)) ℝ =>
                  ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) (j.succAbove i)) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simpa using continuous_const
              | @insert σ s hσ ihs =>
                  simp_rw [Finset.sum_insert hσ]
                  refine (continuous_const.smul ?_).add ihs
                  have hprod_c : ∀ (t : Finset (Fin n)),
                      Continuous (fun M : Matrix (Fin n) (Fin (n + 1)) ℝ =>
                        ∏ i ∈ t, M (σ i) (j.succAbove i)) := by
                    intro t
                    induction t using Finset.induction_on with
                    | empty => simpa using continuous_const
                    | @insert i t hi iht =>
                        simp_rw [Finset.prod_insert hi]
                        have hcent : Continuous (fun M : Matrix (Fin n) (Fin (n + 1)) ℝ =>
                            M (σ i) (j.succAbove i)) :=
                          (continuous_apply (j.succAbove i)).comp (continuous_apply (σ i))
                        exact hcent.mul iht
                  exact hprod_c Finset.univ
            exact hsum_c Finset.univ
          exact hdet_c.continuousAt.comp hJ_γ
        have hdot_deriv : HasDerivAt
            (fun t => ∑ j : Fin (n + 1), f t j * cofactorVec (J (C.γ t)) j)
            (∑ j : Fin (n + 1), u j * cofactorVec (J z) j) 0 := by
          have hterm : ∀ j : Fin (n + 1), HasDerivAt
              (fun t => f t j * cofactorVec (J (C.γ t)) j)
              (u j * cofactorVec (J z) j) 0 := by
            intro j
            have hf0j : f 0 j = 0 := congr_fun hf0 j
            have hfj := hasDerivAt_pi.mp hf_deriv j
            have hcj := continuousAt_pi.mp hcof_cont j
            -- Product rule when f 0 j = 0: only need continuity of cofactorVec at 0!
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have heq : (fun t : ℝ => t⁻¹ • (f (0 + t) j * cofactorVec (J (C.γ (0 + t))) j -
                f 0 j * cofactorVec (J (C.γ 0)) j)) =
                fun t => (t⁻¹ • (f (0 + t) j - f 0 j)) * cofactorVec (J (C.γ (0 + t))) j := by
              funext t; simp [hf0j, smul_eq_mul]; ring
            rw [heq]
            have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hfj
            have h2 : Filter.Tendsto (fun t : ℝ => cofactorVec (J (C.γ (0 + t))) j)
                (nhdsWithin 0 {0}ᶜ) (nhds (cofactorVec (J z) j)) := by
              have hcomp := hcj.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
              simpa [hC0] using hcomp
            exact h1.mul h2
          have hsum_d : ∀ (s : Finset (Fin (n + 1))),
              HasDerivAt (fun t => ∑ j ∈ s, f t j * cofactorVec (J (C.γ t)) j)
                (∑ j ∈ s, u j * cofactorVec (J z) j) 0 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using hasDerivAt_const 0 (0 : ℝ)
            | @insert j s hj ihs =>
                simp_rw [Finset.sum_insert hj]
                exact (hterm j).add ihs
          exact hsum_d Finset.univ
        have hR_deriv2 : HasDerivAt (fun t => Rfun (C.γ t))
            ((z (Fin.last n)) ^ 3 * ∑ j : Fin (n + 1), u j * cofactorVec (J z) j) 0 := by
          have hev : (fun t => Rfun (C.γ t)) =ᶠ[nhds 0]
              fun t => (C.γ t (Fin.last n)) ^ 3 *
                ∑ j : Fin (n + 1), f t j * cofactorVec (J (C.γ t)) j := by
            filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with t ht
            exact hR_eq_f t ht
          have hsum0 : (∑ j : Fin (n + 1), f 0 j * cofactorVec (J (C.γ 0)) j) = 0 := by
            simp [hf0]
          have hy3_d : HasDerivAt (fun t => (C.γ t (Fin.last n)) ^ 3)
              (3 * (C.γ 0 (Fin.last n)) ^ 2 * C.γ' 0 (Fin.last n)) 0 := by
            have hd := (hasDerivAt_pi.mp (C.hderiv 0 h0_Ioo)) (Fin.last n)
            simpa [Function.comp_def] using (hasDerivAt_pow 3 (C.γ 0 (Fin.last n))).comp 0 hd
          have hprod := hy3_d.mul hdot_deriv
          rw [hsum0, mul_zero, zero_add, hC0] at hprod
          exact hprod.congr_of_eventuallyEq hev
        have hu_dot0 : ∑ j : Fin (n + 1), u j * cofactorVec (J z) j = 0 := by
          have h0 := hR_deriv2.unique hR_deriv
          exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 (ne_of_gt hzU))
        -- Therefore ∃ μ : Fin n → ℝ with (J z)ᵀ.mulVec μ = u!
        obtain ⟨μ, hμ⟩ :=
          exists_transpose_mulVec_of_dotProduct_cofactorVec_eq_zero (J z) (hregG z hzU hzG) u hu_dot0
        -- Show fderiv ℝ Ψtilde w0 (Fin.append (C.γ' 0) μ) = 0!
        have hv_ker : fderiv ℝ Ψtilde w0 (Fin.append (C.γ' 0) μ) = 0 := by
          -- Split Fin.append (C.γ' 0) μ = Fin.append (C.γ' 0) 0 + Fin.append 0 μ!
          have hsplit : Fin.append (C.γ' 0) μ = Fin.append (C.γ' 0) 0 + Fin.append 0 μ := by
            ext k
            rw [Pi.add_apply]
            by_cases hk : k.1 < n + 1
            · have hk_eq : k = Fin.castAdd n ⟨k.1, hk⟩ := Fin.ext rfl
              rw [hk_eq, Fin.append_left, Fin.append_left, Fin.append_left, Pi.zero_apply, add_zero]
            · have hk_eq : k = Fin.natAdd (n + 1) ⟨k.1 - (n + 1), by omega⟩ := Fin.ext (by simp; omega)
              rw [hk_eq, Fin.append_right, Fin.append_right, Fin.append_right, Pi.zero_apply, zero_add]
          rw [hsplit, map_add]
          -- Compute fderiv ℝ Ψtilde w0 (Fin.append 0 μ) by differentiating t ↦ Ψtilde (Fin.append z (lam + t • μ)) at 0!
          let β : ℝ → (Fin ((n + 1) + n) → ℝ) := fun t => Fin.append z (lam + t • μ)
          have hβ0 : β 0 = w0 := by simp [β, w0]
          have hβ_deriv : HasDerivAt β (Fin.append (0 : Fin (n + 1) → ℝ) μ) 0 := by
            rw [hasDerivAt_pi]
            intro k
            by_cases hk : k.1 < n + 1
            · have hk_eq : k = Fin.castAdd n ⟨k.1, hk⟩ := Fin.ext rfl
              have heq : (fun t => β t k) = fun _ => z ⟨k.1, hk⟩ := by
                funext t; dsimp [β]; conv_lhs => rw [hk_eq, Fin.append_left]
              have hval : Fin.append (0 : Fin (n + 1) → ℝ) μ k = 0 := by
                conv_lhs => rw [hk_eq, Fin.append_left]
                rfl
              rw [heq, hval]
              exact hasDerivAt_const (0 : ℝ) _
            · have hk_eq : k = Fin.natAdd (n + 1) ⟨k.1 - (n + 1), by omega⟩ := Fin.ext (by simp; omega)
              have heq : (fun t => β t k) = fun t => lam ⟨k.1 - (n + 1), by omega⟩ + t * μ ⟨k.1 - (n + 1), by omega⟩ := by
                funext t; dsimp [β]; conv_lhs => rw [hk_eq, Fin.append_right]; simp
              have hval : Fin.append (0 : Fin (n + 1) → ℝ) μ k = μ ⟨k.1 - (n + 1), by omega⟩ := by
                conv_lhs => rw [hk_eq, Fin.append_right]
              rw [heq, hval]
              have hd := (hasDerivAt_const (0 : ℝ) (lam ⟨k.1 - (n + 1), by omega⟩)).fun_add
                ((hasDerivAt_id (0 : ℝ)).mul_const (μ ⟨k.1 - (n + 1), by omega⟩))
              simpa using hd
          have hΨ_diffβ : HasFDerivAt Ψtilde (fderiv ℝ Ψtilde w0) (β 0) := by
            rw [hβ0]; exact hΨ_diff.hasFDerivAt
          have hΨβ_deriv := hΨ_diffβ.comp_hasDerivAt 0 hβ_deriv
          have hΨβ_val : fderiv ℝ Ψtilde w0 (Fin.append 0 μ) =
              Fin.append (0 : Fin n → ℝ) (-(Matrix.transpose (J z)).mulVec μ) := by
            ext k
            by_cases hk : k.1 < n
            · have hk_eq : k = Fin.castAdd (n + 1) ⟨k.1, hk⟩ := Fin.ext rfl
              have hconst : (fun t => Ψtilde (β t) k) = fun _ => G z ⟨k.1, hk⟩ := by
                funext t
                have hpz : projZ (β t) = z := funext fun r => by simp [projZ, β]
                dsimp [Ψtilde]; conv_lhs => rw [hk_eq, Fin.append_left]; rw [hpz]
              have hd1 := hasDerivAt_pi.mp hΨβ_deriv k
              have hd2 : HasDerivAt (fun t => Ψtilde (β t) k) 0 0 := by
                rw [hconst]; exact hasDerivAt_const (0 : ℝ) _
              conv_rhs => rw [hk_eq, Fin.append_left]
              exact hd1.unique hd2
            · have hj_lt : k.1 - n < n + 1 := by omega
              let j : Fin (n + 1) := ⟨k.1 - n, hj_lt⟩
              have hk_eq : k = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
              have hlin : (fun t => Ψtilde (β t) k) =
                  fun t => gradMorsePhi0 z j - ((Matrix.transpose (J z)).mulVec lam) j -
                    t * ((Matrix.transpose (J z)).mulVec μ) j := by
                funext t
                have hpz : projZ (β t) = z := funext fun r => by simp [projZ, β]
                have hpl : projL (β t) = lam + t • μ := funext fun r => by simp [projL, β]
                dsimp [Ψtilde]; conv_lhs => rw [hk_eq, Fin.append_right]; rw [hpz, hpl]
                simp [Matrix.mulVec_add, Matrix.mulVec_smul]; ring
              have hd1 := hasDerivAt_pi.mp hΨβ_deriv k
              have hd2 : HasDerivAt (fun t => Ψtilde (β t) k)
                  (-((Matrix.transpose (J z)).mulVec μ) j) 0 := by
                rw [hlin]
                have hd := (hasDerivAt_const (0 : ℝ) (gradMorsePhi0 z j - ((Matrix.transpose (J z)).mulVec lam) j)).fun_sub
                  ((hasDerivAt_id (0 : ℝ)).mul_const (((Matrix.transpose (J z)).mulVec μ) j))
                simpa using hd
              conv_rhs => rw [hk_eq, Fin.append_right]
              exact hd1.unique hd2
          -- Also compute the first n coordinates of fderiv ℝ Ψtilde w0 (Fin.append (C.γ' 0) 0) = 0!
          have hΨα_fst : ∀ i : Fin n,
              (fderiv ℝ Ψtilde w0 (Fin.append (C.γ' 0) 0)) (Fin.castAdd (n + 1) i) = 0 := by
            intro i
            have hd1 := hasDerivAt_pi.mp hΨα_deriv (Fin.castAdd (n + 1) i)
            have hev : (fun t => Ψtilde (α t) (Fin.castAdd (n + 1) i)) =ᶠ[nhds 0] fun _ => δ i := by
              filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with t ht
              have hpz : projZ (α t) = C.γ t := funext fun r => by simp [projZ, α]
              dsimp [Ψtilde]; rw [Fin.append_left, hpz, (C.hmaps t ht).1.2]
            have hd2 := (hasDerivAt_const (0 : ℝ) (δ i)).congr_of_eventuallyEq hev
            exact hd1.unique hd2
          rw [hΨβ_val]
          ext k
          rw [Pi.add_apply]
          by_cases hk : k.1 < n
          · have hk_eq : k = Fin.castAdd (n + 1) ⟨k.1, hk⟩ := Fin.ext rfl
            rw [hk_eq, Fin.append_left, hΨα_fst ⟨k.1, hk⟩, Pi.zero_apply, add_zero]; rfl
          · have hj_lt : k.1 - n < n + 1 := by omega
            let j : Fin (n + 1) := ⟨k.1 - n, hj_lt⟩
            have hk_eq : k = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
            rw [hk_eq, Fin.append_right, Pi.neg_apply, hμ]
            change u j + -u j = 0; ring
        -- Yet Fin.append (C.γ' 0) μ ≠ 0 since C.γ' 0 = c0 • cofactorVec (J z) ≠ 0!
        have hv_ne : Fin.append (C.γ' 0) μ ≠ 0 := by
          intro h0
          have hc0_ne : C.γ' 0 ≠ 0 := by
            rw [hc0_eq]
            exact smul_ne_zero (ne_of_gt hc0_pos) (cofactorVec_ne_zero_of_surjective (J z) (hregG z hzU hzG))
          apply hc0_ne; ext j
          have := congr_fun h0 (Fin.castAdd n j)
          simpa using this
        -- Therefore fderiv ℝ Ψtilde w0 is NOT injective, hence NOT surjective (equal finrank (n+1)+n = n+(n+1))!
        have hnot_surj : ¬ Function.Surjective (fderiv ℝ Ψtilde w0) := by
          intro hsurj
          have hfin : Module.finrank ℝ (Fin ((n + 1) + n) → ℝ) =
              Module.finrank ℝ (Fin (n + (n + 1)) → ℝ) := by
            simp; omega
          have hrank := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ Ψtilde w0).toLinearMap
          have hrange : LinearMap.range (fderiv ℝ Ψtilde w0).toLinearMap = ⊤ :=
            LinearMap.range_eq_top.mpr hsurj
          rw [hrange, finrank_top] at hrank
          have hker0 : Module.finrank ℝ (LinearMap.ker (fderiv ℝ Ψtilde w0).toLinearMap) = 0 := by omega
          have hbot : LinearMap.ker (fderiv ℝ Ψtilde w0).toLinearMap = ⊥ :=
            Submodule.finrank_eq_zero.mp hker0
          have hmem : Fin.append (C.γ' 0) μ ∈ LinearMap.ker (fderiv ℝ Ψtilde w0).toLinearMap := hv_ker
          rw [hbot, Submodule.mem_bot] at hmem
          exact hv_ne hmem
        exact ha_reg ⟨w0, ⟨hw0_U, hnot_surj⟩, hΨ_w0⟩
      -- Apply hbound_sys to P_crit = {z ∈ Γ | Rfun z = 0}!
      have hmaxR : max d (n * d + 4) = n * d + 4 := by
        have : d ≤ n * d := Nat.le_mul_of_pos_left d (by omega)
        exact max_eq_right (by omega)
      obtain ⟨P_crit, hP_crit_eq, hP_crit_card⟩ :=
        hbound_sys (n * d + 4) Rpoly (totalDegree_khovanskiiRPoly_le n q d P' hdeg' a_morse)
          0 hreg_R_sys
      rw [hmaxR] at hP_crit_card
      -- Step 8: Show P_crit meets EVERY connected component of Γ (by properness of morsePhi a_morse)!
      let X := {z : Fin (n + 1) → ℝ // z ∈ Γ}
      haveI : LocallyConnectedSpace X :=
        locallyConnectedSpace_regularLevel U hU_open G hG_cd.contDiffOn J
          (fun x _ => hJ_deriv x) hJ_cont.continuousOn δ hregG
      have hP_meets : ∀ x : X, ∃ p ∈ P_crit, ∃ hp : p ∈ Γ,
          connectedComponent x = connectedComponent (⟨p, hp⟩ : X) := by
        intro x
        -- On C_x = Subtype.val '' connectedComponent x, morsePhi a_morse attains its minimum!
        let M0 := morsePhi a_morse x.1
        let K := {z : Fin (n + 1) → ℝ | 0 < z (Fin.last n) ∧ morsePhi a_morse z ≤ M0}
        have hK_comp : IsCompact K := isCompact_morsePhi_sublevel a_morse M0
        let Cx : Set (Fin (n + 1) → ℝ) := Subtype.val '' connectedComponent x
        have hCx_closed_U : IsClosed (Cx ∩ K) := by
          -- connectedComponent x is closed in X, and Γ is closed in U, and K ⊆ U is compact!
          have hcc_closed : IsClosed (connectedComponent x) := isClosed_connectedComponent
          obtain ⟨F_cl, hF_cl_closed, hF_cl_eq⟩ := isClosed_induced_iff.mp hcc_closed
          have heq : Cx ∩ K = (F_cl ∩ {z | G z = δ}) ∩ K := by
            ext z
            constructor
            · rintro ⟨⟨y, hycc, rfl⟩, hzK⟩
              have hyF : y.1 ∈ F_cl := by rw [← hF_cl_eq] at hycc; exact hycc
              exact ⟨⟨hyF, y.2.2⟩, hzK⟩
            · rintro ⟨⟨hzF, hzG⟩, hzK⟩
              have hzΓ : z ∈ Γ := ⟨hzK.1, hzG⟩
              have hzcc : (⟨z, hzΓ⟩ : X) ∈ connectedComponent x := by
                rw [← hF_cl_eq]; exact hzF
              exact ⟨⟨⟨z, hzΓ⟩, hzcc, rfl⟩, hzK⟩
          rw [heq]
          exact (hF_cl_closed.inter (isClosed_eq hG_cd.continuous continuous_const)).inter hK_comp.isClosed
        have hCxK_comp : IsCompact (Cx ∩ K) := hK_comp.of_isClosed_subset hCx_closed_U Set.inter_subset_right
        have hCxK_ne : (Cx ∩ K).Nonempty :=
          ⟨x.1, ⟨x, mem_connectedComponent, rfl⟩, x.2.1, le_rfl⟩
        have hphi_cont : ContinuousOn (morsePhi a_morse) (Cx ∩ K) := fun z hz =>
          (hasFDerivAt_morsePhi a_morse z (ne_of_gt hz.2.1)).continuousAt.continuousWithinAt
        obtain ⟨p, hpCxK, hp_min⟩ := hCxK_comp.exists_isMinOn hCxK_ne hphi_cont
        obtain ⟨⟨pX, hpX_cc, rfl⟩, hpK⟩ := hpCxK
        -- pX.1 is a local minimum of morsePhi a_morse on Γ (since connectedComponent x is open in X!)
        have hp_R0 : Rfun pX.1 = 0 := by
          obtain ⟨C, hC0, hCW_sub, hpW⟩ :=
            exists_oriented_chart U hU_open G hG_cd.contDiffOn J (fun z _ => hJ_deriv z)
              hJ_cont.continuousOn δ hregG pX.1 pX.2.1 pX.2.2 U hU_open pX.2.1
          have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-C.eps) C.eps := ⟨neg_lt_zero.mpr C.heps, C.heps⟩
          -- For all t ∈ (-C.eps, C.eps), C.γ t ∈ Cx, so morsePhi a_morse pX.1 ≤ morsePhi a_morse (C.γ t)!
          have hloc_min : IsLocalMin (fun t => morsePhi a_morse (C.γ t)) 0 := by
            filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with t ht
            have htΓ : C.γ t ∈ Γ := (C.hmaps t ht).1
            have hconn_img : IsConnected (Subtype.val ⁻¹' (C.γ '' Set.Ioo (-C.eps) C.eps) : Set X) := by
              refine ⟨⟨pX, ⟨0, h0_Ioo, hC0⟩⟩, ?_⟩
              have hind : Topology.IsInducing (Subtype.val : X → Fin (n + 1) → ℝ) :=
                Topology.IsInducing.subtypeVal
              rw [← hind.isPreconnected_image]
              have himg : Subtype.val '' (Subtype.val ⁻¹' (C.γ '' Set.Ioo (-C.eps) C.eps) : Set X) =
                  C.γ '' Set.Ioo (-C.eps) C.eps := by
                ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
                  exists_eq_right]
                exact ⟨fun ⟨_, hz⟩ => hz, fun hz => by
                  obtain ⟨s, hs, rfl⟩ := hz; exact ⟨(C.hmaps s hs).1, s, hs, rfl⟩⟩
              rw [himg]
              exact ((isConnected_Ioo (by linarith [C.heps])).image C.γ C.continuousOn).isPreconnected
            have ht_cc : (⟨C.γ t, htΓ⟩ : X) ∈ connectedComponent x := by
              have hsub := hconn_img.subset_connectedComponent (x := pX) ⟨0, h0_Ioo, hC0⟩
              have hmem : (⟨C.γ t, htΓ⟩ : X) ∈ connectedComponent pX := hsub ⟨t, ht, rfl⟩
              rwa [← connectedComponent_eq hpX_cc] at hmem
            by_cases hleM : morsePhi a_morse (C.γ t) ≤ M0
            · rw [hC0]
              exact hp_min ⟨⟨⟨C.γ t, htΓ⟩, ht_cc, rfl⟩, htΓ.1, hleM⟩
            · push Not at hleM
              rw [hC0]
              exact le_trans hpK.2 (le_of_lt hleM)
          have hd0 : deriv (fun t => morsePhi a_morse (C.γ t)) 0 = 0 := hloc_min.deriv_eq_zero
          have hphi_fderiv : HasFDerivAt (morsePhi a_morse)
              (∑ j : Fin (n + 1), (gradMorsePhi0 pX.1 j - a_morse j) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) (C.γ 0) := by
            rw [hC0]; exact hasFDerivAt_morsePhi a_morse pX.1 (ne_of_gt pX.2.1)
          have hd_eval := hphi_fderiv.comp_hasDerivAt 0 (C.hderiv 0 h0_Ioo)
          have hval0 : (∑ j : Fin (n + 1), (gradMorsePhi0 pX.1 j - a_morse j) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) (C.γ' 0) = 0 := by
            have := hd_eval.deriv
            change deriv (fun t => morsePhi a_morse (C.γ t)) 0 = _ at this
            rw [hd0] at this
            exact this.symm
          obtain ⟨c0, hc0_pos, hc0_eq⟩ := C.horient 0 h0_Ioo
          rw [hC0] at hc0_eq
          have hdot0 : ∑ j : Fin (n + 1), (gradMorsePhi0 pX.1 j - a_morse j) * cofactorVec (J pX.1) j = 0 := by
            simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hc0_eq,
              Pi.smul_apply] at hval0
            have h1 : ∑ j : Fin (n + 1), (gradMorsePhi0 pX.1 j - a_morse j) * (c0 * cofactorVec (J pX.1) j) =
                c0 * ∑ j : Fin (n + 1), (gradMorsePhi0 pX.1 j - a_morse j) * cofactorVec (J pX.1) j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            rw [h1] at hval0
            exact (mul_eq_zero.mp hval0).resolve_left (ne_of_gt hc0_pos)
          rw [show Rfun pX.1 = _ from evalExpPoly_khovanskiiRPoly n q hq_le P' a_morse pX.1 (ne_of_gt pX.2.1),
            hdot0, mul_zero]
        have hp_mem : pX.1 ∈ P_crit := by
          have : pX.1 ∈ (P_crit : Set (Fin (n + 1) → ℝ)) := by
            rw [hP_crit_eq]; exact ⟨pX.2, hp_R0⟩
          exact this
        exact ⟨pX.1, hp_mem, pX.2, connectedComponent_eq hpX_cc⟩
      -- Step 9: Apply `card_sep_components_le` on X = Γ with F = F_+ ∪ F_-, P = P_crit, S_X = sol '' S!
      let F_all : Finset (Fin (n + 1) → ℝ) := F_pos ∪ F_neg
      have hF_all_sub : ∀ z ∈ F_all, z ∈ Γ := fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · have : z ∈ (F_pos : Set (Fin (n + 1) → ℝ)) := h1
          rw [hF_pos_eq] at this; exact this.1
        · have : z ∈ (F_neg : Set (Fin (n + 1) → ℝ)) := h2
          rw [hF_neg_eq] at this; exact this.1
      have hP_crit_sub : ∀ z ∈ P_crit, z ∈ Γ := fun z hz => by
        have : z ∈ (P_crit : Set (Fin (n + 1) → ℝ)) := hz
        rw [hP_crit_eq] at this; exact this.1
      let F_X : Finset X := F_all.attach.image fun z => ⟨z.1, hF_all_sub z.1 z.2⟩
      let P_X : Finset X := P_crit.attach.image fun z => ⟨z.1, hP_crit_sub z.1 z.2⟩
      let S_X : Finset X := (Finset.univ : Finset S).image fun a => ⟨sol a, hsol_Γ a⟩
      have hS_X_card : S_X.card = S.card := by
        change ((Finset.univ : Finset S).image (fun a : S => (⟨sol a, hsol_Γ a⟩ : X))).card = S.card
        rw [Finset.card_image_of_injective _ (fun a b h => hsol_inj (congr_arg Subtype.val h))]
        simp
      have hF_X_card : F_X.card ≤ F_pos.card + F_neg.card := by
        calc F_X.card ≤ F_all.attach.card := Finset.card_image_le
          _ = F_all.card := Finset.card_attach
          _ ≤ F_pos.card + F_neg.card := Finset.card_union_le _ _
      have hP_X_card : P_X.card ≤ P_crit.card := by
        calc P_X.card ≤ P_crit.attach.card := Finset.card_image_le
          _ = P_crit.card := Finset.card_attach
      have hdisj_X : Disjoint S_X F_X := by
        rw [Finset.disjoint_left]
        intro x hxS hxF
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxS
        obtain ⟨z, _, hzx⟩ := Finset.mem_image.mp hxF
        have hza : z.1 = sol a := congr_arg Subtype.val hzx
        have hlt := hη_lt a
        rcases Finset.mem_union.mp z.2 with h1 | h2
        · have : z.1 ∈ (F_pos : Set (Fin (n + 1) → ℝ)) := h1
          rw [hF_pos_eq] at this
          have hQ : Qfun (sol a) = η := hza ▸ this.2
          rw [hQ, abs_of_pos hη_pos] at hlt
          exact lt_irrefl _ hlt
        · have : z.1 ∈ (F_neg : Set (Fin (n + 1) → ℝ)) := h2
          rw [hF_neg_eq] at this
          have hQ : Qfun (sol a) = -η := hza ▸ this.2
          rw [hQ, abs_neg, abs_of_pos hη_pos] at hlt
          exact lt_irrefl _ hlt
      -- Every q ∈ F_X has arbitrarily small 1-manifold chart neighborhoods W with W \ {q} ⊆ W₁ ∪ W₂!
      have hW_X : ∀ q ∈ F_X, ∀ V : Set X, IsOpen V → q ∈ V →
          ∃ W : Set X, W ⊆ V ∧ IsOpen W ∧ q ∈ W ∧
            ∃ W₁ W₂ : Set X, W₁ ⊆ V ∧ W₂ ⊆ V ∧ IsConnected W₁ ∧ IsConnected W₂ ∧
              q ∉ W₁ ∧ q ∉ W₂ ∧ W \ {q} ⊆ W₁ ∪ W₂ := by
        intro q _ V hV_open hqV
        obtain ⟨W0, hW0_open, rfl⟩ := isOpen_induced_iff.mp hV_open
        obtain ⟨C, hC0, hCW_sub, hqW⟩ :=
          exists_oriented_chart U hU_open G hG_cd.contDiffOn J (fun z _ => hJ_deriv z)
            hJ_cont.continuousOn δ hregG q.1 q.2.1 q.2.2 W0 hW0_open hqV
        let W₁ : Set X := Subtype.val ⁻¹' (C.γ '' Set.Ioo (-C.eps) 0)
        let W₂ : Set X := Subtype.val ⁻¹' (C.γ '' Set.Ioo 0 C.eps)
        have hindX : Topology.IsInducing (Subtype.val : X → Fin (n + 1) → ℝ) :=
          Topology.IsInducing.subtypeVal
        refine ⟨Subtype.val ⁻¹' C.W, fun x hx => (hCW_sub hx).2,
          C.hW_open.preimage continuous_subtype_val, hqW, W₁, W₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro x ⟨t, ht, htx⟩
          have ht' : t ∈ Set.Ioo (-C.eps) C.eps := ⟨ht.1, lt_trans ht.2 C.heps⟩
          exact (hCW_sub (htx ▸ (C.hmaps t ht').2)).2
        · rintro x ⟨t, ht, htx⟩
          have ht' : t ∈ Set.Ioo (-C.eps) C.eps := ⟨lt_trans (neg_lt_zero.mpr C.heps) ht.1, ht.2⟩
          exact (hCW_sub (htx ▸ (C.hmaps t ht').2)).2
        · have ht0 : (-C.eps / 2) ∈ Set.Ioo (-C.eps) 0 := ⟨by linarith [C.heps], by linarith [C.heps]⟩
          have ht0' : (-C.eps / 2) ∈ Set.Ioo (-C.eps) C.eps := ⟨ht0.1, lt_trans ht0.2 C.heps⟩
          refine ⟨⟨⟨C.γ (-C.eps / 2), (C.hmaps _ ht0').1⟩, ⟨-C.eps / 2, ht0, rfl⟩⟩, ?_⟩
          rw [← hindX.isPreconnected_image]
          have himg : Subtype.val '' W₁ = C.γ '' Set.Ioo (-C.eps) 0 := by
            ext z; simp only [W₁, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hz⟩ => hz, fun ⟨t, ht, htz⟩ =>
              ⟨htz ▸ (C.hmaps t ⟨ht.1, lt_trans ht.2 C.heps⟩).1, t, ht, htz⟩⟩
          rw [himg]
          exact ((isConnected_Ioo (neg_lt_zero.mpr C.heps)).image C.γ
            (C.continuousOn.mono (fun t ht => ⟨ht.1, lt_trans ht.2 C.heps⟩))).isPreconnected
        · have ht0 : (C.eps / 2) ∈ Set.Ioo 0 C.eps := ⟨by linarith [C.heps], by linarith [C.heps]⟩
          have ht0' : (C.eps / 2) ∈ Set.Ioo (-C.eps) C.eps := ⟨lt_trans (neg_lt_zero.mpr C.heps) ht0.1, ht0.2⟩
          refine ⟨⟨⟨C.γ (C.eps / 2), (C.hmaps _ ht0').1⟩, ⟨C.eps / 2, ht0, rfl⟩⟩, ?_⟩
          rw [← hindX.isPreconnected_image]
          have himg : Subtype.val '' W₂ = C.γ '' Set.Ioo 0 C.eps := by
            ext z; simp only [W₂, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hz⟩ => hz, fun ⟨t, ht, htz⟩ =>
              ⟨htz ▸ (C.hmaps t ⟨lt_trans (neg_lt_zero.mpr C.heps) ht.1, ht.2⟩).1, t, ht, htz⟩⟩
          rw [himg]
          exact ((isConnected_Ioo C.heps).image C.γ
            (C.continuousOn.mono (fun t ht => ⟨lt_trans (neg_lt_zero.mpr C.heps) ht.1, ht.2⟩))).isPreconnected
        · rintro ⟨t, ht, htq⟩
          have ht0 : t = 0 := C.injOn ⟨ht.1, lt_trans ht.2 C.heps⟩ ⟨neg_lt_zero.mpr C.heps, C.heps⟩
            (htq.trans hC0.symm)
          linarith [ht.2]
        · rintro ⟨t, ht, htq⟩
          have ht0 : t = 0 := C.injOn ⟨lt_trans (neg_lt_zero.mpr C.heps) ht.1, ht.2⟩
            ⟨neg_lt_zero.mpr C.heps, C.heps⟩ (htq.trans hC0.symm)
          linarith [ht.1]
        · rintro x ⟨hxW, hxq⟩
          obtain ⟨t, ht, htx⟩ := C.hsurj x.1 ⟨x.2, hxW⟩
          rcases lt_trichotomy t 0 with hlt | rfl | hgt
          · exact Or.inl ⟨t, ⟨ht.1, hlt⟩, htx⟩
          · exact absurd (Subtype.ext (htx.symm.trans hC0)) hxq
          · exact Or.inr ⟨t, ⟨hgt, ht.2⟩, htx⟩
      -- No two distinct points of S_X lie in the same connected component of X \ F_X!
      have hS_sep : ∀ s₁ (hs₁ : s₁ ∈ S_X) s₂ (hs₂ : s₂ ∈ S_X),
          connectedComponent (⟨s₁, fun h => Finset.disjoint_left.mp hdisj_X hs₁ h⟩ :
            {x : X // x ∉ (F_X : Set X)}) =
          connectedComponent ⟨s₂, fun h => Finset.disjoint_left.mp hdisj_X hs₂ h⟩ →
          s₁ = s₂ := by
        intro s₁ hs₁ s₂ hs₂ hcc
        obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hs₁
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hs₂
        let X' := {x : X // x ∉ (F_X : Set X)}
        let p₁' : X' := ⟨⟨sol a₁, hsol_Γ a₁⟩, fun h => Finset.disjoint_left.mp hdisj_X hs₁ h⟩
        let p₂' : X' := ⟨⟨sol a₂, hsol_Γ a₂⟩, fun h => Finset.disjoint_left.mp hdisj_X hs₂ h⟩
        let D : Set (Fin (n + 1) → ℝ) := (fun x : X' => x.1.1) '' connectedComponent p₁'
        have hD_sub : D ⊆ Γ := by rintro _ ⟨y, _, rfl⟩; exact y.1.2
        have hD_conn : IsConnected D :=
          isConnected_connectedComponent.image (fun x : X' => x.1.1)
            (continuous_subtype_val.comp continuous_subtype_val).continuousOn
        -- D is open in Γ (connected component of open subspace X \ F_X of locally connected space X)!
        have hD_open : ∃ W_D : Set (Fin (n + 1) → ℝ), IsOpen W_D ∧ D = Γ ∩ W_D := by
          have hopen_FX : IsOpen {x : X | x ∉ (F_X : Set X)} := F_X.finite_toSet.isClosed.isOpen_compl
          haveI : LocallyConnectedSpace X' := IsOpen.locallyConnectedSpace hopen_FX
          have hcc_open : IsOpen (connectedComponent p₁') := isOpen_connectedComponent
          have hopen_in_X : IsOpen (Subtype.val '' connectedComponent p₁' : Set X) :=
            hopen_FX.isOpenMap_subtype_val _ hcc_open
          obtain ⟨W_D, hWD_open, hWD_eq⟩ := isOpen_induced_iff.mp hopen_in_X
          refine ⟨W_D, hWD_open, ?_⟩
          ext z
          constructor
          · rintro ⟨y, hycc, rfl⟩
            have hy_mem : y.1 ∈ Subtype.val ⁻¹' W_D := hWD_eq ▸ ⟨y, hycc, rfl⟩
            exact ⟨y.1.2, hy_mem⟩
          · rintro ⟨hzΓ, hzW⟩
            have hz_in : (⟨z, hzΓ⟩ : X) ∈ Subtype.val '' connectedComponent p₁' := hWD_eq.symm ▸ hzW
            obtain ⟨y, hycc, hyz⟩ := hz_in
            exact ⟨y, hycc, congr_arg Subtype.val hyz⟩
        -- Qfun never takes values η or -η on D!
        have hD_no_η : ∀ z ∈ D, Qfun z ≠ η ∧ Qfun z ≠ -η := by
          rintro _ ⟨y, _, rfl⟩
          constructor
          · intro hQ
            apply y.2
            have hy_mem : y.1.1 ∈ F_pos := by
              have : y.1.1 ∈ (F_pos : Set (Fin (n + 1) → ℝ)) := by
                rw [hF_pos_eq]; exact ⟨y.1.2, hQ⟩
              exact this
            exact Finset.mem_image.mpr ⟨⟨y.1.1, Finset.mem_union_left _ hy_mem⟩,
              Finset.mem_attach _ _, Subtype.ext rfl⟩
          · intro hQ
            apply y.2
            have hy_mem : y.1.1 ∈ F_neg := by
              have : y.1.1 ∈ (F_neg : Set (Fin (n + 1) → ℝ)) := by
                rw [hF_neg_eq]; exact ⟨y.1.2, hQ⟩
              exact this
            exact Finset.mem_image.mpr ⟨⟨y.1.1, Finset.mem_union_right _ hy_mem⟩,
              Finset.mem_attach _ _, Subtype.ext rfl⟩
        -- Since Qfun '' D is connected, contains Qfun (sol a₁) with |Qfun (sol a₁)| > η, and avoids ±η,
        -- either Qfun > 0 on all of D or Qfun < 0 on all of D!
        have hQ_conn : IsConnected (Qfun '' D) :=
          hD_conn.image Qfun (contDiff_evalExpPoly (n + 1) q hq_le Qpoly).continuous.continuousOn
        have hp₁_D : sol a₁ ∈ D := ⟨p₁', mem_connectedComponent, rfl⟩
        have hp₂_D : sol a₂ ∈ D := ⟨p₂', hcc ▸ mem_connectedComponent, rfl⟩
        have hsign : (∀ z ∈ D, 0 < Qfun z) ∨ (∀ z ∈ D, Qfun z < 0) := by
          rcases lt_or_gt_of_ne (hsol_Q a₁) with hneg | hpos
          · right
            have hlt_neg : Qfun (sol a₁) < -η := by
              have := hη_lt a₁; rw [abs_of_neg hneg] at this; linarith
            intro z hzD
            by_contra hge; push Not at hge
            have hmem_Icc : -η ∈ Set.Icc (Qfun (sol a₁)) (Qfun z) := ⟨le_of_lt hlt_neg, by linarith⟩
            have hsub := hQ_conn.isPreconnected.Icc_subset ⟨sol a₁, hp₁_D, rfl⟩ ⟨z, hzD, rfl⟩
            obtain ⟨w, hwD, hwQ⟩ := hsub hmem_Icc
            exact (hD_no_η w hwD).2 hwQ
          · left
            have hgt_pos : η < Qfun (sol a₁) := by
              have := hη_lt a₁; rw [abs_of_pos hpos] at this; linarith
            intro z hzD
            by_contra hle; push Not at hle
            have hmem_Icc : η ∈ Set.Icc (Qfun z) (Qfun (sol a₁)) := ⟨by linarith, le_of_lt hgt_pos⟩
            have hsub := hQ_conn.isPreconnected.Icc_subset ⟨z, hzD, rfl⟩ ⟨sol a₁, hp₁_D, rfl⟩
            obtain ⟨w, hwD, hwQ⟩ := hsub hmem_Icc
            exact (hD_no_η w hwD).1 hwQ
        -- Apply `injOn_of_pos_cofactor_deriv` to `htilde` (if Qfun > 0) or `-htilde` (if Qfun < 0)!
        have heq_sol : sol a₁ = sol a₂ := by
          rcases hsign with hpos | hneg
          · exact injOn_of_pos_cofactor_deriv U hU_open G hG_cd.contDiffOn J
              (fun z _ => hJ_deriv z) hJ_cont.continuousOn δ hregG D hD_sub hD_open hD_conn
              htilde ghtilde hhtilde_deriv
              (fun z hzD => by
                have h1 := hpos z hzD
                rw [hQ_eq_dot z (hD_sub hzD).1] at h1
                exact pos_of_mul_pos_right h1 (le_of_lt (hD_sub hzD).1))
              hp₁_D hp₂_D (by rw [hsol_h a₁, hsol_h a₂])
          · exact injOn_of_pos_cofactor_deriv U hU_open G hG_cd.contDiffOn J
              (fun z _ => hJ_deriv z) hJ_cont.continuousOn δ hregG D hD_sub hD_open hD_conn
              (fun z => -htilde z) (fun z j => -ghtilde z j)
              (fun z hzU => by
                refine (hhtilde_deriv z hzU).neg.congr_fderiv ?_
                apply ContinuousLinearMap.ext; intro v
                simp [Finset.sum_neg_distrib])
              (fun z hzD => by
                have h1 := hneg z hzD
                rw [hQ_eq_dot z (hD_sub hzD).1] at h1
                have h2 : ∑ j : Fin (n + 1), ghtilde z j * cofactorVec (J z) j < 0 :=
                  neg_of_mul_neg_right h1 (le_of_lt (hD_sub hzD).1)
                have h3 : ∑ j : Fin (n + 1), (-ghtilde z j) * cofactorVec (J z) j =
                    -(∑ j : Fin (n + 1), ghtilde z j * cofactorVec (J z) j) := by
                  simp [Finset.sum_neg_distrib]
                linarith)
              hp₁_D hp₂_D (by change -htilde (sol a₁) = -htilde (sol a₂); rw [hsol_h a₁, hsol_h a₂])
        exact Subtype.ext heq_sol
      -- Final inequality from `card_sep_components_le`!
      have hfinal := card_sep_components_le F_X.card F_X P_X S_X rfl
        (fun x => by
          obtain ⟨p, hpP, hpΓ, hcc⟩ := hP_meets x
          exact ⟨⟨p, hpΓ⟩, Finset.mem_image.mpr ⟨⟨p, hpP⟩, Finset.mem_attach _ _, rfl⟩, hcc⟩)
        hW_X hdisj_X hS_sep
      calc S.card = S_X.card := hS_X_card.symm
        _ ≤ P_X.card + F_X.card := hfinal
        _ ≤ P_crit.card + (F_pos.card + F_neg.card) := Nat.add_le_add hP_X_card hF_X_card
        _ ≤ khovanskiiBound' (n + 1) q (n * d + 4) +
            (khovanskiiBound' (n + 1) q (n * d + 1) + khovanskiiBound' (n + 1) q (n * d + 1)) :=
            Nat.add_le_add hP_crit_card (Nat.add_le_add hF_pos_card hF_neg_card)
        _ = khovanskiiBound' n (q + 1) d := by
            change _ = 2 * khovanskiiBound' (n + 1) q (n * d + 1) +
              khovanskiiBound' (n + 1) q (n * d + 4)
            ring

end FODecide.RealExp
