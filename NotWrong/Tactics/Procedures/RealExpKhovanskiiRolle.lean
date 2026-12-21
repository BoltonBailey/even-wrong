module

public import NotWrong.Tactics.Procedures.RealExpKhovanskii
public import NotWrong.Tactics.Procedures.RealExpSard
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Khovanskii–Rolle Finiteness Theorem for Exponential Polynomial Systems

This module proves **Khovanskii's Finiteness Theorem** (`khovanskii_nondeg_zeros`) for systems of
`n` exponential polynomials in `n` real variables involving `q ≤ n` exponentials `e^{x_0}, …, e^{x_{q-1}}`:
any such system of total degree `≤ d` has at most `khovanskiiBound n q d` non-degenerate real zeros.

The proof uses induction on `q`:
- Base case `q = 0`: `real_bezout_nondeg` from `RealExpKhovanskii.lean`.
- Inductive step `q → q + 1`: lift to `U = ℝ^n × (0, ∞)` via `G(x, y) = P(x, e^{x_0}, …, e^{x_{q-1}}, y)`
  and `h(x, y) = log y - x_q`, perturb by a regular value `δ` via `sard_measure_zero_on`, use oriented
  1-manifold IFT charts to show each connected component of `Γ \ ({Q = η} ∪ {Q = -η})` has at most one
  zero of `h`, and bound the connected components of `Γ` via the proper Morse function
  `φ_{a,b}(x, y) = ‖x‖² + y² + y⁻² - ⟨a, x⟩ - b y`.
-/

@[expose] public section

namespace FODecide.RealExp

open MvPolynomial MeasureTheory

/-! ## Section 1: Exponential Polynomial Systems, Derivatives, and Cofactor Vector Field -/

/-- Explicit computable Khovanskii bound on the number of non-degenerate real zeros of `n`
    exponential polynomials of total degree `≤ d` in `n` variables with `q` exponentials. -/
def khovanskiiBound : ℕ → ℕ → ℕ → ℕ
  | n, 0, d => (d + 1) ^ n
  | n, q + 1, d =>
      2 * khovanskiiBound (n + 1) q (n * d) + khovanskiiBound (n + 1) q (n * d + 4)

/-- Embed `x : Fin n → ℝ` into `Fin (n + q) → ℝ` by appending `Real.exp (x j)` for `j < q`. -/
noncomputable def expLift (n q : ℕ) (hq : q ≤ n) (x : Fin n → ℝ) : Fin (n + q) → ℝ :=
  Fin.append x (fun j : Fin q => Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hq⟩))

/-- Evaluate a polynomial `P ∈ ℝ[X_0..X_{n-1}, Y_0..Y_{q-1}]` at `(x, e^{x_0}, …, e^{x_{q-1}})`. -/
noncomputable def evalExpPoly (n q : ℕ) (hq : q ≤ n)
    (P : MvPolynomial (Fin (n + q)) ℝ) (x : Fin n → ℝ) : ℝ :=
  aeval (expLift n q hq x) P

/-- Evaluate a system of `m` exponential polynomials in `n` variables with `q ≤ n` exponentials. -/
noncomputable def evalExpSys (m n q : ℕ) (hq : q ≤ n)
    (P : Fin m → MvPolynomial (Fin (n + q)) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => evalExpPoly n q hq (P i) x

/-- Symbolic partial derivative of `P(x, e^{x_0}, …, e^{x_{q-1}})` with respect to `x_j`,
    represented as a polynomial in `ℝ[X_0..X_{n-1}, Y_0..Y_{q-1}]`:
    `∂P/∂X_j + (if j < q then Y_j * ∂P/∂Y_j else 0)`. -/
noncomputable def expPDeriv (n q : ℕ) (j : Fin n) (P : MvPolynomial (Fin (n + q)) ℝ) :
    MvPolynomial (Fin (n + q)) ℝ :=
  if h : j.1 < q then
    pderiv (Fin.castAdd q j) P +
      X (Fin.natAdd n ⟨j.1, h⟩) * pderiv (Fin.natAdd n ⟨j.1, h⟩) P
  else
    pderiv (Fin.castAdd q j) P

lemma totalDegree_pderiv_le {σ : Type*} (i : σ) (P : MvPolynomial σ ℝ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  have hne : (pderiv i P).coeff s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hne
  have hPne : P.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h0; simp [h0] at hne
  have hmem : s + Finsupp.single i 1 ∈ P.support := Finsupp.mem_support_iff.mpr hPne
  have hle : (s + Finsupp.single i 1).sum (fun _ k => k) ≤ P.totalDegree :=
    Finset.le_sup (f := fun m : σ →₀ ℕ => m.sum fun _ k => k) hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ k => k) = s.sum (fun _ k => k) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

lemma totalDegree_X_mul_pderiv_le {σ : Type*} (i : σ) (P : MvPolynomial σ ℝ) :
    (X i * pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  have hne : (X i * pderiv i P).coeff s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_X_mul'] at hne
  split_ifs at hne with hi
  · rw [MvPolynomial.coeff_pderiv] at hne
    have hs_eq : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
      ext j
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      · simp [hji]
    rw [hs_eq] at hne
    have hPne : P.coeff s ≠ 0 := by intro h0; simp [h0] at hne
    exact Finset.le_sup (f := fun m : σ →₀ ℕ => m.sum fun _ k => k)
      (Finsupp.mem_support_iff.mpr hPne)
  · exact absurd rfl hne

lemma totalDegree_expPDeriv_le (n q : ℕ) (j : Fin n) (P : MvPolynomial (Fin (n + q)) ℝ) :
    (expPDeriv n q j P).totalDegree ≤ P.totalDegree := by
  unfold expPDeriv
  split_ifs with h
  · exact (totalDegree_add _ _).trans
      (max_le (totalDegree_pderiv_le _ P) (totalDegree_X_mul_pderiv_le _ P))
  · exact totalDegree_pderiv_le _ P

lemma contDiff_expLift (n q : ℕ) (hq : q ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (expLift n q hq) := by
  rw [contDiff_pi]
  intro k
  unfold expLift
  by_cases hk : k.1 < n
  · have heq : (fun x : Fin n → ℝ =>
        Fin.append x (fun j : Fin q => Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hq⟩)) k) =
        fun x => x ⟨k.1, hk⟩ := by
      funext x
      have hk_eq : k = Fin.castAdd q ⟨k.1, hk⟩ := Fin.ext rfl
      conv_lhs => rw [hk_eq]
      rw [Fin.append_left]
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1, hk⟩).contDiff
  · have hq_lt : k.1 - n < q := by omega
    have heq : (fun x : Fin n → ℝ =>
        Fin.append x (fun j : Fin q => Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hq⟩)) k) =
        fun x => Real.exp (x ⟨k.1 - n, by omega⟩) := by
      funext x
      have hk_eq : k = Fin.natAdd n ⟨k.1 - n, hq_lt⟩ := Fin.ext (by simp; omega)
      conv_lhs => rw [hk_eq]
      rw [Fin.append_right]
    rw [heq]
    exact Real.contDiff_exp.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1 - n, by omega⟩).contDiff

lemma contDiff_evalExpPoly (n q : ℕ) (hq : q ≤ n) (P : MvPolynomial (Fin (n + q)) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalExpPoly n q hq P) :=
  (contDiff_aeval_real P).comp (contDiff_expLift n q hq)

lemma contDiff_evalExpSys (m n q : ℕ) (hq : q ≤ n)
    (P : Fin m → MvPolynomial (Fin (n + q)) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalExpSys m n q hq P) :=
  contDiff_pi.mpr fun i => contDiff_evalExpPoly n q hq (P i)

lemma hasFDerivAt_evalExpPoly (n q : ℕ) (hq : q ≤ n)
    (P : MvPolynomial (Fin (n + q)) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (evalExpPoly n q hq P)
      (∑ j : Fin n, evalExpPoly n q hq (expPDeriv n q j P) x •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
  have hlift : HasFDerivAt (expLift n q hq)
      (ContinuousLinearMap.pi fun k : Fin (n + q) =>
        if hk : k.1 < n then
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1, hk⟩
        else
          Real.exp (x ⟨k.1 - n, by omega⟩) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1 - n, by omega⟩) x := by
    rw [hasFDerivAt_pi]
    intro k
    unfold expLift
    split_ifs with hk
    · have heq : (fun y : Fin n → ℝ =>
          Fin.append y (fun j : Fin q => Real.exp (y ⟨j.1, lt_of_lt_of_le j.2 hq⟩)) k) =
          fun y => y ⟨k.1, hk⟩ := by
        funext y
        have hk_eq : k = Fin.castAdd q ⟨k.1, hk⟩ := Fin.ext rfl
        conv_lhs => rw [hk_eq]
        rw [Fin.append_left]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1, hk⟩).hasFDerivAt
    · have hq_lt : k.1 - n < q := by omega
      have heq : (fun y : Fin n → ℝ =>
          Fin.append y (fun j : Fin q => Real.exp (y ⟨j.1, lt_of_lt_of_le j.2 hq⟩)) k) =
          fun y => Real.exp (y ⟨k.1 - n, by omega⟩) := by
        funext y
        have hk_eq : k = Fin.natAdd n ⟨k.1 - n, hq_lt⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hk_eq]
        rw [Fin.append_right]
      rw [heq]
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
        ⟨k.1 - n, by omega⟩).hasFDerivAt (x := x)
      exact (Real.hasDerivAt_exp (x ⟨k.1 - n, by omega⟩)).comp_hasFDerivAt x hproj
  have hcomp := (hasFDerivAt_aeval_real P (expLift n q hq x)).comp x hlift
  have heq_fderiv :
      (∑ j : Fin n, evalExpPoly n q hq (expPDeriv n q j P) x •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) =
      (∑ j : Fin (n + q), aeval (expLift n q hq x) (pderiv j P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + q) => ℝ) j).comp
        (ContinuousLinearMap.pi fun k : Fin (n + q) =>
          if hk : k.1 < n then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1, hk⟩
          else
            Real.exp (x ⟨k.1 - n, by omega⟩) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1 - n, by omega⟩) := by
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.pi_apply, sum_apply, smul_apply, smul_eq_mul]
    have hrhs : ∑ k : Fin (n + q), aeval (expLift n q hq x) (pderiv k P) *
        (if hk : k.1 < n then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1, hk⟩
         else Real.exp (x ⟨k.1 - n, by omega⟩) •
           ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1 - n, by omega⟩) v =
        ∑ k : Fin (n + q), aeval (expLift n q hq x) (pderiv k P) *
          (if hk : k.1 < n then v ⟨k.1, hk⟩
           else Real.exp (x ⟨k.1 - n, by omega⟩) * v ⟨k.1 - n, by omega⟩) := by
      apply Finset.sum_congr rfl; intro k _
      split_ifs <;> simp
    rw [hrhs, Fin.sum_univ_add]
    have hleft : ∑ j : Fin n, aeval (expLift n q hq x) (pderiv (Fin.castAdd q j) P) *
        (if hk : (Fin.castAdd q j).1 < n then v ⟨(Fin.castAdd q j).1, hk⟩
         else Real.exp (x ⟨(Fin.castAdd q j).1 - n, by omega⟩) *
           v ⟨(Fin.castAdd q j).1 - n, by omega⟩) =
        ∑ j : Fin n, aeval (expLift n q hq x) (pderiv (Fin.castAdd q j) P) * v j := by
      apply Finset.sum_congr rfl; intro j _
      simp [j.2]
    have hright : ∑ j : Fin q, aeval (expLift n q hq x) (pderiv (Fin.natAdd n j) P) *
        (if hk : (Fin.natAdd n j).1 < n then v ⟨(Fin.natAdd n j).1, hk⟩
         else Real.exp (x ⟨(Fin.natAdd n j).1 - n, by omega⟩) *
           v ⟨(Fin.natAdd n j).1 - n, by omega⟩) =
        ∑ j : Fin q, aeval (expLift n q hq x) (pderiv (Fin.natAdd n j) P) *
          (Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hq⟩) * v ⟨j.1, lt_of_lt_of_le j.2 hq⟩) := by
      apply Finset.sum_congr rfl; intro j _
      have hnot : ¬ (n + j.1 < n) := by omega
      simp [Fin.natAdd, hnot]
    rw [hleft, hright]
    have hsplit : ∑ j : Fin n, evalExpPoly n q hq (expPDeriv n q j P) x * v j =
        (∑ j : Fin n, aeval (expLift n q hq x) (pderiv (Fin.castAdd q j) P) * v j) +
        (∑ j : Fin n, (if h : j.1 < q then
          aeval (expLift n q hq x) (pderiv (Fin.natAdd n ⟨j.1, h⟩) P) *
            (Real.exp (x j) * v j) else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      unfold evalExpPoly expPDeriv
      split_ifs with h
      · simp only [map_add, map_mul, aeval_X, expLift, Fin.append_right]
        ring
      · ring
    rw [hsplit]
    congr 1
    symm
    have hfilt : ∑ j : Fin n, (if h : j.1 < q then
          aeval (expLift n q hq x) (pderiv (Fin.natAdd n ⟨j.1, h⟩) P) *
            (Real.exp (x j) * v j) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < q),
          if h : j.1 < q then
            aeval (expLift n q hq x) (pderiv (Fin.natAdd n ⟨j.1, h⟩) P) *
              (Real.exp (x j) * v j) else 0 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hnot : ¬ j.1 < q := by simpa using hj
      simp [hnot]
    rw [hfilt]
    refine Finset.sum_bij (fun (j : Fin q) _ => (⟨j.1, lt_of_lt_of_le j.2 hq⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ heq; exact Fin.ext (congr_arg (Fin.val (n := n)) heq)
    · intro j hj
      have hjq : j.1 < q := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hjq⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [j.2]
  exact hcomp.congr_fderiv heq_fderiv.symm

/-- The Jacobian matrix of `evalExpSys m n q hq P` at `x`. -/
noncomputable def expSysJac (m n q : ℕ) (hq : q ≤ n)
    (P : Fin m → MvPolynomial (Fin (n + q)) ℝ) (x : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => evalExpPoly n q hq (expPDeriv n q j (P i)) x

lemma hasFDerivAt_evalExpSys (m n q : ℕ) (hq : q ≤ n)
    (P : Fin m → MvPolynomial (Fin (n + q)) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (evalExpSys m n q hq P)
      (Matrix.toLin' (expSysJac m n q hq P x)).toContinuousLinearMap x := by
  have hpi : HasFDerivAt (evalExpSys m n q hq P)
      (ContinuousLinearMap.pi fun i =>
        ∑ j : Fin n, evalExpPoly n q hq (expPDeriv n q j (P i)) x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
    rw [hasFDerivAt_pi]
    intro i
    exact hasFDerivAt_evalExpPoly n q hq (P i) x
  convert hpi using 1
  ext v i
  simp [expSysJac, Matrix.mulVec, dotProduct]

/-- For an `n × (n + 1)` matrix `M`, its **cofactor vector** `cofactorVec M : Fin (n + 1) → ℝ`,
    whose `j`-th entry is `(-1)^(n + j) * det (M with column j deleted)`.
    It satisfies `M.mulVec (cofactorVec M) = 0` and `dotProduct w (cofactorVec M) = det (M ⊞ w)`. -/
def cofactorVec {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℝ) : Fin (n + 1) → ℝ :=
  fun j => (-1 : ℝ) ^ (n + j.1) *
    (Matrix.of fun (i : Fin n) (k : Fin n) => M i (j.succAbove k)).det

/-- Stack an `n × (n + 1)` matrix `M` on top of a row vector `w : Fin (n + 1) → ℝ`. -/
def stackRow {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℝ) (w : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (w j) (fun i' => M i' j) i

lemma det_stackRow_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℝ)
    (w : Fin (n + 1) → ℝ) :
    (stackRow M w).det = ∑ j : Fin (n + 1), w j * cofactorVec M j := by
  rw [Matrix.det_succ_row (stackRow M w) (Fin.last n)]
  apply Finset.sum_congr rfl
  intro j _
  have hlast : stackRow M w (Fin.last n) j = w j := by
    simp [stackRow]
  rw [hlast]
  have hsub : (stackRow M w).submatrix (Fin.last n).succAbove j.succAbove =
      Matrix.of fun (i : Fin n) (k : Fin n) => M i (j.succAbove k) := by
    ext i k
    simp [stackRow, Matrix.submatrix, Fin.succAbove_last]
  rw [hsub]
  simp only [cofactorVec, Fin.val_last]
  ring

lemma mulVec_cofactorVec_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    M.mulVec (cofactorVec M) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hdet := det_stackRow_eq_dotProduct M (fun j => M i j)
  rw [← hdet]
  exact Matrix.det_zero_of_row_eq (i := Fin.castSucc i) (j := Fin.last n)
    (Fin.castSucc_ne_last i) (by ext k; simp [stackRow])

lemma cofactorVec_ne_zero_of_surjective {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℝ)
    (hsurj : Function.Surjective (Matrix.toLin' M)) :
    cofactorVec M ≠ 0 := by
  intro h0
  -- If cofactorVec M = 0, then for every w, det (stackRow M w) = 0!
  -- Yet M has rank n, so its n rows are linearly independent and extend to a basis of ℝ^{n+1}
  -- by some vector w, giving det (stackRow M w) ≠ 0!
  have hrow_li : LinearIndependent ℝ (fun i : Fin n => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨v, hv⟩ := hsurj (Pi.single i 1)
    have hcj : ∀ j : Fin (n + 1), ∑ r : Fin n, c r * M r j = 0 := fun j => by
      have := congr_fun hc j
      simpa [Finset.sum_apply, smul_eq_mul] using this
    have h1 : ∑ r : Fin n, c r * (M.mulVec v) r = 0 := by
      calc ∑ r : Fin n, c r * (M.mulVec v) r
          = ∑ r : Fin n, c r * (∑ j : Fin (n + 1), M r j * v j) := rfl
        _ = ∑ j : Fin (n + 1), (∑ r : Fin n, c r * M r j) * v j := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro r _; ring
        _ = 0 := by simp [hcj]
    have hv' : M.mulVec v = Pi.single i 1 := hv
    rw [hv', Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro r _ hri; simp [Pi.single_eq_of_ne hri]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hspan_ne_top : Submodule.span ℝ (Set.range (fun i : Fin n => M i)) ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (Fin (n + 1) → ℝ) = n := by
      have hcard := finrank_span_eq_card hrow_li
      rw [htop, finrank_top, Fintype.card_fin] at hcard
      exact hcard
    have h2 : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
    omega
  have hex : ∃ w : Fin (n + 1) → ℝ, w ∉ Submodule.span ℝ (Set.range (fun i : Fin n => M i)) := by
    by_contra hall
    push Not at hall
    exact hspan_ne_top (eq_top_iff.mpr fun w _ => hall w)
  obtain ⟨w, hw⟩ := hex
  have hli_all : LinearIndependent ℝ (fun i : Fin (n + 1) => stackRow M w i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlast0 : c (Fin.last n) = 0 := by
      by_contra hne
      have hmem : w ∈ Submodule.span ℝ (Set.range (fun i : Fin n => M i)) := by
        have hsum : (∑ i : Fin n, c (Fin.castSucc i) • M i) + c (Fin.last n) • w = 0 := by
          have h1 := hc
          rw [Fin.sum_univ_castSucc] at h1
          have hrow1 : ∀ i : Fin n, stackRow M w (Fin.castSucc i) = M i := fun i => by
            ext j; simp [stackRow]
          have hrow2 : stackRow M w (Fin.last n) = w := by ext j; simp [stackRow]
          simpa [hrow1, hrow2] using h1
        have hw_eq : w = ∑ i : Fin n, (-(c (Fin.last n))⁻¹ * c (Fin.castSucc i)) • M i := by
          have h1 : c (Fin.last n) • w = -(∑ i : Fin n, c (Fin.castSucc i) • M i) :=
            eq_neg_of_add_eq_zero_right hsum
          have h2 : w = (c (Fin.last n))⁻¹ • (c (Fin.last n) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          rw [h2, h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [smul_smul, neg_mul, neg_smul]
        rw [hw_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact hw hmem
    have hsum0 : ∑ i : Fin n, c (Fin.castSucc i) • M i = 0 := by
      have h1 := hc
      rw [Fin.sum_univ_castSucc, hlast0, zero_smul, add_zero] at h1
      have hrow1 : ∀ i : Fin n, stackRow M w (Fin.castSucc i) = M i := fun i => by
        ext j; simp [stackRow]
      simpa [hrow1] using h1
    intro i
    refine Fin.lastCases hlast0 (fun i' => ?_) i
    exact Fintype.linearIndependent_iff.mp hrow_li (fun k => c (Fin.castSucc k)) hsum0 i'
  have hdet_ne : (stackRow M w).det ≠ 0 := by
    let MT := Matrix.transpose (stackRow M w)
    have hker : LinearMap.ker (Matrix.toLin' MT) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hc
      have hsum : ∑ i : Fin (n + 1), c i • stackRow M w i = 0 := by
        ext j
        have hj := congr_fun hc j
        simp only [MT, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
        simpa [Finset.sum_apply, smul_eq_mul, mul_comm] using hj
      ext i
      exact Fintype.linearIndependent_iff.mp hli_all c hsum i
    have hinj : Function.Injective (Matrix.toLin' MT) := LinearMap.ker_eq_bot.mp hker
    have hbij : Function.Bijective (Matrix.toLin' MT) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hdetT : MT.det ≠ 0 := by
      let heq := LinearEquiv.ofBijective _ hbij
      have hmul : LinearMap.det (Matrix.toLin' MT) *
          LinearMap.det (heq.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp : (Matrix.toLin' MT).comp
            (heq.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) = LinearMap.id := by
          apply LinearMap.ext; intro v; exact heq.apply_symm_apply v
        rw [hcomp, LinearMap.det_id]
      have hdet_lin : LinearMap.det (Matrix.toLin' MT) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
      rwa [LinearMap.det_toLin'] at hdet_lin
    simpa [MT, Matrix.det_transpose] using hdetT
  have hdet_eq : (stackRow M w).det = 0 := by
    rw [det_stackRow_eq_dotProduct, h0]
    simp
  exact hdet_ne hdet_eq

/-! ## Section 2: Oriented 1-Manifold IFT Charts and Topological Component Counting -/

/-- Pure point-set topology lemma: if `X` is a locally connected topological space, `P` meets every
    connected component of `X`, every `q ∈ F` has arbitrarily small open neighborhoods `W` in `X`
    with `W \ {q}` covered by two connected subsets of `W \ {q}`, and no two distinct points of `S`
    lie in the same connected component of `X \ F`, then `S.card ≤ P.card + F.card`. -/
lemma card_sep_components_le :
    ∀ (k : ℕ) {X : Type} [TopologicalSpace X] [T1Space X] [LocallyConnectedSpace X]
      (F P S : Finset X), F.card = k →
      (∀ x : X, ∃ p ∈ P, connectedComponent x = connectedComponent p) →
      (∀ q ∈ F, ∀ U : Set X, IsOpen U → q ∈ U →
        ∃ W : Set X, W ⊆ U ∧ IsOpen W ∧ q ∈ W ∧
          ∃ W₁ W₂ : Set X, W₁ ⊆ U ∧ W₂ ⊆ U ∧ IsConnected W₁ ∧ IsConnected W₂ ∧
            q ∉ W₁ ∧ q ∉ W₂ ∧ W \ {q} ⊆ W₁ ∪ W₂) →
      (hdisj : Disjoint S F) →
      (∀ s₁ (hs₁ : s₁ ∈ S) s₂ (hs₂ : s₂ ∈ S),
        connectedComponent (⟨s₁, fun h => Finset.disjoint_left.mp hdisj hs₁ h⟩ :
          {x : X // x ∉ (F : Set X)}) =
        connectedComponent ⟨s₂, fun h => Finset.disjoint_left.mp hdisj hs₂ h⟩ →
        s₁ = s₂) →
      S.card ≤ P.card + F.card := by
  intro k
  induction k with
  | zero =>
      intro X _ _ _ F P S hFk hP _ hdisj hS
      classical
      have hFe : F = ∅ := Finset.card_eq_zero.mp hFk
      subst hFe
      choose f hfP hfcomp using fun s : S => hP s.1
      have hinj : Function.Injective f := by
        intro s₁ s₂ heq
        apply Subtype.ext
        apply hS s₁.1 s₁.2 s₂.1 s₂.2
        have hcc : connectedComponent s₁.1 = connectedComponent s₂.1 := by
          rw [hfcomp s₁, heq, ← hfcomp s₂]
        let e : X ≃ₜ {x : X // x ∉ ((∅ : Finset X) : Set X)} :=
          { toFun := fun x => ⟨x, by simp⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := continuous_id.subtype_mk (fun x => by simp)
            continuous_invFun := continuous_subtype_val }
        rw [connectedComponent_eq_iff_mem]
        have hmem : s₁.1 ∈ connectedComponent s₂.1 := hcc ▸ mem_connectedComponent
        have himg : e '' connectedComponent s₂.1 ⊆ connectedComponent (e s₂.1) :=
          (isConnected_connectedComponent.image e e.continuous.continuousOn).subset_connectedComponent
            ⟨s₂.1, mem_connectedComponent, rfl⟩
        exact himg ⟨s₁.1, hmem, rfl⟩
      have hle : Fintype.card S ≤ P.card := by
        calc Fintype.card S = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ P.card := Finset.card_le_card (fun p hp => by
              obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
              exact hfP s)
      simpa using hle
  | succ k ih =>
      intro X _ _ _ F P S hFk hP hW hdisj hS
      classical
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hqF⟩ := hFne
      let F' := F.erase q
      have hF_eq : F = insert q F' := (Finset.insert_erase hqF).symm
      have hqF' : q ∉ F' := Finset.notMem_erase q F
      have hF'_card : F'.card = k := by
        have := Finset.card_erase_add_one hqF
        dsimp [F']
        omega
      -- Restrict to the open locally connected subspace X' = {x : X // x ≠ q}
      let X' := ({x : X | x ≠ q} : Set X)
      have hopenX' : IsOpen {x : X | x ≠ q} := isOpen_compl_singleton
      have : LocallyConnectedSpace X' := IsOpen.locallyConnectedSpace hopenX'
      have hindX' : Topology.IsInducing (Subtype.val : X' → X) := Topology.IsInducing.subtypeVal
      obtain ⟨W, _, hW_open, hqW, W₁, W₂, _, _, hW₁_conn, hW₂_conn, hqW₁, hqW₂, hW_sub⟩ :=
        hW q hqF Set.univ isOpen_univ (Set.mem_univ q)
      obtain ⟨w₁, hw₁⟩ := hW₁_conn.nonempty
      obtain ⟨w₂, hw₂⟩ := hW₂_conn.nonempty
      have hw₁_ne : w₁ ≠ q := fun h => hqW₁ (h ▸ hw₁)
      have hw₂_ne : w₂ ≠ q := fun h => hqW₂ (h ▸ hw₂)
      have hcomp_meets : ∀ y : X', connectedComponent y.1 = connectedComponent q →
          connectedComponent y = connectedComponent (⟨w₁, hw₁_ne⟩ : X') ∨
          connectedComponent y = connectedComponent (⟨w₂, hw₂_ne⟩ : X') := by
        intro y hyq
        let D : Set X := Subtype.val '' connectedComponent y
        have hD_open : IsOpen D := hopenX'.isOpenMap_subtype_val _ isOpen_connectedComponent
        have hD_ne : D.Nonempty := ⟨y.1, y, mem_connectedComponent, rfl⟩
        have hD_sub_C : D ⊆ connectedComponent q := by
          rintro _ ⟨z, hz, rfl⟩
          have hz_conn : IsConnected D :=
            isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
          have hy_mem : y.1 ∈ D := ⟨y, mem_connectedComponent, rfl⟩
          have hsub := hz_conn.subset_connectedComponent hy_mem
          rw [hyq] at hsub
          exact hsub ⟨z, hz, rfl⟩
        have hD_meets_W : (D ∩ W).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hD_closed : IsClosed D := by
            rw [← closure_subset_iff_isClosed]
            intro z hz
            by_cases hzq : z = q
            · subst hzq
              exact absurd (mem_closure_iff.mp hz W hW_open hqW) (by
                rw [Set.not_nonempty_iff_eq_empty, Set.inter_comm]; exact hempty)
            · have hz' : (⟨z, hzq⟩ : X') ∈ closure (connectedComponent y) := by
                rw [mem_closure_iff]
                intro U hU hzU
                obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
                obtain ⟨x, hxV, hxD⟩ := mem_closure_iff.mp hz V hV_open hzU
                obtain ⟨x', hx'cc, rfl⟩ := hxD
                exact ⟨x', hxV, hx'cc⟩
              rw [isClosed_connectedComponent.closure_eq] at hz'
              exact ⟨⟨z, hzq⟩, hz', rfl⟩
          have hC_sub : connectedComponent q ⊆ D := by
            have h2 := (isConnected_connectedComponent (x := q)).2
            have hsub := h2 D Dᶜ hD_open hD_closed.isOpen_compl
              (fun z _ => em (z ∈ D)) (hD_ne.mono (Set.subset_inter hD_sub_C Set.Subset.rfl))
            by_contra hnot
            obtain ⟨z, hzC, hzD⟩ := Set.not_subset.mp hnot
            obtain ⟨u, _, huD, huDc⟩ := hsub ⟨z, hzC, hzD⟩
            exact huDc huD
          obtain ⟨z, _, hzq⟩ := hC_sub mem_connectedComponent
          exact z.2 hzq
        obtain ⟨x, hxD, hxW⟩ := hD_meets_W
        obtain ⟨x', hx'cc, rfl⟩ := hxD
        have hx_sub : x'.1 ∈ W₁ ∪ W₂ := hW_sub ⟨hxW, x'.2⟩
        rcases hx_sub with hxW₁ | hxW₂
        · left
          have hW₁_sub : (Subtype.val ⁻¹' W₁ : Set X') ⊆ connectedComponent (⟨w₁, hw₁_ne⟩ : X') := by
            have hconn : IsConnected (Subtype.val ⁻¹' W₁ : Set X') := by
              refine ⟨⟨⟨w₁, hw₁_ne⟩, hw₁⟩, ?_⟩
              rw [← hindX'.isPreconnected_image]
              have himg : Subtype.val '' (Subtype.val ⁻¹' W₁ : Set X') = W₁ := by
                ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
                  exists_eq_right]
                exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨fun h => hqW₁ (h ▸ hz), hz⟩⟩
              rw [himg]; exact hW₁_conn.isPreconnected
            exact hconn.subset_connectedComponent hw₁
          have h1 : connectedComponent (⟨w₁, hw₁_ne⟩ : X') = connectedComponent x' :=
            connectedComponent_eq (hW₁_sub hxW₁)
          have h2 : connectedComponent y = connectedComponent x' :=
            connectedComponent_eq hx'cc
          exact h2.trans h1.symm
        · right
          have hW₂_sub : (Subtype.val ⁻¹' W₂ : Set X') ⊆ connectedComponent (⟨w₂, hw₂_ne⟩ : X') := by
            have hconn : IsConnected (Subtype.val ⁻¹' W₂ : Set X') := by
              refine ⟨⟨⟨w₂, hw₂_ne⟩, hw₂⟩, ?_⟩
              rw [← hindX'.isPreconnected_image]
              have himg : Subtype.val '' (Subtype.val ⁻¹' W₂ : Set X') = W₂ := by
                ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
                  exists_eq_right]
                exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨fun h => hqW₂ (h ▸ hz), hz⟩⟩
              rw [himg]; exact hW₂_conn.isPreconnected
            exact hconn.subset_connectedComponent hw₂
          have h1 : connectedComponent (⟨w₂, hw₂_ne⟩ : X') = connectedComponent x' :=
            connectedComponent_eq (hW₂_sub hxW₂)
          have h2 : connectedComponent y = connectedComponent x' :=
            connectedComponent_eq hx'cc
          exact h2.trans h1.symm
      have hexP' : ∃ P' : Finset X', P'.card ≤ P.card + 1 ∧
          ∀ y : X', ∃ p' ∈ P', connectedComponent y = connectedComponent p' := by
        let fP0 : {x // x ∈ P.erase q} → X' := fun p => ⟨p.1, (Finset.mem_erase.mp p.2).1⟩
        let P0 : Finset X' := (P.erase q).attach.image fP0
        have hfP0_inj : Function.Injective fP0 := fun a b h =>
          Subtype.ext (congr_arg (Subtype.val : X' → X) h)
        have hP0_card : P0.card = (P.erase q).card := by
          change ((P.erase q).attach.image fP0).card = (P.erase q).card
          rw [Finset.card_image_of_injective (P.erase q).attach hfP0_inj, Finset.card_attach]
        have hlift_other : ∀ y : X', connectedComponent y.1 ≠ connectedComponent q →
            ∃ p' ∈ P0, connectedComponent y = connectedComponent p' := by
          intro y hyq
          obtain ⟨p, hpP, hyp⟩ := hP y.1
          have hpq : p ≠ q := fun h => hyq (hyp.trans (by rw [h]))
          refine ⟨⟨p, hpq⟩, Finset.mem_image.mpr ⟨⟨p, Finset.mem_erase.mpr ⟨hpq, hpP⟩⟩,
            Finset.mem_attach _ _, rfl⟩, ?_⟩
          have hC_no_q : q ∉ connectedComponent y.1 := fun h => hyq (connectedComponent_eq h)
          have hpre_conn : IsConnected (Subtype.val ⁻¹' connectedComponent y.1 : Set X') := by
            refine ⟨⟨y, mem_connectedComponent⟩, ?_⟩
            rw [← hindX'.isPreconnected_image]
            have himg : Subtype.val '' (Subtype.val ⁻¹' connectedComponent y.1 : Set X') =
                connectedComponent y.1 := by
              ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists,
                exists_and_right, exists_eq_right]
              exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨fun h => hC_no_q (h ▸ hz), hz⟩⟩
            rw [himg]; exact isConnected_connectedComponent.isPreconnected
          have hp_mem : (⟨p, hpq⟩ : X') ∈ (Subtype.val ⁻¹' connectedComponent y.1 : Set X') :=
            hyp.symm ▸ mem_connectedComponent
          have hy_mem : y ∈ (Subtype.val ⁻¹' connectedComponent y.1 : Set X') :=
            mem_connectedComponent
          exact connectedComponent_eq (hpre_conn.subset_connectedComponent hy_mem hp_mem)
        by_cases hqP : q ∈ P
        · refine ⟨insert ⟨w₁, hw₁_ne⟩ (insert ⟨w₂, hw₂_ne⟩ P0), ?_, ?_⟩
          · have h1 : (P.erase q).card + 1 = P.card := Finset.card_erase_add_one hqP
            calc (insert (⟨w₁, hw₁_ne⟩ : X') (insert ⟨w₂, hw₂_ne⟩ P0)).card
                ≤ (insert (⟨w₂, hw₂_ne⟩ : X') P0).card + 1 := Finset.card_insert_le _ _
              _ ≤ P0.card + 1 + 1 := by linarith [Finset.card_insert_le (⟨w₂, hw₂_ne⟩ : X') P0]
              _ = P.card + 1 := by omega
          · intro y
            by_cases hyq : connectedComponent y.1 = connectedComponent q
            · rcases hcomp_meets y hyq with h1 | h2
              · exact ⟨⟨w₁, hw₁_ne⟩, Finset.mem_insert_self _ _, h1⟩
              · exact ⟨⟨w₂, hw₂_ne⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h2⟩
            · obtain ⟨p', hp', hcc⟩ := hlift_other y hyq
              exact ⟨p', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'), hcc⟩
        · obtain ⟨p₀, hp₀P, hqp₀⟩ := hP q
          have hp₀q : p₀ ≠ q := fun h => hqP (h ▸ hp₀P)
          have hp₀_mem : (⟨p₀, hp₀q⟩ : X') ∈ P0 :=
            Finset.mem_image.mpr ⟨⟨p₀, Finset.mem_erase.mpr ⟨hp₀q, hp₀P⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          rcases hcomp_meets ⟨p₀, hp₀q⟩ hqp₀.symm with h1 | h2
          · refine ⟨insert ⟨w₂, hw₂_ne⟩ P0, ?_, ?_⟩
            · calc (insert (⟨w₂, hw₂_ne⟩ : X') P0).card
                  ≤ P0.card + 1 := Finset.card_insert_le _ _
                _ = (P.erase q).card + 1 := by rw [hP0_card]
                _ ≤ P.card + 1 := by linarith [Finset.card_erase_le (a := q) (s := P)]
            · intro y
              by_cases hyq : connectedComponent y.1 = connectedComponent q
              · rcases hcomp_meets y hyq with hy1 | hy2
                · exact ⟨⟨p₀, hp₀q⟩, Finset.mem_insert_of_mem hp₀_mem, hy1.trans h1.symm⟩
                · exact ⟨⟨w₂, hw₂_ne⟩, Finset.mem_insert_self _ _, hy2⟩
              · obtain ⟨p', hp', hcc⟩ := hlift_other y hyq
                exact ⟨p', Finset.mem_insert_of_mem hp', hcc⟩
          · refine ⟨insert ⟨w₁, hw₁_ne⟩ P0, ?_, ?_⟩
            · calc (insert (⟨w₁, hw₁_ne⟩ : X') P0).card
                  ≤ P0.card + 1 := Finset.card_insert_le _ _
                _ = (P.erase q).card + 1 := by rw [hP0_card]
                _ ≤ P.card + 1 := by linarith [Finset.card_erase_le (a := q) (s := P)]
            · intro y
              by_cases hyq : connectedComponent y.1 = connectedComponent q
              · rcases hcomp_meets y hyq with hy1 | hy2
                · exact ⟨⟨w₁, hw₁_ne⟩, Finset.mem_insert_self _ _, hy1⟩
                · exact ⟨⟨p₀, hp₀q⟩, Finset.mem_insert_of_mem hp₀_mem, hy2.trans h2.symm⟩
              · obtain ⟨p', hp', hcc⟩ := hlift_other y hyq
                exact ⟨p', Finset.mem_insert_of_mem hp', hcc⟩
      obtain ⟨P', hP'_card, hP'_cov⟩ := hexP'
      let fF'' : {x // x ∈ F'} → X' := fun x => ⟨x.1, fun h => hqF' (h ▸ x.2)⟩
      let fS' : {x // x ∈ S} → X' := fun s =>
        ⟨s.1, fun h => Finset.disjoint_left.mp hdisj s.2 (h ▸ hqF)⟩
      let F'' : Finset X' := F'.attach.image fF''
      let S' : Finset X' := S.attach.image fS'
      have hfF''_inj : Function.Injective fF'' := fun a b h =>
        Subtype.ext (congr_arg (Subtype.val : X' → X) h)
      have hfS'_inj : Function.Injective fS' := fun a b h =>
        Subtype.ext (congr_arg (Subtype.val : X' → X) h)
      have hF''_card : F''.card = k := by
        change (F'.attach.image fF'').card = k
        rw [Finset.card_image_of_injective F'.attach hfF''_inj, Finset.card_attach, hF'_card]
      have hS'_card : S'.card = S.card := by
        change (S.attach.image fS').card = S.card
        rw [Finset.card_image_of_injective S.attach hfS'_inj, Finset.card_attach]
      have hdisj' : Disjoint S' F'' := by
        rw [Finset.disjoint_left]
        intro x hxS hxF
        obtain ⟨s, _, hsx⟩ := Finset.mem_image.mp hxS
        obtain ⟨f, _, hfx⟩ := Finset.mem_image.mp hxF
        have hsf : s.1 = f.1 := congr_arg Subtype.val (hsx.trans hfx.symm)
        exact Finset.disjoint_left.mp hdisj s.2 (hsf ▸ Finset.mem_of_mem_erase f.2)
      have hW' : ∀ r ∈ F'', ∀ U' : Set X', IsOpen U' → r ∈ U' →
          ∃ W' : Set X', W' ⊆ U' ∧ IsOpen W' ∧ r ∈ W' ∧
            ∃ W₁' W₂' : Set X', W₁' ⊆ U' ∧ W₂' ⊆ U' ∧ IsConnected W₁' ∧ IsConnected W₂' ∧
              r ∉ W₁' ∧ r ∉ W₂' ∧ W' \ {r} ⊆ W₁' ∪ W₂' := by
        intro r hr U' hU'_open hrU'
        obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hr
        let U : Set X := Subtype.val '' U'
        have hU_open : IsOpen U := hopenX'.isOpenMap_subtype_val U' hU'_open
        have hrU : r0.1 ∈ U := ⟨⟨r0.1, _⟩, hrU', rfl⟩
        obtain ⟨Wr, hWrU, hWr_open, hrWr, A₁, A₂, hA₁U, hA₂U, hA₁, hA₂, hrA₁, hrA₂, hWr_sub⟩ :=
          hW r0.1 (Finset.mem_of_mem_erase r0.2) U hU_open hrU
        refine ⟨Subtype.val ⁻¹' Wr, ?_, hWr_open.preimage continuous_subtype_val, hrWr,
          Subtype.val ⁻¹' A₁, Subtype.val ⁻¹' A₂, ?_, ?_, ?_, ?_, hrA₁, hrA₂, ?_⟩
        · intro x hx
          obtain ⟨y, hyU', hyx⟩ := hWrU hx
          rwa [← Subtype.ext hyx]
        · intro x hx
          obtain ⟨y, hyU', hyx⟩ := hA₁U hx
          rwa [← Subtype.ext hyx]
        · intro x hx
          obtain ⟨y, hyU', hyx⟩ := hA₂U hx
          rwa [← Subtype.ext hyx]
        · obtain ⟨a₁, ha₁⟩ := hA₁.nonempty
          obtain ⟨y₁, _, hy₁⟩ := hA₁U ha₁
          refine ⟨⟨y₁, show y₁.1 ∈ A₁ from hy₁ ▸ ha₁⟩, ?_⟩
          rw [← hindX'.isPreconnected_image]
          have himg : Subtype.val '' (Subtype.val ⁻¹' A₁ : Set X') = A₁ := by
            ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hz⟩ => hz, fun hz => by
              obtain ⟨y, _, hyz⟩ := hA₁U hz; exact ⟨hyz ▸ y.2, hz⟩⟩
          rw [himg]; exact hA₁.isPreconnected
        · obtain ⟨a₂, ha₂⟩ := hA₂.nonempty
          obtain ⟨y₂, _, hy₂⟩ := hA₂U ha₂
          refine ⟨⟨y₂, show y₂.1 ∈ A₂ from hy₂ ▸ ha₂⟩, ?_⟩
          rw [← hindX'.isPreconnected_image]
          have himg : Subtype.val '' (Subtype.val ⁻¹' A₂ : Set X') = A₂ := by
            ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hz⟩ => hz, fun hz => by
              obtain ⟨y, _, hyz⟩ := hA₂U hz; exact ⟨hyz ▸ y.2, hz⟩⟩
          rw [himg]; exact hA₂.isPreconnected
        · intro x ⟨hxW, hxr⟩
          have hxne : x.1 ≠ r0.1 := fun h => hxr (Subtype.ext h)
          exact hWr_sub ⟨hxW, hxne⟩
      have hih := ih F'' P' S' hF''_card hP'_cov hW' hdisj'
        (fun s₁ hs₁ s₂ hs₂ hcc => by
          obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hs₁
          obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hs₂
          apply Subtype.ext
          apply hS a₁.1 a₁.2 a₂.1 a₂.2
          let e : {x : X' // x ∉ (F'' : Set X')} ≃ₜ
              {x : X // x ∉ (F : Set X)} :=
            { toFun := fun x => ⟨x.1.1, fun hf => by
                by_cases hxq : x.1.1 = q
                · exact x.1.2 hxq
                · exact x.2 (Finset.mem_image.mpr
                    ⟨⟨x.1.1, Finset.mem_erase.mpr ⟨hxq, hf⟩⟩, Finset.mem_attach _ _, rfl⟩)⟩
              invFun := fun x => ⟨⟨x.1, fun h => x.2 (h ▸ hqF)⟩, fun hf => by
                obtain ⟨f, _, hfx⟩ := Finset.mem_image.mp hf
                exact x.2 (congr_arg Subtype.val hfx ▸ Finset.mem_of_mem_erase f.2)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
              continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
          rw [connectedComponent_eq_iff_mem]
          let p₁ : {x : X' // x ∉ (F'' : Set X')} :=
            ⟨fS' a₁, fun h => Finset.disjoint_left.mp hdisj' hs₁ h⟩
          let p₂ : {x : X' // x ∉ (F'' : Set X')} :=
            ⟨fS' a₂, fun h => Finset.disjoint_left.mp hdisj' hs₂ h⟩
          have hmem : p₁ ∈ connectedComponent p₂ := hcc ▸ mem_connectedComponent
          have himg := (isConnected_connectedComponent (x := p₂)).image e e.continuous.continuousOn
          have hsub := himg.subset_connectedComponent ⟨p₂, mem_connectedComponent, rfl⟩
          exact hsub ⟨p₁, hmem, rfl⟩)
      omega

/-! ## Section 3: Oriented 1-Manifold Charts and Monotone Uniqueness on Regular Level Sets -/

/-- An oriented smooth chart on a regular level set `Γ = {p ∈ U | G p = δ}` of a `C^∞` map
    `G : ℝ^{n+1} → ℝ^n` with Jacobian `J` and cofactor vector field `V p = cofactorVec (J p)`. -/
structure OrientedChart {n : ℕ} (Γ : Set (Fin (n + 1) → ℝ))
    (J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ) where
  eps : ℝ
  heps : 0 < eps
  γ : ℝ → (Fin (n + 1) → ℝ)
  γ' : ℝ → (Fin (n + 1) → ℝ)
  j0 : Fin (n + 1)
  sgn : ℝ
  hsgn : sgn = 1 ∨ sgn = -1
  p0 : Fin (n + 1) → ℝ
  W : Set (Fin (n + 1) → ℝ)
  hW_open : IsOpen W
  hmaps : ∀ t ∈ Set.Ioo (-eps) eps, γ t ∈ Γ ∩ W
  hsurj : ∀ x ∈ Γ ∩ W, ∃ t ∈ Set.Ioo (-eps) eps, γ t = x
  hleft : ∀ t ∈ Set.Ioo (-eps) eps, sgn * (γ t j0 - p0 j0) = t
  hderiv : ∀ t ∈ Set.Ioo (-eps) eps, HasDerivAt γ (γ' t) t
  horient : ∀ t ∈ Set.Ioo (-eps) eps, ∃ c : ℝ, 0 < c ∧ γ' t = c • cofactorVec (J (γ t))
  hcof_pos : ∀ t ∈ Set.Ioo (-eps) eps, 0 < sgn * cofactorVec (J (γ t)) j0

lemma OrientedChart.continuousOn {n : ℕ} {Γ : Set (Fin (n + 1) → ℝ)}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (C : OrientedChart Γ J) : ContinuousOn C.γ (Set.Ioo (-C.eps) C.eps) :=
  fun t ht => (C.hderiv t ht).continuousAt.continuousWithinAt

lemma OrientedChart.injOn {n : ℕ} {Γ : Set (Fin (n + 1) → ℝ)}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (C : OrientedChart Γ J) : Set.InjOn C.γ (Set.Ioo (-C.eps) C.eps) := by
  intro s hs t ht heq
  rw [← C.hleft s hs, ← C.hleft t ht, heq]

/-- Kernel of a surjective `n × (n + 1)` matrix `M` is spanned by `cofactorVec M`. -/
lemma ker_eq_span_cofactorVec {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℝ)
    (hsurj : Function.Surjective (Matrix.toLin' M)) (v : Fin (n + 1) → ℝ)
    (hv : M.mulVec v = 0) :
    ∃ c : ℝ, v = c • cofactorVec M := by
  have hne : cofactorVec M ≠ 0 := cofactorVec_ne_zero_of_surjective M hsurj
  have hmem_v : v ∈ LinearMap.ker (Matrix.toLin' M) := hv
  have hmem_c : cofactorVec M ∈ LinearMap.ker (Matrix.toLin' M) := mulVec_cofactorVec_eq_zero M
  have hrank : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
    have hrange : LinearMap.range (Matrix.toLin' M) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top] at hrn
    simp only [Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  -- Any two vectors in a 1-dimensional space with the second nonzero are proportional!
  let b : Fin 1 → LinearMap.ker (Matrix.toLin' M) := fun _ => ⟨cofactorVec M, hmem_c⟩
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 • cofactorVec M = 0 := by
      have := congr_arg Subtype.val hg
      simpa [b] using this
    rcases smul_eq_zero.mp h0 with hg0 | hcv0
    · fin_cases i; exact hg0
    · exact absurd hcv0 hne
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hrank]
  have hv_span : (⟨v, hmem_v⟩ : LinearMap.ker (Matrix.toLin' M)) ∈ Submodule.span ℝ (Set.range b) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
  obtain ⟨c, hc⟩ := hv_span
  refine ⟨c 0, ?_⟩
  have := congr_arg Subtype.val hc
  simpa [b] using this.symm

/-- Existence of an oriented 1-manifold IFT chart around any point `p ∈ Γ ∩ W0` where
    `Γ = {x ∈ U | G x = δ}` and `G` is `C^∞` on open `U` with surjective Jacobian at every point of `Γ`. -/
lemma exists_oriented_chart {n : ℕ} (U : Set (Fin (n + 1) → ℝ)) (hU : IsOpen U)
    (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ)
    (hJ : ∀ x ∈ U, HasFDerivAt G (Matrix.toLin' (J x)).toContinuousLinearMap x)
    (hJ_cont : ContinuousOn J U)
    (δ : Fin n → ℝ)
    (hreg : ∀ x ∈ U, G x = δ → Function.Surjective (Matrix.toLin' (J x)))
    (p : Fin (n + 1) → ℝ) (hpU : p ∈ U) (hpG : G p = δ)
    (W0 : Set (Fin (n + 1) → ℝ)) (hW0_open : IsOpen W0) (hpW0 : p ∈ W0) :
    ∃ C : OrientedChart {x ∈ U | G x = δ} J,
      C.γ 0 = p ∧ C.W ⊆ U ∩ W0 ∧ p ∈ C.W := by
  -- Pick coordinate j0 where cofactorVec (J p) j0 ≠ 0
  have hcof_ne : cofactorVec (J p) ≠ 0 := cofactorVec_ne_zero_of_surjective (J p) (hreg p hpU hpG)
  have hex_j0 : ∃ j0 : Fin (n + 1), cofactorVec (J p) j0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hcof_ne (funext hall)
  obtain ⟨j0, hj0⟩ := hex_j0
  let sgn : ℝ := if 0 < cofactorVec (J p) j0 then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by unfold sgn; split_ifs <;> simp
  have hsgn_pos : 0 < sgn * cofactorVec (J p) j0 := by
    unfold sgn
    split_ifs with h
    · simpa using h
    · have hlt : cofactorVec (J p) j0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hj0
      linarith
  -- Define Φ : ℝ^{n+1} → ℝ × ℝ^n by Φ x = (sgn * (x j0 - p j0), G x - δ)
  let Φ : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ) := fun x => (sgn * (x j0 - p j0), G x - δ)
  have hΦ_at : ContDiffAt ℝ 1 Φ p := by
    have h1 : ContDiffAt ℝ 1 (fun x : Fin (n + 1) → ℝ => sgn * (x j0 - p j0)) p :=
      contDiffAt_const.mul (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        j0).contDiff.contDiffAt).sub contDiffAt_const)
    have h2 : ContDiffAt ℝ 1 (fun x : Fin (n + 1) → ℝ => G x - δ) p :=
      ((hG.contDiffAt (hU.mem_nhds hpU)).of_le (by simp)).sub contDiffAt_const
    exact h1.prodMk h2
  -- Derivative of Φ at p is L v = (sgn * v j0, (J p).mulVec v), which is invertible!
  let L_lin : (Fin (n + 1) → ℝ) →ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
    { toFun := fun v => (sgn * v j0, (J p).mulVec v)
      map_add' := fun u v => by
        ext
        · simp [mul_add]
        · simp [Matrix.mulVec_add]
      map_smul' := fun r v => by
        ext
        · simp [smul_eq_mul]; ring
        · simp [Matrix.mulVec_smul] }
  have hL_inj : Function.Injective L_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv1 : sgn * v j0 = 0 := congr_arg Prod.fst hv
    have hv2 : (J p).mulVec v = 0 := congr_arg Prod.snd hv
    obtain ⟨c, rfl⟩ := ker_eq_span_cofactorVec (J p) (hreg p hpU hpG) v hv2
    have hcs : c * (sgn * cofactorVec (J p) j0) = 0 := by
      have : sgn * (c * cofactorVec (J p) j0) = 0 := hv1
      linarith
    have hc0 : c = 0 := (mul_eq_zero.mp hcs).resolve_right (ne_of_gt hsgn_pos)
    simp [hc0]
  have hL_bij : Function.Bijective L_lin := by
    refine ⟨hL_inj, ?_⟩
    -- Same finrank (n + 1) on both sides!
    have hfin : Module.finrank ℝ (Fin (n + 1) → ℝ) = Module.finrank ℝ (ℝ × (Fin n → ℝ)) := by
      simp [Module.finrank_prod, Module.finrank_pi, add_comm]
    have hrank := LinearMap.finrank_range_add_finrank_ker L_lin
    have hker0 : LinearMap.ker L_lin = ⊥ := LinearMap.ker_eq_bot.mpr hL_inj
    rw [hker0, finrank_bot, add_zero] at hrank
    have htop : LinearMap.range L_lin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrank.trans hfin)
    exact LinearMap.range_eq_top.mp htop
  let eΦ : (Fin (n + 1) → ℝ) ≃L[ℝ] (ℝ × (Fin n → ℝ)) :=
    (LinearEquiv.ofBijective L_lin hL_bij).toContinuousLinearEquiv
  have hΦ_deriv : HasFDerivAt Φ (eΦ : (Fin (n + 1) → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ))) p := by
    have h1 : HasFDerivAt (fun x : Fin (n + 1) → ℝ => sgn * (x j0 - p j0))
        (sgn • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j0) p := by
      have hpj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j0).hasFDerivAt
        (x := p)
      have hsub := hpj.sub_const (p j0)
      simpa using hsub.const_mul sgn
    have h2 : HasFDerivAt (fun x : Fin (n + 1) → ℝ => G x - δ)
        (Matrix.toLin' (J p)).toContinuousLinearMap p := (hJ p hpU).sub_const δ
    have hprod := h1.prodMk h2
    refine hprod.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    apply Prod.ext
    · simp [eΦ, L_lin]
    · simp [eΦ, L_lin]
  have hΦ_strict : HasStrictFDerivAt Φ (eΦ : (Fin (n + 1) → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ))) p :=
    hΦ_at.hasStrictFDerivAt hΦ_deriv one_ne_zero
  let Ψ := hΦ_at.localInverse hΦ_deriv one_ne_zero
  have hΦp : Φ p = (0, 0) := by simp [Φ, hpG]
  have hΨ_cd : ContDiffAt ℝ 1 Ψ (0, (0 : Fin n → ℝ)) := by
    rw [← hΦp]; exact hΦ_at.to_localInverse hΦ_deriv one_ne_zero
  have hΨ0 : Ψ (0, (0 : Fin n → ℝ)) = p := by
    rw [← hΦp]; exact hΦ_at.localInverse_apply_image hΦ_deriv one_ne_zero
  have hri : ∀ᶠ q in nhds (0, (0 : Fin n → ℝ)), Φ (Ψ q) = q := by
    rw [← hΦp]; exact hΦ_strict.eventually_right_inverse
  have hli : ∀ᶠ x in nhds p, Ψ (Φ x) = x := hΦ_strict.eventually_left_inverse
  -- Open neighborhood V_loc ⊆ U ∩ W0 of p on which Ψ (Φ x) = x and sgn * cofactorVec (J x) j0 > 0
  have hV_open_mem : {x | x ∈ U ∩ W0 ∧ Ψ (Φ x) = x ∧ 0 < sgn * cofactorVec (J x) j0} ∈ nhds p := by
    have h1 : U ∩ W0 ∈ nhds p := (hU.inter hW0_open).mem_nhds ⟨hpU, hpW0⟩
    have h2 : {x | 0 < sgn * cofactorVec (J x) j0} ∈ nhds p := by
      have hcof_cont : ContinuousAt (fun x => sgn * cofactorVec (J x) j0) p := by
        refine continuousAt_const.mul ?_
        have hJ_at : ContinuousAt J p := hJ_cont.continuousAt (hU.mem_nhds hpU)
        have hdet_cont : Continuous (fun M : Matrix (Fin n) (Fin (n + 1)) ℝ => cofactorVec M j0) := by
          unfold cofactorVec
          refine continuous_const.mul ?_
          simp_rw [Matrix.det_apply]
          have hsum_cont : ∀ (s : Finset (Equiv.Perm (Fin n))),
              Continuous (fun M : Matrix (Fin n) (Fin (n + 1)) ℝ =>
                ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) (j0.succAbove i)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert σ s hσ ih =>
                simp_rw [Finset.sum_insert hσ]
                refine (continuous_const.smul ?_).add ih
                have hprod_cont : ∀ (t : Finset (Fin n)),
                    Continuous (fun M : Matrix (Fin n) (Fin (n + 1)) ℝ =>
                      ∏ i ∈ t, M (σ i) (j0.succAbove i)) := by
                  intro t
                  induction t using Finset.induction_on with
                  | empty => simpa using continuous_const
                  | @insert i t hi iht =>
                      simp_rw [Finset.prod_insert hi]
                      have hcent : Continuous (fun M : Matrix (Fin n) (Fin (n + 1)) ℝ =>
                          M (σ i) (j0.succAbove i)) :=
                        (continuous_apply (j0.succAbove i)).comp (continuous_apply (σ i))
                      exact hcent.mul iht
                exact hprod_cont Finset.univ
          exact hsum_cont Finset.univ
        exact hdet_cont.continuousAt.comp hJ_at
      exact hcof_cont.eventually (Ioi_mem_nhds hsgn_pos)
    exact Filter.inter_mem h1 (Filter.inter_mem hli h2)
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := mem_nhds_iff.mp hV_open_mem
  -- Choose eps > 0 so that for all t ∈ (-eps, eps):
  --   Ψ (t, 0) ∈ V, Φ (Ψ (t, 0)) = (t, 0), and Ψ is differentiable at (t, 0)
  have hΨ_diff_nhds : ∀ᶠ q in nhds (0, (0 : Fin n → ℝ)), DifferentiableAt ℝ Ψ q := by
    have hcd := hΨ_cd.eventually (by norm_num : (1 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
    exact hcd.mono fun q hq => hq.differentiableAt one_ne_zero
  have hγ_ev : ∀ᶠ t : ℝ in nhds (0 : ℝ),
      Ψ (t, (0 : Fin n → ℝ)) ∈ V ∧ Φ (Ψ (t, (0 : Fin n → ℝ))) = (t, 0) ∧
      DifferentiableAt ℝ Ψ (t, (0 : Fin n → ℝ)) := by
    have hmap : ContinuousAt (fun t : ℝ => (t, (0 : Fin n → ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hmemV : ∀ᶠ q in nhds (0, (0 : Fin n → ℝ)), Ψ q ∈ V := by
      have hV' : V ∈ nhds (Ψ (0, (0 : Fin n → ℝ))) := by rw [hΨ0]; exact hV_open.mem_nhds hpV
      exact hΨ_cd.continuousAt.eventually hV'
    exact hmap.eventually (hmemV.and (hri.and hΨ_diff_nhds))
  rw [Metric.eventually_nhds_iff] at hγ_ev
  obtain ⟨eps, heps, hball⟩ := hγ_ev
  let γ : ℝ → (Fin (n + 1) → ℝ) := fun t => Ψ (t, 0)
  let γ' : ℝ → (Fin (n + 1) → ℝ) := fun t => deriv γ t
  let W : Set (Fin (n + 1) → ℝ) := V ∩ {x | |sgn * (x j0 - p j0)| < eps}
  have hW_open : IsOpen W := by
    refine hV_open.inter ?_
    have hcont : Continuous (fun x : Fin (n + 1) → ℝ => |sgn * (x j0 - p j0)|) :=
      continuous_abs.comp (continuous_const.mul ((continuous_apply j0).sub continuous_const))
    exact isOpen_lt hcont continuous_const
  have hpW : p ∈ W := ⟨hpV, by simpa using heps⟩
  have hW_sub : W ⊆ U ∩ W0 := fun x hx => (hV_sub hx.1).1
  have ht_spec : ∀ t ∈ Set.Ioo (-eps) eps,
      γ t ∈ V ∧ Φ (γ t) = (t, 0) ∧ DifferentiableAt ℝ Ψ (t, (0 : Fin n → ℝ)) := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hderiv : ∀ t ∈ Set.Ioo (-eps) eps, HasDerivAt γ (γ' t) t := by
    intro t ht
    have hΨd := (ht_spec t ht).2.2
    have hline : HasDerivAt (fun s : ℝ => (s, (0 : Fin n → ℝ))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : Fin n → ℝ))
    have hcomp := hΨd.hasFDerivAt.comp_hasDerivAt t hline
    exact hcomp.differentiableAt.hasDerivAt
  refine ⟨{
    eps := eps
    heps := heps
    γ := γ
    γ' := γ'
    j0 := j0
    sgn := sgn
    hsgn := hsgn
    p0 := p
    W := W
    hW_open := hW_open
    hmaps := fun t ht => by
      obtain ⟨hVmem, hΦeq, _⟩ := ht_spec t ht
      have hGeq : G (γ t) = δ := sub_eq_zero.mp (congr_arg Prod.snd hΦeq)
      have hjeq : sgn * (γ t j0 - p j0) = t := congr_arg Prod.fst hΦeq
      refine ⟨⟨(hV_sub hVmem).1.1, hGeq⟩, hVmem, ?_⟩
      change |sgn * (γ t j0 - p j0)| < eps
      rw [hjeq, abs_lt]
      exact ht
    hsurj := fun x ⟨⟨_, hxG⟩, hxV, hxabs⟩ => by
      let t := sgn * (x j0 - p j0)
      have ht : t ∈ Set.Ioo (-eps) eps := abs_lt.mp hxabs
      refine ⟨t, ht, ?_⟩
      have hΦx : Φ x = (t, 0) := by simp [Φ, t, hxG]
      have hli_x : Ψ (Φ x) = x := (hV_sub hxV).2.1
      simpa [γ, hΦx] using hli_x
    hleft := fun t ht => congr_arg Prod.fst (ht_spec t ht).2.1
    hderiv := hderiv
    horient := fun t ht => by
      obtain ⟨hVmem, hΦeq, _⟩ := ht_spec t ht
      have hUmem : γ t ∈ U := (hV_sub hVmem).1.1
      have hGeq : G (γ t) = δ := sub_eq_zero.mp (congr_arg Prod.snd hΦeq)
      -- Differentiate G (γ s) = δ at s = t
      have hG_comp : HasDerivAt (fun s => G (γ s)) ((J (γ t)).mulVec (γ' t)) t := by
        simpa [Function.comp_def] using (hJ (γ t) hUmem).comp_hasDerivAt t (hderiv t ht)
      have hG_const : HasDerivAt (fun s => G (γ s)) 0 t := by
        have hev : (fun s => G (γ s)) =ᶠ[nhds t] fun _ => δ := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          exact sub_eq_zero.mp (congr_arg Prod.snd (ht_spec s hs).2.1)
        exact (hasDerivAt_const t δ).congr_of_eventuallyEq hev
      have hmul0 : (J (γ t)).mulVec (γ' t) = 0 := hG_comp.unique hG_const
      obtain ⟨c, hc⟩ := ker_eq_span_cofactorVec (J (γ t)) (hreg (γ t) hUmem hGeq) (γ' t) hmul0
      -- Differentiate sgn * (γ s j0 - p j0) = s at s = t
      have hlin_comp : HasDerivAt (fun s => sgn * (γ s j0 - p j0)) (sgn * γ' t j0) t := by
        have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
          j0).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
        simpa using (hproj.sub_const (p j0)).const_mul sgn
      have hlin_id : HasDerivAt (fun s => sgn * (γ s j0 - p j0)) 1 t := by
        have hev : (fun s => sgn * (γ s j0 - p j0)) =ᶠ[nhds t] id := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          exact congr_arg Prod.fst (ht_spec s hs).2.1
        exact (hasDerivAt_id t).congr_of_eventuallyEq hev
      have h1 : sgn * γ' t j0 = 1 := hlin_comp.unique hlin_id
      have hcof_t : 0 < sgn * cofactorVec (J (γ t)) j0 := (hV_sub hVmem).2.2
      have hcs : c * (sgn * cofactorVec (J (γ t)) j0) = 1 := by
        have hγj : γ' t j0 = c * cofactorVec (J (γ t)) j0 := by
          simpa using congr_fun hc j0
        rw [← h1, hγj]; ring
      have hc_pos : 0 < c := by
        by_contra hle; push Not at hle
        have : c * (sgn * cofactorVec (J (γ t)) j0) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hcof_t)
        linarith
      exact ⟨c, hc_pos, hc⟩
    hcof_pos := fun t ht => (hV_sub (ht_spec t ht).1).2.2
  }, hΨ0, hW_sub, hpW⟩

/-- Every regular level set `Γ = {x ∈ U | G x = δ}` of a `C^∞` map `G : U ⊆ ℝ^{n+1} → ℝ^n`
    is locally connected (since every point has arbitrarily small interval-chart neighborhoods). -/
lemma locallyConnectedSpace_regularLevel {n : ℕ} (U : Set (Fin (n + 1) → ℝ)) (hU : IsOpen U)
    (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ)
    (hJ : ∀ x ∈ U, HasFDerivAt G (Matrix.toLin' (J x)).toContinuousLinearMap x)
    (hJ_cont : ContinuousOn J U)
    (δ : Fin n → ℝ)
    (hreg : ∀ x ∈ U, G x = δ → Function.Surjective (Matrix.toLin' (J x))) :
    LocallyConnectedSpace ({x : Fin (n + 1) → ℝ // x ∈ {x ∈ U | G x = δ}}) := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro p V hV
  obtain ⟨V', hV'sub, hV'_open, hpV'⟩ := mem_nhds_iff.mp hV
  obtain ⟨W0, hW0_open, rfl⟩ := isOpen_induced_iff.mp hV'_open
  obtain ⟨C, hC0, hCW_sub, hpW⟩ :=
    exists_oriented_chart U hU G hG J hJ hJ_cont δ hreg p.1 p.2.1 p.2.2 W0 hW0_open hpV'
  refine ⟨Subtype.val ⁻¹' C.W, ?_, ?_, hpW, ?_⟩
  · intro x hx; exact hV'sub (hCW_sub hx).2
  · exact C.hW_open.preimage continuous_subtype_val
  · -- Subtype.val ⁻¹' C.W is the continuous image of Ioo (-C.eps) C.eps, hence connected!
    have hconn_img : IsConnected (C.γ '' Set.Ioo (-C.eps) C.eps) :=
      (isConnected_Ioo (by linarith [C.heps])).image C.γ C.continuousOn
    have heq_img : Subtype.val '' (Subtype.val ⁻¹' C.W :
        Set {x : Fin (n + 1) → ℝ // x ∈ {x ∈ U | G x = δ}}) = C.γ '' Set.Ioo (-C.eps) C.eps := by
      ext x
      constructor
      · rintro ⟨y, hyW, rfl⟩
        obtain ⟨t, ht, hty⟩ := C.hsurj y.1 ⟨y.2, hyW⟩
        exact ⟨t, ht, hty⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨hΓ, hW⟩ := C.hmaps t ht
        exact ⟨⟨C.γ t, hΓ⟩, hW, rfl⟩
    refine ⟨⟨p, hpW⟩, ?_⟩
    have hind : Topology.IsInducing
        (Subtype.val : {x : Fin (n + 1) → ℝ // x ∈ {x ∈ U | G x = δ}} → Fin (n + 1) → ℝ) :=
      Topology.IsInducing.subtypeVal
    rw [← hind.isPreconnected_image, heq_img]
    exact hconn_img.isPreconnected

/-- **Monotone Uniqueness on a Connected Open Subset of a Regular Level Set**:
    Let `D` be a connected subset of `Γ = {x ∈ U | G x = δ}` that is open in `Γ`, and let
    `h : (Fin (n + 1) → ℝ) → ℝ` be differentiable on `U` with gradient `∇h` such that
    `∑ j, ∇h x j * cofactorVec (J x) j > 0` for all `x ∈ D` (or `< 0` for all `x ∈ D`).
    Then `h` is **injective** on `D` (in particular, `h` has at most one zero in `D`)! -/
lemma injOn_of_pos_cofactor_deriv {n : ℕ} (U : Set (Fin (n + 1) → ℝ)) (hU : IsOpen U)
    (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ)
    (hJ : ∀ x ∈ U, HasFDerivAt G (Matrix.toLin' (J x)).toContinuousLinearMap x)
    (hJ_cont : ContinuousOn J U)
    (δ : Fin n → ℝ)
    (hreg : ∀ x ∈ U, G x = δ → Function.Surjective (Matrix.toLin' (J x)))
    (D : Set (Fin (n + 1) → ℝ)) (hD_sub : D ⊆ {x ∈ U | G x = δ})
    (hD_open : ∃ W_D : Set (Fin (n + 1) → ℝ), IsOpen W_D ∧ D = {x ∈ U | G x = δ} ∩ W_D)
    (hD_conn : IsConnected D)
    (h : (Fin (n + 1) → ℝ) → ℝ)
    (gh : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (hh_deriv : ∀ x ∈ U, HasFDerivAt h
      (∑ j : Fin (n + 1), gh x j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) x)
    (hpos : ∀ x ∈ D, 0 < ∑ j : Fin (n + 1), gh x j * cofactorVec (J x) j) :
    Set.InjOn h D := by
  obtain ⟨W_D, hWD_open, hD_eq⟩ := hD_open
  let Γ := {x ∈ U | G x = δ}
  -- Direct forward relation x ≺ y: there exists an oriented chart inside D with x = γ s, y = γ t, s < t
  let Step : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → Prop := fun x y =>
    ∃ (C : OrientedChart Γ J), C.W ⊆ U ∩ W_D ∧
      ∃ s t : ℝ, s ∈ Set.Ioo (-C.eps) C.eps ∧ t ∈ Set.Ioo (-C.eps) C.eps ∧
        s < t ∧ C.γ s = x ∧ C.γ t = y
  -- Every oriented chart in D has h ∘ γ strictly increasing!
  have hchart_mono : ∀ (C : OrientedChart Γ J), C.W ⊆ U ∩ W_D →
      StrictMonoOn (fun t => h (C.γ t)) (Set.Ioo (-C.eps) C.eps) := by
    intro C hCW
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-C.eps) C.eps)
    · intro t ht
      have hγD : C.γ t ∈ U := (C.hmaps t ht).1.1
      exact ((hh_deriv (C.γ t) hγD).comp_hasDerivAt t (C.hderiv t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have hγU : C.γ t ∈ U := (C.hmaps t ht).1.1
      have hγD : C.γ t ∈ D := by
        rw [hD_eq]; exact ⟨(C.hmaps t ht).1, (hCW (C.hmaps t ht).2).2⟩
      have hd := (hh_deriv (C.γ t) hγU).comp_hasDerivAt t (C.hderiv t ht)
      show 0 < deriv (h ∘ C.γ) t
      rw [hd.deriv]
      obtain ⟨c, hc_pos, hc_eq⟩ := C.horient t ht
      have hsum : (∑ j : Fin (n + 1), gh (C.γ t) j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) (C.γ' t) =
          c * ∑ j : Fin (n + 1), gh (C.γ t) j * cofactorVec (J (C.γ t)) j := by
        simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hc_eq,
          Pi.smul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsum]
      exact mul_pos hc_pos (hpos (C.γ t) hγD)
  -- Step implies h x < h y
  have hStep_lt : ∀ {x y}, Step x y → h x < h y := by
    rintro x y ⟨C, hCW, s, t, hs, ht, hst, rfl, rfl⟩
    exact hchart_mono C hCW hs ht hst
  -- Key Interval-Crossing Lemma (Backward): if x ≺ y and r ≺ y, then x = r ∨ x ≺ r ∨ r ≺ x!
  have hcross_back : ∀ {x r y}, Step x y → Step r y → x = r ∨ Step x r ∨ Step r x := by
    rintro x r y ⟨C₁, hCW₁, s₁, t₁, hs₁, ht₁, hst₁, rfl, hy₁⟩
      ⟨C₂, hCW₂, s₂, t₂, hs₂, ht₂, hst₂, rfl, hy₂⟩
    -- Let A = {t ∈ [s₁, t₁] | ∀ u ∈ [t, t₁], C₁.γ u ∈ C₂.γ '' [s₂, t₂]}
    -- Wait: even simpler! Look at the closed set K = C₂.γ '' [s₂, t₂] in ℝ^{n+1} (compact!).
    -- Define the open set in (s₁, t₁]: S_in = {t ∈ [s₁, t₁] | ∀ u ∈ [t, t₁], C₁.γ u ∈ C₂.γ '' (s₂, t₂]}.
    -- Actually, look at the transition function τ(t) = C₂.sgn * (C₁.γ t C₂.j0 - C₂.p0 C₂.j0)!
    -- Whenever C₁.γ t ∈ C₂.W, τ(t) ∈ (-C₂.eps, C₂.eps) and C₂.γ (τ(t)) = C₁.γ t, AND τ'(t) > 0!
    let τ : ℝ → ℝ := fun t => C₂.sgn * (C₁.γ t C₂.j0 - C₂.p0 C₂.j0)
    have hτ_deriv : ∀ t ∈ Set.Ioo (-C₁.eps) C₁.eps,
        HasDerivAt τ (C₂.sgn * C₁.γ' t C₂.j0) t := fun t ht => by
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        C₂.j0).hasFDerivAt.comp_hasDerivAt t (C₁.hderiv t ht)
      simpa [τ] using (hproj.sub_const (C₂.p0 C₂.j0)).const_mul C₂.sgn
    have hτ_pos : ∀ t ∈ Set.Ioo (-C₁.eps) C₁.eps, C₁.γ t ∈ C₂.W → 0 < deriv τ t := by
      intro t ht hW2
      rw [(hτ_deriv t ht).deriv]
      obtain ⟨c, hc_pos, hc_eq⟩ := C₁.horient t ht
      obtain ⟨u, hu, hu_eq⟩ := C₂.hsurj (C₁.γ t) ⟨(C₁.hmaps t ht).1, hW2⟩
      have hcf : 0 < C₂.sgn * cofactorVec (J (C₁.γ t)) C₂.j0 := by
        rw [← hu_eq]; exact C₂.hcof_pos u hu
      have hγj : C₁.γ' t C₂.j0 = c * cofactorVec (J (C₁.γ t)) C₂.j0 := by
        simpa using congr_fun hc_eq C₂.j0
      rw [hγj]
      have : C₂.sgn * (c * cofactorVec (J (C₁.γ t)) C₂.j0) =
          c * (C₂.sgn * cofactorVec (J (C₁.γ t)) C₂.j0) := by ring
      rw [this]
      exact mul_pos hc_pos hcf
    -- Consider the set B = {t ∈ [s₁, t₁] | C₁.γ t ∉ C₂.γ '' Ioo s₂ t₂}
    -- Wait: C₁.γ t₁ = y = C₂.γ t₂ ∈ C₂.W, so near t₁ we have C₁.γ t ∈ C₂.W and τ(t) < t₂ for t < t₁!
    let Good : Set ℝ := {t ∈ Set.Icc s₁ t₁ | ∀ u ∈ Set.Icc t t₁, C₁.γ u ∈ C₂.W ∧ τ u ∈ Set.Ioc s₂ t₂}
    have ht₁_good : t₁ ∈ Good := by
      refine ⟨⟨le_of_lt hst₁, le_rfl⟩, fun u hu => ?_⟩
      have hut : u = t₁ := le_antisymm hu.2 hu.1
      rw [hut]
      have hW2 : C₁.γ t₁ ∈ C₂.W := by rw [hy₁, ← hy₂]; exact (C₂.hmaps t₂ ht₂).2
      have hτt : τ t₁ = t₂ := by
        dsimp [τ]; rw [hy₁, ← hy₂]; exact C₂.hleft t₂ ht₂
      exact ⟨hW2, by rw [hτt]; exact ⟨hst₂, le_rfl⟩⟩
    have hGood_bdd : BddBelow Good := ⟨s₁, fun t ht => ht.1.1⟩
    let u0 := sInf Good
    have hu0_ge : s₁ ≤ u0 := le_csInf ⟨t₁, ht₁_good⟩ (fun t ht => ht.1.1)
    have hu0_le : u0 ≤ t₁ := csInf_le hGood_bdd ht₁_good
    have hu0_Ioo : u0 ∈ Set.Ioo (-C₁.eps) C₁.eps :=
      ⟨lt_of_lt_of_le hs₁.1 hu0_ge, lt_of_le_of_lt hu0_le ht₁.2⟩
    -- Notice: for EVERY u ∈ (u0, t₁], C₁.γ u ∈ C₂.W and τ u ∈ (s₂, t₂]!
    have hgt_good : ∀ u ∈ Set.Ioc u0 t₁, C₁.γ u ∈ C₂.W ∧ τ u ∈ Set.Ioc s₂ t₂ := by
      intro u hu
      obtain ⟨v, hvG, hvu⟩ := exists_lt_of_csInf_lt ⟨t₁, ht₁_good⟩ hu.1
      exact hvG.2 u ⟨le_of_lt hvu, hu.2⟩
    -- Therefore C₁.γ u0 ∈ closure (C₂.γ '' Icc s₂ t₂) = C₂.γ '' Icc s₂ t₂ (compact in Hausdorff ℝ^{n+1}!)
    have hcomp2 : IsCompact (C₂.γ '' Set.Icc s₂ t₂) := by
      apply isCompact_Icc.image_of_continuousOn
      exact C₂.continuousOn.mono (fun z hz => ⟨lt_of_lt_of_le hs₂.1 hz.1, lt_of_le_of_lt hz.2 ht₂.2⟩)
    have hu0_in_K : C₁.γ u0 ∈ C₂.γ '' Set.Icc s₂ t₂ := by
      rw [← hcomp2.isClosed.closure_eq]
      by_cases hu0t : u0 = t₁
      · rw [hu0t, hy₁, ← hy₂]; exact subset_closure ⟨t₂, ⟨le_of_lt hst₂, le_rfl⟩, rfl⟩
      · have hu0_lt : u0 < t₁ := lt_of_le_of_ne hu0_le hu0t
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hcont_u0 : ContinuousAt C₁.γ u0 := (C₁.hderiv u0 hu0_Ioo).continuousAt
        rw [Metric.continuousAt_iff] at hcont_u0
        obtain ⟨δ₀, hδ₀, hball⟩ := hcont_u0 ε hε
        let u' := min t₁ (u0 + δ₀ / 2)
        have hu'_gt : u0 < u' := lt_min hu0_lt (by linarith)
        have hu'_le : u' ≤ t₁ := min_le_left _ _
        have hu'_dist : dist u' u0 < δ₀ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu'_gt)]
          have : u' ≤ u0 + δ₀ / 2 := min_le_right _ _
          linarith
        obtain ⟨hW2', hτ'⟩ := hgt_good u' ⟨hu'_gt, hu'_le⟩
        have hu'_Ioo : u' ∈ Set.Ioo (-C₁.eps) C₁.eps :=
          ⟨lt_of_lt_of_le hs₁.1 (le_trans hu0_ge (le_of_lt hu'_gt)), lt_of_le_of_lt hu'_le ht₁.2⟩
        obtain ⟨w, hw, hw_eq⟩ := C₂.hsurj (C₁.γ u') ⟨(C₁.hmaps u' hu'_Ioo).1, hW2'⟩
        have hw_val : w = τ u' := by
          dsimp [τ]; rw [← hw_eq, C₂.hleft w hw]
        refine ⟨C₁.γ u', ⟨w, hw_val ▸ ⟨le_of_lt hτ'.1, hτ'.2⟩, hw_eq⟩, ?_⟩
        rw [dist_comm]; exact hball hu'_dist
    obtain ⟨w0, hw0_Icc, hw0_eq⟩ := hu0_in_K
    have hw0_Ioo : w0 ∈ Set.Ioo (-C₂.eps) C₂.eps :=
      ⟨lt_of_lt_of_le hs₂.1 hw0_Icc.1, lt_of_le_of_lt hw0_Icc.2 ht₂.2⟩
    have hu0_W2 : C₁.γ u0 ∈ C₂.W := hw0_eq ▸ (C₂.hmaps w0 hw0_Ioo).2
    have hτ_u0 : τ u0 = w0 := by
      dsimp [τ]; rw [← hw0_eq, C₂.hleft w0 hw0_Ioo]
    -- Case split on whether w0 = s₂ or s₂ < w0!
    by_cases hws : w0 = s₂
    · -- C₁.γ u0 = C₂.γ s₂ = r!
      have heq_r : C₁.γ u0 = C₂.γ s₂ := by rw [← hw0_eq, hws]
      by_cases hus : u0 = s₁
      · left; rw [← hus, heq_r]
      · right; left
        exact ⟨C₁, hCW₁, s₁, u0, hs₁, hu0_Ioo, lt_of_le_of_ne hu0_ge (Ne.symm hus), rfl, heq_r⟩
    · -- s₂ < w0: then u0 MUST equal s₁ (otherwise we could step slightly left of u0 inside Good!)
      have hws_lt : s₂ < w0 := lt_of_le_of_ne hw0_Icc.1 (Ne.symm hws)
      by_cases hus : u0 = s₁
      · -- C₁.γ s₁ = C₂.γ w0 with s₂ < w0! Notice w0 < t₂ since h(C₁.γ s₁) < h(C₁.γ t₁) = h(C₂.γ t₂)!
        right; right
        exact ⟨C₂, hCW₂, s₂, w0, hs₂, hw0_Ioo, hws_lt, rfl, by rw [hw0_eq, hus]⟩
      · exfalso
        have hus_lt : s₁ < u0 := lt_of_le_of_ne hu0_ge (Ne.symm hus)
        -- Near u0, C₁.γ u ∈ C₂.W and τ u > s₂ and τ is strictly increasing!
        have hτ_pos_u0 : 0 < deriv τ u0 := hτ_pos u0 hu0_Ioo hu0_W2
        have hcont_γ : ContinuousAt C₁.γ u0 := (C₁.hderiv u0 hu0_Ioo).continuousAt
        have hcont_τ : ContinuousAt τ u0 := (hτ_deriv u0 hu0_Ioo).continuousAt
        have hevW : ∀ᶠ u in nhds u0, C₁.γ u ∈ C₂.W := hcont_γ.eventually (C₂.hW_open.mem_nhds hu0_W2)
        have hevτ : ∀ᶠ u in nhds u0, s₂ < τ u := hcont_τ.eventually (Ioi_mem_nhds (hτ_u0 ▸ hws_lt))
        have hev_lt : ∀ᶠ u in nhds u0, u < u0 → τ u < τ u0 := by
          have hd := (hτ_deriv u0 hu0_Ioo).tendsto_slope_zero_left
          have hpos' : 0 < C₂.sgn * C₁.γ' u0 C₂.j0 := by
            rwa [← (hτ_deriv u0 hu0_Ioo).deriv]
          have h1 := hd.eventually (Ioi_mem_nhds hpos')
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
          obtain ⟨δ₁, hδ₁, hball1⟩ := h1
          rw [Metric.eventually_nhds_iff]
          refine ⟨δ₁, hδ₁, fun u hu hult => ?_⟩
          have ht_neg : u - u0 < 0 := sub_neg.mpr hult
          have ht_dist : dist (u - u0) 0 < δ₁ := by
            simpa [Real.dist_eq] using hu
          have hslope : 0 < (u - u0)⁻¹ * (τ (u0 + (u - u0)) - τ u0) := by
            simpa [smul_eq_mul] using hball1 ht_dist ht_neg
          have hinv_neg : (u - u0)⁻¹ < 0 := inv_lt_zero.mpr ht_neg
          have hdiff_neg : τ u - τ u0 < 0 := by
            have heq' : u0 + (u - u0) = u := by ring
            rw [heq'] at hslope
            by_contra hge; push Not at hge
            have : (u - u0)⁻¹ * (τ u - τ u0) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (le_of_lt hinv_neg) hge
            linarith
          linarith
        have hev_all := (hevW.and hevτ).and hev_lt
        rw [Metric.eventually_nhds_iff] at hev_all
        obtain ⟨δ₂, hδ₂, hball2⟩ := hev_all
        let u' := max s₁ (u0 - δ₂ / 2)
        have hu'_lt : u' < u0 := max_lt hus_lt (by linarith)
        have hu'_ge : s₁ ≤ u' := le_max_left _ _
        have hu'_good : u' ∈ Good := by
          refine ⟨⟨hu'_ge, le_trans (le_of_lt hu'_lt) hu0_le⟩, fun u hu => ?_⟩
          by_cases hu_gt : u0 < u
          · exact hgt_good u ⟨hu_gt, hu.2⟩
          · push Not at hu_gt
            by_cases hueq : u = u0
            · subst hueq; exact ⟨hu0_W2, hτ_u0 ▸ ⟨hws_lt, hw0_Icc.2⟩⟩
            · have hult : u < u0 := lt_of_le_of_ne hu_gt hueq
              have hdist : dist u u0 < δ₂ := by
                rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hult)]
                have : u0 - δ₂ / 2 ≤ u' := le_max_right _ _
                linarith [hu.1]
              obtain ⟨⟨hWu, hτu⟩, hlt_u⟩ := hball2 hdist
              exact ⟨hWu, hτu, le_trans (le_of_lt (hlt_u hult)) (hτ_u0 ▸ hw0_Icc.2)⟩
        have hle' : u0 ≤ u' := csInf_le hGood_bdd hu'_good
        linarith
  -- Symmetric Interval-Crossing Lemma (Forward): if y ≺ x and y ≺ r, then x = r ∨ x ≺ r ∨ r ≺ x!
  have hcross_fwd : ∀ {y x r}, Step y x → Step y r → x = r ∨ Step x r ∨ Step r x := by
    rintro y x r ⟨C₁, hCW₁, s₁, t₁, hs₁, ht₁, hst₁, hy₁, rfl⟩
      ⟨C₂, hCW₂, s₂, t₂, hs₂, ht₂, hst₂, hy₂, rfl⟩
    let τ : ℝ → ℝ := fun t => C₂.sgn * (C₁.γ t C₂.j0 - C₂.p0 C₂.j0)
    have hτ_deriv : ∀ t ∈ Set.Ioo (-C₁.eps) C₁.eps,
        HasDerivAt τ (C₂.sgn * C₁.γ' t C₂.j0) t := fun t ht => by
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        C₂.j0).hasFDerivAt.comp_hasDerivAt t (C₁.hderiv t ht)
      simpa [τ] using (hproj.sub_const (C₂.p0 C₂.j0)).const_mul C₂.sgn
    have hτ_pos : ∀ t ∈ Set.Ioo (-C₁.eps) C₁.eps, C₁.γ t ∈ C₂.W → 0 < deriv τ t := by
      intro t ht hW2
      rw [(hτ_deriv t ht).deriv]
      obtain ⟨c, hc_pos, hc_eq⟩ := C₁.horient t ht
      obtain ⟨u, hu, hu_eq⟩ := C₂.hsurj (C₁.γ t) ⟨(C₁.hmaps t ht).1, hW2⟩
      have hcf : 0 < C₂.sgn * cofactorVec (J (C₁.γ t)) C₂.j0 := by
        rw [← hu_eq]; exact C₂.hcof_pos u hu
      have hγj : C₁.γ' t C₂.j0 = c * cofactorVec (J (C₁.γ t)) C₂.j0 := by
        simpa using congr_fun hc_eq C₂.j0
      rw [hγj]
      have : C₂.sgn * (c * cofactorVec (J (C₁.γ t)) C₂.j0) =
          c * (C₂.sgn * cofactorVec (J (C₁.γ t)) C₂.j0) := by ring
      rw [this]
      exact mul_pos hc_pos hcf
    let Good : Set ℝ := {t ∈ Set.Icc s₁ t₁ | ∀ u ∈ Set.Icc s₁ t, C₁.γ u ∈ C₂.W ∧ τ u ∈ Set.Ico s₂ t₂}
    have hs₁_good : s₁ ∈ Good := by
      refine ⟨⟨le_rfl, le_of_lt hst₁⟩, fun u hu => ?_⟩
      have hus : u = s₁ := le_antisymm hu.2 hu.1
      rw [hus]
      have hW2 : C₁.γ s₁ ∈ C₂.W := by rw [hy₁, ← hy₂]; exact (C₂.hmaps s₂ hs₂).2
      have hτs : τ s₁ = s₂ := by
        dsimp [τ]; rw [hy₁, ← hy₂]; exact C₂.hleft s₂ hs₂
      exact ⟨hW2, by rw [hτs]; exact ⟨le_rfl, hst₂⟩⟩
    have hGood_bdd : BddAbove Good := ⟨t₁, fun t ht => ht.1.2⟩
    let u0 := sSup Good
    have hu0_ge : s₁ ≤ u0 := le_csSup hGood_bdd hs₁_good
    have hu0_le : u0 ≤ t₁ := csSup_le ⟨s₁, hs₁_good⟩ (fun t ht => ht.1.2)
    have hu0_Ioo : u0 ∈ Set.Ioo (-C₁.eps) C₁.eps :=
      ⟨lt_of_lt_of_le hs₁.1 hu0_ge, lt_of_le_of_lt hu0_le ht₁.2⟩
    have hlt_good : ∀ u ∈ Set.Ico s₁ u0, C₁.γ u ∈ C₂.W ∧ τ u ∈ Set.Ico s₂ t₂ := by
      intro u hu
      obtain ⟨v, hvG, huv⟩ := exists_lt_of_lt_csSup ⟨s₁, hs₁_good⟩ hu.2
      exact hvG.2 u ⟨hu.1, le_of_lt huv⟩
    have hcomp2 : IsCompact (C₂.γ '' Set.Icc s₂ t₂) := by
      apply isCompact_Icc.image_of_continuousOn
      exact C₂.continuousOn.mono (fun z hz => ⟨lt_of_lt_of_le hs₂.1 hz.1, lt_of_le_of_lt hz.2 ht₂.2⟩)
    have hu0_in_K : C₁.γ u0 ∈ C₂.γ '' Set.Icc s₂ t₂ := by
      rw [← hcomp2.isClosed.closure_eq]
      by_cases hu0s : u0 = s₁
      · rw [hu0s, hy₁, ← hy₂]; exact subset_closure ⟨s₂, ⟨le_rfl, le_of_lt hst₂⟩, rfl⟩
      · have hu0_gt : s₁ < u0 := lt_of_le_of_ne hu0_ge (Ne.symm hu0s)
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hcont_u0 : ContinuousAt C₁.γ u0 := (C₁.hderiv u0 hu0_Ioo).continuousAt
        rw [Metric.continuousAt_iff] at hcont_u0
        obtain ⟨δ₀, hδ₀, hball⟩ := hcont_u0 ε hε
        let u' := max s₁ (u0 - δ₀ / 2)
        have hu'_lt : u' < u0 := max_lt hu0_gt (by linarith)
        have hu'_ge : s₁ ≤ u' := le_max_left _ _
        have hu'_dist : dist u' u0 < δ₀ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu'_lt)]
          have : u0 - δ₀ / 2 ≤ u' := le_max_right _ _
          linarith
        obtain ⟨hW2', hτ'⟩ := hlt_good u' ⟨hu'_ge, hu'_lt⟩
        have hu'_Ioo : u' ∈ Set.Ioo (-C₁.eps) C₁.eps :=
          ⟨lt_of_lt_of_le hs₁.1 hu'_ge, lt_of_le_of_lt (le_trans (le_of_lt hu'_lt) hu0_le) ht₁.2⟩
        obtain ⟨w, hw, hw_eq⟩ := C₂.hsurj (C₁.γ u') ⟨(C₁.hmaps u' hu'_Ioo).1, hW2'⟩
        have hw_val : w = τ u' := by
          dsimp [τ]; rw [← hw_eq, C₂.hleft w hw]
        refine ⟨C₁.γ u', ⟨w, hw_val ▸ ⟨hτ'.1, le_of_lt hτ'.2⟩, hw_eq⟩, ?_⟩
        rw [dist_comm]; exact hball hu'_dist
    obtain ⟨w0, hw0_Icc, hw0_eq⟩ := hu0_in_K
    have hw0_Ioo : w0 ∈ Set.Ioo (-C₂.eps) C₂.eps :=
      ⟨lt_of_lt_of_le hs₂.1 hw0_Icc.1, lt_of_le_of_lt hw0_Icc.2 ht₂.2⟩
    have hu0_W2 : C₁.γ u0 ∈ C₂.W := hw0_eq ▸ (C₂.hmaps w0 hw0_Ioo).2
    have hτ_u0 : τ u0 = w0 := by
      dsimp [τ]; rw [← hw0_eq, C₂.hleft w0 hw0_Ioo]
    by_cases hwt : w0 = t₂
    · have heq_r : C₁.γ u0 = C₂.γ t₂ := by rw [← hw0_eq, hwt]
      by_cases hut : u0 = t₁
      · left; rw [← hut, heq_r]
      · right; right
        exact ⟨C₁, hCW₁, u0, t₁, hu0_Ioo, ht₁, lt_of_le_of_ne hu0_le hut, heq_r, rfl⟩
    · have hwt_lt : w0 < t₂ := lt_of_le_of_ne hw0_Icc.2 hwt
      by_cases hut : u0 = t₁
      · right; left
        exact ⟨C₂, hCW₂, w0, t₂, hw0_Ioo, ht₂, hwt_lt, by rw [hw0_eq, hut], rfl⟩
      · exfalso
        have hut_lt : u0 < t₁ := lt_of_le_of_ne hu0_le hut
        have hτ_pos_u0 : 0 < deriv τ u0 := hτ_pos u0 hu0_Ioo hu0_W2
        have hcont_γ : ContinuousAt C₁.γ u0 := (C₁.hderiv u0 hu0_Ioo).continuousAt
        have hcont_τ : ContinuousAt τ u0 := (hτ_deriv u0 hu0_Ioo).continuousAt
        have hevW : ∀ᶠ u in nhds u0, C₁.γ u ∈ C₂.W := hcont_γ.eventually (C₂.hW_open.mem_nhds hu0_W2)
        have hevτ : ∀ᶠ u in nhds u0, τ u < t₂ := hcont_τ.eventually (Iio_mem_nhds (hτ_u0 ▸ hwt_lt))
        have hev_gt : ∀ᶠ u in nhds u0, u0 < u → τ u0 < τ u := by
          have hd := (hτ_deriv u0 hu0_Ioo).tendsto_slope_zero_right
          have hpos' : 0 < C₂.sgn * C₁.γ' u0 C₂.j0 := by
            rwa [← (hτ_deriv u0 hu0_Ioo).deriv]
          have h1 := hd.eventually (Ioi_mem_nhds hpos')
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
          obtain ⟨δ₁, hδ₁, hball1⟩ := h1
          rw [Metric.eventually_nhds_iff]
          refine ⟨δ₁, hδ₁, fun u hu hugt => ?_⟩
          have ht_pos : 0 < u - u0 := sub_pos.mpr hugt
          have ht_dist : dist (u - u0) 0 < δ₁ := by simpa [Real.dist_eq] using hu
          have hslope : 0 < (u - u0)⁻¹ * (τ (u0 + (u - u0)) - τ u0) := by
            simpa [smul_eq_mul] using hball1 ht_dist ht_pos
          have hinv_pos : 0 < (u - u0)⁻¹ := inv_pos.mpr ht_pos
          have heq' : u0 + (u - u0) = u := by ring
          rw [heq'] at hslope
          have hdiff_pos : 0 < τ u - τ u0 := by
            by_contra hle; push Not at hle
            have : (u - u0)⁻¹ * (τ u - τ u0) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt hinv_pos) hle
            linarith
          linarith
        have hev_all := (hevW.and hevτ).and hev_gt
        rw [Metric.eventually_nhds_iff] at hev_all
        obtain ⟨δ₂, hδ₂, hball2⟩ := hev_all
        let u' := min t₁ (u0 + δ₂ / 2)
        have hu'_gt : u0 < u' := lt_min hut_lt (by linarith)
        have hu'_le : u' ≤ t₁ := min_le_left _ _
        have hu'_good : u' ∈ Good := by
          refine ⟨⟨le_trans hu0_ge (le_of_lt hu'_gt), hu'_le⟩, fun u hu => ?_⟩
          by_cases hu_lt : u < u0
          · exact hlt_good u ⟨hu.1, hu_lt⟩
          · push Not at hu_lt
            by_cases hueq : u = u0
            · subst hueq; exact ⟨hu0_W2, hτ_u0 ▸ ⟨hw0_Icc.1, hwt_lt⟩⟩
            · have hugt : u0 < u := lt_of_le_of_ne hu_lt (Ne.symm hueq)
              have hdist : dist u u0 < δ₂ := by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hugt)]
                have : u' ≤ u0 + δ₂ / 2 := min_le_right _ _
                linarith [hu.2]
              obtain ⟨⟨hWu, hτu⟩, hgt_u⟩ := hball2 hdist
              exact ⟨hWu, le_trans (hτ_u0 ▸ hw0_Icc.1) (le_of_lt (hgt_u hugt)), hτu⟩
        have hge' : u' ≤ u0 := le_csSup hGood_bdd hu'_good
        linarith
  -- Transitive closure of Step!
  let Reach := Relation.TransGen Step
  have hReach_lt : ∀ {x y}, Reach x y → h x < h y := by
    intro x y hr
    induction hr with
    | single hxy => exact hStep_lt hxy
    | tail _ hbc ih => exact lt_trans ih (hStep_lt hbc)
  -- Closure of {p₁} ∪ {q | Reach p₁ q} ∪ {q | Reach q p₁} under backward and forward Steps!
  intro p₁ hp₁ p₂ hp₂ hp_eq
  let U₀ : Set (Fin (n + 1) → ℝ) := {q ∈ D | q = p₁ ∨ Reach p₁ q ∨ Reach q p₁}
  have hback_closed : ∀ {r y}, r ∈ D → y ∈ U₀ → Step r y → r ∈ U₀ := by
    intro r y hrD hyU hry
    rcases hyU.2 with rfl | hfwd | hbwd
    · exact ⟨hrD, Or.inr (Or.inr (Relation.TransGen.single hry))⟩
    · -- Induction on Reach p₁ y!
      have hind : ∀ {a b}, Reach a b → ∀ {r}, r ∈ D → Step r b →
          r = a ∨ Reach a r ∨ Reach r a := by
        intro a b hab
        induction hab with
        | single h1 =>
            intro r _ hr1
            rcases hcross_back h1 hr1 with rfl | h2 | h3
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Relation.TransGen.single h2))
            · exact Or.inr (Or.inr (Relation.TransGen.single h3))
        | @tail b c hab hbc ih =>
            intro r hrD hrc
            rcases hcross_back hbc hrc with rfl | hbr | hrb
            · exact Or.inr (Or.inl hab)
            · exact Or.inr (Or.inl (hab.tail hbr))
            · exact ih hrD hrb
      exact ⟨hrD, hind hfwd hrD hry⟩
    · exact ⟨hrD, Or.inr (Or.inr (Relation.TransGen.head hry hbwd))⟩
  have hfwd_closed : ∀ {y r}, r ∈ D → y ∈ U₀ → Step y r → r ∈ U₀ := by
    intro y r hrD hyU hyr
    rcases hyU.2 with rfl | hfwd | hbwd
    · exact ⟨hrD, Or.inr (Or.inl (Relation.TransGen.single hyr))⟩
    · exact ⟨hrD, Or.inr (Or.inl (hfwd.tail hyr))⟩
    · have hind : ∀ {a b}, Reach a b → ∀ {r}, r ∈ D → Step a r →
          r = b ∨ Reach b r ∨ Reach r b := by
        intro a b hab
        induction hab using Relation.TransGen.head_induction_on with
        | single h1 =>
            intro r _ hr1
            rcases hcross_fwd h1 hr1 with rfl | h2 | h3
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Relation.TransGen.single h2))
            · exact Or.inr (Or.inr (Relation.TransGen.single h3))
        | head hab hbc ih =>
            intro r hrD har
            rcases hcross_fwd hab har with rfl | hbr | hrb
            · exact Or.inr (Or.inr hbc)
            · exact ih hrD hbr
            · exact Or.inr (Or.inr (Relation.TransGen.head hrb hbc))
      exact ⟨hrD, hind hbwd hrD hyr⟩
  -- Every point y ∈ D has an open neighborhood W_y in ℝ^{n+1} such that
  -- if y ∈ U₀ then D ∩ W_y ⊆ U₀, and if y ∉ U₀ then D ∩ W_y ⊆ D \ U₀!
  have hchart_all : ∀ y ∈ D, ∃ W_y : Set (Fin (n + 1) → ℝ),
      IsOpen W_y ∧ y ∈ W_y ∧
      (y ∈ U₀ → D ∩ W_y ⊆ U₀) ∧ (y ∉ U₀ → Disjoint (D ∩ W_y) U₀) := by
    intro y hyD
    have hyΓ : y ∈ Γ := hD_sub hyD
    have hyWD : y ∈ W_D := (hD_eq ▸ hyD).2
    obtain ⟨C, hC0, hCW_sub, hyW⟩ :=
      exists_oriented_chart U hU G hG J hJ hJ_cont δ hreg y hyΓ.1 hyΓ.2 W_D hWD_open hyWD
    refine ⟨C.W, C.hW_open, hyW, ?_, ?_⟩
    · intro hyU z ⟨hzD, hzW⟩
      obtain ⟨t, ht, rfl⟩ := C.hsurj z ⟨hD_sub hzD, hzW⟩
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact hback_closed hzD hyU ⟨C, hCW_sub, t, 0, ht, ⟨neg_lt_zero.mpr C.heps, C.heps⟩,
          hlt, rfl, hC0⟩
      · rwa [hC0]
      · exact hfwd_closed hzD hyU ⟨C, hCW_sub, 0, t, ⟨neg_lt_zero.mpr C.heps, C.heps⟩, ht,
          hgt, hC0, rfl⟩
    · intro hyNot
      rw [Set.disjoint_left]
      intro z ⟨hzD, hzW⟩ hzU
      obtain ⟨t, ht, rfl⟩ := C.hsurj z ⟨hD_sub hzD, hzW⟩
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact hyNot (hfwd_closed hyD hzU ⟨C, hCW_sub, t, 0, ht,
          ⟨neg_lt_zero.mpr C.heps, C.heps⟩, hlt, rfl, hC0⟩)
      · exact hyNot (hC0 ▸ hzU)
      · exact hyNot (hback_closed hyD hzU ⟨C, hCW_sub, 0, t,
          ⟨neg_lt_zero.mpr C.heps, C.heps⟩, ht, hgt, hC0, rfl⟩)
  -- Therefore U₀ = D by connectedness of D!
  have hU₀_eq : U₀ = D := by
    apply Set.Subset.antisymm (fun _ (hx : _ ∈ U₀) => hx.1)
    choose Wf hWf_open hWf_mem hWf_in hWf_out using fun y : D => hchart_all y.1 y.2
    let O₁ : Set (Fin (n + 1) → ℝ) := ⋃ (y : D) (_ : y.1 ∈ U₀), Wf y
    let O₂ : Set (Fin (n + 1) → ℝ) := ⋃ (y : D) (_ : y.1 ∉ U₀), Wf y
    have hO₁_open : IsOpen O₁ := isOpen_iUnion fun y => isOpen_iUnion fun _ => hWf_open y
    have hO₂_open : IsOpen O₂ := isOpen_iUnion fun y => isOpen_iUnion fun _ => hWf_open y
    have hcov : D ⊆ O₁ ∪ O₂ := fun y hy => by
      by_cases hyU : y ∈ U₀
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨y, hy⟩, hyU, hWf_mem ⟨y, hy⟩⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨y, hy⟩, hyU, hWf_mem ⟨y, hy⟩⟩)
    have hO₁_sub : D ∩ O₁ ⊆ U₀ := by
      rintro z ⟨hzD, hzO₁⟩
      obtain ⟨y, hyU, hzW⟩ := Set.mem_iUnion₂.mp hzO₁
      exact hWf_in y hyU ⟨hzD, hzW⟩
    have hO₂_disj : Disjoint (D ∩ O₂) U₀ := by
      rw [Set.disjoint_left]
      rintro z ⟨hzD, hzO₂⟩ hzU
      obtain ⟨y, hyNot, hzW⟩ := Set.mem_iUnion₂.mp hzO₂
      exact Set.disjoint_left.mp (hWf_out y hyNot) ⟨hzD, hzW⟩ hzU
    have hmeet₁ : (D ∩ O₁).Nonempty :=
      ⟨p₁, hp₁, Set.mem_iUnion₂.mpr ⟨⟨p₁, hp₁⟩, ⟨hp₁, Or.inl rfl⟩, hWf_mem ⟨p₁, hp₁⟩⟩⟩
    intro z hzD
    by_contra hzNot
    have hmeet₂ : (D ∩ O₂).Nonempty :=
      ⟨z, hzD, Set.mem_iUnion₂.mpr ⟨⟨z, hzD⟩, hzNot, hWf_mem ⟨z, hzD⟩⟩⟩
    obtain ⟨u, huD, huO₁, huO₂⟩ := hD_conn.isPreconnected O₁ O₂ hO₁_open hO₂_open hcov hmeet₁ hmeet₂
    exact Set.disjoint_left.mp hO₂_disj ⟨huD, huO₂⟩ (hO₁_sub ⟨huD, huO₁⟩)
  -- Since p₂ ∈ D = U₀ and h p₁ = h p₂, we MUST have p₂ = p₁!
  have hp₂U : p₂ ∈ U₀ := hU₀_eq.symm ▸ hp₂
  rcases hp₂U.2 with rfl | hfwd | hbwd
  · rfl
  · exact absurd hp_eq (ne_of_lt (hReach_lt hfwd))
  · exact absurd hp_eq.symm (ne_of_lt (hReach_lt hbwd))

end FODecide.RealExp
