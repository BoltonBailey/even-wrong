module

public import NotWrong.Tactics.Procedures.RealExpValRing
public import NotWrong.Tactics.Procedures.RealExpKhovanskiiAxiom

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Definable Calculus and Reduction to Khovanskii Points in Models of `mwAxioms`

This module develops definable real-analytic calculus in an arbitrary model `M ⊨ mwAxioms`
(using `dedekindSentence` and `mw_exp_ge`):
1. `mw_dedekind` / `mw_dedekind_glb`: Dedekind completeness for definable 1-variable sets.
2. Uniform Lipschitz and second-order Taylor bounds for `mExp` and exponential polynomials.
3. Definable attainment of infimum on closed definable varieties (`mw_min_dist_on_variety`)
   and closed boxes (`mw_min_sum_sq_on_box`).
4. Definable 1-parameter Implicit Function Theorem (`mw_ift_1d`) and Gronwall uniqueness
   (`mw_gronwall`).
5. Hilbert-Basis-Theorem reduction (`exists_khovanskii_point_in_variety`): every nonempty
   `M`-definable exponential variety in `N` contains a Khovanskii point over `M`.
-/

namespace FODecide.RealExp

open FirstOrder Language MvPolynomial Theories

/-! ## Section 1: Semantic Dedekind Completeness in Any Model of `mwAxioms` -/

section Dedekind

variable {M : Type*} [ringUnaryLang.Structure M]

lemma eval_leForm_mw (hM : ModelsMW M) (fenv : ℕ → M) (benv : List M) (s t : RETerm) :
    letI := mwField hM; letI := mwLinearOrder hM
    (REForm.leForm s t).eval fenv benv ↔ s.eval fenv benv ≤ t.eval fenv benv := by
  letI := mwField hM; letI := mwLinearOrder hM
  rw [REForm.leForm, REForm.eval_ex, mw_le_iff hM]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hs := RETerm.eval_shift fenv [] [w] benv s
    have ht := RETerm.eval_shift fenv [] [w] benv t
    simp only [List.nil_append, List.singleton_append, List.length_nil, List.length_singleton] at hs ht
    change (t.shift 0 1).eval fenv (w :: benv) =
      (s.shift 0 1).eval fenv (w :: benv) + w * w at hw
    rw [hs, ht] at hw
    exact hw
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hs := RETerm.eval_shift fenv [] [w] benv s
    have ht := RETerm.eval_shift fenv [] [w] benv t
    simp only [List.nil_append, List.singleton_append, List.length_nil, List.length_singleton] at hs ht
    change (t.shift 0 1).eval fenv (w :: benv) =
      (s.shift 0 1).eval fenv (w :: benv) + w * w
    rw [hs, ht]
    exact hw

lemma eval_ltForm_mw (hM : ModelsMW M) (fenv : ℕ → M) (benv : List M) (s t : RETerm) :
    letI := mwField hM; letI := mwLinearOrder hM
    (REForm.and (REForm.not (.eq s t)) (REForm.leForm s t)).eval fenv benv ↔
      s.eval fenv benv < t.eval fenv benv := by
  letI := mwField hM; letI := mwLinearOrder hM
  rw [REForm.eval_and, REForm.eval_not, eval_leForm_mw hM, lt_iff_le_and_ne]
  exact ⟨fun ⟨hne, hle⟩ => ⟨hle, hne⟩, fun ⟨hle, hne⟩ => ⟨hne, hle⟩⟩

/-- Semantic Dedekind completeness for any definable 1-variable set in a model `M ⊨ mwAxioms`. -/
theorem mw_dedekind (hM : ModelsMW M) (m : ℕ) (φ : REForm)
    (hlc : φ.lcAt (m + 1) = true) (hfv : φ.maxFVar = 0)
    (zs : Fin m → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    let S : Set M := { x : M | φ.eval (fun _ => 0) (x :: List.ofFn zs) }
    S.Nonempty → BddAbove S → ∃ s : M, IsLUB S s := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro S hne hbdd
  obtain ⟨idx, hidx⟩ := dedekindAxiom_in_mwAxioms hlc hfv
  have hax := hM idx (dedekindSentence m φ) hidx (fun _ => 0)
  unfold dedekindSentence at hax
  rw [REForm.eval_allN] at hax
  have h1 := hax zs
  rw [List.append_nil] at h1
  simp only [REForm.eval, REForm.eval_and, REForm.eval_ex] at h1
  have hpre : (∃ x, φ.eval (fun _ => 0) (x :: List.ofFn zs)) ∧
      (∃ u, ∀ x, (φ.shift 1 1).eval (fun _ => 0) (x :: u :: List.ofFn zs) →
        (REForm.leForm (.bvar 0) (.bvar 1)).eval (fun _ => 0) (x :: u :: List.ofFn zs)) := by
    refine ⟨hne, ?_⟩
    obtain ⟨u, hu⟩ := hbdd
    refine ⟨u, fun x hx => ?_⟩
    have hsh := REForm.eval_shift (fun _ => (0 : M)) φ [x] [u] (List.ofFn zs)
    rw [eval_leForm_mw hM]
    exact hu (hsh.mp hx)
  obtain ⟨s, hub, hleast⟩ := h1 hpre
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    have hsh := REForm.eval_shift (fun _ => (0 : M)) φ [x] [s] (List.ofFn zs)
    have := hub x (hsh.mpr hx)
    rw [eval_leForm_mw hM] at this
    exact this
  · intro u hu
    have hu' : ∀ x, (φ.shift 1 2).eval (fun _ => 0) (x :: u :: s :: List.ofFn zs) →
        (REForm.leForm (.bvar 0) (.bvar 1)).eval (fun _ => 0) (x :: u :: s :: List.ofFn zs) := by
      intro x hx
      have hsh := REForm.eval_shift (fun _ => (0 : M)) φ [x] [u, s] (List.ofFn zs)
      rw [eval_leForm_mw hM]
      exact hu (hsh.mp hx)
    have := hleast u hu'
    rw [eval_leForm_mw hM] at this
    exact this

/-- Negate variable 0 in `REForm`: `φ(-x, z)` via `∃ y, y + x = 0 ∧ φ(y, z)`. -/
def negVar0Form (φ : REForm) : REForm :=
  REForm.ex (.and (.eq (.add (.bvar 0) (.bvar 1)) .zero) (φ.shift 1 1))

lemma lcAt_negVar0Form {m : ℕ} {φ : REForm} (hlc : φ.lcAt (m + 1) = true) :
    (negVar0Form φ).lcAt (m + 1) = true := by
  unfold negVar0Form
  apply REForm.lcAt_ex
  apply REForm.lcAt_and
  · simp [REForm.lcAt, RETerm.lcAt]
  · exact REForm.lcAt_shift φ 1 1 (m + 1) hlc

lemma maxFVar_negVar0Form {φ : REForm} (hfv : φ.maxFVar = 0) :
    (negVar0Form φ).maxFVar = 0 := by
  unfold negVar0Form
  simp only [REForm.ex, REForm.and, REForm.not, REForm.maxFVar, RETerm.maxFVar,
    Nat.max_zero, REForm.maxFVar_shift, hfv]

/-- Semantic greatest lower bound for any definable 1-variable set in a model `M ⊨ mwAxioms`. -/
theorem mw_dedekind_glb (hM : ModelsMW M) (m : ℕ) (φ : REForm)
    (hlc : φ.lcAt (m + 1) = true) (hfv : φ.maxFVar = 0)
    (zs : Fin m → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    let S : Set M := { x : M | φ.eval (fun _ => 0) (x :: List.ofFn zs) }
    S.Nonempty → BddBelow S → ∃ s : M, IsGLB S s := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro S hne hbdd
  let ψ := negVar0Form φ
  have hψ_eval : ∀ x : M, ψ.eval (fun _ => 0) (x :: List.ofFn zs) ↔ -x ∈ S := by
    intro x
    simp only [ψ, negVar0Form, REForm.eval_ex, REForm.eval_and, REForm.eval, S, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hyx, hy⟩
      have hsh := REForm.eval_shift (fun _ => (0 : M)) φ [y] [x] (List.ofFn zs)
      have hy' : y = -x := by
        change y + x = 0 at hyx; linarith
      rw [← hy']
      exact hsh.mp hy
    · intro hx
      refine ⟨-x, ?_, ?_⟩
      · change -x + x = 0; ring
      · have hsh := REForm.eval_shift (fun _ => (0 : M)) φ [-x] [x] (List.ofFn zs)
        exact hsh.mpr hx
  have hne' : { x : M | ψ.eval (fun _ => 0) (x :: List.ofFn zs) }.Nonempty := by
    obtain ⟨x0, hx0⟩ := hne
    exact ⟨-x0, (hψ_eval (-x0)).mpr (by simpa using hx0)⟩
  have hbdd' : BddAbove { x : M | ψ.eval (fun _ => 0) (x :: List.ofFn zs) } := by
    obtain ⟨l, hl⟩ := hbdd
    refine ⟨-l, fun x hx => ?_⟩
    have h1 := hl ((hψ_eval x).mp hx)
    linarith
  obtain ⟨s, hs⟩ := mw_dedekind hM m ψ (lcAt_negVar0Form hlc) (maxFVar_negVar0Form hfv) zs hne' hbdd'
  refine ⟨-s, ?_, ?_⟩
  · intro x hx
    have h1 : -x ≤ s := hs.1 ((hψ_eval (-x)).mpr (by simpa using hx))
    linarith
  · intro l hl
    have h1 : s ≤ -l := hs.2 fun x hx => by
      have := hl ((hψ_eval x).mp hx)
      linarith
    linarith

end Dedekind

/-! ## Section 2: Uniform Lipschitz and Second-Order Taylor Bounds in `M ⊨ mwAxioms` -/

section TaylorBounds

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Second-order Taylor remainder bound for `mExp`:
for `|h| ≤ 1/2`, `|mExp (x + h) - mExp x - mExp x * h| ≤ 2 * mExp x * h^2`. -/
lemma abs_mExp_sub_linear_le (hM : ModelsMW M) (x : M) {h : M}
    (hh : letI := mwField hM; letI := mwLinearOrder hM; |h| ≤ (2 : M)⁻¹) :
    letI := mwField hM; letI := mwLinearOrder hM
    |mExp (x + h) - mExp x - mExp x * h| ≤ 2 * mExp x * (h * h) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have hexp_pos : (0 : M) < mExp x := mw_exp_pos hM x
  have htwo_pos : (0 : M) < 2 := by norm_num
  have hhalf_pos : (0 : M) < (2 : M)⁻¹ := inv_pos.mpr htwo_pos
  have hh_abs : -(2 : M)⁻¹ ≤ h ∧ h ≤ (2 : M)⁻¹ := abs_le.mp hh
  have h1mh : (2 : M)⁻¹ ≤ 1 - h := by
    have : (2 : M)⁻¹ + (2 : M)⁻¹ = 1 := by ring
    linarith
  have h1mh_pos : (0 : M) < 1 - h := lt_of_lt_of_le hhalf_pos h1mh
  have hge_h : 1 + h ≤ mExp h := mw_exp_ge hM h
  have hge_neg : 1 - h ≤ mExp (-h) := by
    have := mw_exp_ge hM (-h); linarith
  have hexp_h_pos : (0 : M) < mExp h := mw_exp_pos hM h
  have hexp_h_le : mExp h ≤ (1 - h)⁻¹ := by
    have hmul : (1 - h) * mExp h ≤ 1 := by
      have h1 : mExp (-h) * mExp h = 1 := by
        rw [mw_exp_neg hM h, inv_mul_cancel₀ (ne_of_gt hexp_h_pos)]
      nlinarith
    have := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos.mpr h1mh_pos))
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1mh_pos), one_mul, mul_one] at this
    exact this
  have hrem_nonneg : 0 ≤ mExp h - 1 - h := by linarith
  have hrem_le : mExp h - 1 - h ≤ 2 * (h * h) := by
    have hident : (1 - h)⁻¹ - 1 - h = (h * h) * (1 - h)⁻¹ := by
      field_simp [ne_of_gt h1mh_pos]; ring
    have hinv_le : (1 - h)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1mh_pos htwo_pos]; exact h1mh
    have hsq_nn : 0 ≤ h * h := mul_self_nonneg h
    have hmul_le : (h * h) * (1 - h)⁻¹ ≤ (h * h) * 2 :=
      mul_le_mul_of_nonneg_left hinv_le hsq_nn
    linarith
  have hfac : mExp (x + h) - mExp x - mExp x * h = mExp x * (mExp h - 1 - h) := by
    have ha : mExp (x + h) = mExp x * mExp h := m_exp_add hM x h
    rw [ha]; ring
  rw [hfac, abs_of_nonneg (mul_nonneg (le_of_lt hexp_pos) hrem_nonneg)]
  nlinarith

/-- Uniform value, Lipschitz, and second-order Taylor bounds for any `MvPolynomial` on `[-R, R]^m`
in any linearly ordered field. -/
lemma mvPoly_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} (P : MvPolynomial (Fin m) K) (R : K) (hR : 0 ≤ R) :
    ∃ B L C : K, 0 ≤ B ∧ 0 ≤ L ∧ 0 ≤ C ∧
      (∀ u : Fin m → K, (∀ j, |u j| ≤ R) → |aeval u P| ≤ B) ∧
      (∀ u v : Fin m → K, (∀ j, |u j| ≤ R) → (∀ j, |v j| ≤ R) →
        |aeval v P - aeval u P| ≤ L * ∑ j : Fin m, |v j - u j|) ∧
      (∀ u v : Fin m → K, (∀ j, |u j| ≤ R) → (∀ j, |v j| ≤ R) →
        |aeval v P - aeval u P - ∑ j : Fin m, aeval u (pderiv j P) * (v j - u j)| ≤
          C * (∑ j : Fin m, |v j - u j|) ^ 2) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      refine ⟨|a|, 0, 0, abs_nonneg a, le_refl 0, le_refl 0, ?_, ?_, ?_⟩
      · intro u _; simp
      · intro u v _ _; simp
      · intro u v _ _; simp
  | add P Q ihP ihQ =>
      obtain ⟨BP, LP, CP, hBP, hLP, hCP, hP_val, hP_lip, hP_tay⟩ := ihP
      obtain ⟨BQ, LQ, CQ, hBQ, hLQ, hCQ, hQ_val, hQ_lip, hQ_tay⟩ := ihQ
      refine ⟨BP + BQ, LP + LQ, CP + CQ, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
      · intro u hu
        rw [map_add]
        exact (abs_add_le _ _).trans (add_le_add (hP_val u hu) (hQ_val u hu))
      · intro u v hu hv
        have h1 : aeval v (P + Q) - aeval u (P + Q) =
            (aeval v P - aeval u P) + (aeval v Q - aeval u Q) := by
          simp only [map_add]; ring
        rw [h1]
        calc |(aeval v P - aeval u P) + (aeval v Q - aeval u Q)|
            ≤ |aeval v P - aeval u P| + |aeval v Q - aeval u Q| := abs_add_le _ _
          _ ≤ LP * ∑ j, |v j - u j| + LQ * ∑ j, |v j - u j| :=
              add_le_add (hP_lip u v hu hv) (hQ_lip u v hu hv)
          _ = (LP + LQ) * ∑ j, |v j - u j| := by ring
      · intro u v hu hv
        have h1 : aeval v (P + Q) - aeval u (P + Q) -
              ∑ j, aeval u (pderiv j (P + Q)) * (v j - u j) =
            (aeval v P - aeval u P - ∑ j, aeval u (pderiv j P) * (v j - u j)) +
            (aeval v Q - aeval u Q - ∑ j, aeval u (pderiv j Q) * (v j - u j)) := by
          simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
        rw [h1]
        calc _ ≤ |aeval v P - aeval u P - ∑ j, aeval u (pderiv j P) * (v j - u j)| +
                |aeval v Q - aeval u Q - ∑ j, aeval u (pderiv j Q) * (v j - u j)| := abs_add_le _ _
          _ ≤ CP * (∑ j, |v j - u j|) ^ 2 + CQ * (∑ j, |v j - u j|) ^ 2 :=
              add_le_add (hP_tay u v hu hv) (hQ_tay u v hu hv)
          _ = (CP + CQ) * (∑ j, |v j - u j|) ^ 2 := by ring
  | mul_X P k ihP =>
      obtain ⟨BP, LP, CP, hBP, hLP, hCP, hP_val, hP_lip, hP_tay⟩ := ihP
      refine ⟨BP * R, LP * R + BP, CP * R + LP,
        mul_nonneg hBP hR, by nlinarith, by nlinarith, ?_, ?_, ?_⟩
      · intro u hu
        rw [map_mul, aeval_X, abs_mul]
        exact mul_le_mul (hP_val u hu) (hu k) (abs_nonneg _) hBP
      · intro u v hu hv
        have h1 : aeval v (P * X k) - aeval u (P * X k) =
            (aeval v P - aeval u P) * v k + aeval u P * (v k - u k) := by
          simp only [map_mul, aeval_X]; ring
        rw [h1]
        have hsum_ge : |v k - u k| ≤ ∑ j : Fin m, |v j - u j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j - u j)) (Finset.mem_univ k)
        calc |(aeval v P - aeval u P) * v k + aeval u P * (v k - u k)|
            ≤ |(aeval v P - aeval u P) * v k| + |aeval u P * (v k - u k)| := abs_add_le _ _
          _ = |aeval v P - aeval u P| * |v k| + |aeval u P| * |v k - u k| := by
              rw [abs_mul, abs_mul]
          _ ≤ (LP * ∑ j, |v j - u j|) * R + BP * ∑ j, |v j - u j| := by
              gcongr
              · exact hP_lip u v hu hv
              · exact hv k
              · exact hP_val u hu
          _ = (LP * R + BP) * ∑ j, |v j - u j| := by ring
      · intro u v hu hv
        have hderiv : ∑ j : Fin m, aeval u (pderiv j (P * X k)) * (v j - u j) =
            (∑ j : Fin m, aeval u (pderiv j P) * (v j - u j)) * u k +
              aeval u P * (v k - u k) := by
          have hpd : ∀ j : Fin m, aeval u (pderiv j (P * X k)) * (v j - u j) =
              aeval u (pderiv j P) * (v j - u j) * u k +
                (if j = k then aeval u P * (v j - u j) else 0) := by
            intro j
            simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X]
            by_cases hjk : j = k
            · subst hjk
              simp only [Pi.single_eq_same, map_one, mul_one, ite_true]
              ring
            · have hne : k ≠ j := Ne.symm hjk
              simp only [Pi.single_eq_of_ne hne, map_zero, mul_zero, zero_add, hjk, ite_false]
              ring
          simp_rw [hpd, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        have h1 : aeval v (P * X k) - aeval u (P * X k) -
              ∑ j : Fin m, aeval u (pderiv j (P * X k)) * (v j - u j) =
            (aeval v P - aeval u P - ∑ j, aeval u (pderiv j P) * (v j - u j)) * u k +
            (aeval v P - aeval u P) * (v k - u k) := by
          rw [hderiv]; simp only [map_mul, aeval_X]; ring
        rw [h1]
        have hsum_nn : 0 ≤ ∑ j : Fin m, |v j - u j| :=
          Finset.sum_nonneg fun j _ => abs_nonneg _
        have hsum_ge : |v k - u k| ≤ ∑ j : Fin m, |v j - u j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j - u j)) (Finset.mem_univ k)
        calc _ ≤ |(aeval v P - aeval u P - ∑ j, aeval u (pderiv j P) * (v j - u j)) * u k| +
                |(aeval v P - aeval u P) * (v k - u k)| := abs_add_le _ _
          _ = |aeval v P - aeval u P - ∑ j, aeval u (pderiv j P) * (v j - u j)| * |u k| +
                |aeval v P - aeval u P| * |v k - u k| := by rw [abs_mul, abs_mul]
          _ ≤ (CP * (∑ j, |v j - u j|) ^ 2) * R +
                (LP * ∑ j, |v j - u j|) * (∑ j, |v j - u j|) := by
              gcongr
              · exact hP_tay u v hu hv
              · exact hu k
              · exact hP_lip u v hu hv
          _ = (CP * R + LP) * (∑ j, |v j - u j|) ^ 2 := by ring

/-- Uniform value, Lipschitz, and second-order Taylor bounds for an exponential polynomial
`P(x, exp(x))` on `[-R, R]^n` in any model `M ⊨ mwAxioms`. -/
lemma expPoly_taylor_bound (hM : ModelsMW M) {n : ℕ}
    (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M)
    (R : M) (hR : letI := mwField hM; letI := mwLinearOrder hM; 0 ≤ R) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ L C : M, 0 ≤ L ∧ 0 ≤ C ∧
      (∀ x y : Fin n → M, (∀ j, |x j| ≤ R) → (∀ j, |y j| ≤ R) →
        (∀ j, |y j - x j| ≤ (2 : M)⁻¹) →
        |aeval (expLiftRing (mExp (M := M)) n y) P -
          aeval (expLiftRing (mExp (M := M)) n x) P| ≤ L * ∑ j : Fin n, |y j - x j|) ∧
      (∀ x y : Fin n → M, (∀ j, |x j| ≤ R) → (∀ j, |y j| ≤ R) →
        (∀ j, |y j - x j| ≤ (2 : M)⁻¹) →
        |aeval (expLiftRing (mExp (M := M)) n y) P -
          aeval (expLiftRing (mExp (M := M)) n x) P -
          ∑ j : Fin n, aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n j P) * (y j - x j)| ≤
          C * (∑ j : Fin n, |y j - x j|) ^ 2) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  let E : M := mExp R
  have hE_pos : 0 < E := mw_exp_pos hM R
  let R' : M := max R E
  have hR'_nn : 0 ≤ R' := le_trans hR (le_max_left R E)
  obtain ⟨BP, LP, CP, hBP, hLP, hCP, _, hP_lip, hP_tay⟩ := mvPoly_bounds P R' hR'_nn
  -- Also bound `|aeval u (pderiv (Fin.natAdd n j) P)|` on `[-R', R']^{2n}`
  have hpd_bdd : ∃ D : M, 0 ≤ D ∧ ∀ (j : Fin n) (u : Fin (n + n) → M),
      (∀ k, |u k| ≤ R') → |aeval u (pderiv (Fin.natAdd n j) P)| ≤ D := by
    have h1 : ∀ j : Fin n, ∃ Dj : M, 0 ≤ Dj ∧ ∀ u : Fin (n + n) → M,
        (∀ k, |u k| ≤ R') → |aeval u (pderiv (Fin.natAdd n j) P)| ≤ Dj := fun j => by
      obtain ⟨Bj, _, _, hBj, _, _, hval, _, _⟩ := mvPoly_bounds (pderiv (Fin.natAdd n j) P) R' hR'_nn
      exact ⟨Bj, hBj, hval⟩
    choose Dj hDj_nn hDj using h1
    refine ⟨∑ j : Fin n, Dj j, Finset.sum_nonneg fun j _ => hDj_nn j, fun j u hu => ?_⟩
    exact (hDj j u hu).trans
      (Finset.single_le_sum (fun i _ => hDj_nn i) (Finset.mem_univ j))
  obtain ⟨D, hD_nn, hD⟩ := hpd_bdd
  -- Helper: if `|x j| ≤ R`, then `|expLiftRing x k| ≤ R'`
  have hlift_bdd : ∀ (x : Fin n → M), (∀ j, |x j| ≤ R) →
      ∀ k : Fin (n + n), |expLiftRing (mExp (M := M)) n x k| ≤ R' := by
    intro x hx k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [expLiftRing, Fin.coe_castAdd, dif_pos j.2, Fin.eta]
      exact (hx j).trans (le_max_left R E)
    · simp only [expLiftRing, Fin.coe_natAdd, dif_neg (show ¬ n + j.1 < n by omega),
        Nat.add_sub_cancel_left, Fin.eta]
      have hpos : 0 < mExp (x j) := mw_exp_pos hM (x j)
      rw [abs_of_pos hpos]
      have hle : x j ≤ R := (abs_le.mp (hx j)).2
      exact (mExp_mono hM hle).trans (le_max_right R E)
  -- Helper: `∑ k, |expLiftRing y k - expLiftRing x k| ≤ (1 + 2 * E) * ∑ j, |y j - x j|`
  have hlift_diff : ∀ (x y : Fin n → M), (∀ j, |x j| ≤ R) → (∀ j, |y j - x j| ≤ (2 : M)⁻¹) →
      ∑ k : Fin (n + n), |expLiftRing (mExp (M := M)) n y k -
          expLiftRing (mExp (M := M)) n x k| ≤
        (1 + 2 * E) * ∑ j : Fin n, |y j - x j| := by
    intro x y hx hxy
    rw [Fin.sum_univ_add]
    have hleft : ∑ j : Fin n, |expLiftRing (mExp (M := M)) n y (Fin.castAdd n j) -
          expLiftRing (mExp (M := M)) n x (Fin.castAdd n j)| = ∑ j : Fin n, |y j - x j| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [expLiftRing, dif_pos j.2]
    have hright : ∑ j : Fin n, |expLiftRing (mExp (M := M)) n y (Fin.natAdd n j) -
          expLiftRing (mExp (M := M)) n x (Fin.natAdd n j)| ≤
        (2 * E) * ∑ j : Fin n, |y j - x j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [expLiftRing, Fin.coe_natAdd, dif_neg (show ¬ n + j.1 < n by omega),
        Nat.add_sub_cancel_left, Fin.eta]
      have hexp_eq : mExp (y j) - mExp (x j) = mExp (x j) * (mExp (y j - x j) - 1) := by
        have ha : mExp (x j + (y j - x j)) = mExp (x j) * mExp (y j - x j) :=
          m_exp_add hM (x j) (y j - x j)
        rw [add_sub_cancel] at ha; rw [ha]; ring
      rw [hexp_eq, abs_mul, abs_of_pos (mw_exp_pos hM (x j))]
      have h1 : |mExp (y j - x j) - 1| ≤ 2 * |y j - x j| := abs_mExp_sub_one_le hM (hxy j)
      have h2 : mExp (x j) ≤ E := mExp_mono hM (abs_le.mp (hx j)).2
      nlinarith [abs_nonneg (y j - x j), mw_exp_pos hM (x j)]
    rw [hleft]; linarith
  refine ⟨LP * (1 + 2 * E), CP * (1 + 2 * E) ^ 2 + 2 * D * E,
    by nlinarith, by nlinarith, ?_, ?_⟩
  · intro x y hx hy hxy
    calc |aeval (expLiftRing (mExp (M := M)) n y) P -
            aeval (expLiftRing (mExp (M := M)) n x) P|
        ≤ LP * ∑ k : Fin (n + n),
            |expLiftRing (mExp (M := M)) n y k - expLiftRing (mExp (M := M)) n x k| :=
          hP_lip _ _ (hlift_bdd x hx) (hlift_bdd y hy)
      _ ≤ LP * ((1 + 2 * E) * ∑ j : Fin n, |y j - x j|) :=
          mul_le_mul_of_nonneg_left (hlift_diff x y hx hxy) hLP
      _ = (LP * (1 + 2 * E)) * ∑ j : Fin n, |y j - x j| := by ring
  · intro x y hx hy hxy
    set u := expLiftRing (mExp (M := M)) n x
    set v := expLiftRing (mExp (M := M)) n y
    have hsplit : aeval v P - aeval u P -
          ∑ j : Fin n, aeval u (expPDerivRing n j P) * (y j - x j) =
        (aeval v P - aeval u P - ∑ k : Fin (n + n), aeval u (pderiv k P) * (v k - u k)) +
        ∑ j : Fin n, aeval u (pderiv (Fin.natAdd n j) P) *
          (mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j)) := by
      have hsum_k : ∑ k : Fin (n + n), aeval u (pderiv k P) * (v k - u k) =
          ∑ j : Fin n, aeval u (pderiv (Fin.castAdd n j) P) * (y j - x j) +
          ∑ j : Fin n, aeval u (pderiv (Fin.natAdd n j) P) * (mExp (y j) - mExp (x j)) := by
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [u, v, expLiftRing, dif_pos j.2]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [u, v, expLiftRing, dif_neg (show ¬ n + j.1 < n by omega)]
      have hsum_ed : ∑ j : Fin n, aeval u (expPDerivRing n j P) * (y j - x j) =
          ∑ j : Fin n, aeval u (pderiv (Fin.castAdd n j) P) * (y j - x j) +
          ∑ j : Fin n, aeval u (pderiv (Fin.natAdd n j) P) * (mExp (x j) * (y j - x j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [expPDerivRing, map_add, map_mul, aeval_X, u, expLiftRing, Fin.coe_natAdd,
          dif_neg (show ¬ n + j.1 < n by omega), Nat.add_sub_cancel_left, Fin.eta]
        ring
      rw [hsum_k, hsum_ed]
      have : ∀ j : Fin n,
          aeval u (pderiv (Fin.natAdd n j) P) * (mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j)) =
          aeval u (pderiv (Fin.natAdd n j) P) * (mExp (y j) - mExp (x j)) -
          aeval u (pderiv (Fin.natAdd n j) P) * (mExp (x j) * (y j - x j)) := fun j => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have hterm1 : |aeval v P - aeval u P - ∑ k : Fin (n + n), aeval u (pderiv k P) * (v k - u k)| ≤
        CP * (1 + 2 * E) ^ 2 * (∑ j : Fin n, |y j - x j|) ^ 2 := by
      have h1 := hP_tay u v (hlift_bdd x hx) (hlift_bdd y hy)
      have h2 := hlift_diff x y hx hxy
      have hnn : 0 ≤ ∑ k : Fin (n + n), |v k - u k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsq : (∑ k : Fin (n + n), |v k - u k|) ^ 2 ≤
          ((1 + 2 * E) * ∑ j : Fin n, |y j - x j|) ^ 2 := by
        have hnn2 : 0 ≤ ∑ j : Fin n, |y j - x j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith
      calc _ ≤ CP * (∑ k : Fin (n + n), |v k - u k|) ^ 2 := h1
        _ ≤ CP * ((1 + 2 * E) * ∑ j : Fin n, |y j - x j|) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hCP
        _ = CP * (1 + 2 * E) ^ 2 * (∑ j : Fin n, |y j - x j|) ^ 2 := by ring
    have hterm2 : |∑ j : Fin n, aeval u (pderiv (Fin.natAdd n j) P) *
          (mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j))| ≤
        2 * D * E * (∑ j : Fin n, |y j - x j|) ^ 2 := by
      calc _ ≤ ∑ j : Fin n, |aeval u (pderiv (Fin.natAdd n j) P) *
              (mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, D * (2 * E * ((y j - x j) * (y j - x j))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hpd := hD j u (hlift_bdd x hx)
            have hexp_rem : |mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j)| ≤
                2 * mExp (x j) * ((y j - x j) * (y j - x j)) := by
              have h := abs_mExp_sub_linear_le hM (x j) (hxy j)
              rwa [add_sub_cancel] at h
            have hleE : mExp (x j) ≤ E := mExp_mono hM (abs_le.mp (hx j)).2
            have hsq_nn : 0 ≤ (y j - x j) * (y j - x j) := mul_self_nonneg _
            have hrem2 : |mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j)| ≤
                2 * E * ((y j - x j) * (y j - x j)) := by nlinarith
            exact mul_le_mul hpd hrem2 (abs_nonneg _) hD_nn
        _ = 2 * D * E * ∑ j : Fin n, |y j - x j| ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq_abs]; ring
        _ ≤ 2 * D * E * (∑ j : Fin n, |y j - x j|) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by nlinarith)
            have hle : ∀ j : Fin n, |y j - x j| ^ 2 ≤ |y j - x j| * ∑ i : Fin n, |y i - x i| := by
              intro j
              rw [sq]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun i _ => abs_nonneg (y i - x i)) (Finset.mem_univ j))
                (abs_nonneg _)
            calc ∑ j : Fin n, |y j - x j| ^ 2
                ≤ ∑ j : Fin n, |y j - x j| * ∑ i : Fin n, |y i - x i| :=
                  Finset.sum_le_sum fun j _ => hle j
              _ = (∑ j : Fin n, |y j - x j|) ^ 2 := by rw [← Finset.sum_mul, sq]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ _ := add_le_add hterm1 hterm2
      _ = (CP * (1 + 2 * E) ^ 2 + 2 * D * E) * (∑ j : Fin n, |y j - x j|) ^ 2 := by ring

end TaylorBounds

/-! ## Section 3: Definable Attainment of Infimum on Closed Varieties & Boxes -/

section MinAttainment

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Helper: `RETerm` for `(t_1 - t_2)^2`. -/
def sqSubTerm (t1 t2 : RETerm) : RETerm :=
  .mul (.add t1 (.neg t2)) (.add t1 (.neg t2))

lemma lcAt_sqSubTerm {k : ℕ} {t1 t2 : RETerm}
    (h1 : t1.lcAt k = true) (h2 : t2.lcAt k = true) :
    (sqSubTerm t1 t2).lcAt k = true := by
  simp [sqSubTerm, RETerm.lcAt, h1, h2]

lemma maxFVar_sqSubTerm {t1 t2 : RETerm}
    (h1 : t1.maxFVar = 0) (h2 : t2.maxFVar = 0) :
    (sqSubTerm t1 t2).maxFVar = 0 := by
  simp [sqSubTerm, RETerm.maxFVar, h1, h2]

lemma eval_sqSubTerm {K : Type*} [CommRing K] {f : K → K} (fenv : ℕ → K) (benv : List K)
    (t1 t2 : RETerm) :
    letI := ringUnaryStructure K f
    (sqSubTerm t1 t2).eval fenv benv = (t1.eval fenv benv - t2.eval fenv benv) ^ 2 := by
  letI := ringUnaryStructure K f
  change (t1.eval fenv benv + -t2.eval fenv benv) * (t1.eval fenv benv + -t2.eval fenv benv) = _
  ring

/-- Helper: `REForm` asserting `|s - t| ≤ e` (i.e. `s - t ≤ e ∧ t - s ≤ e`). -/
def absSubLeForm (s t e : RETerm) : REForm :=
  .and (REForm.leForm (.add s (.neg t)) e) (REForm.leForm (.add t (.neg s)) e)

lemma lcAt_absSubLeForm {k : ℕ} {s t e : RETerm}
    (hs : s.lcAt k = true) (ht : t.lcAt k = true) (he : e.lcAt k = true) :
    (absSubLeForm s t e).lcAt k = true := by
  apply REForm.lcAt_and <;> apply REForm.lcAt_leForm <;> simp [RETerm.lcAt, hs, ht, he]

lemma maxFVar_absSubLeForm {s t e : RETerm}
    (hs : s.maxFVar = 0) (ht : t.maxFVar = 0) (he : e.maxFVar = 0) :
    (absSubLeForm s t e).maxFVar = 0 := by
  unfold absSubLeForm
  simp only [REForm.and, REForm.not, REForm.leForm, REForm.ex, REForm.maxFVar,
    RETerm.maxFVar, RETerm.maxFVar_shift, hs, ht, he, Nat.max_zero]

lemma eval_absSubLeForm_mw (hM : ModelsMW M) (fenv : ℕ → M) (benv : List M) (s t e : RETerm) :
    letI := mwField hM; letI := mwLinearOrder hM
    (absSubLeForm s t e).eval fenv benv ↔ |s.eval fenv benv - t.eval fenv benv| ≤ e.eval fenv benv := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  rw [absSubLeForm, REForm.eval_and, eval_leForm_mw hM, eval_leForm_mw hM, abs_le]
  change (s.eval fenv benv + -(t.eval fenv benv) ≤ e.eval fenv benv ∧
    t.eval fenv benv + -(s.eval fenv benv) ≤ e.eval fenv benv) ↔ _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Helper: `REForm` for `0 < t`. -/
def ltZeroForm (t : RETerm) : REForm :=
  .and (.not (.eq .zero t)) (REForm.leForm .zero t)

lemma lcAt_ltZeroForm {k : ℕ} {t : RETerm} (ht : t.lcAt k = true) :
    (ltZeroForm t).lcAt k = true := by
  apply REForm.lcAt_and
  · apply REForm.lcAt_not; simp [REForm.lcAt, RETerm.lcAt, ht]
  · exact REForm.lcAt_leForm (by simp [RETerm.lcAt]) ht

lemma maxFVar_ltZeroForm {t : RETerm} (ht : t.maxFVar = 0) :
    (ltZeroForm t).maxFVar = 0 := by
  unfold ltZeroForm
  simp only [REForm.and, REForm.not, REForm.leForm, REForm.ex, REForm.maxFVar,
    RETerm.maxFVar, RETerm.maxFVar_shift, ht, Nat.max_zero]

lemma eval_ltZeroForm_mw (hM : ModelsMW M) (fenv : ℕ → M) (benv : List M) (t : RETerm) :
    letI := mwField hM; letI := mwLinearOrder hM
    (ltZeroForm t).eval fenv benv ↔ (0 : M) < t.eval fenv benv := by
  letI := mwField hM; letI := mwLinearOrder hM
  exact eval_ltForm_mw hM fenv benv .zero t

/-- Generic definable attainment of infimum:
Suppose `φ(y_0, ..., y_{n-1}, z_0, ..., z_{m-1})` defines a closed nonempty subset `Z ⊆ M^n`,
and `fTerm(y, z)` defines a continuous non-negative function `f : M^n → M` that is coercive
(`f(y) ≤ C → ∀ j, |y j| ≤ B`). Then `f` attains its minimum on `Z`! -/
theorem mw_definable_min_attained (hM : ModelsMW M) (n m : ℕ)
    (φ : REForm) (hlc_φ : φ.lcAt (n + m) = true) (hfv_φ : φ.maxFVar = 0)
    (fTerm : RETerm) (hlc_f : fTerm.lcAt (n + m) = true) (hfv_f : fTerm.maxFVar = 0)
    (zs : Fin m → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    let Z : Set (Fin n → M) := { y | φ.eval (fun _ => 0) (List.ofFn y ++ List.ofFn zs) }
    let f : (Fin n → M) → M := fun y => fTerm.eval (fun _ => 0) (List.ofFn y ++ List.ofFn zs)
    Z.Nonempty →
    (∀ y ∈ Z, 0 ≤ f y) →
    (∀ y : Fin n → M, (∀ ε : M, 0 < ε → ∃ y' ∈ Z, ∀ j, |y' j - y j| ≤ ε) → y ∈ Z) →
    (∀ y : Fin n → M, ∀ δ : M, 0 < δ → ∃ ε : M, 0 < ε ∧
      ∀ y' : Fin n → M, (∀ j, |y' j - y j| ≤ ε) → |f y' - f y| ≤ δ) →
    (∀ C : M, ∃ B : M, 0 ≤ B ∧ ∀ y ∈ Z, f y ≤ C → ∀ j, |y j| ≤ B) →
    ∃ a : Fin n → M, a ∈ Z ∧ ∀ y ∈ Z, f a ≤ f y := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro Z f hZ_ne hf_nn hZ_closed hf_cont hf_coerc
  -- Step 1: Find `mVal = inf { f y | y ∈ Z }` using `mw_dedekind_glb`
  -- Formula `ψ_inf(t, zs) := ∃ y_0 ... y_{n-1}, φ(y, zs) ∧ fTerm(y, zs) = t`
  -- Inside `exN n`, benv is `List.ofFn y ++ (t :: List.ofFn zs)`.
  -- So `t` is at bvar `n`, `y_j` at bvar `j`, `zs_i` at bvar `n + 1 + i`.
  -- `φ.shift n 1` shifts bvars ≥ n by +1, so `y` stays at `0..n-1` and `zs` shifts to `n+1..n+m`!
  let ψ_inf : REForm :=
    REForm.exN n (.and (φ.shift n 1) (.eq (fTerm.shift n 1) (.bvar n)))
  have hψ_inf_lc : ψ_inf.lcAt (m + 1) = true := by
    apply REForm.lcAt_exN
    apply REForm.lcAt_and
    · have h := REForm.lcAt_shift φ n 1 (n + m) hlc_φ
      rwa [show n + m + 1 = m + 1 + n by omega] at h
    · simp only [REForm.lcAt, RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, by omega⟩
      have h := RETerm.lcAt_shift n 1 (n + m) fTerm hlc_f
      rwa [show n + m + 1 = m + 1 + n by omega] at h
  have hψ_inf_fv : ψ_inf.maxFVar = 0 := by
    unfold ψ_inf
    apply maxFVar_exN
    simp only [REForm.and, REForm.not, REForm.maxFVar, RETerm.maxFVar,
      REForm.maxFVar_shift, RETerm.maxFVar_shift, hfv_φ, hfv_f, Nat.max_zero]
  have hψ_inf_eval : ∀ t : M,
      ψ_inf.eval (fun _ => 0) (t :: List.ofFn zs) ↔ ∃ y ∈ Z, f y = t := by
    intro t
    rw [REForm.eval_exN]
    refine exists_congr fun y => ?_
    rw [REForm.eval_and]
    have hsh1 := REForm.eval_shift (fun _ => (0 : M)) φ (List.ofFn y) [t] (List.ofFn zs)
    have hsh2 := RETerm.eval_shift (fun _ => (0 : M)) (List.ofFn y) [t] (List.ofFn zs) fTerm
    rw [List.length_ofFn] at hsh1 hsh2
    simp only [List.length_singleton, List.append_assoc, List.singleton_append] at hsh1 hsh2
    rw [hsh1]
    have hbvar : (RETerm.bvar n).eval (fun _ => 0) (List.ofFn y ++ t :: List.ofFn zs) = t := by
      simp only [RETerm.eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self]
      rfl
    change (y ∈ Z ∧ (fTerm.shift n 1).eval (fun _ => 0) (List.ofFn y ++ t :: List.ofFn zs) =
      (RETerm.bvar n).eval (fun _ => 0) (List.ofFn y ++ t :: List.ofFn zs)) ↔ _
    rw [hsh2, hbvar]
  have hS_ne : { t : M | ψ_inf.eval (fun _ => 0) (t :: List.ofFn zs) }.Nonempty := by
    obtain ⟨y0, hy0⟩ := hZ_ne
    exact ⟨f y0, (hψ_inf_eval (f y0)).mpr ⟨y0, hy0, rfl⟩⟩
  have hS_bdd : BddBelow { t : M | ψ_inf.eval (fun _ => 0) (t :: List.ofFn zs) } := by
    refine ⟨0, fun t ht => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (hψ_inf_eval t).mp ht
    exact hf_nn y hy
  obtain ⟨mVal, hmVal_lb, hmVal_glb⟩ := mw_dedekind_glb hM m ψ_inf hψ_inf_lc hψ_inf_fv zs hS_ne hS_bdd
  have hmVal_le : ∀ y ∈ Z, mVal ≤ f y := fun y hy =>
    hmVal_lb ((hψ_inf_eval (f y)).mpr ⟨y, hy, rfl⟩)
  -- Step 2: Inductively construct coordinates `a_0, ..., a_{n-1}` such that for each `k ≤ n`,
  -- `∀ ε > 0, ∃ y ∈ Z, f y ≤ mVal + ε ∧ ∀ j < k, |y j - a j| ≤ ε`.
  obtain ⟨B, hB_nn, hB⟩ := hf_coerc (mVal + 1)
  have hstep : ∀ k : ℕ, (hk : k ≤ n) →
      ∃ a : Fin k → M, ∀ ε : M, 0 < ε →
        ∃ y ∈ Z, f y ≤ mVal + ε ∧ ∀ j : Fin k, |y ⟨j.1, lt_of_lt_of_le j.2 hk⟩ - a j| ≤ ε := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨Fin.elim0, fun ε hε => ?_⟩
        by_contra hno
        push_neg at hno
        have hlb : mVal + ε ∈ lowerBounds { t : M | ψ_inf.eval (fun _ => 0) (t :: List.ofFn zs) } := by
          intro t ht
          obtain ⟨y, hy, rfl⟩ := (hψ_inf_eval t).mp ht
          have h1 := hno y hy
          by_contra hlt
          push_neg at hlt
          obtain ⟨j, _⟩ := h1 (le_of_lt hlt)
          exact Fin.elim0 j
        have := hmVal_glb hlb
        linarith
    | succ k ih =>
        intro hkn
        obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hkn)
        -- Define S_k = { t : M | ∃ ε > 0, ∀ y ∈ Z, (f y ≤ mVal + ε ∧ ∀ j < k, |y j - a j| ≤ ε) → t ≤ y_k }
        -- Parameters: `mVal` (bvar 1), `a 0, ..., a (k-1)` (bvars 2..k+1), `zs` (bvars k+2..k+m+1).
        -- Under `∃ ε, ∀ y_0 ... y_{n-1}`, benv is:
        -- `List.ofFn y ++ [ε, t, mVal] ++ List.ofFn a ++ List.ofFn zs`
        -- Indices in benv:
        --   `y_j`: `j` (for `j < n`)
        --   `ε`: `n`
        --   `t`: `n + 1`
        --   `mVal`: `n + 2`
        --   `a_j`: `n + 3 + j` (for `j < k`)
        --   `zs_i`: `n + 3 + k + i` (for `i < m`)
        let condY : REForm :=
          .and (φ.shift n (3 + k))
            (.and (REForm.leForm (fTerm.shift n (3 + k)) (.add (.bvar (n + 2)) (.bvar n)))
              (REForm.andList (List.ofFn fun j : Fin k =>
                absSubLeForm (.bvar j.1) (.bvar (n + 3 + j.1)) (.bvar n))))
        let ψ_k : REForm :=
          .ex (.and (ltZeroForm (.bvar 0))
            (REForm.allN n (.imp condY (REForm.leForm (.bvar (n + 1)) (.bvar k)))))
        let params : Fin (1 + k + m) → M := fun i =>
          if h0 : i.1 = 0 then mVal
          else if h1 : i.1 < 1 + k then a ⟨i.1 - 1, by omega⟩
          else zs ⟨i.1 - (1 + k), by omega⟩
        have hparams_list : List.ofFn params = mVal :: (List.ofFn a ++ List.ofFn zs) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2
            rw [List.getElem_ofFn]
            cases i with
            | zero => simp [params]
            | succ i' =>
                simp only [List.getElem_cons_succ, params, Nat.succ_ne_zero, ↓reduceDIte]
                split_ifs with hlt
                · rw [List.getElem_append_left (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
                  rfl
                · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
                    List.getElem_ofFn]
                  congr 1; apply Fin.ext; simp [List.length_ofFn]; omega
        have hψ_k_lc : ψ_k.lcAt ((1 + k + m) + 1) = true := by
          apply REForm.lcAt_ex
          apply REForm.lcAt_and
          · exact lcAt_ltZeroForm (by simp [RETerm.lcAt])
          · apply REForm.lcAt_allN
            simp only [REForm.lcAt, Bool.and_eq_true]
            refine ⟨?_, REForm.lcAt_leForm (by simp [RETerm.lcAt]; omega)
              (by simp [RETerm.lcAt]; omega)⟩
            apply REForm.lcAt_and
            · have h := REForm.lcAt_shift φ n (3 + k) (n + m) hlc_φ
              rwa [show n + m + (3 + k) = 1 + k + m + 1 + 1 + n by omega] at h
            · apply REForm.lcAt_and
              · apply REForm.lcAt_leForm
                · have h := RETerm.lcAt_shift n (3 + k) (n + m) fTerm hlc_f
                  rwa [show n + m + (3 + k) = 1 + k + m + 1 + 1 + n by omega] at h
                · simp [RETerm.lcAt]; omega
              · apply REForm.lcAt_andList
                intro ψ hψ
                rw [List.mem_ofFn] at hψ
                obtain ⟨j, rfl⟩ := hψ
                exact lcAt_absSubLeForm (by simp [RETerm.lcAt]; omega)
                  (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt])
        have hψ_k_fv : ψ_k.maxFVar = 0 := by
          unfold ψ_k condY
          simp only [REForm.ex, REForm.and, REForm.not, REForm.maxFVar, Nat.max_zero,
            Nat.max_eq_zero_iff]
          refine ⟨maxFVar_ltZeroForm rfl, ?_⟩
          apply maxFVar_allN
          simp only [REForm.and, REForm.not, REForm.leForm, REForm.ex, REForm.maxFVar,
            RETerm.maxFVar, REForm.maxFVar_shift, RETerm.maxFVar_shift, hfv_φ, hfv_f,
            Nat.max_zero]
          apply maxFVar_andList
          intro ψ hψ
          rw [List.mem_ofFn] at hψ
          obtain ⟨j, rfl⟩ := hψ
          exact maxFVar_absSubLeForm rfl rfl rfl
        have hψ_k_eval : ∀ t : M, ψ_k.eval (fun _ => 0) (t :: List.ofFn params) ↔
            ∃ ε : M, 0 < ε ∧ ∀ y ∈ Z,
              (f y ≤ mVal + ε ∧ ∀ j : Fin k, |y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hkn)⟩ - a j| ≤ ε) →
              t ≤ y ⟨k, hkn⟩ := by
          intro t
          rw [hparams_list]
          simp only [ψ_k, REForm.eval_ex, REForm.eval_and, eval_ltZeroForm_mw hM, REForm.eval_allN]
          refine exists_congr fun ε => and_congr Iff.rfl ?_
          refine forall_congr' fun y => ?_
          set benv := List.ofFn y ++ (ε :: t :: mVal :: (List.ofFn a ++ List.ofFn zs))
          have hget_y : ∀ (i : Fin n), benv.getD i.1 0 = y i := fun i => by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact i.2),
              List.getElem?_ofFn, dif_pos i.2]; rfl
          have hget_eps : benv.getD n 0 = ε := by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn,
              Nat.sub_self]; rfl
          have hget_t : benv.getD (n + 1) 0 = t := by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
              show n + 1 - n = 1 by omega]; rfl
          have hget_m : benv.getD (n + 2) 0 = mVal := by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
              show n + 2 - n = 2 by omega]; rfl
          have hget_a : ∀ j : Fin k, benv.getD (n + 3 + j.1) 0 = a j := fun j => by
            simp only [benv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
              show n + 3 + j.1 - n = j.1 + 3 by omega]
            simp only [List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2),
              List.getElem?_ofFn, dif_pos j.2]; rfl
          have hsh_mid : (ε :: t :: mVal :: List.ofFn a).length = 3 + k := by
            simp [List.length_ofFn]; omega
          have hsh_phi : (φ.shift n (3 + k)).eval (fun _ => 0) benv ↔ y ∈ Z := by
            have h := REForm.eval_shift (fun _ => (0 : M)) φ (List.ofFn y)
              (ε :: t :: mVal :: List.ofFn a) (List.ofFn zs)
            rw [List.length_ofFn, hsh_mid] at h
            simpa [benv, Z, List.append_assoc] using h
          have hsh_f : (fTerm.shift n (3 + k)).eval (fun _ => 0) benv = f y := by
            have h := RETerm.eval_shift (fun _ => (0 : M)) (List.ofFn y)
              (ε :: t :: mVal :: List.ofFn a) (List.ofFn zs) fTerm
            rw [List.length_ofFn, hsh_mid] at h
            simpa [benv, f, List.append_assoc] using h
          simp only [REForm.eval, condY, REForm.eval_and, REForm.eval_andList,
            eval_leForm_mw hM, hsh_phi]
          have h1 : (fTerm.shift n (3 + k)).eval (fun _ => 0) benv ≤
              (RETerm.add (.bvar (n + 2)) (.bvar n)).eval (fun _ => 0) benv ↔ f y ≤ mVal + ε := by
            rw [hsh_f]
            change _ ≤ benv.getD (n + 2) 0 + benv.getD n 0 ↔ _
            rw [hget_m, hget_eps]
          have hlist_eq : (∀ ψ ∈ List.ofFn fun j : Fin k =>
              absSubLeForm (.bvar j.1) (.bvar (n + 3 + j.1)) (.bvar n),
              ψ.eval (fun _ => 0) benv) ↔
              ∀ j : Fin k, |y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hkn)⟩ - a j| ≤ ε := by
            constructor
            · intro h j
              have hj := h _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
              rw [eval_absSubLeForm_mw hM] at hj
              change |benv.getD j.1 0 - benv.getD (n + 3 + j.1) 0| ≤ benv.getD n 0 at hj
              rwa [hget_y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hkn)⟩, hget_a j, hget_eps] at hj
            · intro h ψ hψ
              rw [List.mem_ofFn] at hψ
              obtain ⟨j, rfl⟩ := hψ
              rw [eval_absSubLeForm_mw hM]
              change |benv.getD j.1 0 - benv.getD (n + 3 + j.1) 0| ≤ benv.getD n 0
              rw [hget_y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hkn)⟩, hget_a j, hget_eps]
              exact h j
          have hrhs_eq : (RETerm.bvar (n + 1)).eval (fun _ => 0) benv ≤
              (RETerm.bvar k).eval (fun _ => 0) benv ↔ t ≤ y ⟨k, hkn⟩ := by
            change benv.getD (n + 1) 0 ≤ benv.getD k 0 ↔ _
            rw [hget_t, hget_y ⟨k, hkn⟩]
          rw [h1, hlist_eq, hrhs_eq]
          tauto
        let Sk : Set M := { t : M | ψ_k.eval (fun _ => 0) (t :: List.ofFn params) }
        have hSk_ne : Sk.Nonempty := by
          refine ⟨-B, (hψ_k_eval (-B)).mpr ⟨1, one_pos, fun y hy hcond => ?_⟩⟩
          exact (abs_le.mp (hB y hy hcond.1 ⟨k, hkn⟩)).1
        have hSk_bdd : BddAbove Sk := by
          refine ⟨B, fun t ht => ?_⟩
          obtain ⟨ε, hε, hcond⟩ := (hψ_k_eval t).mp ht
          let δ := min ε 1
          have hδ_pos : 0 < δ := lt_min hε one_pos
          obtain ⟨y, hy, hfy, hya⟩ := ha δ hδ_pos
          have ht_le : t ≤ y ⟨k, hkn⟩ := hcond y hy ⟨le_trans hfy (by linarith [min_le_left ε 1]),
            fun j => le_trans (hya j) (min_le_left ε 1)⟩
          have hy_le : y ⟨k, hkn⟩ ≤ B :=
            (abs_le.mp (hB y hy (le_trans hfy (by linarith [min_le_right ε 1])) ⟨k, hkn⟩)).2
          exact le_trans ht_le hy_le
        obtain ⟨ak, hak_ub, hak_lub⟩ := mw_dedekind hM (1 + k + m) ψ_k hψ_k_lc hψ_k_fv params hSk_ne hSk_bdd
        refine ⟨Fin.snoc a ak, fun ε hε => ?_⟩
        -- Since `ak - ε < ak = sup Sk`, there exists `t ∈ Sk` with `ak - ε < t`.
        have hex_t : ∃ t ∈ Sk, ak - ε < t := by
          by_contra hno
          push_neg at hno
          have := hak_lub hno
          linarith
        obtain ⟨t, ht_mem, ht_gt⟩ := hex_t
        obtain ⟨δ1, hδ1_pos, hδ1⟩ := (hψ_k_eval t).mp ht_mem
        -- Since `ak + ε > ak = sup Sk`, `ak + ε ∉ Sk`.
        have hnot_mem : ak + ε ∉ Sk := fun h => by
          have := hak_ub h; linarith
        rw [show ak + ε ∈ Sk ↔ ψ_k.eval (fun _ => 0) ((ak + ε) :: List.ofFn params) from Iff.rfl,
          hψ_k_eval] at hnot_mem
        push_neg at hnot_mem
        let δ := min ε δ1
        have hδ_pos : 0 < δ := lt_min hε hδ1_pos
        obtain ⟨y, hy, ⟨hfy, hya⟩, hyk_lt⟩ := hnot_mem δ hδ_pos
        have hyk_ge : t ≤ y ⟨k, hkn⟩ := hδ1 y hy ⟨le_trans hfy (by linarith [min_le_right ε δ1]),
          fun j => le_trans (hya j) (min_le_right ε δ1)⟩
        refine ⟨y, hy, le_trans hfy (by linarith [min_le_left ε δ1]), fun j => ?_⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.val_last, Fin.snoc_last]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp only [Fin.coe_castSucc, Fin.snoc_castSucc]
          exact le_trans (hya j') (min_le_left ε δ1)
  -- Step 3: At `k = n`, `a ∈ Z` by closedness and `f a = mVal` by continuity!
  obtain ⟨a, ha⟩ := hstep n (le_refl n)
  have ha_mem : a ∈ Z := hZ_closed a fun ε hε => by
    obtain ⟨y, hy, _, hya⟩ := ha ε hε
    exact ⟨y, hy, hya⟩
  refine ⟨a, ha_mem, fun y hy => ?_⟩
  have hfa_le : f a ≤ mVal := by
    by_contra hgt
    push_neg at hgt
    let δ := (f a - mVal) / 3
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨ε1, hε1_pos, hε1⟩ := hf_cont a δ hδ_pos
    let ε := min ε1 δ
    have hε_pos : 0 < ε := lt_min hε1_pos hδ_pos
    obtain ⟨y', _, hfy', hya'⟩ := ha ε hε_pos
    have hdiff := hε1 y' fun j => le_trans (hya' j) (min_le_left ε1 δ)
    have h1 := (abs_le.mp hdiff).1
    have h2 : f y' ≤ mVal + δ := le_trans hfy' (by linarith [min_le_right ε1 δ])
    have : 3 * δ = f a - mVal := by simp only [δ]; ring
    linarith
  exact le_trans hfa_le (hmVal_le y hy)

/-- Helper: encode `P : Fin r → MvPolynomial (Fin (n + n)) M` using `genericExpPolyTerm`
and `coeffsToMvPoly` from `RealExpKhovanskiiAxiom.lean`. -/
lemma poly_family_to_reTerms (hM : ModelsMW M) {n r : ℕ}
    (P : letI := mwField hM; Fin r → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM
    ∃ (d : ℕ) (cFlat : Fin (r * (monomialsList (n + n) d).length) → M),
      ∀ (i : Fin r) (x : Fin n → M) (extra : List M),
        (genericExpPolyTerm n d (n + extra.length) 0 i.1).eval (fun _ => 0)
          (List.ofFn x ++ extra ++ List.ofFn cFlat) =
          aeval (expLiftRing (mExp (M := M)) n x) (P i) := by
  letI := mwField hM
  let d : ℕ := Finset.univ.sup fun i : Fin r => (P i).totalDegree
  let Mon := (monomialsList (n + n) d).length
  let c : Fin r → Fin Mon → M := fun i j =>
    (P i).coeff (listToMonomial n ((monomialsList (n + n) d).get j))
  have hP_eq : ∀ i : Fin r, coeffsToMvPoly n d (c i) = P i := by
    intro i
    ext m
    rw [coeffsToMvPoly, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ (P i).support
    · have hmsum : (∑ k : Fin (n + n), m k) ≤ d := by
        have hle : m.sum (fun _ e => e) ≤ (P i).totalDegree := MvPolynomial.le_totalDegree hm
        have hd : (P i).totalDegree ≤ d := Finset.le_sup (f := fun j : Fin r => (P j).totalDegree) (Finset.mem_univ i)
        have heq : m.sum (fun _ e => e) = ∑ k : Fin (n + n), m k :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        omega
      have hmem : List.ofFn (fun k : Fin (n + n) => m k) ∈ monomialsList (n + n) d :=
        ofFn_mem_monomialsList (n + n) d (fun k => m k) hmsum
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      have hmj : listToMonomial n ((monomialsList (n + n) d).get j) = m := by
        ext k
        change ((monomialsList (n + n) d).get j).getD k.1 0 = m k
        rw [hj, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos k.2, Option.getD_some]
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.coeff_monomial, if_pos hmj]; simp only [c, hmj]
      · intro j' _ hjne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hjne
        have he_eq : (monomialsList (n + n) d).get j' = (monomialsList (n + n) d).get j := by
          apply List.ext_getElem
          · rw [length_mem_monomialsList (n + n) d (List.get_mem _ j'),
                length_mem_monomialsList (n + n) d (List.get_mem _ j)]
          · intro k hk1 _
            have hk_lt : k < n + n := by
              rw [length_mem_monomialsList (n + n) d (List.get_mem _ j')] at hk1; exact hk1
            have h1 : listToMonomial n ((monomialsList (n + n) d).get j') ⟨k, hk_lt⟩ =
                listToMonomial n ((monomialsList (n + n) d).get j) ⟨k, hk_lt⟩ := by
              rw [heq, hmj]
            change ((monomialsList (n + n) d).get j').getD k 0 =
              ((monomialsList (n + n) d).get j).getD k 0 at h1
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by
              rw [length_mem_monomialsList (n + n) d (List.get_mem _ j)]; exact hk_lt)] at h1
            simpa using h1
        exact (List.nodup_iff_injective_get.mp (nodup_monomialsList (n + n) d)) he_eq
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      apply Finset.sum_eq_zero
      intro j _
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · simp only [c, heq, MvPolynomial.notMem_support_iff.mp hm]
      · rfl
  let cFlat : Fin (r * Mon) → M := fun idx =>
    if h0 : Mon = 0 then 0
    else c ⟨idx.1 / Mon, Nat.div_lt_of_lt_mul (calc idx.1 < r * Mon := idx.2
        _ = Mon * r := mul_comm _ _)⟩
           ⟨idx.1 % Mon, Nat.mod_lt _ (Nat.pos_of_ne_zero h0)⟩
  refine ⟨d, cFlat, fun i x extra => ?_⟩
  set benv := List.ofFn x ++ extra ++ List.ofFn cFlat
  have hget_x : ∀ k : Fin n, benv.getD (0 + k.1) 0 = x k := fun k => by
    simp only [Nat.zero_add, benv, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact k.2),
      List.getElem?_ofFn, dif_pos k.2]; rfl
  have hget_c : ∀ j : Fin Mon, benv.getD ((n + extra.length) + i.1 * Mon + j.1) 0 = c i j := by
    intro j
    have hM0 : Mon ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.2)
    have hlt : i.1 * Mon + j.1 < r * Mon := by
      have h1 : i.1 * Mon + Mon ≤ r * Mon := by
        have := Nat.mul_le_mul_right Mon i.2; linarith
      omega
    have hge : (List.ofFn x ++ extra).length ≤ (n + extra.length) + i.1 * Mon + j.1 := by
      simp [List.length_ofFn]; omega
    have hsub : (n + extra.length) + i.1 * Mon + j.1 - (List.ofFn x ++ extra).length =
        i.1 * Mon + j.1 := by
      simp [List.length_ofFn]; omega
    simp only [benv, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right hge, hsub, List.getElem?_ofFn, dif_pos hlt]
    simp only [Option.getD_some, cFlat, dif_neg hM0]
    have hdiv : (i.1 * Mon + j.1) / Mon = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hM0), Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (i.1 * Mon + j.1) % Mon = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  -- Evaluate `genericExpPolyTerm` directly (same calculation as `eval_genericExpPolyTerm` but for `Fin r`)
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
  have heval_eq : ∀ s1 s2 : ringUnaryLang.Structure M, s1 = s2 →
      @RETerm.eval M s1 (fun _ => 0) benv (genericExpPolyTerm n d (n + extra.length) 0 i.1) =
      @RETerm.eval M s2 (fun _ => 0) benv (genericExpPolyTerm n d (n + extra.length) 0 i.1) := by
    intro s1 s2 hs; subst hs; rfl
  rw [heval_eq _ _ hstruct, genericExpPolyTerm, eval_sumTerms, List.map_ofFn, List.sum_ofFn,
    ← hP_eq i, coeffsToMvPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change benv.getD ((n + extra.length) + i.1 * Mon + j.1) 0 *
    @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0) benv
      (monomialExpTerm n 0 ((monomialsList (n + n) d).get j)) = _
  rw [hget_c j, eval_monomialExpTerm (fun _ => (0 : M)) benv n 0 x hget_x]
  rw [aeval_monomial, aeval_monomial, map_one, one_mul]; rfl

/-- In any model `M ⊨ mwAxioms`, the squared distance to `p : Fin n → M` attains its minimum
on any nonempty exponential variety `Z = { x | ∀ i, P_i(x, e^x) = 0 }`. -/
theorem mw_min_dist_on_variety (hM : ModelsMW M) {n r : ℕ}
    (P : letI := mwField hM; Fin r → MvPolynomial (Fin (n + n)) M)
    (p : Fin n → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    let Z : Set (Fin n → M) := { x | ∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) n x) (P i) = 0 }
    Z.Nonempty →
    ∃ a : Fin n → M, a ∈ Z ∧ ∀ x ∈ Z, ∑ j : Fin n, (a j - p j) ^ 2 ≤ ∑ j : Fin n, (x j - p j) ^ 2 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro Z hZ_ne
  obtain ⟨d, cFlat, hcFlat⟩ := poly_family_to_reTerms hM P
  let Mon := (monomialsList (n + n) d).length
  let m := n + r * Mon
  let zs : Fin m → M := fun i =>
    if h : i.1 < n then p ⟨i.1, h⟩
    else cFlat ⟨i.1 - n, by have hi := i.2; dsimp only [m, Mon] at hi ⊢; omega⟩
  have hzs_list : List.ofFn zs = List.ofFn p ++ List.ofFn cFlat := by
    apply List.ext_getElem
    · simp [m, Mon]
    · intro i h1 h2
      rw [List.getElem_ofFn]
      by_cases hlt : i < n
      · simp only [zs, dif_pos hlt]
        rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      · simp only [zs, dif_neg hlt]
        rw [List.getElem_append_right (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
        congr 1; apply Fin.ext; simp [List.length_ofFn]
  let φ : REForm := REForm.andList (List.ofFn fun i : Fin r =>
    .eq (genericExpPolyTerm n d (n + n) 0 i.1) .zero)
  let fTerm : RETerm := sumTerms (List.ofFn fun j : Fin n =>
    sqSubTerm (.bvar j.1) (.bvar (n + j.1)))
  have hlc_φ : φ.lcAt (n + m) = true := by
    apply REForm.lcAt_andList
    intro ψ hψ
    rw [List.mem_ofFn] at hψ
    obtain ⟨i, rfl⟩ := hψ
    simp only [REForm.lcAt, RETerm.lcAt, Bool.and_eq_true, and_true]
    unfold genericExpPolyTerm
    apply lcAt_sumTerms
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, lcAt_monomialExpTerm (by omega) _⟩
    have hi : i.1 * Mon + j.1 < r * Mon := by
      have h1 : i.1 * Mon + Mon ≤ r * Mon := by
        have := Nat.mul_le_mul_right Mon i.2; linarith
      omega
    change n + n + i.1 * Mon + j.1 < n + m
    have hm_eq : m = n + r * Mon := rfl
    omega
  have hfv_φ : φ.maxFVar = 0 := by
    apply maxFVar_andList
    intro ψ hψ
    rw [List.mem_ofFn] at hψ
    obtain ⟨i, rfl⟩ := hψ
    simp only [REForm.maxFVar, RETerm.maxFVar, Nat.max_zero]
    unfold genericExpPolyTerm
    apply maxFVar_sumTerms
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    simp [RETerm.maxFVar, maxFVar_monomialExpTerm]
  have hlc_f : fTerm.lcAt (n + m) = true := by
    apply lcAt_sumTerms
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    exact lcAt_sqSubTerm (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt]; omega)
  have hfv_f : fTerm.maxFVar = 0 := by
    apply maxFVar_sumTerms
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    exact maxFVar_sqSubTerm rfl rfl
  have hφ_eval : ∀ x : Fin n → M,
      φ.eval (fun _ => 0) (List.ofFn x ++ List.ofFn zs) ↔ x ∈ Z := by
    intro x
    rw [hzs_list, ← List.append_assoc]
    simp only [φ, REForm.eval_andList, Z, Set.mem_setOf_eq]
    constructor
    · intro h i
      have hi := h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hev := hcFlat i x (List.ofFn p)
      rw [List.length_ofFn] at hev
      change (genericExpPolyTerm n d (n + n) 0 i.1).eval (fun _ => 0) _ = 0 at hi
      rwa [hev] at hi
    · intro h ψ hψ
      rw [List.mem_ofFn] at hψ
      obtain ⟨i, rfl⟩ := hψ
      have hev := hcFlat i x (List.ofFn p)
      rw [List.length_ofFn] at hev
      change (genericExpPolyTerm n d (n + n) 0 i.1).eval (fun _ => 0) _ = 0
      rw [hev]
      exact h i
  have hf_eval : ∀ x : Fin n → M,
      fTerm.eval (fun _ => 0) (List.ofFn x ++ List.ofFn zs) = ∑ j : Fin n, (x j - p j) ^ 2 := by
    intro x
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
    have heval_eq : ∀ s1 s2 : ringUnaryLang.Structure M, s1 = s2 →
        @RETerm.eval M s1 (fun _ => 0) (List.ofFn x ++ List.ofFn p ++ List.ofFn cFlat) fTerm =
        @RETerm.eval M s2 (fun _ => 0) (List.ofFn x ++ List.ofFn p ++ List.ofFn cFlat) fTerm := by
      intro s1 s2 hs; subst hs; rfl
    rw [hzs_list, ← List.append_assoc, heval_eq _ _ hstruct, eval_sumTerms, List.map_ofFn,
      List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [eval_sqSubTerm]
    congr 1
    have h1 : @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0)
        (List.ofFn x ++ List.ofFn p ++ List.ofFn cFlat) (.bvar j.1) = x j := by
      simp only [RETerm.eval, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2), List.getElem?_ofFn,
        dif_pos j.2]; rfl
    have h2 : @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0)
        (List.ofFn x ++ List.ofFn p ++ List.ofFn cFlat) (.bvar (n + j.1)) = p j := by
      simp only [RETerm.eval, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2),
        List.getElem?_ofFn, dif_pos j.2]; rfl
    rw [h1, h2]
  have hres := mw_definable_min_attained hM n m φ hlc_φ hfv_φ fTerm hlc_f hfv_f zs
  simp only [hφ_eval, hf_eval] at hres
  refine hres hZ_ne (fun y _ => Finset.sum_nonneg fun j _ => sq_nonneg _) ?_ ?_ ?_
  · -- Closedness of `Z` from Lipschitz continuity of `P i`
    intro y hy i
    let R : M := (∑ j : Fin n, |y j|) + 1
    have hR_nn : 0 ≤ R := by
      have : 0 ≤ ∑ j : Fin n, |y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    obtain ⟨L, _, hL_nn, _, hLip, _⟩ := expPoly_taylor_bound hM (P i) R hR_nn
    by_contra hne
    have hpos : 0 < |aeval (expLiftRing (mExp (M := M)) n y) (P i)| := abs_pos.mpr hne
    let ε : M := min ((2 : M)⁻¹) (|aeval (expLiftRing (mExp (M := M)) n y) (P i)| /
      ((L + 1) * (n + 1)))
    have hden_pos : 0 < (L + 1) * ((n : M) + 1) := by positivity
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hpos hden_pos)
    obtain ⟨y', hy'_mem, hy'_near⟩ := hy ε hε_pos
    have hy_bdd : ∀ j, |y j| ≤ R := fun j => by
      have := Finset.single_le_sum (fun k _ => abs_nonneg (y k)) (Finset.mem_univ j)
      linarith
    have hy'_bdd : ∀ j, |y' j| ≤ R := fun j => by
      have h1 : |y' j| ≤ |y' j - y j| + |y j| := by
        have := abs_add_le (y' j - y j) (y j); rwa [sub_add_cancel] at this
      have h2 : |y' j - y j| ≤ (2 : M)⁻¹ := le_trans (hy'_near j) (min_le_left _ _)
      have h3 : |y j| ≤ ∑ k : Fin n, |y k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (y k)) (Finset.mem_univ j)
      have hhalf : (2 : M)⁻¹ ≤ 1 := by
        have h2p : (0 : M) < 2 := by norm_num
        rw [inv_le_one_iff₀]; right; linarith
      linarith
    have hdiff := hLip y y' hy_bdd hy'_bdd fun j => le_trans (hy'_near j) (min_le_left _ _)
    rw [hy'_mem i, zero_sub, abs_neg] at hdiff
    have hsum_le : ∑ j : Fin n, |y' j - y j| ≤ (n : M) * ε := by
      calc ∑ j : Fin n, |y' j - y j| ≤ ∑ _j : Fin n, ε := Finset.sum_le_sum fun j _ => hy'_near j
        _ = (n : M) * ε := by simp
    have hle1 : L * ∑ j : Fin n, |y' j - y j| ≤ L * ((n : M) * ε) :=
      mul_le_mul_of_nonneg_left hsum_le hL_nn
    have hε_le : ε ≤ |aeval (expLiftRing (mExp (M := M)) n y) (P i)| / ((L + 1) * ((n : M) + 1)) :=
      min_le_right _ _
    have hlt : L * ((n : M) * ε) < |aeval (expLiftRing (mExp (M := M)) n y) (P i)| := by
      have h1 : L * (n : M) < (L + 1) * ((n : M) + 1) := by nlinarith
      have h2 : ((L + 1) * ((n : M) + 1)) * ε ≤ |aeval (expLiftRing (mExp (M := M)) n y) (P i)| := by
        have := mul_le_mul_of_nonneg_left hε_le (le_of_lt hden_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at this
      nlinarith
    linarith
  · -- Continuity of `f y = ∑ (y j - p j)^2`
    intro y δ hδ
    let K : M := 2 * (∑ j : Fin n, |y j - p j|) + (n : M) + 1
    have hK_pos : 0 < K := by
      have : 0 ≤ ∑ j : Fin n, |y j - p j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have : (0 : M) ≤ (n : M) := Nat.cast_nonneg n
      linarith
    let ε := min 1 (δ / K)
    have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ hK_pos)
    refine ⟨ε, hε_pos, fun y' hy' => ?_⟩
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ δ / K := min_le_right _ _
    calc |∑ j : Fin n, (y' j - p j) ^ 2 - ∑ j : Fin n, (y j - p j) ^ 2|
        = |∑ j : Fin n, ((y' j - p j) ^ 2 - (y j - p j) ^ 2)| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin n, |(y' j - p j) ^ 2 - (y j - p j) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, (2 * |y j - p j| + 1) * ε := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hfac : (y' j - p j) ^ 2 - (y j - p j) ^ 2 =
              (y' j - y j) * (2 * (y j - p j) + (y' j - y j)) := by ring
          rw [hfac, abs_mul]
          have h1 : |2 * (y j - p j) + (y' j - y j)| ≤ 2 * |y j - p j| + 1 := by
            calc |2 * (y j - p j) + (y' j - y j)|
                ≤ |2 * (y j - p j)| + |y' j - y j| := abs_add_le _ _
              _ = 2 * |y j - p j| + |y' j - y j| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : M) < 2)]
              _ ≤ 2 * |y j - p j| + 1 := by linarith [hy' j]
          have h2 := hy' j
          nlinarith [abs_nonneg (y' j - y j), abs_nonneg (y j - p j)]
      _ = (2 * (∑ j : Fin n, |y j - p j|) + (n : M)) * ε := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ K * ε := by nlinarith
      _ ≤ δ := by
          have := mul_le_mul_of_nonneg_left hε_le2 (le_of_lt hK_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hK_pos)] at this
  · -- Coercivity of `∑ (y j - p j)^2`
    intro C
    let B := (∑ j : Fin n, |p j|) + max C 0 + 1
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ ∑ j : Fin n, |p j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [le_max_right C 0]
    refine ⟨B, hB_nn, fun y _ hfy j => ?_⟩
    have hsq : (y j - p j) ^ 2 ≤ C :=
      (Finset.single_le_sum (fun k _ => sq_nonneg (y k - p k)) (Finset.mem_univ j)).trans hfy
    have habs_sub : |y j - p j| ≤ max C 0 + 1 := by
      by_contra hgt
      push_neg at hgt
      have h1 : 1 ≤ |y j - p j| := by linarith [le_max_right C 0]
      have h2 : |y j - p j| ≤ |y j - p j| ^ 2 := by nlinarith
      rw [sq_abs] at h2
      linarith [le_max_left C 0]
    have htri : |y j| ≤ |y j - p j| + |p j| := by
      have := abs_add_le (y j - p j) (p j); rwa [sub_add_cancel] at this
    have hp : |p j| ≤ ∑ k : Fin n, |p k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (p k)) (Finset.mem_univ j)
    linarith

/-- In any model `M ⊨ mwAxioms`, `∑ i, (Q_i(x, e^x))^2` attains its minimum on any nonempty
closed box `[lo, hi]`. -/
theorem mw_min_sum_sq_on_box (hM : ModelsMW M) {n k : ℕ}
    (Q : letI := mwField hM; Fin k → MvPolynomial (Fin (n + n)) M)
    (lo hi : Fin n → M) (hlohi : letI := mwLinearOrder hM; ∀ j, lo j ≤ hi j) :
    letI := mwField hM; letI := mwLinearOrder hM
    let B : Set (Fin n → M) := { x | ∀ j, lo j ≤ x j ∧ x j ≤ hi j }
    ∃ a : Fin n → M, a ∈ B ∧ ∀ x ∈ B,
      ∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n a) (Q i)) ^ 2 ≤
      ∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro B
  obtain ⟨d, cFlat, hcFlat⟩ := poly_family_to_reTerms hM Q
  let Mon := (monomialsList (n + n) d).length
  let m := n + n + k * Mon
  let zs : Fin m → M := fun i =>
    if h1 : i.1 < n then lo ⟨i.1, h1⟩
    else if h2 : i.1 < n + n then hi ⟨i.1 - n, by omega⟩
    else cFlat ⟨i.1 - (n + n), by have hi := i.2; dsimp only [m, Mon] at hi ⊢; omega⟩
  have hzs_list : List.ofFn zs = List.ofFn lo ++ List.ofFn hi ++ List.ofFn cFlat := by
    apply List.ext_getElem
    · simp [m, Mon]; omega
    · intro i h1 h2
      rw [List.getElem_ofFn]
      by_cases hlt1 : i < n
      · simp only [zs, dif_pos hlt1, List.append_assoc]
        rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlt1), List.getElem_ofFn]
      · by_cases hlt2 : i < n + n
        · simp only [zs, dif_neg hlt1, dif_pos hlt2, List.append_assoc]
          rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
            List.getElem_append_left (by simp [List.length_ofFn]; omega), List.getElem_ofFn]
          congr 1; apply Fin.ext; simp [List.length_ofFn]
        · simp only [zs, dif_neg hlt1, dif_neg hlt2, List.append_assoc]
          rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
            List.getElem_append_right (by simp [List.length_ofFn]; omega),
            List.getElem_ofFn]
          congr 1; apply Fin.ext; simp [List.length_ofFn]; omega
  let φ : REForm := REForm.andList (List.ofFn fun j : Fin n =>
    .and (REForm.leForm (.bvar (n + j.1)) (.bvar j.1))
         (REForm.leForm (.bvar j.1) (.bvar (n + n + j.1))))
  let fTerm : RETerm := sumTerms (List.ofFn fun i : Fin k =>
    let t := genericExpPolyTerm n d (n + (n + n)) 0 i.1
    .mul t t)
  have hlc_φ : φ.lcAt (n + m) = true := by
    apply REForm.lcAt_andList
    intro ψ hψ
    rw [List.mem_ofFn] at hψ
    obtain ⟨j, rfl⟩ := hψ
    apply REForm.lcAt_and <;> apply REForm.lcAt_leForm <;> simp [RETerm.lcAt] <;> omega
  have hfv_φ : φ.maxFVar = 0 := by
    apply maxFVar_andList
    intro ψ hψ
    rw [List.mem_ofFn] at hψ
    obtain ⟨j, rfl⟩ := hψ
    simp only [REForm.and, REForm.not, REForm.leForm, REForm.ex, REForm.maxFVar,
      RETerm.maxFVar, RETerm.maxFVar_shift, Nat.max_zero]
  have hlc_f : fTerm.lcAt (n + m) = true := by
    apply lcAt_sumTerms
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    simp only [RETerm.lcAt, Bool.and_eq_true, and_self]
    unfold genericExpPolyTerm
    apply lcAt_sumTerms
    intro s hs
    rw [List.mem_ofFn] at hs
    obtain ⟨j, rfl⟩ := hs
    simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, lcAt_monomialExpTerm (by omega) _⟩
    have hi : i.1 * Mon + j.1 < k * Mon := by
      have h1 : i.1 * Mon + Mon ≤ k * Mon := by
        have := Nat.mul_le_mul_right Mon i.2; linarith
      omega
    change n + (n + n) + i.1 * Mon + j.1 < n + m
    have hm_eq : m = n + n + k * Mon := rfl
    omega
  have hfv_f : fTerm.maxFVar = 0 := by
    apply maxFVar_sumTerms
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    simp only [RETerm.maxFVar, Nat.max_self]
    unfold genericExpPolyTerm
    apply maxFVar_sumTerms
    intro s hs
    rw [List.mem_ofFn] at hs
    obtain ⟨j, rfl⟩ := hs
    simp [RETerm.maxFVar, maxFVar_monomialExpTerm]
  have hφ_eval : ∀ x : Fin n → M,
      φ.eval (fun _ => 0) (List.ofFn x ++ List.ofFn zs) ↔ x ∈ B := by
    intro x
    rw [hzs_list]
    set benv := List.ofFn x ++ (List.ofFn lo ++ List.ofFn hi ++ List.ofFn cFlat)
    have hget_x : ∀ j : Fin n, benv.getD j.1 0 = x j := fun j => by
      simp only [benv, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2), List.getElem?_ofFn,
        dif_pos j.2]; rfl
    have hget_lo : ∀ j : Fin n, benv.getD (n + j.1) 0 = lo j := fun j => by
      simp only [benv, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2),
        List.getElem?_ofFn, dif_pos j.2]; rfl
    have hget_hi : ∀ j : Fin n, benv.getD (n + n + j.1) 0 = hi j := fun j => by
      simp only [benv, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
        show n + n + j.1 - n = n + j.1 by omega,
        List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2),
        List.getElem?_ofFn, dif_pos j.2]; rfl
    simp only [φ, REForm.eval_andList, B, Set.mem_setOf_eq]
    constructor
    · intro h j
      have hj := h _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
      rw [REForm.eval_and, eval_leForm_mw hM, eval_leForm_mw hM] at hj
      change benv.getD (n + j.1) 0 ≤ benv.getD j.1 0 ∧
        benv.getD j.1 0 ≤ benv.getD (n + n + j.1) 0 at hj
      rwa [hget_lo j, hget_x j, hget_hi j] at hj
    · intro h ψ hψ
      rw [List.mem_ofFn] at hψ
      obtain ⟨j, rfl⟩ := hψ
      rw [REForm.eval_and, eval_leForm_mw hM, eval_leForm_mw hM]
      change benv.getD (n + j.1) 0 ≤ benv.getD j.1 0 ∧
        benv.getD j.1 0 ≤ benv.getD (n + n + j.1) 0
      rw [hget_lo j, hget_x j, hget_hi j]
      exact h j
  have hf_eval : ∀ x : Fin n → M,
      fTerm.eval (fun _ => 0) (List.ofFn x ++ List.ofFn zs) =
        ∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n x) (Q i)) ^ 2 := by
    intro x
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
    rw [hzs_list]
    have hassoc : List.ofFn x ++ (List.ofFn lo ++ List.ofFn hi ++ List.ofFn cFlat) =
        List.ofFn x ++ (List.ofFn lo ++ List.ofFn hi) ++ List.ofFn cFlat := by
      simp [List.append_assoc]
    have heval_eq : ∀ s1 s2 : ringUnaryLang.Structure M, s1 = s2 → ∀ (t : RETerm),
        @RETerm.eval M s1 (fun _ => 0)
          (List.ofFn x ++ (List.ofFn lo ++ List.ofFn hi) ++ List.ofFn cFlat) t =
        @RETerm.eval M s2 (fun _ => 0)
          (List.ofFn x ++ (List.ofFn lo ++ List.ofFn hi) ++ List.ofFn cFlat) t := by
      intro s1 s2 hs t; subst hs; rfl
    rw [hassoc, heval_eq _ _ hstruct fTerm, eval_sumTerms, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev := hcFlat i x (List.ofFn lo ++ List.ofFn hi)
    rw [List.length_append, List.length_ofFn, List.length_ofFn,
      heval_eq _ _ hstruct (genericExpPolyTerm n d (n + (n + n)) 0 i.1)] at hev
    change @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0) _
        (genericExpPolyTerm n d (n + (n + n)) 0 i.1) *
      @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) (fun _ => 0) _
        (genericExpPolyTerm n d (n + (n + n)) 0 i.1) = _
    rw [hev, sq]
  have hres := mw_definable_min_attained hM n m φ hlc_φ hfv_φ fTerm hlc_f hfv_f zs
  simp only [hφ_eval, hf_eval] at hres
  refine hres ⟨lo, fun j => ⟨le_refl _, hlohi j⟩⟩
    (fun y _ => Finset.sum_nonneg fun i _ => sq_nonneg _) ?_ ?_ ?_
  · -- Closedness of box `B`
    intro y hy j
    constructor
    · by_contra hgt
      push_neg at hgt
      obtain ⟨y', hy'_mem, hy'_near⟩ := hy ((lo j - y j) / 2) (by linarith)
      have h1 := (abs_le.mp (hy'_near j)).2
      have h2 := (hy'_mem j).1
      linarith
    · by_contra hgt
      push_neg at hgt
      obtain ⟨y', hy'_mem, hy'_near⟩ := hy ((y j - hi j) / 2) (by linarith)
      have h1 := (abs_le.mp (hy'_near j)).1
      have h2 := (hy'_mem j).2
      linarith
  · -- Continuity of `∑ (Q_i(y, e^y))^2`
    intro y δ hδ
    let R : M := (∑ j : Fin n, |y j|) + 1
    have hR_nn : 0 ≤ R := by
      have : 0 ≤ ∑ j : Fin n, |y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hLi : ∀ i : Fin k, ∃ Li : M, 0 ≤ Li ∧
        ∀ x y' : Fin n → M, (∀ j, |x j| ≤ R) → (∀ j, |y' j| ≤ R) →
          (∀ j, |y' j - x j| ≤ (2 : M)⁻¹) →
          |aeval (expLiftRing (mExp (M := M)) n y') (Q i) -
            aeval (expLiftRing (mExp (M := M)) n x) (Q i)| ≤ Li * ∑ j : Fin n, |y' j - x j| := by
      intro i
      obtain ⟨Li, _, hLi, _, hLip, _⟩ := expPoly_taylor_bound hM (Q i) R hR_nn
      exact ⟨Li, hLi, hLip⟩
    choose Li hLi_nn hLi using hLi
    let Lmax : M := ∑ i : Fin k, Li i
    let Vmax : M := ∑ i : Fin k, |aeval (expLiftRing (mExp (M := M)) n y) (Q i)|
    let K : M := (2 * Vmax + Lmax * (n : M) + 1) * (Lmax * (n : M) + 1) + 1
    have hLmax_nn : 0 ≤ Lmax := Finset.sum_nonneg fun i _ => hLi_nn i
    have hVmax_nn : 0 ≤ Vmax := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hK_pos : 0 < K := by positivity
    let ε := min ((2 : M)⁻¹) (δ / K)
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hK_pos)
    refine ⟨ε, hε_pos, fun y' hy' => ?_⟩
    have hy_bdd : ∀ j, |y j| ≤ R := fun j => by
      have := Finset.single_le_sum (fun l _ => abs_nonneg (y l)) (Finset.mem_univ j)
      linarith
    have hy'_bdd : ∀ j, |y' j| ≤ R := fun j => by
      have h1 : |y' j| ≤ |y' j - y j| + |y j| := by
        have := abs_add_le (y' j - y j) (y j); rwa [sub_add_cancel] at this
      have h2 : |y' j - y j| ≤ (2 : M)⁻¹ := le_trans (hy' j) (min_le_left _ _)
      have h3 : |y j| ≤ ∑ l : Fin n, |y l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (y l)) (Finset.mem_univ j)
      have hhalf : (2 : M)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; norm_num
      linarith
    have hsum_le : ∑ j : Fin n, |y' j - y j| ≤ (n : M) * ε := by
      calc ∑ j : Fin n, |y' j - y j| ≤ ∑ _j : Fin n, ε := Finset.sum_le_sum fun j _ => hy' j
        _ = (n : M) * ε := by simp
    have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (by rw [inv_le_one_iff₀]; right; norm_num)
    have hε_le2 : ε ≤ δ / K := min_le_right _ _
    calc |∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n y') (Q i)) ^ 2 -
            ∑ i : Fin k, (aeval (expLiftRing (mExp (M := M)) n y) (Q i)) ^ 2|
        = |∑ i : Fin k, ((aeval (expLiftRing (mExp (M := M)) n y') (Q i)) ^ 2 -
            (aeval (expLiftRing (mExp (M := M)) n y) (Q i)) ^ 2)| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin k, |(aeval (expLiftRing (mExp (M := M)) n y') (Q i)) ^ 2 -
            (aeval (expLiftRing (mExp (M := M)) n y) (Q i)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, (2 * |aeval (expLiftRing (mExp (M := M)) n y) (Q i)| +
            Lmax * (n : M)) * (Li i * ((n : M) * ε)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          set a := aeval (expLiftRing (mExp (M := M)) n y) (Q i)
          set b := aeval (expLiftRing (mExp (M := M)) n y') (Q i)
          have hfac : b ^ 2 - a ^ 2 = (2 * a + (b - a)) * (b - a) := by ring
          rw [hfac, abs_mul]
          have hba : |b - a| ≤ Li i * ((n : M) * ε) :=
            (hLi i y y' hy_bdd hy'_bdd fun j => le_trans (hy' j) (min_le_left _ _)).trans
              (mul_le_mul_of_nonneg_left hsum_le (hLi_nn i))
          have hLi_le : Li i ≤ Lmax :=
            Finset.single_le_sum (fun j _ => hLi_nn j) (Finset.mem_univ i)
          have hba_le : |b - a| ≤ Lmax * (n : M) := by
            have hn_nn : (0 : M) ≤ (n : M) := Nat.cast_nonneg n
            have h1 : Li i * ((n : M) * ε) ≤ Lmax * ((n : M) * 1) := by
              have hne : (n : M) * ε ≤ (n : M) * 1 := mul_le_mul_of_nonneg_left hε_le1 hn_nn
              exact mul_le_mul hLi_le hne (mul_nonneg hn_nn (le_of_lt hε_pos)) hLmax_nn
            linarith
          have h1 : |2 * a + (b - a)| ≤ 2 * |a| + Lmax * (n : M) := by
            calc |2 * a + (b - a)| ≤ |2 * a| + |b - a| := abs_add_le _ _
              _ = 2 * |a| + |b - a| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : M) < 2)]
              _ ≤ 2 * |a| + Lmax * (n : M) := by linarith
          exact mul_le_mul h1 hba (abs_nonneg _) (by positivity)
      _ ≤ (2 * Vmax + Lmax * (n : M)) * (Lmax * ((n : M) * ε)) := by
          have h1 : ∀ i : Fin k,
              (2 * |aeval (expLiftRing (mExp (M := M)) n y) (Q i)| + Lmax * (n : M)) *
                (Li i * ((n : M) * ε)) ≤
              (2 * Vmax + Lmax * (n : M)) * (Li i * ((n : M) * ε)) := fun i => by
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (hLi_nn i) (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hε_pos)))
            have := Finset.single_le_sum (fun j _ => abs_nonneg (aeval (expLiftRing (mExp (M := M)) n y) (Q j)))
              (Finset.mem_univ i)
            linarith
          calc _ ≤ ∑ i : Fin k, (2 * Vmax + Lmax * (n : M)) * (Li i * ((n : M) * ε)) :=
                Finset.sum_le_sum fun i _ => h1 i
            _ = (2 * Vmax + Lmax * (n : M)) * ((∑ i : Fin k, Li i) * ((n : M) * ε)) := by
                rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ = _ := rfl
      _ ≤ K * ε := by
          have hnn : (0 : M) ≤ (n : M) := Nat.cast_nonneg n
          have hA : 2 * Vmax + Lmax * (n : M) ≤ 2 * Vmax + Lmax * (n : M) + 1 := by linarith
          have hB : Lmax * (n : M) ≤ Lmax * (n : M) + 1 := by linarith
          have hAB : (2 * Vmax + Lmax * (n : M)) * (Lmax * (n : M)) ≤ K := by
            have h1 : (2 * Vmax + Lmax * (n : M)) * (Lmax * (n : M)) ≤
                (2 * Vmax + Lmax * (n : M) + 1) * (Lmax * (n : M) + 1) :=
              mul_le_mul hA hB (mul_nonneg hLmax_nn hnn) (by nlinarith)
            linarith
          have hmul : (2 * Vmax + Lmax * (n : M)) * (Lmax * (n : M)) * ε ≤ K * ε :=
            mul_le_mul_of_nonneg_right hAB (le_of_lt hε_pos)
          linarith
      _ ≤ δ := by
          have := mul_le_mul_of_nonneg_left hε_le2 (le_of_lt hK_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hK_pos)] at this
  · -- Coercivity on the box `B` (trivially bounded!)
    intro _
    let R := ∑ j : Fin n, (|lo j| + |hi j|)
    refine ⟨R, Finset.sum_nonneg fun j _ => by positivity, fun y hy _ j => ?_⟩
    have h1 : |y j| ≤ |lo j| + |hi j| := by
      have ⟨hlo, hhi⟩ := hy j
      exact abs_le.mpr ⟨by linarith [neg_abs_le (lo j), abs_nonneg (hi j)],
        by linarith [le_abs_self (hi j), abs_nonneg (lo j)]⟩
    exact h1.trans (Finset.single_le_sum (f := fun l : Fin n => |lo l| + |hi l|)
      (fun l _ => add_nonneg (abs_nonneg (lo l)) (abs_nonneg (hi l))) (Finset.mem_univ j))

end MinAttainment

end FODecide.RealExp
