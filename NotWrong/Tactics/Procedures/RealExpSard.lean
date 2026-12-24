module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Sard's Theorem for Smooth Maps `ℝ^m → ℝ^n`

This module proves Milnor's elementary proof of Sard's theorem (`sard_measure_zero`):
for any `m, n : ℕ`, any open set `U ⊆ (Fin m → ℝ)`, and any `C^∞` map `f` on `U`, the set of
critical values `{f x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}` has Lebesgue measure zero
in `Fin n → ℝ`.

As a direct corollary (`dense_regularValues`), regular values of any smooth map (or any finite
family of smooth maps) are dense in `Fin n → ℝ`.
-/

namespace FODecide.RealExp

open MeasureTheory Set Filter

/-- A point `x : Fin m → ℝ` is a critical point of `f : (Fin m → ℝ) → (Fin n → ℝ)` if
    `fderiv ℝ f x` is not surjective. -/
def IsCriticalPoint {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) : Prop :=
  ¬ Function.Surjective (fderiv ℝ f x)

/-- The set of critical values of `f` on a set `U`. -/
def critValOn {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (U : Set (Fin m → ℝ)) : Set (Fin n → ℝ) :=
  f '' {x ∈ U | IsCriticalPoint f x}

/-- Taylor remainder bound on a compact convex subset `K ⊆ U` of an open set `U`:
    if `f` is `C^∞` on `U` and `iteratedFDeriv ℝ j f x = 0` for `1 ≤ j ≤ k` at `x ∈ K`,
    then `‖f y - f x‖ ≤ C * ‖y - x‖ ^ (k + 1)` for all `y ∈ K`. -/
lemma taylor_bound_on_of_iteratedFDeriv_zero {m n : ℕ} (k : ℕ)
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (U : Set (Fin m → ℝ)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (K : Set (Fin m → ℝ)) (hKU : K ⊆ U) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      (∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0) →
      ∀ y ∈ K, ‖f y - f x‖ ≤ C * ‖y - x‖ ^ (k + 1) := by
  have hf_at : ∀ z ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) f z := fun z hz => hf.contDiffAt (hU.mem_nhds hz)
  have hcont_on : ContinuousOn (fun x => ‖iteratedFDeriv ℝ (k + 1) f x‖) K := by
    refine ContinuousOn.norm ?_
    intro z hz
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) f z := hf_at z (hKU hz)
    have h1 : ContinuousAt (iteratedFDeriv ℝ (k + 1) f) z :=
      hcd.continuousAt_iteratedFDeriv (by simp)
    exact h1.continuousWithinAt
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_on
  let M' : ℝ := max M 0
  refine ⟨M', le_max_right M 0, fun x hx hzero y hy => ?_⟩
  let v : Fin m → ℝ := y - x
  let g : ℝ → (Fin n → ℝ) := fun t => f (x + t • v)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ K := by
    intro t ht
    have hconv : (1 - t) • x + t • y ∈ K :=
      hK_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
    have heq : x + t • v = (1 - t) • x + t • y := by
      simp only [v, sub_smul, one_smul, smul_sub]; abel
    rwa [heq]
  have hg_cd_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) g t := by
    intro t ht
    have hlin : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => x + s • v) t :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact (hf_at (x + t • v) (hKU (hseg t ht))).comp t hlin
  -- Compute iteratedDeriv r g s = iteratedFDeriv ℝ r f (x + s • v) (fun _ => v) on open nbhd of [0, 1]
  let W : Set ℝ := (fun s : ℝ => x + s • v) ⁻¹' U
  have hW_open : IsOpen W := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hIcc_W : Set.Icc (0 : ℝ) 1 ⊆ W := fun t ht => hKU (hseg t ht)
  have hgen : ∀ (r : ℕ) (s : ℝ), s ∈ W →
      iteratedDeriv r g s = iteratedFDeriv ℝ r f (x + s • v) (fun _ => v) := by
    intro r
    induction r with
    | zero => intro s _; simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply, g]
    | succ r ih =>
        intro s hs
        rw [iteratedDeriv_succ]
        have hloc : iteratedDeriv r g =ᶠ[nhds s]
            fun u => iteratedFDeriv ℝ r f (x + u • v) (fun _ => v) := by
          filter_upwards [hW_open.mem_nhds hs] with u hu
          exact ih u hu
        rw [hloc.deriv_eq]
        have hlin : HasDerivAt (fun u : ℝ => x + u • v) v s := by
          simpa using (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const v)
        have hcd_r : ContDiffAt ℝ 1 (iteratedFDeriv ℝ r f) (x + s • v) :=
          ((hf_at (x + s • v) hs).iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).of_le (by simp)
        have hF : HasFDerivAt (iteratedFDeriv ℝ r f)
            (fderiv ℝ (iteratedFDeriv ℝ r f) (x + s • v)) (x + s • v) :=
          (hcd_r.differentiableAt one_ne_zero).hasFDerivAt
        have heval : HasFDerivAt
            (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin m → ℝ) (Fin n → ℝ) =>
              L (fun _ => v))
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin m → ℝ) (Fin n → ℝ)
              (fun _ => v))
            (iteratedFDeriv ℝ r f (x + s • v)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin m → ℝ) (Fin n → ℝ)
            (fun _ => v)).hasFDerivAt
        have hchain := (heval.comp (x + s • v) hF).comp_hasDerivAt s hlin
        exact hchain.deriv.trans (by
          simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
            iteratedFDeriv_succ_apply_left]; rfl)
  have hg_deriv_zero : ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedDeriv j g 0 = 0 := by
    intro j hj1 hjk
    rw [hgen j 0 (hIcc_W ⟨le_rfl, zero_le_one⟩), zero_smul, add_zero, hzero j hj1 hjk]
    simp
  have hg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv (k + 1) g t‖ ≤ M' * ‖v‖ ^ (k + 1) := by
    intro t ht
    rw [hgen (k + 1) t (hIcc_W ht)]
    calc ‖iteratedFDeriv ℝ (k + 1) f (x + t • v) (fun _ => v)‖
        ≤ ‖iteratedFDeriv ℝ (k + 1) f (x + t • v)‖ * ∏ _i : Fin (k + 1), ‖v‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (k + 1) f (x + t • v)‖ * ‖v‖ ^ (k + 1) := by simp
      _ ≤ M' * ‖v‖ ^ (k + 1) := by
          gcongr
          exact (le_trans (le_abs_self _) (hM (x + t • v) (hseg t ht))).trans (le_max_left M 0)
  have hg_cd_on : ContDiffOn ℝ (k + 1) g (Set.Icc 0 1) := fun t ht =>
    ((hg_cd_at t ht).of_le (by simp)).contDiffWithinAt
  have htaylor := taylor_mean_remainder_bound (f := g) (a := (0 : ℝ)) (b := (1 : ℝ)) (x := (1 : ℝ))
    (n := k) (C := M' * ‖v‖ ^ (k + 1)) hg_cd_on ⟨zero_le_one, le_rfl⟩ (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        ((hg_cd_at t ht).of_le (by simp)) ht]
      exact hg_bound t ht)
  have hpoly : taylorWithinEval g k (Set.Icc 0 1) 0 1 = f x := by
    rw [taylor_within_apply]
    rw [Finset.sum_eq_single 0]
    · simp [iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
        ((hg_cd_at 0 ⟨le_rfl, zero_le_one⟩).of_le (by simp)) ⟨le_rfl, zero_le_one⟩,
        iteratedDeriv_zero, g]
    · intro j hj hj0
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
        ((hg_cd_at 0 ⟨le_rfl, zero_le_one⟩).of_le (by simp)) ⟨le_rfl, zero_le_one⟩,
        hg_deriv_zero j hj1 hjk, smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
  have hg1 : g 1 = f y := by simp [g, v]
  rw [hg1, hpoly] at htaylor
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc ‖f y - f x‖
      ≤ M' * ‖v‖ ^ (k + 1) * (1 - 0) ^ (k + 1) / (k.factorial : ℝ) := htaylor
    _ = M' * ‖v‖ ^ (k + 1) / (k.factorial : ℝ) := by simp
    _ ≤ M' * ‖v‖ ^ (k + 1) := div_le_self (mul_nonneg (le_max_right M 0) (pow_nonneg (norm_nonneg _) _)) hfac

/-- Cube covering lemma: if `S ⊆ K = [a, a + L]^m` and every `x ∈ S` satisfies
    `∀ y ∈ K, ‖f y - f x‖ ≤ C * ‖y - x‖ ^ (k + 1)` with `m < n * (k + 1)`,
    then `volume (f '' S) = 0`. -/
lemma measure_image_eq_zero_of_taylor {m n : ℕ} (k : ℕ) (hkn : m < n * (k + 1))
    (f : (Fin m → ℝ) → (Fin n → ℝ))
    (a : Fin m → ℝ) (L : ℝ) (hL : 0 < L)
    (S : Set (Fin m → ℝ))
    (hS_sub : S ⊆ Set.pi Set.univ fun i => Set.Icc (a i) (a i + L))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ S, ∀ y ∈ Set.pi Set.univ (fun i => Set.Icc (a i) (a i + L)),
      ‖f y - f x‖ ≤ C * ‖y - x‖ ^ (k + 1)) :
    volume (f '' S) = 0 := by
  let K := Set.pi Set.univ fun i : Fin m => Set.Icc (a i) (a i + L)
  have hle_N : ∀ N : ℕ, 0 < N →
      volume (f '' S) ≤ ENNReal.ofReal ((2 * C * (L / N) ^ (k + 1)) ^ n * (N : ℝ) ^ m) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let h : ℝ := L / N
    have hh_pos : 0 < h := div_pos hL hN_pos
    let subcube (idx : Fin m → Fin N) : Set (Fin m → ℝ) :=
      Set.pi Set.univ fun i => Set.Icc (a i + (idx i).val * h) (a i + ((idx i).val + 1) * h)
    have hK_cov : K ⊆ ⋃ idx : Fin m → Fin N, subcube idx := by
      intro x hx
      rw [Set.mem_iUnion]
      have hcoord : ∀ i : Fin m, ∃ j : Fin N,
          a i + j.val * h ≤ x i ∧ x i ≤ a i + (j.val + 1) * h := by
        intro i
        have hxi := hx i (Set.mem_univ i)
        let j0 : ℕ := min (N - 1) (Nat.floor ((x i - a i) / h))
        have hj0_lt : j0 < N := by omega
        refine ⟨⟨j0, hj0_lt⟩, ?_, ?_⟩
        · have hnonneg : 0 ≤ (x i - a i) / h := div_nonneg (by linarith [hxi.1]) (le_of_lt hh_pos)
          have hfl : (j0 : ℝ) ≤ (x i - a i) / h := by
            have : j0 ≤ Nat.floor ((x i - a i) / h) := Nat.min_le_right _ _
            exact le_trans (Nat.cast_le.mpr this) (Nat.floor_le hnonneg)
          have hmul := (le_div_iff₀ hh_pos).mp hfl
          linarith
        · dsimp only
          by_cases hcase : Nat.floor ((x i - a i) / h) < N - 1
          · have hj0_eq : j0 = Nat.floor ((x i - a i) / h) := Nat.min_eq_right (le_of_lt hcase)
            rw [hj0_eq]
            have hlt : (x i - a i) / h < (Nat.floor ((x i - a i) / h) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            have hmul := (div_lt_iff₀ hh_pos).mp hlt
            linarith
          · have hj0_eq : j0 = N - 1 := Nat.min_eq_left (by omega)
            rw [hj0_eq]
            have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              rw [Nat.cast_sub hN, Nat.cast_one]; ring
            rw [hN1]
            have : (N : ℝ) * h = L := by simp only [h]; field_simp [ne_of_gt hN_pos]
            linarith [hxi.2]
      choose idx hidx using hcoord
      exact ⟨idx, fun i _ => hidx i⟩
    have hsub_K : ∀ idx, subcube idx ⊆ K := by
      intro idx x hx i _
      have hxi := hx i (Set.mem_univ i)
      constructor
      · have : (0 : ℝ) ≤ (idx i).val * h := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hh_pos)
        linarith [hxi.1]
      · have hleN : ((idx i).val + 1 : ℝ) ≤ N := by exact_mod_cast (idx i).isLt
        have : ((idx i).val + 1 : ℝ) * h ≤ L := by
          calc ((idx i).val + 1 : ℝ) * h ≤ (N : ℝ) * h := by gcongr
          _ = L := by simp only [h]; field_simp [ne_of_gt hN_pos]
        linarith [hxi.2]
    have hfS_sub : f '' S ⊆ ⋃ idx : Fin m → Fin N, f '' (S ∩ subcube idx) := by
      rintro _ ⟨x, hxS, rfl⟩
      obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hK_cov (hS_sub hxS))
      exact Set.mem_iUnion.mpr ⟨idx, x, ⟨hxS, hidx⟩, rfl⟩
    have hpiece : ∀ idx : Fin m → Fin N,
        volume (f '' (S ∩ subcube idx)) ≤ ENNReal.ofReal ((2 * C * h ^ (k + 1)) ^ n) := by
      intro idx
      by_cases hne : (S ∩ subcube idx).Nonempty
      · obtain ⟨x0, hx0S, hx0c⟩ := hne
        let R : ℝ := C * h ^ (k + 1)
        have hR : 0 ≤ R := mul_nonneg hC (pow_nonneg (le_of_lt hh_pos) _)
        have hbox : f '' (S ∩ subcube idx) ⊆
            Set.pi Set.univ fun j : Fin n => Set.Icc (f x0 j - R) (f x0 j + R) := by
          rintro _ ⟨y, ⟨_, hyc⟩, rfl⟩ j _
          have hdist : ‖y - x0‖ ≤ h := by
            rw [pi_norm_le_iff_of_nonneg (le_of_lt hh_pos)]
            intro i
            have hyi := hyc i (Set.mem_univ i)
            have hxi := hx0c i (Set.mem_univ i)
            rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hyi.1, hyi.2, hxi.1, hxi.2]
          have hfy : ‖f y - f x0‖ ≤ R :=
            (hbound x0 hx0S y (hsub_K idx hyc)).trans (by dsimp only [R]; gcongr)
          have hj : |f y j - f x0 j| ≤ R := by
            have := (norm_le_pi_norm (f y - f x0) j).trans hfy
            simpa [Pi.sub_apply, Real.norm_eq_abs] using this
          rw [abs_le] at hj
          exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
        calc volume (f '' (S ∩ subcube idx))
            ≤ volume (Set.pi Set.univ fun j : Fin n => Set.Icc (f x0 j - R) (f x0 j + R)) :=
              measure_mono hbox
          _ = ∏ j : Fin n, volume (Set.Icc (f x0 j - R) (f x0 j + R)) :=
              Measure.pi_pi _ _
          _ = ∏ _j : Fin n, ENNReal.ofReal (2 * R) := by
              apply Finset.prod_congr rfl; intro j _
              rw [Real.volume_Icc]; congr 1; ring
          _ = ENNReal.ofReal ((2 * R) ^ n) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← ENNReal.ofReal_pow (by linarith)]
          _ = ENNReal.ofReal ((2 * C * h ^ (k + 1)) ^ n) := by
              congr 1; ring
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]
        exact bot_le
    calc volume (f '' S)
        ≤ volume (⋃ idx : Fin m → Fin N, f '' (S ∩ subcube idx)) := measure_mono hfS_sub
      _ ≤ ∑ idx : Fin m → Fin N, volume (f '' (S ∩ subcube idx)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _idx : Fin m → Fin N, ENNReal.ofReal ((2 * C * h ^ (k + 1)) ^ n) :=
          Finset.sum_le_sum fun idx _ => hpiece idx
      _ = ENNReal.ofReal ((2 * C * h ^ (k + 1)) ^ n * (N : ℝ) ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_comm,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
          congr 1; push_cast; ring
  have hto0 : Filter.Tendsto
      (fun N : ℕ => ENNReal.ofReal ((2 * C * (L / (N : ℝ)) ^ (k + 1)) ^ n * (N : ℝ) ^ m))
      Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto
        (fun N : ℕ => (2 * C * (L / (N : ℝ)) ^ (k + 1)) ^ n * (N : ℝ) ^ m)
        Filter.atTop (nhds 0) := by
      let A : ℝ := (2 * C * L ^ (k + 1)) ^ n
      have hev : ∀ᶠ N : ℕ in Filter.atTop,
          (2 * C * (L / (N : ℝ)) ^ (k + 1)) ^ n * (N : ℝ) ^ m =
          A / (N : ℝ) ^ (n * (k + 1) - m) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow_eq : (N : ℝ) ^ (n * (k + 1)) = (N : ℝ) ^ m * (N : ℝ) ^ (n * (k + 1) - m) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkn)]
        simp only [A, div_pow, mul_pow, ← pow_mul]
        rw [show (k + 1) * n = n * (k + 1) by ring, hpow_eq]
        field_simp [hNne]
      rw [Filter.tendsto_congr' hev]
      have hpow_inf : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (n * (k + 1) - m))
          Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop (by omega : n * (k + 1) - m ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hpow_inf
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp
  exact le_antisymm (ge_of_tendsto hto0 (by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact hle_N N hN)) bot_le

/-- Fubini null-slice lemma: if `A` is measurable and every horizontal slice
    `{u : Fin n → ℝ | i0.insertNth t u ∈ A}` has Lebesgue measure 0 in `Fin n → ℝ` for every
    `t : ℝ`, then `A` has Lebesgue measure 0 in `Fin (n + 1) → ℝ`. -/
lemma measure_eq_zero_of_slices_null {n : ℕ} (i0 : Fin (n + 1))
    (A : Set (Fin (n + 1) → ℝ)) (hA : MeasurableSet A)
    (hslices : ∀ t : ℝ, volume {u : Fin n → ℝ | i0.insertNth t u ∈ A} = 0) :
    volume A = 0 := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) i0
  have heq : volume A = (volume.prod volume) (e.symm ⁻¹' A) := by
    rw [← hmp.measure_preimage (hA.preimage e.symm.measurable).nullMeasurableSet]
    congr 1; ext x; simp
  rw [heq, Measure.prod_apply (hA.preimage e.symm.measurable)]
  have hzero : ∀ t : ℝ, volume (Prod.mk t ⁻¹' (e.symm ⁻¹' A)) = 0 := by
    intro t
    have hset : Prod.mk t ⁻¹' (e.symm ⁻¹' A) = {u : Fin n → ℝ | i0.insertNth t u ∈ A} := by
      ext u; rfl
    rw [hset]
    exact hslices t
  simp [hzero]

/-- On an open set `U` where `f` is `C^1`, the set of non-critical points `{x ∈ U | Surjective (fderiv ℝ f x)}`
    is open, so `{x ∈ K | IsCriticalPoint f x}` is compact for any compact `K ⊆ U`. -/
lemma isCompact_criticalPoints_inter {m n : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (U : Set (Fin m → ℝ)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (K : Set (Fin m → ℝ)) (hKU : K ⊆ U) (hK : IsCompact K) :
    IsCompact (K ∩ {x | IsCriticalPoint f x}) := by
  -- A linear map L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) is surjective iff some n×n minor of its matrix is ≠ 0!
  -- Specifically, L is surjective ↔ ∃ (cols : Fin n → Fin m), det (Matrix.of fun i j => L (Pi.single (cols j) 1) i) ≠ 0
  have hsurj_iff : ∀ L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ),
      Function.Surjective L ↔
      ∃ cols : Fin n → Fin m,
        (Matrix.of fun i j : Fin n => L (Pi.single (cols j) 1) i).det ≠ 0 := by
    intro L
    constructor
    · intro hsurj
      -- The columns `v j := L (Pi.single j 1)` span `Fin n → ℝ`, so some `n` of them form a basis!
      let v : Fin m → (Fin n → ℝ) := fun j => L (Pi.single j 1)
      have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        intro y _
        obtain ⟨x, rfl⟩ := hsurj y
        have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℝ) := by
          ext a; simp [Finset.sum_apply, Pi.single_apply]
        rw [hx, map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range v)
      have htop : Submodule.span ℝ s = ⊤ := top_le_iff.mp (hspan.trans (by rw [hs_span]))
      haveI : Finite s := Set.Finite.to_subtype ((Set.finite_range v).subset hs_sub)
      haveI := Fintype.ofFinite s
      have hcard : Fintype.card s = n := by
        have hb : Module.Basis s ℝ (Fin n → ℝ) := Module.Basis.mk hs_li (by rw [Subtype.range_coe, htop])
        have := Module.finrank_eq_card_basis hb
        simp only [Module.finrank_pi, Fintype.card_fin] at this
        exact this.symm
      let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
      have hpick : ∀ j : Fin n, ∃ c : Fin m, v c = (e j).1 := fun j => hs_sub (e j).2
      choose cols hcols using hpick
      refine ⟨cols, ?_⟩
      let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => L (Pi.single (cols j) 1) i
      have hMinj : Function.Injective M.mulVec := by
        change Function.Injective (Matrix.mulVecLin M)
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro w hw
        have hcomb : ∑ j : Fin n, w j • (e j).1 = 0 := by
          ext i
          have hi := congr_fun hw i
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hi
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          convert hi using 1
          apply Finset.sum_congr rfl; intro j _
          rw [← hcols j, mul_comm]; rfl
        have hli_e : LinearIndependent ℝ (fun j : Fin n => (e j).1) :=
          hs_li.comp e e.injective
        have := Fintype.linearIndependent_iff.mp hli_e w hcomb
        exact funext this
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hMinj))
    · rintro ⟨cols, hdet⟩ y
      let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => L (Pi.single (cols j) 1) i
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      let w : Fin n → ℝ := M⁻¹.mulVec y
      refine ⟨∑ j : Fin n, w j • Pi.single (cols j) 1, ?_⟩
      rw [map_sum]
      ext i
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      have hMy : M.mulVec w = y := by
        simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit]
      have hi := congr_fun hMy i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at hi
      rw [← hi]
      apply Finset.sum_congr rfl; intro j _; ring
  -- Hence {x ∈ U | Surjective (fderiv ℝ f x)} is open!
  have hopen_reg : IsOpen {x ∈ U | Function.Surjective (fderiv ℝ f x)} := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨hxU, hsurj⟩
    obtain ⟨cols, hdet⟩ := (hsurj_iff (fderiv ℝ f x)).mp hsurj
    let detFn : (Fin m → ℝ) → ℝ := fun z =>
      (Matrix.of fun i j : Fin n => fderiv ℝ f z (Pi.single (cols j) 1) i).det
    have hdet_cont : ContinuousAt detFn x := by
      have hfderiv_cont : ContinuousAt (fderiv ℝ f) x :=
        (hf.contDiffAt (hU.mem_nhds hxU)).continuousAt_fderiv (by simp)
      have hentry : ∀ i j : Fin n, ContinuousAt (fun z => fderiv ℝ f z (Pi.single (cols j) 1) i) x :=
        fun i j =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
            (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single (cols j) 1))).continuous.continuousAt.comp
            hfderiv_cont
      unfold detFn
      simp only [Matrix.det_apply]
      have hsum : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → (Fin m → ℝ) → ℝ),
          (∀ a ∈ s, ContinuousAt (g a) x) → ContinuousAt (fun z => ∑ a ∈ s, g a z) x := by
        intro α _ s g hg
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hg a (Finset.mem_insert_self _ _)).add
              (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
      have hprod : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → (Fin m → ℝ) → ℝ),
          (∀ a ∈ s, ContinuousAt (g a) x) → ContinuousAt (fun z => ∏ a ∈ s, g a z) x := by
        intro α _ s g hg
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hg a (Finset.mem_insert_self _ _)).mul
              (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
      exact hsum (Finset.univ : Finset (Equiv.Perm (Fin n))) _ fun τ _ =>
        continuousAt_const.smul (hprod (Finset.univ : Finset (Fin n)) _ fun i _ => hentry (τ i) i)
    have hopen_nhds : {z | detFn z ≠ 0} ∈ nhds x :=
      hdet_cont.eventually (isOpen_ne.mem_nhds hdet)
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hopen_nhds
    refine ⟨U ∩ V, ?_, hU.inter hV_open, hxU, hxV⟩
    intro z ⟨hzU, hzV⟩
    exact ⟨hzU, (hsurj_iff (fderiv ℝ f z)).mpr ⟨cols, hV_sub hzV⟩⟩
  have hclosed_diff : K ∩ {x | IsCriticalPoint f x} = K \ {x ∈ U | Function.Surjective (fderiv ℝ f x)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, IsCriticalPoint, Set.mem_diff]
    constructor
    · rintro ⟨hxK, hcrit⟩; exact ⟨hxK, fun ⟨_, hs⟩ => hcrit hs⟩
    · rintro ⟨hxK, hnot⟩; exact ⟨hxK, fun hs => hnot ⟨hKU hxK, hs⟩⟩
  rw [hclosed_diff]
  exact hK.diff hopen_reg

/-- **Sard's Theorem on open sets**: for any `m, n : ℕ`, open `U ⊆ (Fin m → ℝ)`, and `C^∞` map
    `f` on `U`, `volume (critValOn f U) = 0`. -/
theorem sard_measure_zero_on :
    ∀ (m n : ℕ) (U : Set (Fin m → ℝ)), IsOpen U →
      ∀ (f : (Fin m → ℝ) → (Fin n → ℝ)), ContDiffOn ℝ (⊤ : ℕ∞) f U →
        volume (critValOn f U) = 0 := by
  intro m
  induction m with
  | zero =>
      intro n U _ f _
      cases n with
      | zero =>
          have hempty : critValOn f U = ∅ := by
            ext y; simp only [critValOn, Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false,
              iff_false, not_exists, not_and]
            intro x ⟨_, hcrit⟩ _
            exact hcrit fun w => ⟨0, Subsingleton.elim _ _⟩
          rw [hempty, measure_empty]
      | succ n0 =>
          have hsub : critValOn f U ⊆ {f Fin.elim0} := by
            rintro _ ⟨x, _, rfl⟩
            simp [Subsingleton.elim x Fin.elim0]
          exact measure_mono_null hsub (measure_singleton _)
  | succ m ih =>
      intro n U hU f hf
      cases n with
      | zero =>
          have hempty : critValOn f U = ∅ := by
            ext y; simp only [critValOn, Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false,
              iff_false, not_exists, not_and]
            intro x ⟨_, hcrit⟩ _
            exact hcrit fun w => ⟨0, Subsingleton.elim _ _⟩
          rw [hempty, measure_empty]
      | succ n0 =>
          let n := n0 + 1
          have hf_at : ∀ z ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) f z := fun z hz => hf.contDiffAt (hU.mem_nhds hz)
          let C : Set (Fin (m + 1) → ℝ) := {x ∈ U | IsCriticalPoint f x}
          let Cr (r : ℕ) : Set (Fin (m + 1) → ℝ) :=
            {x ∈ U | ∀ j : ℕ, 1 ≤ j → j ≤ r → iteratedFDeriv ℝ j f x = 0}
          let k : ℕ := m + 1
          -- Helper: local measure zero implies global measure zero (by second countability!)
          have hlocal_to_global : ∀ S : Set (Fin (m + 1) → ℝ), S ⊆ U →
              (∀ x ∈ S, ∃ W : Set (Fin (m + 1) → ℝ), IsOpen W ∧ x ∈ W ∧
                volume (f '' (S ∩ W)) = 0) →
              volume (f '' S) = 0 := by
            intro S _ hloc
            choose W hW_open hW_mem hW_null using fun x : S => hloc x.1 x.2
            have hcov : S ⊆ ⋃ x : S, W x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hW_mem ⟨x, hx⟩⟩
            obtain ⟨T, hT_count, hT_cov⟩ :=
              TopologicalSpace.isOpen_iUnion_countable (fun x : S => W x) hW_open
            have hS_sub : S ⊆ ⋃ x ∈ T, S ∩ W x := by
              intro y hy
              have hyW : y ∈ ⋃ x : S, W x := hcov hy
              rw [← hT_cov] at hyW
              obtain ⟨x, hxT, hyWx⟩ := Set.mem_iUnion₂.mp hyW
              exact Set.mem_iUnion₂.mpr ⟨x, hxT, hy, hyWx⟩
            have hf_sub : f '' S ⊆ ⋃ x ∈ T, f '' (S ∩ W x) := by
              rintro _ ⟨y, hy, rfl⟩
              obtain ⟨x, hxT, hyx⟩ := Set.mem_iUnion₂.mp (hS_sub hy)
              exact Set.mem_iUnion₂.mpr ⟨x, hxT, y, hyx, rfl⟩
            haveI : Countable T := hT_count.to_subtype
            refine measure_mono_null hf_sub ?_
            rw [Set.biUnion_eq_iUnion]
            exact measure_iUnion_null fun x => hW_null x.1
          -- Helper: straightening a single coordinate j0 by a smooth scalar function w with ∂w/∂x_j0 ≠ 0
          have hstraighten : ∀ (x0 : Fin (m + 1) → ℝ) (hx0 : x0 ∈ U) (j0 : Fin (m + 1))
              (w : (Fin (m + 1) → ℝ) → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) w U →
              fderiv ℝ w x0 (Pi.single j0 1) ≠ 0 →
              ∃ (W : Set (Fin (m + 1) → ℝ)) (V : Set (Fin (m + 1) → ℝ))
                (hinv : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)),
                IsOpen W ∧ x0 ∈ W ∧ W ⊆ U ∧ IsOpen V ∧
                (∀ x ∈ W, Function.update x j0 (w x) ∈ V) ∧
                (∀ x ∈ W, hinv (Function.update x j0 (w x)) = x) ∧
                (∀ u ∈ V, Function.update (hinv u) j0 (w (hinv u)) = u) ∧
                ContDiffOn ℝ (⊤ : ℕ∞) hinv V ∧
                (∀ u ∈ V, hinv u ∈ W) := by
            intro x0 hx0 j0 w hw_on hw_ne
            let h : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x => Function.update x j0 (w x)
            have hh_on : ContDiffOn ℝ (⊤ : ℕ∞) h U :=
              contDiffOn_pi.mpr fun j => by
                by_cases hjj : j = j0
                · subst hjj; simpa [h] using hw_on
                · have hfn : (fun x : Fin (m + 1) → ℝ => h x j) =
                      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j :=
                    funext fun x => by simp [h, hjj]
                  rw [hfn]
                  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).contDiff.contDiffOn
            -- Helper: at ANY x ∈ U with ∂w/∂x_{j0}(x) ≠ 0, fderiv ℝ h x is an invertible CLE!
            have hh_cle : ∀ x ∈ U, fderiv ℝ w x (Pi.single j0 1) ≠ 0 →
                ∃ eh : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ),
                  HasFDerivAt h (eh : _ →L[ℝ] _) x := by
              intro x hxU hwx_ne
              have hw_at : ContDiffAt ℝ (⊤ : ℕ∞) w x := hw_on.contDiffAt (hU.mem_nhds hxU)
              let Mh : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun j l =>
                if j = j0 then fderiv ℝ w x (Pi.single l 1) else if j = l then 1 else 0
              have hh_deriv : HasFDerivAt h (Matrix.toLin' Mh).toContinuousLinearMap x := by
                have hpi : HasFDerivAt h (ContinuousLinearMap.pi fun j =>
                    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).comp
                      (Matrix.toLin' Mh).toContinuousLinearMap) x := by
                  rw [hasFDerivAt_pi]
                  intro j
                  by_cases hjj : j = j0
                  · subst hjj
                    have hfn : (fun y => h y j) = w := funext fun y => by simp [h]
                    rw [hfn]
                    have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).comp
                        (Matrix.toLin' Mh).toContinuousLinearMap = fderiv ℝ w x := by
                      ext v
                      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
                        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
                        dotProduct, Mh, Matrix.of_apply, ↓reduceIte]
                      have hv : v = ∑ l : Fin (m + 1), v l • Pi.single l (1 : ℝ) := by
                        ext a; simp [Finset.sum_apply, Pi.single_apply]
                      conv_rhs => rw [hv]
                      rw [map_sum]
                      apply Finset.sum_congr rfl; intro l _
                      rw [map_smul, smul_eq_mul, mul_comm]
                    rw [heq]
                    exact (hw_at.differentiableAt (by simp)).hasFDerivAt
                  · have hfn : (fun y => h y j) = fun y => y j := funext fun y => by simp [h, hjj]
                    rw [hfn]
                    have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).comp
                        (Matrix.toLin' Mh).toContinuousLinearMap =
                        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j := by
                      ext v
                      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
                        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
                        dotProduct, Mh, Matrix.of_apply, hjj, ↓reduceIte]
                      rw [Finset.sum_eq_single j]
                      · simp
                      · intro l _ hlj; simp [Ne.symm hlj]
                      · intro hm; exact absurd (Finset.mem_univ j) hm
                    rw [heq]
                    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).hasFDerivAt
                convert hpi using 1
                ext v j; simp
              have hMh_inj : Function.Injective Mh.mulVec := by
                change Function.Injective (Matrix.mulVecLin Mh)
                rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
                intro v hv
                have hv0 : ∀ j, Mh.mulVec v j = 0 := fun j => congr_fun hv j
                have hv_ne : ∀ j, j ≠ j0 → v j = 0 := by
                  intro j hjj
                  have h1 := hv0 j
                  simp only [Matrix.mulVec, dotProduct, Mh, Matrix.of_apply, hjj, ↓reduceIte] at h1
                  rw [Finset.sum_eq_single j] at h1
                  · simpa using h1
                  · intro l _ hlj; simp [Ne.symm hlj]
                  · intro hm; exact absurd (Finset.mem_univ j) hm
                have hv_j0 : v j0 = 0 := by
                  have h1 := hv0 j0
                  simp only [Matrix.mulVec, dotProduct, Mh, Matrix.of_apply, ↓reduceIte] at h1
                  rw [Finset.sum_eq_single j0] at h1
                  · exact (mul_eq_zero.mp h1).resolve_left hwx_ne
                  · intro l _ hlj; rw [hv_ne l hlj, mul_zero]
                  · intro hm; exact absurd (Finset.mem_univ j0) hm
                funext j
                by_cases hjj : j = j0
                · subst hjj; exact hv_j0
                · exact hv_ne j hjj
              have hMh_det : Mh.det ≠ 0 :=
                isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Mh).mp
                  (Matrix.mulVec_injective_iff_isUnit.mp hMh_inj))
              let eh : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
                LinearEquiv.toContinuousLinearEquiv
                  { toLinearMap := Matrix.toLin' Mh
                    invFun := Matrix.toLin' Mh⁻¹
                    left_inv := fun v => by
                      simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
                        Matrix.nonsing_inv_mul Mh (isUnit_iff_ne_zero.mpr hMh_det)]
                    right_inv := fun v => by
                      simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
                        Matrix.mul_nonsing_inv Mh (isUnit_iff_ne_zero.mpr hMh_det)] }
              exact ⟨eh, hh_deriv⟩
            obtain ⟨eh0, hh_deriv0⟩ := hh_cle x0 hx0 hw_ne
            have hh_at0 : ContDiffAt ℝ (⊤ : ℕ∞) h x0 := hh_on.contDiffAt (hU.mem_nhds hx0)
            have hh_strict0 : HasStrictFDerivAt h (eh0 : _ →L[ℝ] _) x0 :=
              hh_at0.hasStrictFDerivAt hh_deriv0 (by simp)
            let ph := hh_strict0.toOpenPartialHomeomorph h
            -- Open set W1 = {x ∈ ph.source ∩ U | ∂w/∂x_{j0}(x) ≠ 0}
            have hdw_open : IsOpen {x ∈ U | fderiv ℝ w x (Pi.single j0 1) ≠ 0} := by
              rw [isOpen_iff_forall_mem_open]
              intro x ⟨hxU, hne⟩
              have hcont : ContinuousAt (fun z => fderiv ℝ w z (Pi.single j0 1)) x :=
                (ContinuousLinearMap.apply ℝ ℝ (Pi.single j0 1)).continuous.continuousAt.comp
                  ((hw_on.contDiffAt (hU.mem_nhds hxU)).continuousAt_fderiv (by simp))
              obtain ⟨S, hS_sub, hS_open, hxS⟩ := mem_nhds_iff.mp (hcont.eventually (isOpen_ne.mem_nhds hne))
              exact ⟨U ∩ S, fun z ⟨hzU, hzS⟩ => ⟨hzU, hS_sub hzS⟩, hU.inter hS_open, hxU, hxS⟩
            let W1 : Set (Fin (m + 1) → ℝ) := ph.source ∩ {x ∈ U | fderiv ℝ w x (Pi.single j0 1) ≠ 0}
            have hW1_open : IsOpen W1 := ph.open_source.inter hdw_open
            have hx0_W1 : x0 ∈ W1 := ⟨hh_strict0.mem_toOpenPartialHomeomorph_source, hx0, hw_ne⟩
            let V1 : Set (Fin (m + 1) → ℝ) := ph.target ∩ ph.symm ⁻¹' W1
            have hV1_open : IsOpen V1 :=
              ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hW1_open
            refine ⟨W1, V1, ph.symm, hW1_open, hx0_W1, fun x hx => hx.2.1, hV1_open, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              have hsrc : x ∈ ph.source := hx.1
              refine ⟨ph.map_source hsrc, ?_⟩
              change ph.symm (ph x) ∈ W1
              rwa [ph.left_inv hsrc]
            · intro x hx; exact ph.left_inv hx.1
            · intro u hu; exact ph.right_inv hu.1
            · -- At every u ∈ V1, x := ph.symm u ∈ W1 has invertible fderiv h x, so ph.symm is C^∞ at u!
              intro u hu
              let x := ph.symm u
              have hxW1 : x ∈ W1 := hu.2
              have hhx : h x = u := ph.right_inv hu.1
              obtain ⟨ehx, hdx⟩ := hh_cle x hxW1.2.1 hxW1.2.2
              have hhat : ContDiffAt ℝ (⊤ : ℕ∞) h x := hh_on.contDiffAt (hU.mem_nhds hxW1.2.1)
              have hinv_at : ContDiffAt ℝ (⊤ : ℕ∞) (hhat.localInverse hdx (by simp)) u := by
                rw [← hhx]; exact hhat.to_localInverse hdx (by simp)
              have hev_eq : ph.symm =ᶠ[nhds u] hhat.localInverse hdx (by simp) := by
                have hstrict_x : HasStrictFDerivAt h (ehx : _ →L[ℝ] _) x :=
                  hhat.hasStrictFDerivAt hdx (by simp)
                have hli : ∀ᶠ y in nhds x, hhat.localInverse hdx (by simp) (h y) = y :=
                  hstrict_x.eventually_left_inverse
                have hcont_symm : ContinuousAt ph.symm u :=
                  ph.continuousOn_symm.continuousAt (ph.open_target.mem_nhds hu.1)
                have hli_u : ∀ᶠ v in nhds u, hhat.localInverse hdx (by simp) (h (ph.symm v)) = ph.symm v :=
                  hcont_symm.eventually hli
                filter_upwards [hV1_open.mem_nhds hu, hli_u] with v hv hv_li
                have hrv : h (ph.symm v) = v := ph.right_inv hv.1
                rw [hrv] at hv_li
                exact hv_li.symm
              exact (hinv_at.congr_of_eventuallyEq hev_eq).contDiffWithinAt
            · intro u hu; exact hu.2
          -- Step 1: f '' Cr k has measure 0 (locally on compact cubes K ⊆ U!)
          have hCk_null : volume (f '' Cr k) = 0 := by
            apply hlocal_to_global (Cr k) (fun x hx => hx.1)
            intro x0 hx0
            obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hU x0 hx0.1
            let L : ℝ := r0 / 2
            have hL_pos : 0 < L := half_pos hr0_pos
            let a : Fin (m + 1) → ℝ := fun i => x0 i - L / 2
            let K : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun i => Set.Icc (a i) (a i + L)
            let W : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun i => Set.Ioo (a i) (a i + L)
            have hW_open : IsOpen W := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
            have hx0_W : x0 ∈ W := fun i _ => ⟨by simp [a]; linarith, by simp [a]; linarith⟩
            have hW_sub_K : W ⊆ K := fun x hx i hi => ⟨le_of_lt (hx i hi).1, le_of_lt (hx i hi).2⟩
            have hK_sub_U : K ⊆ U := fun x hx => hr0_sub (by
              rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr0_pos]
              intro i
              have hxi := hx i (Set.mem_univ i)
              rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
              simp only [a, L] at hxi
              constructor <;> linarith [hxi.1, hxi.2])
            have hK_comp : IsCompact K := isCompact_univ_pi fun i => isCompact_Icc
            have hK_conv : Convex ℝ K := convex_pi fun i _ => convex_Icc _ _
            obtain ⟨C_t, hCt_nonneg, hCt_bound⟩ :=
              taylor_bound_on_of_iteratedFDeriv_zero k f U hU hf K hK_sub_U hK_comp hK_conv
            have hkn : m + 1 < n * (k + 1) := by
              have : 1 ≤ n := Nat.succ_pos n0
              dsimp only [k]; nlinarith
            refine ⟨W, hW_open, hx0_W, ?_⟩
            exact measure_image_eq_zero_of_taylor k hkn f a L hL_pos (Cr k ∩ W)
              (Set.inter_subset_right.trans hW_sub_K) C_t hCt_nonneg
              (fun x hx y hy => hCt_bound x (hW_sub_K hx.2) hx.1.2 y hy)
          -- Step 2: For every 1 ≤ r, f '' (Cr r \ Cr (r + 1)) has measure 0!
          have hCr_diff_null : ∀ r : ℕ, 1 ≤ r → volume (f '' (Cr r \ Cr (r + 1))) = 0 := by
            intro r hr
            apply hlocal_to_global (Cr r \ Cr (r + 1)) (fun x hx => hx.1.1)
            intro x0 ⟨hx0_r, hx0_not⟩
            have hne : iteratedFDeriv ℝ (r + 1) f x0 ≠ 0 := by
              intro h0
              apply hx0_not
              refine ⟨hx0_r.1, fun j hj1 hjr1 => ?_⟩
              by_cases hle : j ≤ r
              · exact hx0_r.2 j hj1 hle
              · have hj_eq : j = r + 1 := by omega
                subst hj_eq; exact h0
            have hex_dir : ∃ (j0 : Fin (m + 1)) (w : (Fin (m + 1) → ℝ) → ℝ),
                ContDiffOn ℝ (⊤ : ℕ∞) w U ∧
                (∀ x ∈ Cr r, w x = 0) ∧
                fderiv ℝ w x0 (Pi.single j0 1) ≠ 0 := by
              have hex_u : ∃ u : Fin (r + 1) → (Fin (m + 1) → ℝ),
                  iteratedFDeriv ℝ (r + 1) f x0 u ≠ 0 := by
                by_contra hall; push_neg at hall
                exact hne (ContinuousMultilinearMap.ext hall)
              obtain ⟨u, hu⟩ := hex_u
              have hex_j0 : ∃ j0 : Fin (m + 1),
                  iteratedFDeriv ℝ (r + 1) f x0 (Fin.cons (Pi.single j0 1) (Fin.tail u)) ≠ 0 := by
                by_contra hall; push_neg at hall
                apply hu
                have hu0 : u 0 = ∑ j : Fin (m + 1), (u 0 j) • Pi.single j (1 : ℝ) := by
                  ext l; simp [Finset.sum_apply, Pi.single_apply]
                have hcons : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
                rw [hcons, hu0]
                have hlin : iteratedFDeriv ℝ (r + 1) f x0
                    (Fin.cons (∑ j : Fin (m + 1), (u 0 j) • Pi.single j (1 : ℝ)) (Fin.tail u)) =
                    ∑ j : Fin (m + 1), (u 0 j) •
                      iteratedFDeriv ℝ (r + 1) f x0 (Fin.cons (Pi.single j 1) (Fin.tail u)) := by
                  have h0 : Fin.cons (∑ j : Fin (m + 1), (u 0 j) • Pi.single j (1 : ℝ)) (Fin.tail u) =
                      Function.update (Fin.cons 0 (Fin.tail u)) 0
                        (∑ j : Fin (m + 1), (u 0 j) • Pi.single j (1 : ℝ)) := by
                    ext l; cases l using Fin.cases <;> simp
                  have hsum_upd : ∀ (S : Finset (Fin (m + 1))) (a : Fin (m + 1) → (Fin (m + 1) → ℝ)),
                      iteratedFDeriv ℝ (r + 1) f x0
                        (Function.update (Fin.cons 0 (Fin.tail u)) 0 (∑ j ∈ S, a j)) =
                      ∑ j ∈ S, iteratedFDeriv ℝ (r + 1) f x0
                        (Function.update (Fin.cons 0 (Fin.tail u)) 0 (a j)) := by
                    intro S a
                    induction S using Finset.induction_on with
                    | empty =>
                        simp only [Finset.sum_empty]
                        exact ContinuousMultilinearMap.map_coord_zero _ 0 (by simp)
                    | insert j S hj ihS =>
                        rw [Finset.sum_insert hj, Finset.sum_insert hj,
                          ContinuousMultilinearMap.map_update_add, ihS]
                  rw [h0, hsum_upd]
                  apply Finset.sum_congr rfl; intro j _
                  rw [ContinuousMultilinearMap.map_update_smul]
                  congr 2; ext l; cases l using Fin.cases with
                  | zero => simp
                  | succ l => simp
                rw [hlin]
                exact Finset.sum_eq_zero fun j _ => by rw [hall j, smul_zero]
              obtain ⟨j0, hj0⟩ := hex_j0
              have hex_i0 : ∃ i0 : Fin n,
                  iteratedFDeriv ℝ (r + 1) f x0 (Fin.cons (Pi.single j0 1) (Fin.tail u)) i0 ≠ 0 := by
                by_contra hall; push_neg at hall; exact hj0 (funext hall)
              obtain ⟨i0, hi0⟩ := hex_i0
              let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).comp
                (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin (m + 1) → ℝ) (Fin n → ℝ)
                  (Fin.tail u))
              let w : (Fin (m + 1) → ℝ) → ℝ := fun x => L (iteratedFDeriv ℝ r f x)
              have hw_on : ContDiffOn ℝ (⊤ : ℕ∞) w U := fun z hz =>
                (L.contDiff.contDiffAt.comp z
                  ((hf_at z hz).iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp))).contDiffWithinAt
              have hw_zero : ∀ x ∈ Cr r, w x = 0 := by
                intro x hx; simp only [w, hx.2 r hr le_rfl, map_zero]
              have hw_deriv : fderiv ℝ w x0 (Pi.single j0 1) =
                  iteratedFDeriv ℝ (r + 1) f x0 (Fin.cons (Pi.single j0 1) (Fin.tail u)) i0 := by
                have hcd_r : ContDiffAt ℝ 1 (iteratedFDeriv ℝ r f) x0 :=
                  ((hf_at x0 hx0_r.1).iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).of_le (by simp)
                have hF : HasFDerivAt (iteratedFDeriv ℝ r f)
                    (fderiv ℝ (iteratedFDeriv ℝ r f) x0) x0 :=
                  (hcd_r.differentiableAt one_ne_zero).hasFDerivAt
                have hw_fderiv : HasFDerivAt w (L.comp (fderiv ℝ (iteratedFDeriv ℝ r f) x0)) x0 :=
                  L.hasFDerivAt.comp x0 hF
                rw [hw_fderiv.fderiv]
                simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
                  ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
                rfl
              exact ⟨j0, w, hw_on, hw_zero, hw_deriv.symm ▸ hi0⟩
            obtain ⟨j0, w, hw_on, hw_zero, hw_ne⟩ := hex_dir
            obtain ⟨W, V, hinv, hW_open, hx0_W, hW_U, hV_open, hmap_V, hleft, hright,
              hinv_cd, hinv_W⟩ := hstraighten x0 hx0_r.1 j0 w hw_on hw_ne
            -- Define slice g_0 : (Fin m → ℝ) → (Fin n → ℝ) on V_0 = {u | j0.insertNth 0 u ∈ V}
            let ins0 : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun u => j0.insertNth 0 u
            have hins0_cd : ContDiff ℝ (⊤ : ℕ∞) ins0 :=
              contDiff_pi.mpr fun j => by
                refine j0.succAboveCases ?_ (fun l => ?_) j
                · simpa [ins0] using contDiff_const
                · have hfn : (fun u : Fin m → ℝ => ins0 u (j0.succAbove l)) =
                      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l :=
                    funext fun u => by simp [ins0]
                  rw [hfn]
                  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l).contDiff
            let V0 : Set (Fin m → ℝ) := ins0 ⁻¹' V
            have hV0_open : IsOpen V0 := hV_open.preimage hins0_cd.continuous
            let g0 : (Fin m → ℝ) → (Fin n → ℝ) := fun u => f (hinv (ins0 u))
            have hg0_cd : ContDiffOn ℝ (⊤ : ℕ∞) g0 V0 :=
              (hf.comp hinv_cd (fun u hu => hW_U (hinv_W u hu))).comp hins0_cd.contDiffOn
                (fun u hu => hu)
            -- Every x ∈ Cr r ∩ W maps into critValOn g0 V0 (since fderiv f x = 0 ⇒ fderiv g0 u = 0!)
            have hsub_crit : f '' ((Cr r \ Cr (r + 1)) ∩ W) ⊆ critValOn g0 V0 := by
              rintro _ ⟨x, ⟨⟨hx_r, _⟩, hxW⟩, rfl⟩
              let u : Fin m → ℝ := j0.removeNth x
              have hins_eq : ins0 u = Function.update x j0 (w x) := by
                ext j
                refine j0.succAboveCases ?_ (fun l => ?_) j
                · simp [ins0, hw_zero x hx_r]
                · simp [ins0, u, Fin.succAbove_ne]; rfl
              have hu_V0 : u ∈ V0 := by
                change ins0 u ∈ V
                rw [hins_eq]
                exact hmap_V x hxW
              have hinv_u : hinv (ins0 u) = x := by
                rw [hins_eq]; exact hleft x hxW
              refine ⟨u, ⟨hu_V0, ?_⟩, by simp [g0, hinv_u]⟩
              -- Since x ∈ Cr r (r ≥ 1), fderiv ℝ f x = 0, so fderiv ℝ g0 u = 0, not surjective (n ≥ 1)!
              have hdf0 : fderiv ℝ f x = 0 := by
                have h1 := hx_r.2 1 le_rfl hr
                ext v
                have h2 := congr_arg (fun L => L (fun _ => v)) h1
                have h3 : (iteratedFDeriv ℝ 1 f x (fun _ => v)) = fderiv ℝ f x v :=
                  iteratedFDeriv_one_apply (fun _ => v)
                rw [h3] at h2
                exact congr_fun h2 _
              have hdg0 : fderiv ℝ g0 u = 0 := by
                have hd_ins : HasFDerivAt ins0 (fderiv ℝ ins0 u) u :=
                  (hins0_cd.differentiable (by simp) u).hasFDerivAt
                have hd_hinv : HasFDerivAt hinv (fderiv ℝ hinv (ins0 u)) (ins0 u) :=
                  ((hinv_cd.contDiffAt (hV_open.mem_nhds hu_V0)).differentiableAt (by simp)).hasFDerivAt
                have hd_f : HasFDerivAt f (fderiv ℝ f (hinv (ins0 u))) (hinv (ins0 u)) :=
                  ((hf_at _ (hW_U (hinv_W _ hu_V0))).differentiableAt (by simp)).hasFDerivAt
                have hcomp : HasFDerivAt g0
                    ((fderiv ℝ f (hinv (ins0 u))).comp ((fderiv ℝ hinv (ins0 u)).comp (fderiv ℝ ins0 u))) u :=
                  (hd_f.comp (ins0 u) hd_hinv).comp u hd_ins
                rw [hcomp.fderiv, hinv_u, hdf0, ContinuousLinearMap.zero_comp]
              intro hsurj
              rw [hdg0] at hsurj
              obtain ⟨v, hv⟩ := hsurj (fun _ => (1 : ℝ))
              have h01 := congr_fun hv ⟨0, Nat.succ_pos n0⟩
              simp at h01
            exact ⟨W, hW_open, hx0_W, measure_mono_null hsub_crit (ih n V0 hV0_open g0 hg0_cd)⟩
          -- Step 3: f '' (C \ Cr 1) has measure 0 (by straightening f_i0 + Fubini + IH!)
          have hC1_diff_null : volume (f '' (C \ Cr 1)) = 0 := by
            apply hlocal_to_global (C \ Cr 1) (fun x hx => hx.1.1)
            intro x0 ⟨hx0_C, hx0_not1⟩
            -- Since x0 ∉ Cr 1, fderiv ℝ f x0 ≠ 0, so some ∂f_{i0}/∂x_{j0}(x0) ≠ 0!
            have hdf_ne : fderiv ℝ f x0 ≠ 0 := by
              intro h0
              apply hx0_not1
              refine ⟨hx0_C.1, fun j hj1 hj1' => ?_⟩
              have hj : j = 1 := by omega
              subst hj
              ext v
              have h3 : (iteratedFDeriv ℝ 1 f x0 v) = fderiv ℝ f x0 (v 0) :=
                iteratedFDeriv_one_apply v
              rw [h3, h0]; rfl
            have hex_ij : ∃ (i0 : Fin n) (j0 : Fin (m + 1)),
                fderiv ℝ (fun x => f x i0) x0 (Pi.single j0 1) ≠ 0 := by
              have hex_j : ∃ j0 : Fin (m + 1), fderiv ℝ f x0 (Pi.single j0 1) ≠ 0 := by
                by_contra hall; push_neg at hall
                apply hdf_ne
                apply ContinuousLinearMap.ext; intro v
                have hv : v = ∑ j : Fin (m + 1), v j • Pi.single j (1 : ℝ) := by
                  ext a; simp [Finset.sum_apply, Pi.single_apply]
                rw [hv, map_sum]
                exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hall j, smul_zero]
              obtain ⟨j0, hj0⟩ := hex_j
              have hex_i : ∃ i0 : Fin n, fderiv ℝ f x0 (Pi.single j0 1) i0 ≠ 0 := by
                by_contra hall; push_neg at hall; exact hj0 (funext hall)
              obtain ⟨i0, hi0⟩ := hex_i
              refine ⟨i0, j0, ?_⟩
              have hd_fi : HasFDerivAt (fun x => f x i0)
                  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).comp
                    (fderiv ℝ f x0)) x0 :=
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).hasFDerivAt.comp x0
                  ((hf_at x0 hx0_C.1).differentiableAt (by simp)).hasFDerivAt
              rw [hd_fi.fderiv]
              exact hi0
            obtain ⟨i0, j0, hij_ne⟩ := hex_ij
            let w : (Fin (m + 1) → ℝ) → ℝ := fun x => f x i0
            have hw_on : ContDiffOn ℝ (⊤ : ℕ∞) w U :=
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).contDiff.contDiffOn.comp
                hf (fun _ _ => Set.mem_univ _)
            obtain ⟨W, V, hinv, hW_open, hx0_W, hW_U, hV_open, hmap_V, hleft, hright,
              hinv_cd, hinv_W⟩ := hstraighten x0 hx0_C.1 j0 w hw_on hij_ne
            -- Shrink W to an open ball B0 whose closure K0 ⊆ W is compact (so f '' (C ∩ K0) is compact ⇒ measurable!)
            obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hW_open x0 hx0_W
            let B0 : Set (Fin (m + 1) → ℝ) := Metric.ball x0 (r0 / 2)
            let K0 : Set (Fin (m + 1) → ℝ) := Metric.closedBall x0 (r0 / 2)
            have hB0_open : IsOpen B0 := Metric.isOpen_ball
            have hx0_B0 : x0 ∈ B0 := Metric.mem_ball_self (half_pos hr0_pos)
            have hK0_W : K0 ⊆ W := fun x hx => hr0_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr0_pos))
            have hK0_comp : IsCompact K0 := isCompact_closedBall x0 (r0 / 2)
            have hCK_comp : IsCompact (K0 ∩ {x | IsCriticalPoint f x}) :=
              isCompact_criticalPoints_inter f U hU hf K0 (hK0_W.trans hW_U) hK0_comp
            have hfCK_comp : IsCompact (f '' (K0 ∩ {x | IsCriticalPoint f x})) :=
              hCK_comp.image_of_continuousOn
                (hf.continuousOn.mono (Set.inter_subset_left.trans (hK0_W.trans hW_U)))
            have hsub_K0 : f '' ((C \ Cr 1) ∩ B0) ⊆ f '' (K0 ∩ {x | IsCriticalPoint f x}) := by
              rintro _ ⟨x, ⟨⟨hxC, _⟩, hxB⟩, rfl⟩
              exact ⟨x, ⟨Metric.ball_subset_closedBall hxB, hxC.2⟩, rfl⟩
            refine ⟨B0, hB0_open, hx0_B0, measure_mono_null hsub_K0 ?_⟩
            -- Apply Fubini null-slice lemma to the compact (hence measurable) set A = f '' (K0 ∩ crit)!
            apply measure_eq_zero_of_slices_null i0 _ hfCK_comp.measurableSet
            intro t
            -- Define slice g_t : (Fin m → ℝ) → (Fin n0 → ℝ) on V_t = {u | j0.insertNth t u ∈ V}
            let inst : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun u => j0.insertNth t u
            have hinst_cd : ContDiff ℝ (⊤ : ℕ∞) inst :=
              contDiff_pi.mpr fun j => by
                refine j0.succAboveCases ?_ (fun l => ?_) j
                · simpa [inst] using contDiff_const
                · have hfn : (fun u : Fin m → ℝ => inst u (j0.succAbove l)) =
                      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l :=
                    funext fun u => by simp [inst]
                  rw [hfn]
                  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l).contDiff
            let Vt : Set (Fin m → ℝ) := inst ⁻¹' V
            have hVt_open : IsOpen Vt := hV_open.preimage hinst_cd.continuous
            let rem : (Fin n → ℝ) →L[ℝ] (Fin n0 → ℝ) :=
              ContinuousLinearMap.pi fun l =>
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (i0.succAbove l)
            let gt : (Fin m → ℝ) → (Fin n0 → ℝ) := fun u => rem (f (hinv (inst u)))
            have hgt_cd : ContDiffOn ℝ (⊤ : ℕ∞) gt Vt :=
              rem.contDiff.contDiffOn.comp
                ((hf.comp hinv_cd (fun u hu => hW_U (hinv_W u hu))).comp hinst_cd.contDiffOn
                  (fun u hu => hu)) (fun _ _ => Set.mem_univ _)
            -- Show the t-slice is contained in critValOn gt Vt!
            have hslice_sub : {y : Fin n0 → ℝ | i0.insertNth t y ∈ f '' (K0 ∩ {x | IsCriticalPoint f x})} ⊆
                critValOn gt Vt := by
              rintro y ⟨x, ⟨hxK0, hx_crit⟩, hfx⟩
              have hxW : x ∈ W := hK0_W hxK0
              have hwx : w x = t := by
                have := congr_fun hfx i0
                simpa [w] using this
              let u : Fin m → ℝ := j0.removeNth x
              have hins_eq : inst u = Function.update x j0 (w x) := by
                ext j
                refine j0.succAboveCases ?_ (fun l => ?_) j
                · simp [inst, hwx]
                · simp [inst, u, Fin.succAbove_ne]; rfl
              have hu_Vt : u ∈ Vt := by
                change inst u ∈ V
                rw [hins_eq]
                exact hmap_V x hxW
              have hinv_u : hinv (inst u) = x := by
                rw [hins_eq]; exact hleft x hxW
              have hgt_u : gt u = y := by
                ext l
                simp only [gt, rem, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
                  hinv_u, hfx, Fin.insertNth_apply_succAbove]
              refine ⟨u, ⟨hu_Vt, ?_⟩, hgt_u⟩
              -- If fderiv gt u were surjective, then fderiv (f ∘ hinv) (inst u) would be surjective,
              -- contradicting IsCriticalPoint f x (since fderiv hinv (inst u) is bijective)!
              intro hsurj_gt
              apply hx_crit
              -- Show fderiv (f ∘ hinv) (inst u) is surjective!
              have hg_full_surj : Function.Surjective (fderiv ℝ (f ∘ hinv) (inst u)) := by
                intro z
                -- Notice (f ∘ hinv) (v) i0 = v j0 for all v ∈ V (by hright)!
                have hcoord_i0 : ∀ v ∈ V, (f ∘ hinv) v i0 = v j0 := fun v hv => by
                  have h := congr_fun (hright v hv) j0
                  simpa [w] using h
                have hd_g : HasFDerivAt (f ∘ hinv) (fderiv ℝ (f ∘ hinv) (inst u)) (inst u) :=
                  (((hf.comp hinv_cd (fun v hv => hW_U (hinv_W v hv))).contDiffAt
                    (hV_open.mem_nhds hu_Vt)).differentiableAt (by simp)).hasFDerivAt
                have hd_gi0 : HasFDerivAt (fun v => (f ∘ hinv) v i0)
                    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).comp
                      (fderiv ℝ (f ∘ hinv) (inst u))) (inst u) :=
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).hasFDerivAt.comp
                    (inst u) hd_g
                have hloc_i0 : (fun v => (f ∘ hinv) v i0) =ᶠ[nhds (inst u)] fun v => v j0 := by
                  filter_upwards [hV_open.mem_nhds hu_Vt] with v hv
                  exact hcoord_i0 v hv
                have hproj_eq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).comp
                    (fderiv ℝ (f ∘ hinv) (inst u)) =
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j0 :=
                  (hd_gi0.congr_of_eventuallyEq hloc_i0.symm).unique
                    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j0).hasFDerivAt
                -- Compute fderiv gt u in terms of fderiv (f ∘ hinv) (inst u)
                let ins0_lin : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
                  ContinuousLinearMap.pi fun j =>
                    j0.succAboveCases 0 (fun l =>
                      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l) j
                have hd_inst : HasFDerivAt inst ins0_lin u := by
                  rw [hasFDerivAt_pi]
                  intro j
                  refine j0.succAboveCases ?_ (fun l => ?_) j
                  · have hfn : (fun u' : Fin m → ℝ => inst u' j0) = fun _ => t :=
                      funext fun u' => by simp [inst]
                    rw [hfn]
                    convert hasFDerivAt_const t u using 1
                    simp [Fin.succAboveCases]
                  · have hfn : (fun u' : Fin m → ℝ => inst u' (j0.succAbove l)) =
                        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l :=
                      funext fun u' => by simp [inst]
                    rw [hfn]
                    convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l).hasFDerivAt using 1
                    simp
                have hd_gt : HasFDerivAt gt
                    (rem.comp ((fderiv ℝ (f ∘ hinv) (inst u)).comp ins0_lin)) u :=
                  (rem.hasFDerivAt.comp (inst u) hd_g).comp u hd_inst
                have hgt_eq : fderiv ℝ gt u = rem.comp ((fderiv ℝ (f ∘ hinv) (inst u)).comp ins0_lin) :=
                  hd_gt.fderiv
                -- Set v1 := z i0 • Pi.single j0 1; then (fderiv (f ∘ hinv)) v1 has i0-coord = z i0!
                let v1 : Fin (m + 1) → ℝ := z i0 • Pi.single j0 1
                let rem_target : Fin n0 → ℝ := rem (z - fderiv ℝ (f ∘ hinv) (inst u) v1)
                obtain ⟨du, hdu⟩ := hsurj_gt rem_target
                refine ⟨v1 + ins0_lin du, ?_⟩
                ext i
                refine i0.succAboveCases ?_ (fun l => ?_) i
                · -- i = i0
                  have h1 := congr_arg (fun L : _ →L[ℝ] _ => L (v1 + ins0_lin du)) hproj_eq
                  have hj0_zero : ins0_lin du j0 = 0 := by
                    simp [ins0_lin, Fin.succAboveCases]
                  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
                    Pi.add_apply, v1, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
                    hj0_zero, add_zero] at h1
                  exact h1
                · -- i = i0.succAbove l
                  rw [hgt_eq] at hdu
                  have hl := congr_fun hdu l
                  simp only [ContinuousLinearMap.comp_apply, rem, ContinuousLinearMap.pi_apply,
                    ContinuousLinearMap.proj_apply, rem_target, map_sub, Pi.sub_apply] at hl
                  rw [map_add, Pi.add_apply]
                  linarith
              -- Since fderiv (f ∘ hinv) (inst u) = (fderiv f x) ∘ (fderiv hinv (inst u)), fderiv f x is surjective!
              have hd_hinv : HasFDerivAt hinv (fderiv ℝ hinv (inst u)) (inst u) :=
                ((hinv_cd.contDiffAt (hV_open.mem_nhds hu_Vt)).differentiableAt (by simp)).hasFDerivAt
              have hd_f : HasFDerivAt f (fderiv ℝ f x) x :=
                ((hf_at x (hW_U hxW)).differentiableAt (by simp)).hasFDerivAt
              have hd_comp : HasFDerivAt (f ∘ hinv) ((fderiv ℝ f x).comp (fderiv ℝ hinv (inst u)))
                  (inst u) := by
                have hd_f' : HasFDerivAt f (fderiv ℝ f x) (hinv (inst u)) := by rwa [hinv_u]
                exact hd_f'.comp (inst u) hd_hinv
              rw [hd_comp.fderiv] at hg_full_surj
              intro z
              obtain ⟨v, hv⟩ := hg_full_surj z
              exact ⟨fderiv ℝ hinv (inst u) v, hv⟩
            exact measure_mono_null hslice_sub (ih n0 Vt hVt_open gt hgt_cd)
          -- Step 4: Combine C ⊆ (C \ Cr 1) ∪ (⋃_{1 ≤ r < k} (Cr r \ Cr (r + 1))) ∪ Cr k!
          have hC_decomp : C ⊆ (C \ Cr 1) ∪ (⋃ r ∈ Finset.Ico 1 k, Cr r \ Cr (r + 1)) ∪ Cr k := by
            intro x hxC
            by_cases h1 : x ∈ Cr 1
            · by_cases hk : x ∈ Cr k
              · exact Or.inr hk
              · left; right
                -- Find the largest r ∈ [1, k) with x ∈ Cr r (so x ∉ Cr (r + 1))!
                have hex : ∃ r, 1 ≤ r ∧ r < k ∧ x ∈ Cr r ∧ x ∉ Cr (r + 1) := by
                  have hnat : ∀ s : ℕ, 1 ≤ s → x ∉ Cr s →
                      ∃ r, 1 ≤ r ∧ r < s ∧ x ∈ Cr r ∧ x ∉ Cr (r + 1) := by
                    intro s
                    induction s with
                    | zero => intro h0; omega
                    | succ s ihs =>
                        intro hs1 hnot
                        by_cases hs : x ∈ Cr s
                        · have hs_ge1 : 1 ≤ s := by
                            by_contra hlt; have hs0 : s = 0 := by omega
                            subst hs0; exact hnot h1
                          exact ⟨s, hs_ge1, Nat.lt_succ_self s, hs, hnot⟩
                        · have hs_ge1 : 1 ≤ s := by
                            by_contra hlt; have hs0 : s = 0 := by omega
                            subst hs0; exact hs ⟨hxC.1, fun j hj1 hj0 => by omega⟩
                          obtain ⟨r, hr1, hrs, hxr, hxr1⟩ := ihs hs_ge1 hs
                          exact ⟨r, hr1, Nat.lt_trans hrs (Nat.lt_succ_self s), hxr, hxr1⟩
                  exact hnat k (Nat.succ_pos m) hk
                obtain ⟨r, hr1, hrk, hxr, hxr1⟩ := hex
                exact Set.mem_iUnion₂.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr1, hrk⟩, hxr, hxr1⟩
            · exact Or.inl (Or.inl ⟨hxC, h1⟩)
          have hf_decomp : critValOn f U ⊆
              f '' (C \ Cr 1) ∪ (⋃ r ∈ Finset.Ico 1 k, f '' (Cr r \ Cr (r + 1))) ∪ f '' Cr k := by
            rintro _ ⟨x, hxC, rfl⟩
            rcases hC_decomp hxC with (h1 | h2) | h3
            · exact Or.inl (Or.inl ⟨x, h1, rfl⟩)
            · obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp h2
              exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨r, hr, x, hxr, rfl⟩))
            · exact Or.inr ⟨x, h3, rfl⟩
          refine measure_mono_null hf_decomp (measure_union_null (measure_union_null hC1_diff_null ?_) hCk_null)
          have hEqU : (⋃ r ∈ Finset.Ico 1 k, f '' (Cr r \ Cr (r + 1))) =
              ⋃ r : {r // r ∈ Finset.Ico 1 k}, f '' (Cr r.1 \ Cr (r.1 + 1)) := by
            ext y; simp
          rw [hEqU]
          exact measure_iUnion_null fun r => hCr_diff_null r.1 (Finset.mem_Ico.mp r.2).1

/-- **Sard's Theorem** on all of `ℝ^m`: for any `C^∞` map `f : (Fin m → ℝ) → (Fin n → ℝ)`,
    the set of critical values has Lebesgue measure zero. -/
theorem sard_measure_zero {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    volume {y : Fin n → ℝ | ∃ x : Fin m → ℝ, IsCriticalPoint f x ∧ f x = y} = 0 := by
  have h := sard_measure_zero_on m n Set.univ isOpen_univ f hf.contDiffOn
  convert h using 1
  congr 1; ext y; simp [critValOn]

/-- Corollary: for any `C^∞` map `f : (Fin m → ℝ) → (Fin n → ℝ)`, regular values are dense in `ℝ^n`. -/
theorem exists_regularValue_near {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (y0 : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball y0 r, ∀ x : Fin m → ℝ, f x = y → Function.Surjective (fderiv ℝ f x) := by
  by_contra hall
  push_neg at hall
  have hsub : Metric.ball y0 r ⊆ {y : Fin n → ℝ | ∃ x : Fin m → ℝ, IsCriticalPoint f x ∧ f x = y} := by
    intro y hy
    obtain ⟨x, hfx, hcrit⟩ := hall y hy
    exact ⟨x, hcrit, hfx⟩
  have h0 : volume (Metric.ball y0 r) = 0 := measure_mono_null hsub (sard_measure_zero f hf)
  have hpos : 0 < volume (Metric.ball y0 r) := Metric.measure_ball_pos volume y0 hr
  exact ne_of_gt hpos h0

end FODecide.RealExp

