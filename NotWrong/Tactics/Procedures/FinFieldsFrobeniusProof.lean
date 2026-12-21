/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsFrobenius
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.FieldTheory.Fixed

/-!
# Frobenius Realization Theorem over `ℚ` (Part 2)

Combines the real log-zeta Euler product bound from `FinFieldsFrobenius.lean` with
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` and Hilbert's ramification theory to prove
the Frobenius Realization Theorem (`exists_prime_frobenius_pow_eq`):

For any finite Galois number field `L / ℚ`, any `σ : L ≃ₐ[ℚ] L`, and any `N : ℕ`, there exist a
rational prime `p > N`, an exponent `k ≥ 1`, and a maximal ideal `P` of `𝓞 L` lying over `(p : ℤ)`
such that `σ` induces the `p ^ k`-th power Frobenius map on `𝓞 L / P`.
-/

@[expose] public section

namespace FODecide.FinFields

open Filter Ideal NumberField IsDedekindDomain
open scoped Topology BigOperators

noncomputable section

/-! ## Section 1b: Degree-1 prime sum equals `log (1 / (s - 1)) + O(1)` -/

/-- Number of prime ideals of `𝓞 K` with absolute norm equal to `p`.
For a rational prime `p`, these are precisely the degree-1 primes of `𝓞 K` lying over `p`. -/
def degOneCount (K : Type*) [Field K] [NumberField K] (p : ℕ) : ℕ :=
  Nat.card {𝔭 : HeightOneSpectrum (𝓞 K) // absNorm 𝔭.asIdeal = p}

/-- The prime ideal sum `∑' 𝔭, (absNorm 𝔭)^(-s)` differs from `Real.log (1 / (s - 1))` by a
bounded amount on `(1, 1 + δ)` for some `δ > 0`. -/
theorem primeSum_sub_log_bounded (K : Type*) [Field K] [NumberField K] :
    ∃ δ > 0, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s < 1 + δ →
      |(∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
        Real.log (1 / (s - 1))| ≤ C := by
  have htend_c := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have htend_r : Tendsto (fun s : ℝ => (s - 1) * realDedekindZeta K s) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
    have hre : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * dedekindZeta K (s : ℂ)).re) (𝓝[>] 1)
        (𝓝 (dedekindZeta_residue K)) := by
      have h1 := (Complex.continuous_re.tendsto (dedekindZeta_residue K : ℂ)).comp htend_c
      rw [Complex.ofReal_re] at h1
      exact h1
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : (1 : ℝ) < s := hs
    rw [show ((s : ℂ) - 1) = (((s - 1 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.re_ofReal_mul, realDedekindZeta_eq_re K hs1]
  have hres_pos : 0 < dedekindZeta_residue K := dedekindZeta_residue_pos K
  have hlog_tend : Tendsto (fun s : ℝ => Real.log ((s - 1) * realDedekindZeta K s)) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K))) :=
    (Real.continuousAt_log hres_pos.ne').tendsto.comp htend_r
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1,
      |Real.log ((s - 1) * realDedekindZeta K s) - Real.log (dedekindZeta_residue K)| < 1 := by
    exact Metric.tendsto_nhds.mp hlog_tend 1 one_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, |Real.log (dedekindZeta_residue K)| + 1 +
    2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ), ?_⟩
  intro s hs1 hs2
  have hmem : dist s 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have h1 := hball hmem hs1
  have hζ_pos : 0 < realDedekindZeta K s := by
    rw [realDedekindZeta_eq_tsum_ideals K hs1]
    have hle := Summable.le_tsum (summable_ideal_absNorm_rpow K hs1) ⟨⊤, top_ne_bot⟩
      (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have : (1 : ℝ) ≤ ∑' I : {I : Ideal (𝓞 K) // I ≠ 0}, (absNorm I.1 : ℝ) ^ (-s) := by simpa using hle
    linarith
  have hlog_eq : Real.log ((s - 1) * realDedekindZeta K s) =
      Real.log (realDedekindZeta K s) - Real.log (1 / (s - 1)) := by
    rw [Real.log_mul (by linarith) hζ_pos.ne', one_div, Real.log_inv]
    ring
  rw [hlog_eq] at h1
  have h2 := abs_log_realDedekindZeta_sub_primeSum_le K hs1
  have h3 : |Real.log (realDedekindZeta K s) - Real.log (1 / (s - 1))| ≤
      |Real.log (dedekindZeta_residue K)| + 1 := by
    have := abs_sub_abs_le_abs_sub (Real.log (realDedekindZeta K s) - Real.log (1 / (s - 1)))
      (Real.log (dedekindZeta_residue K))
    linarith
  have h4 : |(∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
      Real.log (1 / (s - 1))| ≤
      |Real.log (realDedekindZeta K s) -
        ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)| +
      |Real.log (realDedekindZeta K s) - Real.log (1 / (s - 1))| := by
    have htri := abs_sub_le
      (∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s))
      (Real.log (realDedekindZeta K s))
      (Real.log (1 / (s - 1)))
    rwa [abs_sub_comm (∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s))
      (Real.log (realDedekindZeta K s))] at htri
  linarith

/-- For every nonzero prime ideal `𝔭` of `𝓞 K`, `absNorm 𝔭.asIdeal` is a prime power `p ^ f`
with `p` prime and `1 ≤ f`. -/
theorem absNorm_prime_eq_pow (K : Type*) [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ absNorm 𝔭.asIdeal = p ^ f := by
  have h2 := two_le_absNorm_prime K 𝔭
  have hmin := Nat.minFac_prime (by omega : absNorm 𝔭.asIdeal ≠ 1)
  let p := (absNorm 𝔭.asIdeal).minFac
  have hpdvd : p ∣ absNorm 𝔭.asIdeal := Nat.minFac_dvd _
  -- Since `𝔭` is a maximal ideal of `𝓞 K`, `𝓞 K ⧸ 𝔭` is a finite field of characteristic `p`,
  -- so its cardinality `absNorm 𝔭` is a power of `p`!
  haveI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let F := 𝓞 K ⧸ 𝔭.asIdeal
  letI : Field F := Ideal.Quotient.field 𝔭.asIdeal
  have hcard_ne0 : Nat.card F ≠ 0 := by
    change Submodule.cardQuot 𝔭.asIdeal ≠ 0
    rw [← Ideal.absNorm_apply]; omega
  haveI : Finite F := Nat.finite_of_card_ne_zero hcard_ne0
  letI : Fintype F := Fintype.ofFinite F
  rcases FiniteField.card F (ringChar F) with ⟨f, hqprime, hcard⟩
  have hnorm_card : absNorm 𝔭.asIdeal = Fintype.card F := by
    rw [Ideal.absNorm_apply, ← Nat.card_eq_fintype_card]; rfl
  exact ⟨ringChar F, f, hqprime, f.pos, hnorm_card.trans hcard⟩

/-- The sum of `(absNorm 𝔭) ^ (-1)` over all prime ideals `𝔭` whose `absNorm` is NOT prime
(i.e. `inertiaDeg ≥ 2`) is finite! -/
theorem summable_nonprime_absNorm_inv (K : Type*) [Field K] [NumberField K] :
    Summable fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime} =>
      (absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ) := by
  classical
  -- Each such `𝔭` has `absNorm 𝔭 = p ^ f` with `f ≥ 2`, so `absNorm 𝔭 ≥ p ^ 2`, and at most
  -- `finrank ℚ K` primes lie over any given rational prime `p`!
  -- Actually even simpler: for each `p`, `p ∣ absNorm 𝔭` implies `(p : 𝓞 K) ∈ 𝔭`!
  -- And `∑_{n ≥ 2} n^{-2}` is summable, and for each prime `p`, the number of `𝔭` with `p ∣ absNorm 𝔭`
  -- is at most `finrank ℚ K` (in fact `≤ absNorm (span {(p : 𝓞 K)}) = p ^ d`, wait:
  -- `∑_{𝔭 ∣ (p)} e_𝔭 * f_𝔭 = d`, so at most `d` primes lie over `p`!).
  -- Let `basePrime 𝔭 = (absNorm 𝔭.asIdeal).minFac`.
  let basePrime : {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime} → ℕ :=
    fun 𝔭 => (absNorm 𝔭.1.asIdeal).minFac
  have hbase_sq : ∀ 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime},
      (basePrime 𝔭) ^ 2 ≤ absNorm 𝔭.1.asIdeal := by
    intro 𝔭
    rcases absNorm_prime_eq_pow K 𝔭.1 with ⟨p, f, hp, hf1, hpow⟩
    have hf2 : 2 ≤ f := by
      by_contra hlt
      have : f = 1 := by omega
      rw [this, pow_one] at hpow
      exact 𝔭.2 (hpow ▸ hp)
    have hmin : basePrime 𝔭 = p := by
      dsimp only [basePrime]
      rw [hpow]
      have h1 : (p ^ f).minFac.Prime := Nat.minFac_prime (by
        have := hp.two_le; have : 2 ≤ p ^ f := le_trans this (Nat.le_self_pow (by omega) p); omega)
      have h2 : (p ^ f).minFac ∣ p ^ f := Nat.minFac_dvd _
      have h3 : (p ^ f).minFac ∣ p := h1.dvd_of_dvd_pow h2
      exact (hp.eq_one_or_self_of_dvd _ h3).resolve_left h1.ne_one
    rw [hmin, hpow]
    exact Nat.pow_le_pow_right hp.pos hf2
  -- For each `p`, how many `𝔭` have `basePrime 𝔭 = p`?
  -- Every such `𝔭` satisfies `(p : 𝓞 K) ∈ 𝔭`, hence `𝔭 ∣ Ideal.span {(p : 𝓞 K)}`!
  -- So the number of such `𝔭` is at most `(normalizedFactors (span {(p : 𝓞 K)})).card`!
  -- Even simpler: `∏_{𝔭 ∈ F_p} 𝔭 ∣ span {(p : 𝓞 K)}`, so `p ^ |F_p| ≤ ∏ absNorm 𝔭 ≤ absNorm (span {(p : 𝓞 K)}) = p ^ d`,
  -- hence `|F_p| ≤ d = Module.finrank ℚ K`!!
  let d := Module.finrank ℚ K
  have hcard_fiber : ∀ (F : Finset {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime})
      (p : ℕ), (F.filter (fun 𝔭 => basePrime 𝔭 = p)).card ≤ d := by
    intro F p
    set Fp := F.filter (fun 𝔭 => basePrime 𝔭 = p)
    by_cases hempty : Fp = ∅
    · rw [hempty, Finset.card_empty]; exact Nat.zero_le d
    · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨𝔭₀, h𝔭₀⟩
      have hbp₀ : basePrime 𝔭₀ = p := (Finset.mem_filter.mp h𝔭₀).2
      have hp_prime : p.Prime := by
        rw [← hbp₀]
        have h2 := two_le_absNorm_prime K 𝔭₀.1
        exact Nat.minFac_prime (by omega)
      -- Every `𝔭 ∈ Fp` divides `Ideal.span {(p : 𝓞 K)}`!
      have hdvd_p : ∀ 𝔭 ∈ Fp, 𝔭.1.asIdeal ∣ Ideal.span {(p : 𝓞 K)} := by
        intro 𝔭 h𝔭
        have hbp : basePrime 𝔭 = p := (Finset.mem_filter.mp h𝔭).2
        have hpdvd_norm : p ∣ absNorm 𝔭.1.asIdeal := hbp ▸ Nat.minFac_dvd _
        rw [Ideal.dvd_span_singleton]
        -- `absNorm 𝔭 = |𝓞 K / 𝔭|`, and `p ∣ |𝓞 K / 𝔭|`, and `𝓞 K / 𝔭` is a field, so `char(𝓞 K / 𝔭) = p`, hence `(p : 𝓞 K) ∈ 𝔭`!
        haveI : 𝔭.1.asIdeal.IsMaximal := 𝔭.1.isMaximal
        let E := 𝓞 K ⧸ 𝔭.1.asIdeal
        letI : Field E := Ideal.Quotient.field 𝔭.1.asIdeal
        have hcard_ne0 : Nat.card E ≠ 0 := by
          change Submodule.cardQuot 𝔭.1.asIdeal ≠ 0
          rw [← Ideal.absNorm_apply]; have := two_le_absNorm_prime K 𝔭.1; omega
        haveI : Finite E := Nat.finite_of_card_ne_zero hcard_ne0
        letI : Fintype E := Fintype.ofFinite E
        rcases FiniteField.card E (ringChar E) with ⟨f, hqprime, hcard⟩
        have hnorm_card : absNorm 𝔭.1.asIdeal = Fintype.card E := by
          rw [Ideal.absNorm_apply, ← Nat.card_eq_fintype_card]; rfl
        rw [hnorm_card, hcard] at hpdvd_norm
        have hp_eq : p = ringChar E :=
          (hqprime.eq_one_or_self_of_dvd p (hp_prime.dvd_of_dvd_pow hpdvd_norm)).resolve_left hp_prime.ne_one
        have h0 : ((p : 𝓞 K) : E) = 0 := by
          change Ideal.Quotient.mk 𝔭.1.asIdeal (p : 𝓞 K) = 0
          rw [map_natCast, hp_eq, CharP.cast_eq_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      -- The distinct primes `𝔭 ∈ Fp` are pairwise coprime, so `∏ 𝔭 ∈ Fp, 𝔭.1.asIdeal ∣ span {(p : 𝓞 K)}`!
      have hprod_dvd : (∏ 𝔭 ∈ Fp, 𝔭.1.asIdeal) ∣ Ideal.span {(p : 𝓞 K)} := by
        have hcop : Set.Pairwise (Fp : Set {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime})
            (fun a b => IsCoprime a.1.asIdeal b.1.asIdeal) := by
          intro a _ b _ hab
          have hne : a.1.asIdeal ≠ b.1.asIdeal := fun h => hab (Subtype.ext (HeightOneSpectrum.ext h))
          exact Ideal.isCoprime_iff_sup_eq.mpr
            (Ideal.IsMaximal.coprime_of_ne (HeightOneSpectrum.isMaximal a.1) (HeightOneSpectrum.isMaximal b.1) hne)
        exact Finset.prod_dvd_of_coprime hcop hdvd_p
      have hnorm_dvd : absNorm (∏ 𝔭 ∈ Fp, 𝔭.1.asIdeal) ∣ absNorm (Ideal.span {(p : 𝓞 K)}) :=
        map_dvd absNorm hprod_dvd
      have hnorm_span : absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ d := by
        rw [Ideal.absNorm_span_singleton, show (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by simp,
            Algebra.norm_algebraMap, RingOfIntegers.rank]
        simp [d]
      have hprod_ge : p ^ Fp.card ≤ absNorm (∏ 𝔭 ∈ Fp, 𝔭.1.asIdeal) := by
        rw [map_prod, ← Finset.prod_const]
        refine Finset.prod_le_prod' fun 𝔭 h𝔭 => ?_
        have hbp : basePrime 𝔭 = p := (Finset.mem_filter.mp h𝔭).2
        have hsq := hbase_sq 𝔭
        rw [hbp] at hsq
        exact le_trans (Nat.le_self_pow (by omega : 2 ≠ 0) p) hsq
      have hle : p ^ Fp.card ≤ p ^ d :=
        le_trans hprod_ge (Nat.le_of_dvd (pow_pos hp_prime.pos d) (hnorm_span ▸ hnorm_dvd))
      exact (Nat.pow_le_pow_iff_right hp_prime.one_lt).mp hle
  -- Now bound every finite sum over `F` by `d * ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ)`!
  have hp2 : Summable fun n : ℕ => (n : ℝ) ^ (-2 : ℝ) := by
    simpa using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  refine summable_of_sum_le (c := (d : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ))
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun F => ?_
  let ps := F.image basePrime
  rw [← Finset.sum_fiberwise_of_maps_to (g := basePrime)
        (fun 𝔭 h𝔭 => Finset.mem_image_of_mem basePrime h𝔭)]
  calc ∑ p ∈ ps, ∑ 𝔭 ∈ F.filter (fun 𝔭 => basePrime 𝔭 = p), (absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ)
      ≤ ∑ p ∈ ps, (d : ℝ) * (p : ℝ) ^ (-2 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hterm : ∀ 𝔭 ∈ F.filter (fun 𝔭 => basePrime 𝔭 = p),
            (absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-2 : ℝ) := by
          intro 𝔭 h𝔭
          have hbp : basePrime 𝔭 = p := (Finset.mem_filter.mp h𝔭).2
          have hsq := hbase_sq 𝔭
          rw [hbp] at hsq
          have hp_pos : (0 : ℝ) < (p : ℝ) := by
            have hmin_pos : 0 < (absNorm 𝔭.1.asIdeal).minFac := Nat.minFac_pos _
            have hp_nat : 0 < p := by rw [← hbp]; exact hmin_pos
            exact_mod_cast hp_nat
          rw [Real.rpow_neg_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg hp_pos.le, Real.rpow_natCast]
          refine inv_anti₀ (pow_pos hp_pos 2) ?_
          exact_mod_cast hsq
        calc ∑ 𝔭 ∈ F.filter (fun 𝔭 => basePrime 𝔭 = p), (absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ)
            ≤ ∑ _ ∈ F.filter (fun 𝔭 => basePrime 𝔭 = p), (p : ℝ) ^ (-2 : ℝ) :=
              Finset.sum_le_sum hterm
          _ = ((F.filter (fun 𝔭 => basePrime 𝔭 = p)).card : ℝ) * (p : ℝ) ^ (-2 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (p : ℝ) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fiber F p)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (d : ℝ) * ∑ p ∈ ps, (p : ℝ) ^ (-2 : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (d : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Summable.sum_le_tsum ps (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hp2)
          (Nat.cast_nonneg d)

/-- Summability of `(degOneCount K p : ℝ) * (p : ℝ) ^ (-s)` over primes `p` for `s > 1`. -/
theorem summable_degOneCount_rpow (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun p : {p : ℕ // p.Prime} => (degOneCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s) := by
  have hsum_nat := summable_realDedekindZeta_nat K hs
  have hinj : Function.Injective (Subtype.val : {p : ℕ // p.Prime} → ℕ) := Subtype.val_injective
  have hcomp := hsum_nat.comp_injective hinj
  refine Summable.of_nonneg_of_le
    (fun p => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun p => ?_) hcomp
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfin : Finite {I : Ideal (𝓞 K) // absNorm I = p.1} :=
    Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) p.1
  exact_mod_cast Nat.card_le_card_of_injective
    (fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // absNorm 𝔭.asIdeal = p.1} =>
      (⟨𝔭.1.asIdeal, 𝔭.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p.1}))
    (fun a b h => Subtype.ext (HeightOneSpectrum.ext (congr_arg Subtype.val h)))

/-- The sum over degree-1 primes (excluding any finite set `S_bad` of rational primes) differs
from `Real.log (1 / (s - 1))` by a bounded amount on `(1, 1 + δ)` for some `δ > 0`! -/
theorem degOnePrimeSum_sub_log_bounded (K : Type*) [Field K] [NumberField K] (S_bad : Finset ℕ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s < 1 + δ →
      |(∑' p : {p : ℕ // p.Prime ∧ p ∉ S_bad}, (degOneCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)) -
        Real.log (1 / (s - 1))| ≤ C := by
  classical
  rcases primeSum_sub_log_bounded K with ⟨δ, hδ, C₀, hC₀⟩
  let C₁ : ℝ := ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime},
    (absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ)
  let C₂ : ℝ := ∑ p ∈ S_bad, (degOneCount K p : ℝ)
  refine ⟨δ, hδ, C₀ + C₁ + C₂, fun s hs1 hs2 => ?_⟩
  have hsumP := summable_prime_absNorm_rpow K hs1
  -- Split `HeightOneSpectrum (𝓞 K)` into `absNorm.Prime` vs `¬ absNorm.Prime`:
  have hsplit := Summable.tsum_subtype_add_tsum_subtype_compl (s := {𝔭 : HeightOneSpectrum (𝓞 K) | (absNorm 𝔭.asIdeal).Prime}) hsumP
  -- The `¬ absNorm.Prime` part is `≤ C₁`:
  have hnonprime_le : (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime},
      (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) ≤ C₁ := by
    refine Summable.tsum_le_tsum (fun 𝔭 => ?_)
      (hsumP.subtype _) (summable_nonprime_absNorm_inv K)
    have h2 : (1 : ℝ) ≤ (absNorm 𝔭.1.asIdeal : ℝ) := by
      have := two_le_absNorm_prime K 𝔭.1; exact_mod_cast (by omega : 1 ≤ absNorm 𝔭.1.asIdeal)
    exact Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
  -- The `absNorm.Prime` part equals `∑' p : {p // p.Prime}, degOneCount K p * p ^ (-s)`!
  have hprime_eq : (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // (absNorm 𝔭.asIdeal).Prime},
      (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) =
      ∑' p : {p : ℕ // p.Prime}, (degOneCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s) := by
    let e : {𝔭 : HeightOneSpectrum (𝓞 K) // (absNorm 𝔭.asIdeal).Prime} ≃
        (p : {p : ℕ // p.Prime}) × {𝔭 : HeightOneSpectrum (𝓞 K) // absNorm 𝔭.asIdeal = p.1} :=
      { toFun := fun 𝔭 => ⟨⟨absNorm 𝔭.1.asIdeal, 𝔭.2⟩, ⟨𝔭.1, rfl⟩⟩
        invFun := fun x => ⟨x.2.1, x.2.2.symm ▸ x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨p, hp⟩, ⟨𝔭, h⟩⟩ => by
          dsimp only at h ⊢
          subst h; rfl }
    have he_tsum : (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // (absNorm 𝔭.asIdeal).Prime},
        (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) =
        ∑' x : (p : {p : ℕ // p.Prime}) × {𝔭 : HeightOneSpectrum (𝓞 K) // absNorm 𝔭.asIdeal = p.1},
          (x.1.1 : ℝ) ^ (-s) :=
      Equiv.tsum_eq e (fun x => (x.1.1 : ℝ) ^ (-s))
    rw [he_tsum]
    have hsum_sig : Summable (fun x : (p : {p : ℕ // p.Prime}) ×
        {𝔭 : HeightOneSpectrum (𝓞 K) // absNorm 𝔭.asIdeal = p.1} => (x.1.1 : ℝ) ^ (-s)) :=
      ((hsumP.subtype _).comp_injective e.symm.injective).congr fun x => by
        rcases x with ⟨⟨p, hp⟩, ⟨𝔭, h⟩⟩; simp [e, h]
    rw [Summable.tsum_sigma' (fun p => by
      have hfin : Finite {I : Ideal (𝓞 K) // absNorm I = p.1} :=
        Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) p.1
      have : Finite {𝔭 : HeightOneSpectrum (𝓞 K) // absNorm 𝔭.asIdeal = p.1} :=
        Finite.of_injective (fun x => (⟨x.1.asIdeal, x.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p.1}))
          (fun a b h => Subtype.ext (HeightOneSpectrum.ext (congr_arg Subtype.val h)))
      exact Summable.of_finite) hsum_sig]
    congr 1; funext p
    have hfin : Finite {I : Ideal (𝓞 K) // absNorm I = p.1} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) p.1
    have hfin' : Finite {𝔭 : HeightOneSpectrum (𝓞 K) // absNorm 𝔭.asIdeal = p.1} :=
      Finite.of_injective (fun x => (⟨x.1.asIdeal, x.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p.1}))
        (fun a b h => Subtype.ext (HeightOneSpectrum.ext (congr_arg Subtype.val h)))
    letI : Fintype {𝔭 : HeightOneSpectrum (𝓞 K) // absNorm 𝔭.asIdeal = p.1} := Fintype.ofFinite _
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  -- Now split `{p // p.Prime}` into `p ∉ S_bad` vs `p ∈ S_bad`:
  have hsumD := summable_degOneCount_rpow K hs1
  have hsplit2 := Summable.tsum_subtype_add_tsum_subtype_compl (s := {p : {p : ℕ // p.Prime} | p.1 ∉ S_bad}) hsumD
  have hgood_eq : (∑' p : {p : {p : ℕ // p.Prime} // p.1 ∉ S_bad}, (degOneCount K p.1.1 : ℝ) * (p.1.1 : ℝ) ^ (-s)) =
      ∑' p : {p : ℕ // p.Prime ∧ p ∉ S_bad}, (degOneCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s) := by
    let e2 : {p : {p : ℕ // p.Prime} // p.1 ∉ S_bad} ≃ {p : ℕ // p.Prime ∧ p ∉ S_bad} :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Equiv.tsum_eq e2 (fun p : {p : ℕ // p.Prime ∧ p ∉ S_bad} => (degOneCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s))
  have hbad_le : (∑' p : {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad}, (degOneCount K p.1.1 : ℝ) * (p.1.1 : ℝ) ^ (-s)) ≤ C₂ := by
    have hfin_bad : Finite {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad} := by
      refine Finite.of_injective (fun x : {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad} =>
        (⟨x.1.1, not_not.mp x.2⟩ : {p // p ∈ S_bad}))
        (fun a b h => Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val h)))
    letI : Fintype {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad} := Fintype.ofFinite _
    rw [tsum_fintype]
    let emb : {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad} → ℕ := fun x => x.1.1
    have hemb : Function.Injective emb := fun a b h => Subtype.ext (Subtype.ext h)
    calc ∑ x : {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad}, (degOneCount K x.1.1 : ℝ) * (x.1.1 : ℝ) ^ (-s)
        ≤ ∑ x : {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad}, (degOneCount K x.1.1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : (1 : ℝ) ≤ (x.1.1 : ℝ) := by exact_mod_cast x.1.2.one_lt.le
          have hrpow : (x.1.1 : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) hrpow
      _ = ∑ p ∈ Finset.univ.image emb, (degOneCount K p : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h => hemb h)]
      _ ≤ ∑ p ∈ S_bad, (degOneCount K p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Nat.cast_nonneg _)
          rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
          exact not_not.mp x.2
  have hnonneg1 : 0 ≤ ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime},
      (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnonneg2 : 0 ≤ ∑' p : {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad},
      (degOneCount K p.1.1 : ℝ) * (p.1.1 : ℝ) ^ (-s) :=
    tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbase := hC₀ s hs1 hs2
  have hsplit_eq : (∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) =
      (∑' p : {p : ℕ // p.Prime ∧ p ∉ S_bad}, (degOneCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)) +
      (∑' p : {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad}, (degOneCount K p.1.1 : ℝ) * (p.1.1 : ℝ) ^ (-s)) +
      (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime}, (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) := by
    have h1 : (∑' 𝔭 : HeightOneSpectrum (𝓞 K), (absNorm 𝔭.asIdeal : ℝ) ^ (-s)) =
        (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // (absNorm 𝔭.asIdeal).Prime}, (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) +
        (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // ¬ (absNorm 𝔭.asIdeal).Prime}, (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) :=
      hsplit.symm
    have h2 : (∑' p : {p : ℕ // p.Prime}, (degOneCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)) =
        (∑' p : {p : {p : ℕ // p.Prime} // p.1 ∉ S_bad}, (degOneCount K p.1.1 : ℝ) * (p.1.1 : ℝ) ^ (-s)) +
        (∑' p : {p : {p : ℕ // p.Prime} // ¬ p.1 ∉ S_bad}, (degOneCount K p.1.1 : ℝ) * (p.1.1 : ℝ) ^ (-s)) :=
      hsplit2.symm
    rw [h1, hprime_eq, h2, hgood_eq]
  rw [hsplit_eq] at hbase
  rw [abs_le] at hbase ⊢
  constructor <;> linarith

end

end FODecide.FinFields
