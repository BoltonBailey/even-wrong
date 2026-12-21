/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsGaloisProof
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Correctness of `factorPolyExtGen`, `adjoinRootPrimGen`, and `splittingFieldGen`

Completes the generic Galois-theory verification over any `CompFieldModel K F` with `[CharZero F]`
and any valid factorizer `factorK` for `F[X]`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

namespace CompFieldModel

variable {α : Type} {K : CompField α} {F : Type*} [Field F] (M : CompFieldModel K F)

/-! ## Section 1: Field-Homomorphism Divisibility & Trager Irreducibility -/

lemma dvd_of_map_dvd {E Ω : Type*} [Field E] [Field Ω] (φ : E →+* Ω) {p q : Polynomial E}
    (h : p.map φ ∣ q.map φ) : p ∣ q := by
  classical
  by_cases hp : p = 0
  · subst hp; simp only [Polynomial.map_zero, zero_dvd_iff, Polynomial.map_eq_zero] at h; rw [h]
  · by_cases hdeg0 : p.natDegree = 0
    · have hu : IsUnit p := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (isUnit_iff_ne_zero.mpr fun hc => hp
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C
      exact hu.dvd
    · have hdiv := EuclideanDomain.mod_add_div q p
      have hmap := congrArg (Polynomial.map φ) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul] at hmap
      by_cases hr : q % p = 0
      · exact ⟨q / p, by linear_combination hdiv.symm + hr⟩
      · exfalso
        obtain ⟨w, hw⟩ := h
        have hdvd_r : p.map φ ∣ (q % p).map φ :=
          ⟨w - (q / p).map φ, by linear_combination hmap + hw⟩
        have hle := Polynomial.natDegree_le_of_dvd hdvd_r (Polynomial.map_ne_zero hr)
        rw [Polynomial.natDegree_map_eq_of_injective φ.injective,
          Polynomial.natDegree_map_eq_of_injective φ.injective] at hle
        have hlt : (q % p).natDegree < p.natDegree := Polynomial.natDegree_mod_lt q hdeg0
        omega

lemma algPolyNorm_mul {Ω : Type*} [Field Ω] (ι : F →+* Ω) (m : Polynomial F)
    (f g : Polynomial (AdjoinRoot m)) :
    algPolyNorm ι m (f * g) = algPolyNorm ι m f * algPolyNorm ι m g := by
  classical
  by_cases hm : m = 0
  · subst hm; simp [algPolyNorm]
  · unfold algPolyNorm
    have hfn : (fun x : {r // r ∈ (m.map ι).roots} =>
        (f * g).map (liftRoot ι m x.1 ((Polynomial.mem_roots (Polynomial.map_ne_zero hm)).mp x.2))) =
        fun x : {r // r ∈ (m.map ι).roots} =>
          f.map (liftRoot ι m x.1 ((Polynomial.mem_roots (Polynomial.map_ne_zero hm)).mp x.2)) *
          g.map (liftRoot ι m x.1 ((Polynomial.mem_roots (Polynomial.map_ne_zero hm)).mp x.2)) := by
      funext ⟨r, hr⟩
      exact Polynomial.map_mul (liftRoot ι m r ((Polynomial.mem_roots (Polynomial.map_ne_zero hm)).mp hr))
    change (Multiset.map (fun x : {r // r ∈ (m.map ι).roots} =>
        (f * g).map (liftRoot ι m x.1 ((Polynomial.mem_roots (Polynomial.map_ne_zero hm)).mp x.2)))
        (m.map ι).roots.attach).prod = _
    rw [hfn, Multiset.prod_map_mul]

/-- Every polynomial `f ∈ (AdjoinRoot m)[Y]` divides its norm `N ∈ F[Y]` after lifting to `(AdjoinRoot m)[Y]`. -/
lemma dvd_algPolyNorm {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω)
    {m : Polynomial F} [hm_fact : Fact (Irreducible m)] (hm_mon : m.Monic)
    {f : Polynomial (AdjoinRoot m)} {N : Polynomial F}
    (hN : N.map ι = algPolyNorm ι m f) :
    f ∣ N.map (AdjoinRoot.of m) := by
  classical
  have hm_deg_pos : 0 < m.natDegree := by
    by_contra h0; have hdeg0 : m.natDegree = 0 := by omega
    exact hm_fact.out.not_isUnit (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact (isUnit_iff_ne_zero.mpr fun h => hm_fact.out.ne_zero
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h, map_zero])).map Polynomial.C)
  have hroots_pos : 0 < (m.map ι).roots.card := by
    rw [← (IsAlgClosed.splits (m.map ι)).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective ι.injective]
    exact hm_deg_pos
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hroots_pos
  have hhr : (m.map ι).IsRoot r := (Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr
  set φ : AdjoinRoot m →+* Ω := liftRoot ι m r hhr
  apply dvd_of_map_dvd φ
  have hcomp : φ.comp (AdjoinRoot.of m) = ι := by
    ext c; exact liftRoot_of ι m r hhr c
  rw [Polynomial.map_map, hcomp, hN]
  unfold algPolyNorm
  exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨⟨r, hr⟩, Multiset.mem_attach _ _, rfl⟩)

/-- **Trager's Norm Irreducibility Lemma**: if `g ∈ E[Y]` is irreducible and its norm `N ∈ F[Y]`
is monic squarefree, then `N` is irreducible in `F[Y]`. -/
lemma trager_norm_irreducible {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω)
    {m : Polynomial F} [hm_fact : Fact (Irreducible m)] (hm_mon : m.Monic)
    {g : Polynomial (AdjoinRoot m)} {N : Polynomial F}
    (hg_irred : Irreducible g)
    (hN_mon : N.Monic) (hN_eq : N.map ι = algPolyNorm ι m g)
    (hN_nodup : (N.map ι).roots.Nodup) :
    Irreducible N := by
  classical
  have hg_dvd_N : g ∣ N.map (AdjoinRoot.of m) := dvd_algPolyNorm ι hm_mon hN_eq
  have hN_deg_pos : 0 < N.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hg_dvd_N (Polynomial.map_ne_zero hN_mon.ne_zero)
    rw [Polynomial.natDegree_map_eq_of_injective (AdjoinRoot.of m).injective] at h1
    have hg_pos : 0 < g.natDegree := by
      by_contra h0; have hdeg0 : g.natDegree = 0 := by omega
      exact hg_irred.not_isUnit (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (isUnit_iff_ne_zero.mpr fun h => hg_irred.ne_zero
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h, map_zero])).map Polynomial.C)
    omega
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab => ?_⟩
  have ha_ne : a ≠ 0 := fun h0 => hN_mon.ne_zero (by rw [hab, h0, zero_mul])
  have hb_ne : b ≠ 0 := fun h0 => hN_mon.ne_zero (by rw [hab, h0, mul_zero])
  by_cases ha0 : a.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
    exact (isUnit_iff_ne_zero.mpr fun hc => ha_ne
      (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc, map_zero])).map Polynomial.C
  · by_cases hb0 : b.natDegree = 0
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
      exact (isUnit_iff_ne_zero.mpr fun hc => hb_ne
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc, map_zero])).map Polynomial.C
    · exfalso
      -- Since `g` is prime and `g ∣ a.map of * b.map of`, WLOG `g ∣ a.map of` or `g ∣ b.map of`:
      have hcontra : ∀ (u v : Polynomial F), N = u * v → u ≠ 0 → v ≠ 0 →
          v.natDegree ≠ 0 → g ∣ u.map (AdjoinRoot.of m) → False := by
        intro u v huv hu_ne hv_ne hv_deg hg_dvd_u
        obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (v.map ι) (by
          rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hv_ne),
            Polynomial.natDegree_map_eq_of_injective ι.injective]
          exact_mod_cast hv_deg)
        have hβ_N : (N.map ι).eval β = 0 := by
          rw [huv, Polynomial.map_mul, Polynomial.eval_mul, hβ, mul_zero]
        rw [hN_eq] at hβ_N
        unfold algPolyNorm at hβ_N
        rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hβ_N
        obtain ⟨x, hx, hval0⟩ := Multiset.mem_map.mp hβ_N
        obtain ⟨⟨r, hr⟩, _, rfl⟩ := Multiset.mem_map.mp hx
        have hhr : (m.map ι).IsRoot r :=
          (Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr
        have hβ_u : (u.map ι).eval β = 0 := by
          have hmap := Polynomial.map_dvd (liftRoot ι m r hhr) hg_dvd_u
          have hcomp : (liftRoot ι m r hhr).comp (AdjoinRoot.of m) = ι := by
            ext c; exact liftRoot_of ι m r hhr c
          rw [Polynomial.map_map, hcomp] at hmap
          obtain ⟨w, hw⟩ := hmap
          rw [hw, Polynomial.eval_mul]
          dsimp only at hval0
          rw [hval0, zero_mul]
        -- Now `β` is a root of both `u.map ι` and `v.map ι`, contradicting `hN_nodup`!
        have hN_roots : (N.map ι).roots = (u.map ι).roots + (v.map ι).roots := by
          rw [huv, Polynomial.map_mul, Polynomial.roots_mul
            (mul_ne_zero (Polynomial.map_ne_zero hu_ne) (Polynomial.map_ne_zero hv_ne))]
        rw [hN_roots, Multiset.nodup_add] at hN_nodup
        exact Multiset.disjoint_left.mp hN_nodup.2.2
          ((Polynomial.mem_roots (Polynomial.map_ne_zero hu_ne)).mpr hβ_u)
          ((Polynomial.mem_roots (Polynomial.map_ne_zero hv_ne)).mpr hβ)
      rw [hab, Polynomial.map_mul] at hg_dvd_N
      rcases hg_irred.prime.dvd_or_dvd hg_dvd_N with hga | hgb
      · exact hcontra a b hab ha_ne hb_ne hb0 hga
      · exact hcontra b a (by rw [hab, mul_comm]) hb_ne ha_ne ha0 hgb

/-- **Trager's Factor Irreducibility Lemma**: if `N ∈ F[Y]` is monic squarefree with
`N.map ι = algPolyNorm ι m fs`, `n ∈ F[Y]` is irreducible dividing `N`, and `g ∈ E[Y]` is a
monic nonconstant divisor of both `fs` and `n.map (AdjoinRoot.of m)`, then `g` is irreducible! -/
lemma trager_factor_irreducible {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω)
    {m : Polynomial F} [hm_fact : Fact (Irreducible m)] (hm_mon : m.Monic)
    {fs g : Polynomial (AdjoinRoot m)} {N n : Polynomial F}
    (hN_mon : N.Monic) (hN_eq : N.map ι = algPolyNorm ι m fs)
    (hN_nodup : (N.map ι).roots.Nodup)
    (hn_irred : Irreducible n)
    (hg_mon : g.Monic) (hg_pos : 1 ≤ g.natDegree)
    (hg_dvd_fs : g ∣ fs) (hg_dvd_n : g ∣ n.map (AdjoinRoot.of m)) :
    Irreducible g := by
  classical
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun h₁ h₂ hh => ?_⟩
  have hh1_ne : h₁ ≠ 0 := fun h0 => hg_mon.ne_zero (by rw [hh, h0, zero_mul])
  have hh2_ne : h₂ ≠ 0 := fun h0 => hg_mon.ne_zero (by rw [hh, h0, mul_zero])
  by_cases hd1 : h₁.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hd1]
    exact (isUnit_iff_ne_zero.mpr fun hc => hh1_ne
      (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd1, hc, map_zero])).map Polynomial.C
  · by_cases hd2 : h₂.natDegree = 0
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hd2]
      exact (isUnit_iff_ne_zero.mpr fun hc => hh2_ne
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd2, hc, map_zero])).map Polynomial.C
    · exfalso
      have hm_deg_pos : 0 < m.natDegree := by
        by_contra h0; have hdeg0 : m.natDegree = 0 := by omega
        exact hm_fact.out.not_isUnit (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
          exact (isUnit_iff_ne_zero.mpr fun h => hm_fact.out.ne_zero
            (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h, map_zero])).map Polynomial.C)
      have hroots_pos : 0 < (m.map ι).roots.card := by
        rw [← (IsAlgClosed.splits (m.map ι)).natDegree_eq_card_roots,
          Polynomial.natDegree_map_eq_of_injective ι.injective]
        exact hm_deg_pos
      obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hroots_pos
      have hhr₀ : (m.map ι).IsRoot r₀ :=
        (Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr₀
      set σ₀ : AdjoinRoot m →+* Ω := liftRoot ι m r₀ hhr₀
      obtain ⟨β₁, hβ₁⟩ := IsAlgClosed.exists_root (h₁.map σ₀) (by
        rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hh1_ne),
          Polynomial.natDegree_map_eq_of_injective σ₀.injective]
        exact_mod_cast hd1)
      obtain ⟨β₂, hβ₂⟩ := IsAlgClosed.exists_root (h₂.map σ₀) (by
        rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hh2_ne),
          Polynomial.natDegree_map_eq_of_injective σ₀.injective]
        exact_mod_cast hd2)
      have hcomp₀ : σ₀.comp (AdjoinRoot.of m) = ι := by ext c; exact liftRoot_of ι m r₀ hhr₀ c
      have hβ₁_n : (n.map ι).IsRoot β₁ := by
        have hdvd : h₁ ∣ n.map (AdjoinRoot.of m) := dvd_trans ⟨h₂, hh⟩ hg_dvd_n
        have hmap := Polynomial.map_dvd σ₀ hdvd
        rw [Polynomial.map_map, hcomp₀] at hmap
        obtain ⟨w, hw⟩ := hmap
        rw [Polynomial.IsRoot, hw, Polynomial.eval_mul, hβ₁, zero_mul]
      have hβ₂_n : (n.map ι).IsRoot β₂ := by
        have hdvd : h₂ ∣ n.map (AdjoinRoot.of m) := dvd_trans ⟨h₁, by rw [hh, mul_comm]⟩ hg_dvd_n
        have hmap := Polynomial.map_dvd σ₀ hdvd
        rw [Polynomial.map_map, hcomp₀] at hmap
        obtain ⟨w, hw⟩ := hmap
        rw [Polynomial.IsRoot, hw, Polynomial.eval_mul, hβ₂, zero_mul]
      -- Use `AdjoinRoot n` with `φ₁` (`root n ↦ β₁`) and `φ₂` (`root n ↦ β₂`), and `q = minpoly (AdjoinRoot n) r₀`:
      haveI : Fact (Irreducible n) := ⟨hn_irred⟩
      let φ₁ : AdjoinRoot n →+* Ω := liftRoot ι n β₁ hβ₁_n
      let φ₂ : AdjoinRoot n →+* Ω := liftRoot ι n β₂ hβ₂_n
      letI : Algebra (AdjoinRoot n) Ω := φ₁.toAlgebra
      have hr₀_int : IsIntegral (AdjoinRoot n) r₀ := by
        refine ⟨m.map (AdjoinRoot.of n), hm_mon.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp₁ : φ₁.comp (AdjoinRoot.of n) = ι := by
          ext c; exact liftRoot_of ι n β₁ hβ₁_n c
        change Polynomial.eval₂ (φ₁.comp (AdjoinRoot.of n)) r₀ m = 0
        rw [hcomp₁, ← Polynomial.eval_map]; exact hhr₀
      set q : Polynomial (AdjoinRoot n) := minpoly (AdjoinRoot n) r₀
      have hq_irred : Irreducible q := minpoly.irreducible hr₀_int
      have hq_dvd_m : q ∣ m.map (AdjoinRoot.of n) := by
        apply minpoly.dvd
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp₁ : φ₁.comp (AdjoinRoot.of n) = ι := by
          ext c; exact liftRoot_of ι n β₁ hβ₁_n c
        change Polynomial.eval₂ (φ₁.comp (AdjoinRoot.of n)) r₀ m = 0
        rw [hcomp₁, ← Polynomial.eval_map]; exact hhr₀
      have hq_deg_pos : 0 < q.natDegree := minpoly.natDegree_pos hr₀_int
      obtain ⟨r', hr'⟩ := IsAlgClosed.exists_root (q.map φ₂) (by
        rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hq_irred.ne_zero),
          Polynomial.natDegree_map_eq_of_injective φ₂.injective]
        exact_mod_cast Nat.ne_of_gt hq_deg_pos)
      have hr'_m : (m.map ι).IsRoot r' := by
        have hmap := Polynomial.map_dvd φ₂ hq_dvd_m
        have hcomp₂ : φ₂.comp (AdjoinRoot.of n) = ι := by
          ext c; exact liftRoot_of ι n β₂ hβ₂_n c
        rw [Polynomial.map_map, hcomp₂] at hmap
        obtain ⟨w, hw⟩ := hmap
        rw [Polynomial.IsRoot, hw, Polynomial.eval_mul, hr', zero_mul]
      -- Lift `φ₁` and `φ₂` to `ψ₁, ψ₂ : AdjoinRoot q →+* Ω` sending `root q` to `r₀` and `r'`:
      haveI : Fact (Irreducible q) := ⟨hq_irred⟩
      have hr₀_q : (q.map φ₁).IsRoot r₀ := by
        rw [Polynomial.IsRoot, Polynomial.eval_map]
        exact minpoly.aeval (AdjoinRoot n) r₀
      let ψ₁ : AdjoinRoot q →+* Ω := liftRoot φ₁ q r₀ hr₀_q
      let ψ₂ : AdjoinRoot q →+* Ω := liftRoot φ₂ q r' hr'
      -- Construct `τ_m : AdjoinRoot m →+* AdjoinRoot q` sending `root m ↦ root q`:
      have hroot_q_m : Polynomial.eval₂ ((AdjoinRoot.of q).comp (AdjoinRoot.of n))
          (AdjoinRoot.root q) m = 0 := by
        rw [← Polynomial.eval₂_map, ← Polynomial.eval_map]
        have hmap := Polynomial.map_dvd (AdjoinRoot.of q) hq_dvd_m
        obtain ⟨w, hw⟩ := hmap
        rw [hw, Polynomial.eval_mul, Polynomial.eval_map, AdjoinRoot.eval₂_root, zero_mul]
      let τ_m : AdjoinRoot m →+* AdjoinRoot q :=
        AdjoinRoot.lift ((AdjoinRoot.of q).comp (AdjoinRoot.of n)) (AdjoinRoot.root q) hroot_q_m
      have hψ₁_τ : ψ₁.comp τ_m = σ₀ := by
        apply AdjoinRoot.ringHom_ext
        · ext c
          change ψ₁ (τ_m (AdjoinRoot.of m c)) = σ₀ (AdjoinRoot.of m c)
          rw [AdjoinRoot.lift_of, RingHom.comp_apply, liftRoot_of, liftRoot_of, liftRoot_of]
        · change ψ₁ (τ_m (AdjoinRoot.root m)) = σ₀ (AdjoinRoot.root m)
          rw [AdjoinRoot.lift_root, liftRoot_root, liftRoot_root]
      have hψ₂_τ : ψ₂.comp τ_m = liftRoot ι m r' hr'_m := by
        apply AdjoinRoot.ringHom_ext
        · ext c
          change ψ₂ (τ_m (AdjoinRoot.of m c)) = liftRoot ι m r' hr'_m (AdjoinRoot.of m c)
          rw [AdjoinRoot.lift_of, RingHom.comp_apply, liftRoot_of, liftRoot_of, liftRoot_of]
        · change ψ₂ (τ_m (AdjoinRoot.root m)) = liftRoot ι m r' hr'_m (AdjoinRoot.root m)
          rw [AdjoinRoot.lift_root, liftRoot_root, liftRoot_root]
      -- In `AdjoinRoot q`, `(h₁.map τ_m).eval (of q (root n))` maps under `ψ₁` to `(h₁.map σ₀).eval β₁ = 0`:
      have hval_q : (h₁.map τ_m).eval (AdjoinRoot.of q (AdjoinRoot.root n)) = 0 := by
        apply ψ₁.injective
        rw [map_zero, Polynomial.eval_eq_sum_range, map_sum]
        have hsum : ∑ i ∈ Finset.range ((h₁.map τ_m).natDegree + 1),
            ψ₁ ((h₁.map τ_m).coeff i * (AdjoinRoot.of q (AdjoinRoot.root n)) ^ i) =
            (h₁.map σ₀).eval β₁ := by
          rw [Polynomial.eval_eq_sum_range,
            Polynomial.natDegree_map_eq_of_injective τ_m.injective,
            Polynomial.natDegree_map_eq_of_injective σ₀.injective]
          apply Finset.sum_congr rfl; intro i _
          rw [map_mul, map_pow, Polynomial.coeff_map, Polynomial.coeff_map, liftRoot_of,
            liftRoot_root]
          congr 1
          exact RingHom.congr_fun hψ₁_τ (h₁.coeff i)
        rw [hsum]; exact hβ₁
      -- Apply `ψ₂` to `hval_q`: `(h₁.map (liftRoot ι m r' hr'_m)).eval β₂ = 0`!
      have hβ₂_h₁ : (h₁.map (liftRoot ι m r' hr'_m)).IsRoot β₂ := by
        have h0 := congrArg ψ₂ hval_q
        rw [map_zero, Polynomial.eval_eq_sum_range, map_sum] at h0
        rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, ← h0,
          Polynomial.natDegree_map_eq_of_injective τ_m.injective,
          Polynomial.natDegree_map_eq_of_injective (liftRoot ι m r' hr'_m).injective]
        apply Finset.sum_congr rfl; intro i _
        rw [map_mul, map_pow, Polynomial.coeff_map, Polynomial.coeff_map, liftRoot_of, liftRoot_root]
        congr 1
        exact (RingHom.congr_fun hψ₂_τ (h₁.coeff i)).symm
      -- Hence `β₂` is a root of BOTH `algPolyNorm ι m h₁` and `algPolyNorm ι m h₂`!
      have hβ₂_norm1 : (algPolyNorm ι m h₁).IsRoot β₂ := by
        unfold algPolyNorm
        rw [Polynomial.IsRoot, Polynomial.eval_multiset_prod]
        apply Multiset.prod_eq_zero
        have hr'_mem : r' ∈ (m.map ι).roots :=
          (Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mpr hr'_m
        refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr
          ⟨⟨r', hr'_mem⟩, Multiset.mem_attach _ _, rfl⟩, ?_⟩
        exact hβ₂_h₁
      have hβ₂_norm2 : (algPolyNorm ι m h₂).IsRoot β₂ := by
        unfold algPolyNorm
        rw [Polynomial.IsRoot, Polynomial.eval_multiset_prod]
        apply Multiset.prod_eq_zero
        refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr
          ⟨⟨r₀, hr₀⟩, Multiset.mem_attach _ _, rfl⟩, ?_⟩
        exact hβ₂
      -- And `algPolyNorm ι m h₁ * algPolyNorm ι m h₂ ∣ algPolyNorm ι m fs = N.map ι`!
      obtain ⟨w, hw⟩ := hg_dvd_fs
      have hN_fac : N.map ι = algPolyNorm ι m h₁ * algPolyNorm ι m h₂ * algPolyNorm ι m w := by
        rw [hN_eq, hw, hh, algPolyNorm_mul, algPolyNorm_mul]
      have hN_ne : N.map ι ≠ 0 := Polynomial.map_ne_zero hN_mon.ne_zero
      have h12_ne : algPolyNorm ι m h₁ * algPolyNorm ι m h₂ ≠ 0 :=
        fun h0 => hN_ne (by rw [hN_fac, h0, zero_mul])
      have h1_ne : algPolyNorm ι m h₁ ≠ 0 := left_ne_zero_of_mul h12_ne
      have h2_ne : algPolyNorm ι m h₂ ≠ 0 := right_ne_zero_of_mul h12_ne
      have hN_fac_ne : algPolyNorm ι m h₁ * algPolyNorm ι m h₂ * algPolyNorm ι m w ≠ 0 := by
        rw [← hN_fac]; exact hN_ne
      rw [hN_fac] at hN_nodup
      rw [Polynomial.roots_mul hN_fac_ne,
        Polynomial.roots_mul h12_ne, Multiset.nodup_add, Multiset.nodup_add] at hN_nodup
      exact Multiset.disjoint_left.mp hN_nodup.1.2.2
        ((Polynomial.mem_roots h1_ne).mpr hβ₂_norm1)
        ((Polynomial.mem_roots h2_ne).mpr hβ₂_norm2)

/-! ## Section 2: `findGoodShiftGenAux_spec` & `prod_gcd_eq_of_dvd_prod` -/

lemma findGoodShiftGenAux_spec {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    {f : Poly (Poly α)} (hf_v : (M.extFieldModel m hm_v).PolyValid f)
    (hf_mon : ((M.extFieldModel m hm_v).polyToF f).Monic) :
    ∀ (fuel s₀ : Nat),
      (∃ s, s₀ ≤ s ∧ s < s₀ + fuel ∧
        isSqfreeGen K (tragerNormGen K m (shiftByAlphaGen K m s f)) = true) →
      let (s, N) := findGoodShiftGenAux K m f fuel s₀
      N = tragerNormGen K m (shiftByAlphaGen K m s f) ∧
      isSqfreeGen K N = true := by
  intro fuel
  induction fuel with
  | zero => intro s₀ ⟨s, h1, h2, _⟩; omega
  | succ fuel ih =>
      intro s₀ ⟨s, h1, h2, hs⟩
      unfold findGoodShiftGenAux
      by_cases hsq : isSqfreeGen K (tragerNormGen K m (shiftByAlphaGen K m s₀ f)) = true
      · simp only [hsq, ↓reduceIte]
        exact ⟨trivial, trivial⟩
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
        have hne : s ≠ s₀ := by intro heq; subst heq; exact hsq hs
        exact ih (s₀ + 1) ⟨s, by omega, by omega, hs⟩

lemma prod_gcd_eq_of_dvd_prod {E : Type*} [Field E] :
    ∀ (ns : List (Polynomial E)) (f : Polynomial E),
    f.Monic → Squarefree f → ns.Pairwise IsCoprime →
    f ∣ ns.prod →
    ∀ (gs : List (Polynomial E)) (hlen : gs.length = ns.length),
    (∀ i (hi : i < ns.length),
      (gs[i]'(hlen ▸ hi)).Monic ∧
      gs[i]'(hlen ▸ hi) ∣ f ∧
      gs[i]'(hlen ▸ hi) ∣ ns[i] ∧
      ∀ d, d ∣ f → d ∣ ns[i] → d ∣ gs[i]'(hlen ▸ hi)) →
    gs.prod = f := by
  intro ns
  induction ns with
  | nil =>
      intro f hf_mon _ _ hdvd gs hlen _
      have hnil : gs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      rw [hnil, List.prod_nil]
      simp only [List.prod_nil] at hdvd
      exact (Polynomial.eq_one_of_monic_natDegree_zero hf_mon
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd))).symm
  | cons n rest ih =>
      intro f hf_mon hf_sqf hpair hdvd gs hlen hgs
      cases gs with
      | nil => simp at hlen
      | cons g grest =>
          simp only [List.prod_cons] at hdvd ⊢
          have ⟨hg_mon, hg_f, hg_n, hg_max⟩ := hgs 0 (by simp)
          simp only [List.getElem_cons_zero] at hg_mon hg_f hg_n hg_max
          obtain ⟨q, hq⟩ := hg_f
          have hq_mon : q.Monic := by
            have hlc := congrArg Polynomial.leadingCoeff hq
            rw [Polynomial.leadingCoeff_mul, hg_mon.leadingCoeff, one_mul, hf_mon.leadingCoeff] at hlc
            exact hlc.symm
          have hq_sqf : Squarefree q := fun u hu => hf_sqf u (dvd_trans hu ⟨g, by rw [hq, mul_comm]⟩)
          have ⟨hcop_n_rest, hpair_rest⟩ := List.pairwise_cons.mp hpair
          have hcop_q_n : IsCoprime q n := by
            classical
            have hgcd_u : IsUnit (EuclideanDomain.gcd q n) := by
              by_contra hnot
              have hne0 : EuclideanDomain.gcd q n ≠ 0 :=
                fun h0 => hq_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
              obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot hne0
              have hu_q : u ∣ q := dvd_trans hu_dvd (EuclideanDomain.gcd_dvd_left _ _)
              have hu_n : u ∣ n := dvd_trans hu_dvd (EuclideanDomain.gcd_dvd_right _ _)
              have hu_ndvd_g : ¬ u ∣ g := by
                intro hu_g
                have hu2 : u * u ∣ f := by
                  rw [hq]; exact mul_dvd_mul hu_g hu_q
                exact hu_irred.not_isUnit (hf_sqf u hu2)
              have hug_n : u * g ∣ n := by
                obtain ⟨w, hw⟩ := hg_n
                have hu_w : u ∣ w := (hu_irred.prime.dvd_or_dvd (hw ▸ hu_n)).resolve_left hu_ndvd_g
                obtain ⟨w', hw'⟩ := hu_w
                exact ⟨w', by rw [hw, hw']; ring⟩
              have hug_f : u * g ∣ f := by
                obtain ⟨w, hw⟩ := hu_q
                exact ⟨w, by rw [hq, hw]; ring⟩
              have hug_g : u * g ∣ g := hg_max (u * g) hug_f hug_n
              obtain ⟨w, hw⟩ := hug_g
              have h1 : g * (u * w) = g * 1 := by linear_combination -hw
              have huw : u * w = 1 := mul_left_cancel₀ hg_mon.ne_zero h1
              exact hu_irred.not_isUnit (isUnit_iff_exists_inv.mpr ⟨w, huw⟩)
            obtain ⟨ug, hug⟩ := hgcd_u
            refine ⟨ug.inv * EuclideanDomain.gcdA q n, ug.inv * EuclideanDomain.gcdB q n, ?_⟩
            have hbez := EuclideanDomain.gcd_eq_gcd_ab q n
            calc ug.inv * EuclideanDomain.gcdA q n * q + ug.inv * EuclideanDomain.gcdB q n * n
                = ug.inv * (q * EuclideanDomain.gcdA q n + n * EuclideanDomain.gcdB q n) := by ring
              _ = ug.inv * ug := by rw [← hbez, ← hug]
              _ = 1 := ug.inv_val
          have hq_dvd_rest : q ∣ rest.prod := by
            have h1 : q ∣ n * rest.prod := dvd_trans ⟨g, by rw [hq, mul_comm]⟩ hdvd
            exact hcop_q_n.dvd_of_dvd_mul_left h1
          have hlen_rest : grest.length = rest.length := by simpa using hlen
          have hih := ih q hq_mon hq_sqf hpair_rest hq_dvd_rest grest hlen_rest (fun j hj => by
            have ⟨hgj_mon, hgj_f, hgj_r, hgj_max⟩ := hgs (j + 1) (by simpa using hj)
            simp only [List.getElem_cons_succ] at hgj_mon hgj_f hgj_r hgj_max
            have hcop_g_rj : IsCoprime g rest[j] := by
              obtain ⟨a, b, hab⟩ := hcop_n_rest rest[j] (List.getElem_mem hj)
              obtain ⟨w, hw⟩ := hg_n
              exact ⟨a * w, b, by linear_combination hab - a * hw⟩
            have hgj_q : grest[j]'(hlen_rest ▸ hj) ∣ q := by
              have hcop_gj_g : IsCoprime (grest[j]'(hlen_rest ▸ hj)) g := by
                obtain ⟨a, b, hab⟩ := hcop_g_rj.symm
                obtain ⟨w, hw⟩ := hgj_r
                exact ⟨a * w, b, by linear_combination hab - a * hw⟩
              rw [hq] at hgj_f
              exact hcop_gj_g.dvd_of_dvd_mul_left hgj_f
            refine ⟨hgj_mon, hgj_q, hgj_r, fun d hdq hdr => hgj_max d (dvd_trans hdq ⟨g, by rw [hq, mul_comm]⟩) hdr⟩)
          rw [hih, ← hq]

/-! ## Section 3: `factorPolyExtGen_spec` -/

/-- **Main Specification of `factorPolyExtGen`**:
Given a valid factorizer `factorK` for `M`, monic irreducible `m`, and valid `f ∈ E[Y]` whose
interpretation `ME.polyToF f` is nonzero and squarefree (`IsCoprime f f'`), `factorPolyExtGen`
returns valid monic irreducible factors in `E[Y]` whose product is `polyMonic E f`! -/
theorem factorPolyExtGen_spec [CharZero F] (factorK : Poly α → List (Poly α)) (hfac : IsFactorizer M factorK)
    {m : Poly α} (hm_v : M.PolyValid m) [hm_fact : Fact (Irreducible (M.polyToF m))]
    (hm_mon : (M.polyToF m).Monic)
    {f : Poly (Poly α)} (hf_v : (M.extFieldModel m hm_v).PolyValid f)
    (hf_nz : (M.extFieldModel m hm_v).polyToF f ≠ 0)
    (hf_sep : IsCoprime ((M.extFieldModel m hm_v).polyToF f)
      (Polynomial.derivative ((M.extFieldModel m hm_v).polyToF f))) :
    let ME := M.extFieldModel m hm_v
    (∀ g ∈ factorPolyExtGen K factorK m f,
      ME.PolyValid g ∧ (ME.polyToF g).Monic ∧ Irreducible (ME.polyToF g)) ∧
    ((factorPolyExtGen K factorK m f).map ME.polyToF).prod =
      ME.polyToF (polyMonic (extField K m) f) := by
  classical
  set ME := M.extFieldModel m hm_v
  unfold factorPolyExtGen
  dsimp only
  set ft := polyMonic (extField K m) f
  have hft_v : ME.PolyValid ft := ME.polyValid_monic hf_v
  have ⟨hft_eq, hft_mon⟩ := ME.polyToF_monic hf_v hf_nz
  have hft_sep : IsCoprime (ME.polyToF ft) (Polynomial.derivative (ME.polyToF ft)) := by
    rw [hft_eq, Polynomial.derivative_C_mul]
    obtain ⟨u, v, huv⟩ := hf_sep
    refine ⟨u * Polynomial.C (ME.polyToF f).leadingCoeff,
      v * Polynomial.C (ME.polyToF f).leadingCoeff, ?_⟩
    have hinv : Polynomial.C (ME.polyToF f).leadingCoeff * Polynomial.C (ME.polyToF f).leadingCoeff⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_nz), map_one]
    calc u * Polynomial.C (ME.polyToF f).leadingCoeff * (Polynomial.C (ME.polyToF f).leadingCoeff⁻¹ * ME.polyToF f) +
          v * Polynomial.C (ME.polyToF f).leadingCoeff * (Polynomial.C (ME.polyToF f).leadingCoeff⁻¹ * Polynomial.derivative (ME.polyToF f))
        = u * (Polynomial.C (ME.polyToF f).leadingCoeff * Polynomial.C (ME.polyToF f).leadingCoeff⁻¹) * ME.polyToF f +
          v * (Polynomial.C (ME.polyToF f).leadingCoeff * Polynomial.C (ME.polyToF f).leadingCoeff⁻¹) * Polynomial.derivative (ME.polyToF f) := by ring
      _ = u * ME.polyToF f + v * Polynomial.derivative (ME.polyToF f) := by rw [hinv, mul_one, mul_one]
      _ = 1 := huv
  by_cases hdf0 : (polyDeg (extField K m) ft == 0) = true
  · simp only [hdf0, ↓reduceIte, List.not_mem_nil, false_implies, implies_true,
      List.map_nil, List.prod_nil, true_and]
    have hdeg0 : (ME.polyToF ft).natDegree = 0 := by
      rw [ME.polyToF_natDegree hft_v]; exact beq_iff_eq.mp hdf0
    exact (Polynomial.eq_one_of_monic_natDegree_zero hft_mon hdeg0).symm
  · simp only [hdf0, Bool.false_eq_true, ↓reduceIte]
    by_cases hdf1 : (polyDeg (extField K m) ft == 1) = true
    · simp only [hdf1, ↓reduceIte, List.mem_singleton, List.map_singleton, List.prod_singleton]
      have hdeg1 : (ME.polyToF ft).natDegree = 1 := by
        rw [ME.polyToF_natDegree hft_v]; exact beq_iff_eq.mp hdf1
      refine ⟨fun g hg => ?_, trivial⟩
      subst hg
      exact ⟨hft_v, hft_mon, Polynomial.irreducible_of_degree_eq_one
        (Polynomial.degree_eq_natDegree hft_mon.ne_zero ▸ by exact_mod_cast hdeg1)⟩
    · simp only [hdf1, Bool.false_eq_true, ↓reduceIte]
      by_cases hdm1 : polyDeg K m ≤ 1
      · simp only [hdm1, ↓reduceIte]
        have hm_deg1 : (M.polyToF m).natDegree = 1 := by
          have hm_pos : 0 < (M.polyToF m).natDegree := by
            by_contra h0; have hdeg0 : (M.polyToF m).natDegree = 0 := by omega
            exact hm_fact.out.not_isUnit (by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
              exact (isUnit_iff_ne_zero.mpr fun hc => hm_fact.out.ne_zero
                (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
          have hdeg_m := M.polyToF_natDegree hm_v
          omega
        -- Every `ME`-valid element `c` has `(M.polyToF c).natDegree = 0`, so `ME.toF c = AdjoinRoot.of m (M.toF (polyCoeff K c 0))`!
        have hc_const : ∀ c : Poly α, ME.valid c →
            M.valid (polyCoeff K c 0) ∧
            ME.toF c = AdjoinRoot.of (M.polyToF m) (M.toF (polyCoeff K c 0)) := by
          intro c ⟨hc_v, hc_d⟩
          have hdeg0 : (M.polyToF c).natDegree = 0 := by
            rcases hc_d with h0 | hlt
            · rw [h0, Polynomial.natDegree_zero]
            · omega
          have hcoeff_v : M.valid (polyCoeff K c 0) := by
            cases c with
            | nil => exact M.valid_zero
            | cons a _ => exact hc_v a (by simp)
          have hcoeff_eq : M.toF (polyCoeff K c 0) = (M.polyToF c).coeff 0 := by
            cases c with
            | nil => simp [polyCoeff, polyToF, M.toF_zero]
            | cons a _ => simp [polyCoeff, polyToF]
          refine ⟨hcoeff_v, ?_⟩
          change AdjoinRoot.mk (M.polyToF m) (M.polyToF c) = _
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← hcoeff_eq, AdjoinRoot.mk_C]
        set fK : Poly α := ft.map (fun c => polyCoeff K c 0)
        have hfK_v : M.PolyValid fK := by
          intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hc_const c (hft_v c hc)).1
        have hfK_map : (M.polyToF fK).map (AdjoinRoot.of (M.polyToF m)) = ME.polyToF ft := by
          have hgen : ∀ l : Poly (Poly α), ME.PolyValid l →
              (M.polyToF (l.map fun c => polyCoeff K c 0)).map (AdjoinRoot.of (M.polyToF m)) = ME.polyToF l := by
            intro l hl; induction l with
            | nil => simp [polyToF]
            | cons c rest ih =>
                simp only [List.map_cons, polyToF, Polynomial.map_add, Polynomial.map_C,
                  Polynomial.map_mul, Polynomial.map_X]
                rw [← (hc_const c (hl c (by simp))).2, ih (fun x hx => hl x (by simp [hx]))]
          exact hgen ft hft_v
        have hfK_mon : (M.polyToF fK).Monic := by
          rw [Polynomial.Monic]
          apply (AdjoinRoot.of (M.polyToF m)).injective
          rw [map_one, ← Polynomial.leadingCoeff_map_of_injective (AdjoinRoot.of (M.polyToF m)).injective,
            hfK_map, hft_mon.leadingCoeff]
        -- `AdjoinRoot.of (M.polyToF m)` is surjective (since `deg m = 1`)!
        have hof_surj : Function.Surjective (AdjoinRoot.of (M.polyToF m)) := by
          intro x
          obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
          have hdiv := EuclideanDomain.mod_add_div p (M.polyToF m)
          have hr_deg0 : (p % M.polyToF m).natDegree = 0 := by
            by_cases hr0 : p % M.polyToF m = 0
            · rw [hr0, Polynomial.natDegree_zero]
            · have := Polynomial.natDegree_mod_lt p (by omega : (M.polyToF m).natDegree ≠ 0)
              omega
          refine ⟨(p % M.polyToF m).coeff 0, ?_⟩
          conv_rhs => rw [← hdiv]
          rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero,
            Polynomial.eq_C_of_natDegree_eq_zero hr_deg0, AdjoinRoot.mk_C, Polynomial.coeff_C_zero]
        let e : F ≃+* AdjoinRoot (M.polyToF m) :=
          RingEquiv.ofBijective (AdjoinRoot.of (M.polyToF m))
            ⟨(AdjoinRoot.of (M.polyToF m)).injective, hof_surj⟩
        have ⟨hfac_mem, hfac_prod⟩ := hfac fK hfK_v
        have hfac_prod' := hfac_prod hfK_mon.ne_zero
        -- Since `fK` is monic and squarefree (as `ft` is squarefree), `polySqfreePart K fK = fK`!
        have hfK_sep : IsCoprime (M.polyToF fK) (Polynomial.derivative (M.polyToF fK)) := by
          have : (M.polyToF fK).Separable := by
            rw [← Polynomial.separable_map (AdjoinRoot.of (M.polyToF m)), hfK_map]; exact hft_sep
          exact this
        have hsf_eq : M.polyToF (polySqfreePart K fK) = M.polyToF fK := by
          have ⟨_, hsf_mon, hsf_dvd, hsf_irred, _⟩ := M.polySqfreePart_spec hfK_v hfK_mon.ne_zero
          obtain ⟨w, hw⟩ := hsf_dvd
          have hw_unit : IsUnit w := by
            by_contra hnot
            have hw_ne : w ≠ 0 := fun h0 => hfK_mon.ne_zero (by rw [hw, h0, mul_zero])
            obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot hw_ne
            have hu_sf : u ∣ M.polyToF (polySqfreePart K fK) :=
              (hsf_irred u hu_irred).mpr (dvd_trans hu_dvd ⟨M.polyToF (polySqfreePart K fK), by rw [hw, mul_comm]⟩)
            have hu2 : u * u ∣ M.polyToF fK := by rw [hw]; exact mul_dvd_mul hu_sf hu_dvd
            exact hu_irred.not_isUnit (Polynomial.Separable.squarefree hfK_sep u hu2)
          have hdeg_eq : (M.polyToF (polySqfreePart K fK)).natDegree = (M.polyToF fK).natDegree := by
            rw [hw, Polynomial.natDegree_mul hsf_mon.ne_zero hw_unit.ne_zero,
              Polynomial.natDegree_eq_zero_of_isUnit hw_unit, add_zero]
          have hlc : w.leadingCoeff = 1 := by
            have := congrArg Polynomial.leadingCoeff hw
            rw [Polynomial.leadingCoeff_mul, hsf_mon.leadingCoeff, one_mul, hfK_mon.leadingCoeff] at this
            exact this.symm
          have hw1 : w = 1 := Polynomial.eq_one_of_monic_natDegree_zero hlc
            (Polynomial.natDegree_eq_zero_of_isUnit hw_unit)
          rw [hw, hw1, mul_one]
        rw [hsf_eq] at hfac_prod'
        refine ⟨fun g hg => ?_, ?_⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
          have ⟨hp_v, hp_mon, hp_irred⟩ := hfac_mem p hp
          have ⟨hg_v, hg_eq⟩ := M.extPolyToF_map_polyC hm_v hp_v
          refine ⟨hg_v, by rw [hg_eq]; exact hp_mon.map _, ?_⟩
          rw [hg_eq]
          change Irreducible ((M.polyToF p).map e.toRingHom)
          exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).mpr hp_irred
        · have hmap_eq : ((factorK fK).map fun p => p.map (polyC K)).map ME.polyToF =
              ((factorK fK).map M.polyToF).map (Polynomial.map (AdjoinRoot.of (M.polyToF m))) := by
            rw [List.map_map, List.map_map]
            apply List.map_congr_left
            intro p hp
            exact (M.extPolyToF_map_polyC hm_v (hfac_mem p hp).1).2
          rw [hmap_eq, ← Polynomial.map_list_prod, hfac_prod', hfK_map]
      · simp only [hdm1, ↓reduceIte]
        -- General case `dm ≥ 2`: Trager's algorithm!
        set dm := polyDeg K m
        set df := polyDeg (extField K m) ft
        set maxS := dm * df * dm * df + 2
        have hdm_eq : dm = (M.polyToF m).natDegree := (M.polyToF_natDegree hm_v).symm
        have hdf_eq : df = (ME.polyToF ft).natDegree := (ME.polyToF_natDegree hft_v).symm
        have hex := M.exists_good_trager_shift hm_v hm_mon hft_v hft_mon hft_sep
        have hfg := M.findGoodShiftGenAux_spec hm_v hm_mon hft_v hft_mon maxS 0 (by
          obtain ⟨s, hs_lt, hs_sq⟩ := hex
          exact ⟨s, Nat.zero_le s, by rw [zero_add]; change s < dm * df * dm * df + 2; rw [hdm_eq, hdf_eq]; exact hs_lt, hs_sq⟩)
        rcases hfind : findGoodShiftGenAux K m ft maxS 0 with ⟨s, N⟩
        rw [hfind] at hfg
        have ⟨hN_def, hN_sq⟩ := hfg
        dsimp only
        set fs := shiftByAlphaGen K m s ft
        have ⟨hfs_v, hfs_eq⟩ := M.shiftByAlphaGen_spec hm_v s hft_v
        have hfs_mon : (ME.polyToF fs).Monic := by
          rw [hfs_eq]
          exact hft_mon.comp (Polynomial.monic_X_sub_C _) (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
        set Ω := AlgebraicClosure F
        set ι : F →+* Ω := algebraMap F Ω
        have ⟨hN_v, hN_mon, hN_map⟩ := M.tragerNormGen_spec ι hm_v hm_mon hfs_v hfs_mon
        rw [← hN_def] at hN_v hN_mon hN_map
        have ⟨_, hN_sep⟩ := (M.isSqfreeGen_iff hN_v).mp hN_sq
        have hN_nodup : (M.polyToF N |>.map ι).roots.Nodup :=
          (isCoprime_deriv_iff_roots_nodup ι hN_mon.ne_zero).mp hN_sep
        -- Factor `N` in `F[Y]` using `factorK`:
        set normFactors := factorK N
        have ⟨hnf_mem, hnf_prod⟩ := hfac N hN_v
        have hnf_prod' := hnf_prod hN_mon.ne_zero
        have hN_sf_eq : M.polyToF (polySqfreePart K N) = M.polyToF N := by
          have ⟨_, hsf_mon, hsf_dvd, hsf_irred, _⟩ := M.polySqfreePart_spec hN_v hN_mon.ne_zero
          obtain ⟨w, hw⟩ := hsf_dvd
          have hw_unit : IsUnit w := by
            by_contra hnot
            have hw_ne : w ≠ 0 := fun h0 => hN_mon.ne_zero (by rw [hw, h0, mul_zero])
            obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot hw_ne
            have hu_sf := (hsf_irred u hu_irred).mpr (dvd_trans hu_dvd ⟨_, by rw [hw, mul_comm]⟩)
            exact hu_irred.not_isUnit (Polynomial.Separable.squarefree hN_sep u (by rw [hw]; exact mul_dvd_mul hu_sf hu_dvd))
          have hlc : w.leadingCoeff = 1 := by
            have := congrArg Polynomial.leadingCoeff hw
            rw [Polynomial.leadingCoeff_mul, hsf_mon.leadingCoeff, one_mul, hN_mon.leadingCoeff] at this
            exact this.symm
          rw [hw, Polynomial.eq_one_of_monic_natDegree_zero hlc (Polynomial.natDegree_eq_zero_of_isUnit hw_unit),
            mul_one]
        rw [hN_sf_eq] at hnf_prod'
        -- Shift-back polynomial `Y + s * α`:
        set posSAlpha := polyMod K [K.zero, K.ofNat s] m
        set shiftBack : Poly (Poly α) := [posSAlpha, (extField K m).one]
        have hpsa_raw_v : M.PolyValid [K.zero, K.ofNat s] := by
          intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact M.valid_zero
          · exact M.valid_ofNat s
        have ⟨hpsa_v, ⟨q_psa, hdiv_psa⟩, hpsa_deg⟩ := M.polyMod_spec hpsa_raw_v hm_v hm_mon.ne_zero
        have hpsa_ME_v : ME.valid posSAlpha := ⟨hpsa_v, hpsa_deg⟩
        have hpsa_eq : ME.toF posSAlpha = (s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m) := by
          change AdjoinRoot.mk (M.polyToF m) (M.polyToF posSAlpha) = _
          have hsub : M.polyToF posSAlpha = M.polyToF [K.zero, K.ofNat s] - q_psa * M.polyToF m := by
            linear_combination -hdiv_psa
          rw [hsub, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
          simp only [polyToF, M.toF_zero, M.toF_ofNat, map_zero, zero_add, mul_zero, add_zero,
            map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
          rw [mul_comm, map_natCast]
        have hsb_v : ME.PolyValid shiftBack := by
          intro c hc; simp only [shiftBack, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hpsa_ME_v
          · exact ME.valid_one
        have hsb_eq : ME.polyToF shiftBack =
            Polynomial.X + Polynomial.C ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)) := by
          simp only [shiftBack, polyToF, hpsa_eq, ME.toF_one, map_one, mul_zero, add_zero, mul_one]
          ring
        -- Helper: composing with `Y + c` is a ring automorphism of `E[Y]`, preserving monicity and irreducibility!
        have hcomp_aut : ∀ p : Polynomial (AdjoinRoot (M.polyToF m)),
            (p.comp (Polynomial.X + Polynomial.C ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))).comp
              (Polynomial.X - Polynomial.C ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))) = p := by
          intro p
          rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
            sub_add_cancel, Polynomial.comp_X]
        have hcomp_aut' : ∀ p : Polynomial (AdjoinRoot (M.polyToF m)),
            (p.comp (Polynomial.X - Polynomial.C ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))).comp
              (Polynomial.X + Polynomial.C ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))) = p := by
          intro p
          rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
            add_sub_cancel_right, Polynomial.comp_X]
        -- Now prove both conjuncts!
        constructor
        · -- Every returned factor is valid, monic, and irreducible!
          intro h hh
          obtain ⟨ni, hni_mem, hni_some⟩ := List.mem_filterMap.mp hh
          split_ifs at hni_some with hdeg_ge
          injection hni_some with hh_eq; subst hh_eq
          have ⟨hni_v, hni_mon, hni_irred⟩ := hnf_mem ni hni_mem
          have ⟨hniE_v, hniE_eq⟩ := M.extPolyToF_map_polyC hm_v hni_v
          set g := polyGcd (extField K m) fs (ni.map (polyC K))
          have ⟨hg_v, hg_fs, hg_ni, _, hg_mon_fn⟩ := ME.polyGcd_spec hfs_v hniE_v
          rw [hniE_eq] at hg_ni
          have hg_mon := hg_mon_fn (Or.inl hfs_mon.ne_zero)
          have hg_pos : 1 ≤ (ME.polyToF g).natDegree := by
            rw [ME.polyToF_natDegree hg_v]; exact hdeg_ge
          have hg_irred : Irreducible (ME.polyToF g) :=
            trager_factor_irreducible ι hm_mon hN_mon hN_map hN_nodup hni_irred hg_mon hg_pos hg_fs hg_ni
          have hgc_v := ME.polyValid_comp hg_v hsb_v
          have hgc_eq : ME.polyToF (polyComp (extField K m) g shiftBack) =
              (ME.polyToF g).comp (Polynomial.X + Polynomial.C ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))) := by
            rw [ME.polyToF_comp hg_v hsb_v, hsb_eq]
          have hgc_mon : (ME.polyToF (polyComp (extField K m) g shiftBack)).Monic := by
            rw [hgc_eq]
            exact hg_mon.comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
          have hmon_idem : ME.polyToF (polyMonic (extField K m) (polyComp (extField K m) g shiftBack)) =
              ME.polyToF (polyComp (extField K m) g shiftBack) := by
            rw [(ME.polyToF_monic hgc_v hgc_mon.ne_zero).1, hgc_mon.leadingCoeff, inv_one, map_one, one_mul]
          refine ⟨ME.polyValid_monic hgc_v, by rw [hmon_idem]; exact hgc_mon, ?_⟩
          rw [hmon_idem, hgc_eq]
          -- Composition by `X + c` preserves irreducibility (since it's a ring equivalence):
          refine ⟨fun hu => hg_irred.not_isUnit ?_, fun a b hab => ?_⟩
          · obtain ⟨u, hu⟩ := hu
            refine isUnit_iff_exists_inv.mpr ⟨u.inv.comp (Polynomial.X - Polynomial.C
              ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))), ?_⟩
            have h1 := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C
              ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))) hu
            rw [hcomp_aut] at h1
            rw [← h1, ← Polynomial.mul_comp, u.val_inv, Polynomial.one_comp]
          · have hab' := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C
              ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))) hab
            rw [hcomp_aut, Polynomial.mul_comp] at hab'
            rcases hg_irred.isUnit_or_isUnit hab' with ha | hb
            · left; obtain ⟨u, hu⟩ := ha
              refine isUnit_iff_exists_inv.mpr ⟨u.inv.comp (Polynomial.X + Polynomial.C
                ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))), ?_⟩
              have := congrArg (fun p => p.comp (Polynomial.X + Polynomial.C
                ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))) hu
              rw [hcomp_aut'] at this
              rw [← this, ← Polynomial.mul_comp, u.val_inv, Polynomial.one_comp]
            · right; obtain ⟨u, hu⟩ := hb
              refine isUnit_iff_exists_inv.mpr ⟨u.inv.comp (Polynomial.X + Polynomial.C
                ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))), ?_⟩
              have := congrArg (fun p => p.comp (Polynomial.X + Polynomial.C
                ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))) hu
              rw [hcomp_aut'] at this
              rw [← this, ← Polynomial.mul_comp, u.val_inv, Polynomial.one_comp]
        · -- Product of returned factors equals `ME.polyToF ft`!
          -- First show the product of `g_i = gcd(fs, ni)` over ALL `ni ∈ normFactors` equals `ME.polyToF fs`!
          have hpair_nf : (normFactors.map M.polyToF).Pairwise IsCoprime := by
            -- Since `N` is squarefree and `∏ ni = N` with each `ni` irreducible, the `ni` are pairwise coprime!
            have hsq_prod : Squarefree (normFactors.map M.polyToF).prod := by
              rw [hnf_prod']; exact Polynomial.Separable.squarefree hN_sep
            have hirr_all : ∀ p ∈ normFactors.map M.polyToF, Irreducible p := by
              intro p hp; obtain ⟨ni, hni, rfl⟩ := List.mem_map.mp hp; exact (hnf_mem ni hni).2.2
            have hgen : ∀ l : List (Polynomial F), (∀ p ∈ l, Irreducible p) → Squarefree l.prod →
                l.Pairwise IsCoprime := by
              intro l hl hsq
              induction l with
              | nil => exact List.Pairwise.nil
              | cons p rest ih =>
                  rw [List.prod_cons] at hsq
                  refine List.pairwise_cons.mpr ⟨fun q hq => ?_,
                    ih (fun x hx => hl x (by simp [hx])) (fun u hu => hsq u (dvd_trans hu (dvd_mul_left _ _)))⟩
                  have hp_ir := hl p (by simp)
                  have hq_ir := hl q (by simp [hq])
                  refine (hp_ir.coprime_iff_not_dvd).mpr fun hpq => ?_
                  have hq_dvd_rest : q ∣ rest.prod := List.dvd_prod hq
                  exact hp_ir.not_isUnit (hsq p (mul_dvd_mul (dvd_refl p) (dvd_trans hpq hq_dvd_rest)))
            exact hgen _ hirr_all hsq_prod
          have hpair_E : (normFactors.map fun ni => (M.polyToF ni).map (AdjoinRoot.of (M.polyToF m))).Pairwise IsCoprime := by
            have hmp : (normFactors.map fun ni => (M.polyToF ni).map (AdjoinRoot.of (M.polyToF m))) =
                (normFactors.map M.polyToF).map (Polynomial.map (AdjoinRoot.of (M.polyToF m))) := by
              rw [List.map_map]; rfl
            rw [hmp]
            exact hpair_nf.map _ (fun _ _ h => h.map (Polynomial.mapRingHom (AdjoinRoot.of (M.polyToF m))))
          have hfs_dvd_N : ME.polyToF fs ∣ (normFactors.map fun ni =>
              (M.polyToF ni).map (AdjoinRoot.of (M.polyToF m))).prod := by
            have hmp : (normFactors.map fun ni => (M.polyToF ni).map (AdjoinRoot.of (M.polyToF m))) =
                (normFactors.map M.polyToF).map (Polynomial.map (AdjoinRoot.of (M.polyToF m))) := by
              rw [List.map_map]; rfl
            rw [hmp, ← Polynomial.map_list_prod, hnf_prod']
            exact dvd_algPolyNorm ι hm_mon hN_map
          have hfs_sqf : Squarefree (ME.polyToF fs) := by
            -- `fs = ft(Y - s*α)` is separable since `ft` is separable!
            have hsep : (ME.polyToF fs).Separable := by
              rw [hfs_eq]
              set cS : AdjoinRoot (M.polyToF m) := (s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)
              have hderiv : Polynomial.derivative ((ME.polyToF ft).comp (Polynomial.X - Polynomial.C cS)) =
                  (Polynomial.derivative (ME.polyToF ft)).comp (Polynomial.X - Polynomial.C cS) := by
                rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
                  Polynomial.derivative_C, sub_zero, one_mul]
              obtain ⟨u, v, huv⟩ := hft_sep
              refine ⟨u.comp (Polynomial.X - Polynomial.C cS), v.comp (Polynomial.X - Polynomial.C cS), ?_⟩
              rw [hderiv, ← Polynomial.mul_comp, ← Polynomial.mul_comp, ← Polynomial.add_comp, huv,
                Polynomial.one_comp]
            exact hsep.squarefree
          set gs := normFactors.map fun ni => ME.polyToF (polyGcd (extField K m) fs (ni.map (polyC K)))
          have hgs_prod : gs.prod = ME.polyToF fs := by
            apply prod_gcd_eq_of_dvd_prod _ _ hfs_mon hfs_sqf hpair_E hfs_dvd_N gs (by simp [gs])
            intro i hi
            have hi' : i < normFactors.length := by simpa using hi
            have hni_v := (hnf_mem normFactors[i] (List.getElem_mem hi')).1
            have ⟨hniE_v, hniE_eq⟩ := M.extPolyToF_map_polyC hm_v hni_v
            have ⟨_, hg_fs, hg_ni, hg_max, hg_mon_fn⟩ := ME.polyGcd_spec hfs_v hniE_v
            simp only [gs, List.getElem_map]
            rw [hniE_eq] at hg_ni hg_max
            exact ⟨hg_mon_fn (Or.inl hfs_mon.ne_zero), hg_fs, hg_ni, hg_max⟩
          -- Dropping degree-0 factors (which are monic, hence `= 1`) doesn't change the product,
          -- and shifting each factor by `Y + s*α` shifts the product `fs` back to `ft`!
          have hfilt_prod : ((normFactors.filterMap fun ni =>
              let g := polyGcd (extField K m) fs (ni.map (polyC K))
              if polyDeg (extField K m) g ≥ 1 then
                some (polyMonic (extField K m) (polyComp (extField K m) g shiftBack))
              else none).map ME.polyToF).prod =
              (gs.map fun p => p.comp (Polynomial.X + Polynomial.C
                ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))).prod := by
            have hgen : ∀ l : List (Poly α), (∀ ni ∈ l, M.PolyValid ni) →
                ((l.filterMap fun ni =>
                  let g := polyGcd (extField K m) fs (ni.map (polyC K))
                  if polyDeg (extField K m) g ≥ 1 then
                    some (polyMonic (extField K m) (polyComp (extField K m) g shiftBack))
                  else none).map ME.polyToF).prod =
                ((l.map fun ni => ME.polyToF (polyGcd (extField K m) fs (ni.map (polyC K)))).map
                  fun p => p.comp (Polynomial.X + Polynomial.C
                    ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))).prod := by
              intro l hl
              induction l with
              | nil => simp
              | cons ni rest ih =>
                  have hni_v := hl ni (by simp)
                  have ⟨hniE_v, _⟩ := M.extPolyToF_map_polyC hm_v hni_v
                  set g := polyGcd (extField K m) fs (ni.map (polyC K))
                  have ⟨hg_v, _, _, _, hg_mon_fn⟩ := ME.polyGcd_spec hfs_v hniE_v
                  have hg_mon := hg_mon_fn (Or.inl hfs_mon.ne_zero)
                  simp only [List.filterMap_cons, List.map_cons, List.prod_cons]
                  split_ifs with hdeg_ge
                  · simp only [List.map_cons, List.prod_cons]
                    have hgc_v := ME.polyValid_comp hg_v hsb_v
                    have hgc_eq : ME.polyToF (polyComp (extField K m) g shiftBack) =
                        (ME.polyToF g).comp (Polynomial.X + Polynomial.C
                          ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))) := by
                      rw [ME.polyToF_comp hg_v hsb_v, hsb_eq]
                    have hgc_mon : (ME.polyToF (polyComp (extField K m) g shiftBack)).Monic := by
                      rw [hgc_eq]; exact hg_mon.comp (Polynomial.monic_X_add_C _)
                        (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
                    rw [(ME.polyToF_monic hgc_v hgc_mon.ne_zero).1, hgc_mon.leadingCoeff, inv_one,
                      map_one, one_mul, hgc_eq, ih (fun x hx => hl x (by simp [hx]))]
                  · have hdeg0 : (ME.polyToF g).natDegree = 0 := by
                      rw [ME.polyToF_natDegree hg_v]
                      change polyDeg (extField K m) (polyGcd (extField K m) fs (ni.map (polyC K))) = 0
                      omega
                    have hg1 : ME.polyToF g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon hdeg0
                    rw [hg1, Polynomial.one_comp, one_mul, ih (fun x hx => hl x (by simp [hx]))]
            exact hgen normFactors (fun ni hni => (hnf_mem ni hni).1)
          rw [hfilt_prod]
          have hcomp_prod : ∀ l : List (Polynomial (AdjoinRoot (M.polyToF m))),
              (l.map fun p => p.comp (Polynomial.X + Polynomial.C
                ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)))).prod =
              l.prod.comp (Polynomial.X + Polynomial.C
                ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))) := by
            intro l; induction l with
            | nil => simp
            | cons p rest ih => rw [List.map_cons, List.prod_cons, List.prod_cons, Polynomial.mul_comp, ih]
          rw [hcomp_prod, hgs_prod, hfs_eq, hcomp_aut']

end CompFieldModel

end FODecide.FinFields
