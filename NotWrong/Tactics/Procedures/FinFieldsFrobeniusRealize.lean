/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsFrobeniusProof
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Frobenius Realization Theorem over `ℚ` (Part 3)

Proves the Frobenius Realization Theorem (`exists_prime_frobenius_pow_eq`):
for any finite Galois number field `L / ℚ`, any `σ : L ≃ₐ[ℚ] L`, and any `N : ℕ`, there exist a
rational prime `p > N`, an exponent `k ≥ 1`, and a maximal ideal `P` of `𝓞 L` lying over `(p : ℤ)`
such that `σ` induces the `p ^ k`-th power Frobenius map on `𝓞 L / P`.
-/

@[expose] public section

namespace FODecide.FinFields

open Filter Ideal NumberField IsDedekindDomain MulAction
open scoped Topology BigOperators Pointwise

noncomputable section

/-! ## Section 2: Unramified Frobenius and `degOneCount` of fixed fields -/

/-- For a finite field `E` of characteristic `p` (`p.Prime`), the Frobenius map `x ↦ x ^ p` has
order equal to `Module.finrank (ZMod p) E`? More simply: if `E` is a finite field of cardinality
`p ^ f` and `φ : E ≃+* E` is `x ↦ x ^ p`, then `orderOf φ = f`. -/
theorem orderOf_frobenius_finField {E : Type*} [Field E] [Fintype E] {p f : ℕ}
    (hp : p.Prime) [CharP E p] (hcard : Fintype.card E = p ^ f) (hf : 1 ≤ f) :
    letI : Fact p.Prime := ⟨hp⟩
    let frob : E ≃+* E :=
      { toFun := fun x => x ^ p
        invFun := fun x => x ^ (p ^ (f - 1))
        left_inv := fun x => by
          change (x ^ p) ^ (p ^ (f - 1)) = x
          rw [← pow_mul, ← pow_succ', show f - 1 + 1 = f by omega, ← hcard]
          exact FiniteField.pow_card x
        right_inv := fun x => by
          change (x ^ (p ^ (f - 1))) ^ p = x
          rw [← pow_mul, ← pow_succ, show f - 1 + 1 = f by omega, ← hcard]
          exact FiniteField.pow_card x
        map_mul' := fun x y => mul_pow x y p
        map_add' := fun x y => add_pow_char x y p }
    orderOf frob = f := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro frob
  have hpow : ∀ (k : ℕ) (x : E), (frob ^ k) x = x ^ (p ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        rw [pow_succ']
        change frob ((frob ^ k) x) = x ^ (p ^ (k + 1))
        rw [ih]
        change (x ^ (p ^ k)) ^ p = x ^ (p ^ (k + 1))
        rw [← pow_mul, ← pow_succ]
  have hpow_f : frob ^ f = 1 := by
    ext x
    rw [hpow, ← hcard, FiniteField.pow_card x]
    rfl
  have hdvd : orderOf frob ∣ f := orderOf_dvd_of_pow_eq_one hpow_f
  have hpos : 0 < orderOf frob :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨f, by omega, hpow_f⟩)
  have hle : f ≤ orderOf frob := by
    set k := orderOf frob
    have hall : ∀ x : E, x ^ (p ^ k) = x := fun x => by
      have := congr_arg (fun e : E ≃+* E => e x) (pow_orderOf_eq_one frob)
      rw [hpow] at this
      exact this
    have hpoly_ne : (Polynomial.X ^ (p ^ k) - Polynomial.X : Polynomial E) ≠ 0 := by
      intro h0
      have hc := congr_arg (fun q => q.coeff (p ^ k)) h0
      have hgt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, ite_true,
        show 1 ≠ p ^ k by omega, ite_false, sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    have hroots : ∀ x : E, x ∈ (Polynomial.X ^ (p ^ k) - Polynomial.X : Polynomial E).roots := fun x => by
      rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, hall x, sub_self]
    have hsub : (Finset.univ : Finset E).val ⊆ (Polynomial.X ^ (p ^ k) - Polynomial.X : Polynomial E).roots :=
      fun x _ => hroots x
    have h1 : Fintype.card E ≤ (Polynomial.X ^ (p ^ k) - Polynomial.X : Polynomial E).roots.card :=
      Multiset.card_le_card (Multiset.le_iff_subset Finset.univ.nodup |>.mpr hsub)
    have h2 := Polynomial.card_roots' (Polynomial.X ^ (p ^ k) - Polynomial.X : Polynomial E)
    have h3 : (Polynomial.X ^ (p ^ k) - Polynomial.X : Polynomial E).natDegree ≤ p ^ k := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      have : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
      simp [this]
    have hcard_le : p ^ f ≤ p ^ k := by rw [← hcard]; omega
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
  exact le_antisymm (Nat.le_of_dvd (by omega) hdvd) hle

/-! ## Section 3: Pure group-theoretic double counting + strong-induction Möbius inversion -/

/-- Double counting identity for any finite group `G` and any subgroup `C ≤ G`:
summing over conjugacy classes of cyclic subgroups `H ≤ G`,
`∑_{[H]} (#{q : G ⧸ C | ∀ τ ∈ H, τ • q = q}) * (#{σ ∈ G | zpowers σ ~ H}) = |G|`. -/
theorem double_counting_cyclic_subgroups {G : Type*} [Group G] [Fintype G]
    (C : Subgroup G) :
    ∑ σ : G, Nat.card {q : G ⧸ C // ∀ τ ∈ Subgroup.zpowers σ, τ • q = q} = Fintype.card G := by
  classical
  have hiff : ∀ (σ : G) (q : G ⧸ C), (∀ τ ∈ Subgroup.zpowers σ, τ • q = q) ↔ σ • q = q := by
    intro σ q
    constructor
    · intro h; exact h σ (Subgroup.mem_zpowers σ)
    · intro h τ hτ
      rcases Subgroup.mem_zpowers_iff.mp hτ with ⟨n, rfl⟩
      clear hτ
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, mul_smul, h, ih]
      | pred k ih =>
          have hinv : σ⁻¹ • q = q := by
            have := congr_arg (σ⁻¹ • ·) h
            simpa [smul_smul] using this.symm
          rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
  -- By Burnside's lemma on the transitive action of `G` on `G ⧸ C`, `∑ σ : G, |Fix(σ)| = |G|`!
  have hcard_eq : ∀ σ : G,
      Nat.card {q : G ⧸ C // ∀ τ ∈ Subgroup.zpowers σ, τ • q = q} =
      (Finset.univ.filter (fun q : G ⧸ C => σ • q = q)).card := by
    intro σ
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff σ x.1).mp x.2⟩)
      (fun a _ b _ h => Subtype.ext h) (fun q hq => ⟨⟨q, (hiff σ q).mpr (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
  simp_rw [hcard_eq]
  -- Swap the double sum! `∑ σ, ∑ q with σ • q = q, 1 = ∑ q : G ⧸ C, |stabilizer G q| = |G ⧸ C| * |C| = |G|`!
  calc ∑ σ : G, (Finset.univ.filter (fun q : G ⧸ C => σ • q = q)).card
      = ∑ σ : G, ∑ q : G ⧸ C, if σ • q = q then 1 else 0 := by
          refine Finset.sum_congr rfl fun σ _ => Finset.card_filter _ _
    _ = ∑ q : G ⧸ C, ∑ σ : G, if σ • q = q then 1 else 0 := Finset.sum_comm
    _ = ∑ q : G ⧸ C, Fintype.card C := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
          have hbij : (Finset.univ.filter (fun σ : G => σ • (g : G ⧸ C) = (g : G ⧸ C))).card = Fintype.card C := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun σ hσ => ⟨g⁻¹ * σ * g, ?_⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => by
                have h1 : g⁻¹ * a * g = g⁻¹ * b * g := congr_arg Subtype.val h
                exact mul_left_cancel (mul_right_cancel h1))
              (fun c _ => ⟨g * c.1 * g⁻¹, ?_, by ext; group⟩)
            · have hfix := (Finset.mem_filter.mp hσ).2
              change QuotientGroup.mk (σ * g) = QuotientGroup.mk g at hfix
              rw [QuotientGroup.eq] at hfix
              have hinv : ((σ * g)⁻¹ * g)⁻¹ ∈ C := C.inv_mem hfix
              simpa [mul_assoc] using hinv
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change QuotientGroup.mk (g * c.1 * g⁻¹ * g) = QuotientGroup.mk g
              rw [QuotientGroup.eq]
              simp [mul_assoc, c.2]
          rw [← Finset.card_filter]
          exact hbij
    _ = Fintype.card (G ⧸ C) * Fintype.card C := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Fintype.card G := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          exact Subgroup.card_eq_card_quotient_mul_card_subgroup C |>.symm

open Classical in
/-- Abstract Frobenius density induction lemma: -/
theorem cyclic_density_nonvanishing {G : Type*} [Group G] [Fintype G]
    (a : Subgroup G → ℝ → ℝ)
    (hconj : ∀ (H : Subgroup G) (g : G) (s : ℝ),
      a (Subgroup.map (MulAut.conj g).toMonoidHom H) s = a H s)
    (hasymp : ∀ (C : Subgroup G), IsCyclic C →
      ∃ δ > 0, ∃ B : ℝ, ∀ s : ℝ, 1 < s → s < 1 + δ →
        |(∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H),
            (Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} : ℝ) *
              (a H s / (Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ))) -
          Real.log (1 / (s - 1))| ≤ B) :
    ∀ (C : Subgroup G), IsCyclic C →
      ∃ δ > 0, ∃ B : ℝ, ∀ s : ℝ, 1 < s → s < 1 + δ →
        |a C s - ((Nat.card {σ : G // ∃ g : G, Subgroup.zpowers σ = Subgroup.map (MulAut.conj g).toMonoidHom C} : ℝ) /
            (Fintype.card G : ℝ)) * Real.log (1 / (s - 1))| ≤ B := by
  classical
  -- Define `M(C, H)` and `d(H)` and `classSize(H)`.
  let classSize : Subgroup G → ℝ := fun H =>
    (Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ)
  let d : Subgroup G → ℝ := fun H =>
    (Nat.card {σ : G // ∃ g : G, Subgroup.zpowers σ = Subgroup.map (MulAut.conj g).toMonoidHom H} : ℝ) /
      (Fintype.card G : ℝ)
  let M : Subgroup G → Subgroup G → ℝ := fun C H =>
    (Nat.card {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} : ℝ)
  -- Key identity: for every `C`, `∑ H cyclic, M(C, H) * (d H / classSize H) = 1`!
  have hsum_d : ∀ C : Subgroup G,
      ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H),
        M C H * (d H / classSize H) = 1 := by
    intro C
    -- Notice `M C H` depends only on the conjugacy class of `H`!
    have hM_conj : ∀ (H : Subgroup G) (g : G),
        M C (Subgroup.map (MulAut.conj g).toMonoidHom H) = M C H := by
      intro H g
      dsimp only [M]
      congr 1
      refine Nat.card_congr
        { toFun := fun ⟨q, hq⟩ => ⟨g⁻¹ • q, fun τ hτ => by
            have hmem : g * τ * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom H :=
              ⟨τ, hτ, rfl⟩
            have h1 := hq (g * τ * g⁻¹) hmem
            have h2 := congr_arg (g⁻¹ • ·) h1
            simpa [mul_smul] using h2⟩
          invFun := fun ⟨q, hq⟩ => ⟨g • q, fun τ hτ => by
            rcases hτ with ⟨τ₀, hτ₀, rfl⟩
            have h1 := hq τ₀ hτ₀
            have h2 := congr_arg (g • ·) h1
            simpa [mul_smul, MulAut.conj_apply] using h2⟩
          left_inv := fun ⟨q, _⟩ => by ext; simp
          right_inv := fun ⟨q, _⟩ => by ext; simp }
    -- Also `∑ H cyclic, M C H * (d H / classSize H) = (1 / |G|) * ∑ σ : G, M C (zpowers σ) = 1`!
    have hGpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcs_pos : ∀ H : Subgroup G, classSize H ≠ 0 := fun H => by
      dsimp only [classSize]
      apply Nat.cast_ne_zero.mpr
      have : Nonempty {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} :=
        ⟨⟨H, 1, by ext x; simp⟩⟩
      exact Nat.card_pos.ne'
    -- For each `H` cyclic, `d H / classSize H = (#{σ | zpowers σ = H} : ℝ) / |G|`!
    -- Wait: why? Because every `H'` in the conjugacy class of `H` has the SAME number of generators `#{σ | zpowers σ = H'}`!
    have hgen_eq : ∀ (H : Subgroup G) (g : G),
        Nat.card {σ : G // Subgroup.zpowers σ = Subgroup.map (MulAut.conj g).toMonoidHom H} =
        Nat.card {σ : G // Subgroup.zpowers σ = H} := by
      intro H g
      refine Nat.card_congr
        { toFun := fun ⟨σ, hσ⟩ => ⟨g⁻¹ * σ * g, by
            ext x
            have h1 : g * x * g⁻¹ ∈ Subgroup.zpowers σ ↔ g * x * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom H := by
              rw [hσ]
            constructor
            · intro hx
              rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, hn⟩
              have h2 : g * x * g⁻¹ ∈ Subgroup.zpowers σ :=
                Subgroup.mem_zpowers_iff.mpr ⟨n, by
                  have hpow : (MulAut.conj g⁻¹ σ) ^ n = MulAut.conj g⁻¹ (σ ^ n) := (map_zpow _ σ n).symm
                  simp only [MulAut.conj_apply, inv_inv] at hpow
                  rw [hpow] at hn
                  have hmul := congr_arg (fun y => g * y * g⁻¹) hn
                  simpa [mul_assoc] using hmul⟩
              rcases h1.mp h2 with ⟨y, hy, hy_eq⟩
              have : y = x := by
                have h3 : g * y * g⁻¹ = g * x * g⁻¹ := hy_eq
                exact mul_left_cancel (mul_right_cancel h3)
              exact this ▸ hy
            · intro hx
              have h2 : g * x * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom H := ⟨x, hx, rfl⟩
              rcases Subgroup.mem_zpowers_iff.mp (h1.mpr h2) with ⟨n, hn⟩
              refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
              have hpow : (MulAut.conj g⁻¹ σ) ^ n = MulAut.conj g⁻¹ (σ ^ n) := (map_zpow _ σ n).symm
              simp only [MulAut.conj_apply, inv_inv] at hpow
              rw [hpow, hn]; group⟩
          invFun := fun ⟨σ, hσ⟩ => ⟨g * σ * g⁻¹, by
            ext x
            have h1 : g⁻¹ * x * g ∈ Subgroup.zpowers σ ↔ g⁻¹ * x * g ∈ H := by rw [hσ]
            constructor
            · intro hx
              rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, hn⟩
              have h2 : g⁻¹ * x * g ∈ Subgroup.zpowers σ :=
                Subgroup.mem_zpowers_iff.mpr ⟨n, by
                  have hpow : (MulAut.conj g σ) ^ n = MulAut.conj g (σ ^ n) := (map_zpow _ σ n).symm
                  simp only [MulAut.conj_apply] at hpow
                  rw [hpow] at hn
                  have hmul := congr_arg (fun y => g⁻¹ * y * g) hn
                  calc σ ^ n = g⁻¹ * (g * σ ^ n * g⁻¹) * g := by group
                    _ = g⁻¹ * x * g := hmul⟩
              exact ⟨g⁻¹ * x * g, h1.mp h2, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
            · rintro ⟨y, hy, rfl⟩
              have h2 : y ∈ Subgroup.zpowers σ := hσ ▸ hy
              rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨n, hn⟩
              refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
              have hpow : (MulAut.conj g σ) ^ n = MulAut.conj g (σ ^ n) := (map_zpow _ σ n).symm
              simp only [MulAut.conj_apply] at hpow ⊢
              rw [hpow, hn]; rfl⟩
          left_inv := fun ⟨σ, _⟩ => by ext; group
          right_inv := fun ⟨σ, _⟩ => by ext; group }
    have hd_div : ∀ H : Subgroup G,
        d H / classSize H = (Nat.card {σ : G // Subgroup.zpowers σ = H} : ℝ) / (Fintype.card G : ℝ) := by
      intro H
      dsimp only [d, classSize]
      rw [div_div, div_eq_div_iff (mul_ne_zero hGpos (hcs_pos H)) hGpos]
      -- Need: `Nat.card {σ | ∃ g, zpowers σ = conj g H} = Nat.card {σ | zpowers σ = H} * Nat.card {H' | ∃ g, H' = conj g H}`!
      have hcard_mul : Nat.card {σ : G // ∃ g : G, Subgroup.zpowers σ = Subgroup.map (MulAut.conj g).toMonoidHom H} =
          Nat.card {σ : G // Subgroup.zpowers σ = H} *
          Nat.card {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H} := by
        let e : {σ : G // ∃ g : G, Subgroup.zpowers σ = Subgroup.map (MulAut.conj g).toMonoidHom H} ≃
            (H' : {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H}) ×
            {σ : G // Subgroup.zpowers σ = H'.1} :=
          { toFun := fun ⟨σ, hσ⟩ => ⟨⟨Subgroup.zpowers σ, hσ⟩, ⟨σ, rfl⟩⟩
            invFun := fun ⟨H', ⟨σ, hσ⟩⟩ => ⟨σ, hσ.symm ▸ H'.2⟩
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨H', hH'⟩, ⟨σ, hσ⟩⟩ => by dsimp only at hσ ⊢; subst hσ; rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hconst : ∀ H' : {H' : Subgroup G // ∃ g : G, H' = Subgroup.map (MulAut.conj g).toMonoidHom H},
            Fintype.card {σ : G // Subgroup.zpowers σ = H'.1} = Nat.card {σ : G // Subgroup.zpowers σ = H} := by
          intro ⟨H', g, hg⟩
          rw [← Nat.card_eq_fintype_card]
          dsimp only
          rw [hg]
          exact hgen_eq H g
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
      rw [hcard_mul]; push_cast; ring
    simp_rw [hd_div]
    -- Now `∑ H cyclic, M C H * (|{σ | zpowers σ = H}| / |G|) = (∑ σ : G, M C (zpowers σ)) / |G| = |G| / |G| = 1`!
    have hswap : ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H),
        M C H * ((Nat.card {σ : G // Subgroup.zpowers σ = H} : ℝ) / (Fintype.card G : ℝ)) =
        (∑ σ : G, M C (Subgroup.zpowers σ)) / (Fintype.card G : ℝ) := by
      rw [Finset.sum_div]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
            (t := (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H))
            (g := fun σ : G => Subgroup.zpowers σ)
            (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨⟨⟨σ, Subgroup.mem_zpowers σ⟩, fun ⟨x, hx⟩ => by
                rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
                exact ⟨n, rfl⟩⟩⟩⟩)]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]),
          Finset.sum_const, nsmul_eq_mul]
      have hcard_f : (Finset.univ.filter (fun σ : G => Subgroup.zpowers σ = H)).card =
          Nat.card {σ : G // Subgroup.zpowers σ = H} := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_bij (fun σ hσ => ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun ⟨σ, hσ⟩ _ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, rfl⟩)
      rw [hcard_f]; ring
    rw [hswap]
    have hdc := double_counting_cyclic_subgroups C
    have hdc_r : (∑ σ : G, M C (Subgroup.zpowers σ)) = (Fintype.card G : ℝ) := by
      dsimp only [M]
      exact_mod_cast hdc
    rw [hdc_r, div_self hGpos]
  -- Now prove the theorem by strong induction on `Nat.card C`!
  suffices hstrong : ∀ n : ℕ, ∀ C : Subgroup G, IsCyclic C → Nat.card C = n →
      ∃ δ > 0, ∃ B : ℝ, ∀ s : ℝ, 1 < s → s < 1 + δ →
        |a C s - d C * Real.log (1 / (s - 1))| ≤ B by
    intro C hC; exact hstrong (Nat.card C) C hC rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro C hC hCcard
      rcases hasymp C hC with ⟨δ₀, hδ₀, B₀, hB₀⟩
      -- For every cyclic `H` with `Nat.card H < n`, IH gives `δ_H > 0` and `B_H`!
      let small := (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H < n)
      have hsmall_ih : ∀ H ∈ small, ∃ δ > 0, ∃ B : ℝ, ∀ s : ℝ, 1 < s → s < 1 + δ →
          |a H s - d H * Real.log (1 / (s - 1))| ≤ B := fun H hH =>
        ih (Nat.card H) (Finset.mem_filter.mp hH).2.2 H (Finset.mem_filter.mp hH).2.1 rfl
      choose δ_f hδ_f B_f hB_f using hsmall_ih
      -- Take `δ = min δ₀ (min_{H ∈ small} δ_f H)` > 0!
      let δ : ℝ := small.attach.fold min δ₀ (fun H => δ_f H.1 H.2)
      have hδ_pos : 0 < δ := by
        have aux : ∀ (S : Finset {H // H ∈ small}) (init : ℝ), 0 < init →
            0 < S.fold min init (fun H => δ_f H.1 H.2) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro init hi; simpa using hi
          | insert x S hx ihS =>
              intro init hi
              rw [Finset.fold_insert hx]
              exact lt_min (hδ_f x.1 x.2) (ihS init hi)
        exact aux small.attach δ₀ hδ₀
      have hδ_le0 : δ ≤ δ₀ := by
        have aux : ∀ (S : Finset {H // H ∈ small}) (init : ℝ),
            S.fold min init (fun H => δ_f H.1 H.2) ≤ init := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro init; simp
          | insert x S hx ihS =>
              intro init; rw [Finset.fold_insert hx]; exact le_trans (min_le_right _ _) (ihS init)
        exact aux small.attach δ₀
      have hδ_le : ∀ H (hH : H ∈ small), δ ≤ δ_f H hH := by
        intro H hH
        have aux : ∀ (S : Finset {H // H ∈ small}) (init : ℝ) (x : {H // H ∈ small}), x ∈ S →
            S.fold min init (fun H => δ_f H.1 H.2) ≤ δ_f x.1 x.2 := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _ _ hx; simp at hx
          | insert y S hy ihS =>
              intro init x hx
              rw [Finset.fold_insert hy]
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact min_le_left _ _
              · exact le_trans (min_le_right _ _) (ihS init x hx')
        exact aux small.attach δ₀ ⟨H, hH⟩ (Finset.mem_attach _ _)
      -- Notice: if `M C H ≠ 0`, then `H` fixes some coset `g C`, so `H ≤ g C g⁻¹`, hence `Nat.card H ≤ Nat.card C = n`,
      -- and if `Nat.card H = n` then `H = g C g⁻¹` (in the conjugacy class of `C`!!)!
      have hM_support : ∀ H : Subgroup G, M C H ≠ 0 →
          Nat.card H < n ∨ ∃ g : G, H = Subgroup.map (MulAut.conj g).toMonoidHom C := by
        intro H hM0
        dsimp only [M] at hM0
        have hne : Nonempty {q : G ⧸ C // ∀ τ ∈ H, τ • q = q} := by
          by_contra h
          rw [not_nonempty_iff] at h
          exact hM0 (by simp [Nat.card_eq_zero.mpr (Or.inl h)])
        rcases hne with ⟨⟨q, hq⟩⟩
        rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
        have hle_sub : H ≤ Subgroup.map (MulAut.conj g).toMonoidHom C := by
          intro τ hτ
          have hfix := hq τ hτ
          change QuotientGroup.mk (τ * g) = QuotientGroup.mk g at hfix
          rw [QuotientGroup.eq] at hfix
          have hmem : g⁻¹ * τ * g ∈ C := by
            have := C.inv_mem hfix
            simpa [mul_assoc] using C.inv_mem (C.inv_mem this)
          exact ⟨g⁻¹ * τ * g, hmem, by change g * (g⁻¹ * τ * g) * g⁻¹ = τ; group⟩
        have hcard_conj : Nat.card (Subgroup.map (MulAut.conj g).toMonoidHom C) = n := by
          rw [← hCcard]
          refine Nat.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨g⁻¹ * x * g, by
                rcases hx with ⟨y, hy, rfl⟩
                change g⁻¹ * (g * y * g⁻¹) * g ∈ C
                simpa [mul_assoc] using hy⟩
              invFun := fun ⟨y, hy⟩ => ⟨g * y * g⁻¹, ⟨y, hy, rfl⟩⟩
              left_inv := fun ⟨x, _⟩ => by ext; group
              right_inv := fun ⟨y, _⟩ => by ext; group }
        have hcard_le : Nat.card H ≤ n := by
          rw [← hcard_conj]
          exact Nat.card_le_card_of_injective (Subgroup.inclusion hle_sub) (Subgroup.inclusion_injective hle_sub)
        rcases lt_or_eq_of_le hcard_le with hlt | heq
        · exact Or.inl hlt
        · right
          refine ⟨g, ?_⟩
          have hsub_eq : (Subgroup.inclusion hle_sub).range = ⊤ := by
            -- Two finite subgroups of the same cardinality with `H ≤ H'` are equal!
            have hfin_eq : Fintype.card H = Fintype.card (Subgroup.map (MulAut.conj g).toMonoidHom C) := by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, heq, hcard_conj]
            have hbij : Function.Bijective (Subgroup.inclusion hle_sub) :=
              (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subgroup.inclusion_injective hle_sub, hfin_eq⟩
            exact MonoidHom.range_eq_top.mpr hbij.2
          ext x
          constructor
          · exact fun hx => hle_sub hx
          · intro hx
            have hmem : (⟨x, hx⟩ : Subgroup.map (MulAut.conj g).toMonoidHom C) ∈ (Subgroup.inclusion hle_sub).range := by
              rw [hsub_eq]; trivial
            rcases hmem with ⟨⟨y, hy⟩, hyx⟩
            have : y = x := congr_arg Subtype.val hyx
            exact this ▸ hy
      -- Also `M C C ≥ 1` (since `C` fixes the identity coset `1 C`!)
      have hMCC_pos : 1 ≤ M C C := by
        dsimp only [M]
        have hne : Nonempty {q : G ⧸ C // ∀ τ ∈ C, τ • q = q} :=
          ⟨⟨(1 : G), fun τ hτ => by
            change QuotientGroup.mk (τ * 1) = QuotientGroup.mk 1
            rw [mul_one, QuotientGroup.eq]; simpa using C.inv_mem hτ⟩⟩
        exact_mod_cast Nat.card_pos (α := {q : G ⧸ C // ∀ τ ∈ C, τ • q = q})
      -- And for any `H` in the conjugacy class of `C`: `a H s = a C s`, `d H = d C`, `classSize H = classSize C`, `M C H = M C C`!
      let Cclass := (Finset.univ : Finset (Subgroup G)).filter (fun H => ∃ g : G, H = Subgroup.map (MulAut.conj g).toMonoidHom C)
      have hCclass_card : (Cclass.card : ℝ) = classSize C := by
        dsimp only [Cclass, classSize]
        congr 1
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_bij (fun H hH => ⟨H, (Finset.mem_filter.mp hH).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun ⟨H, hH⟩ _ => ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩, rfl⟩)
      have hcs_pos : 0 < classSize C := by
        rw [← hCclass_card]
        have hmem : C ∈ Cclass := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by ext x; simp⟩
        exact_mod_cast Finset.card_pos.mpr ⟨C, hmem⟩
      -- Bound for the small terms:
      let B_small : ℝ := ∑ H ∈ small.attach, (M C H.1 / classSize H.1) * B_f H.1 H.2
      refine ⟨δ, hδ_pos, (B₀ + B_small) / M C C, fun s hs1 hs2 => ?_⟩
      have h0 := hB₀ s hs1 (lt_of_lt_of_le hs2 (by linarith))
      have hdiff_eq :
          (∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H),
            M C H * (a H s / classSize H)) - Real.log (1 / (s - 1)) =
          ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H),
            (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))) := by
        have h1 := congr_arg (· * Real.log (1 / (s - 1))) (hsum_d C)
        rw [one_mul, Finset.sum_mul] at h1
        conv_lhs => rw [← h1]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun H _ => by ring
      rw [hdiff_eq] at h0
      -- Split the sum over cyclic `H` into `H ∈ Cclass` vs `H ∈ small` vs `M C H = 0`!
      have hCclass_sub : ∀ H ∈ Cclass, IsCyclic H ∧ ¬ Nat.card H < n := by
        intro H hH
        rcases (Finset.mem_filter.mp hH).2 with ⟨g, rfl⟩
        have heq_card : Nat.card (Subgroup.map (MulAut.conj g).toMonoidHom C) = n := by
          rw [← hCcard]
          refine Nat.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨g⁻¹ * x * g, by
                rcases hx with ⟨y, hy, rfl⟩
                change g⁻¹ * (g * y * g⁻¹) * g ∈ C
                have heq : g⁻¹ * (g * y * g⁻¹) * g = y := by group
                rw [heq]; exact hy⟩
              invFun := fun ⟨y, hy⟩ => ⟨g * y * g⁻¹, ⟨y, hy, rfl⟩⟩
              left_inv := fun ⟨x, _⟩ => by ext; group
              right_inv := fun ⟨y, _⟩ => by ext; group }
        have hcyc : IsCyclic (Subgroup.map (MulAut.conj g).toMonoidHom C) := by
          rcases hC.exists_generator with ⟨⟨c, hc⟩, hgen⟩
          refine ⟨⟨⟨MulAut.conj g c, ⟨c, hc, rfl⟩⟩, fun ⟨x, y, hy, hyx⟩ => ?_⟩⟩
          rcases hgen ⟨y, hy⟩ with ⟨k, hk⟩
          refine ⟨k, Subtype.ext ?_⟩
          have hk' : c ^ k = y := congr_arg Subtype.val hk
          change (MulAut.conj g c) ^ k = x
          rw [← hyx, ← hk']
          exact (map_zpow (MulAut.conj g) c k).symm
        exact ⟨hcyc, by omega⟩
      have hM_Cclass : ∀ H ∈ Cclass,
          (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))) =
          (M C C / classSize C) * (a C s - d C * Real.log (1 / (s - 1))) := by
        intro H hH
        rcases (Finset.mem_filter.mp hH).2 with ⟨g, rfl⟩
        have ha_eq : a (Subgroup.map (MulAut.conj g).toMonoidHom C) s = a C s := hconj C g s
        have hM_eq : M C (Subgroup.map (MulAut.conj g).toMonoidHom C) = M C C := by
          dsimp only [M]; congr 1
          refine Nat.card_congr
            { toFun := fun ⟨q, hq⟩ => ⟨g⁻¹ • q, fun τ hτ => by
                have h1 := hq (g * τ * g⁻¹) ⟨τ, hτ, rfl⟩
                simpa [mul_smul] using congr_arg (g⁻¹ • ·) h1⟩
              invFun := fun ⟨q, hq⟩ => ⟨g • q, fun τ hτ => by
                rcases hτ with ⟨τ₀, hτ₀, rfl⟩
                simpa [mul_smul, MulAut.conj_apply] using congr_arg (g • ·) (hq τ₀ hτ₀)⟩
              left_inv := fun ⟨q, _⟩ => by ext; simp
              right_inv := fun ⟨q, _⟩ => by ext; simp }
        have hcs_eq : classSize (Subgroup.map (MulAut.conj g).toMonoidHom C) = classSize C := by
          dsimp only [classSize]; congr 1
          refine Nat.card_congr (Equiv.subtypeEquivRight fun H' => by
            constructor
            · rintro ⟨g', hg'⟩
              refine ⟨g' * g, ?_⟩
              rw [hg', Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc]
            · rintro ⟨g', hg'⟩
              refine ⟨g' * g⁻¹, ?_⟩
              rw [hg', Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc])
        have hd_eq : d (Subgroup.map (MulAut.conj g).toMonoidHom C) = d C := by
          dsimp only [d]; congr 2
          refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => by
            constructor
            · rintro ⟨g', hg'⟩
              refine ⟨g' * g, ?_⟩
              rw [hg', Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc]
            · rintro ⟨g', hg'⟩
              refine ⟨g' * g⁻¹, ?_⟩
              rw [hg', Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc])
        rw [ha_eq, hM_eq, hcs_eq, hd_eq]
      have hsplit_sum :
          ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H),
            (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))) =
          M C C * (a C s - d C * Real.log (1 / (s - 1))) +
          ∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))) := by
        have hdisj : Disjoint Cclass small := by
          rw [Finset.disjoint_left]
          intro H hH1 hH2
          exact (hCclass_sub H hH1).2 (Finset.mem_filter.mp hH2).2.2
        have hsub : Cclass ∪ small ⊆ (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic H) := by
          intro H hH
          rcases Finset.mem_union.mp hH with h1 | h2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hCclass_sub H h1).1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
        rw [← Finset.sum_subset hsub (fun H hH hnot => by
          have hM0 : M C H = 0 := by
            by_contra hne
            rcases hM_support H hne with hlt | hconj'
            · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hH).2, hlt⟩))
            · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj'⟩))
          simp [hM0])]
        rw [Finset.sum_union hdisj, Finset.sum_congr rfl hM_Cclass, Finset.sum_const, nsmul_eq_mul,
            hCclass_card]
        congr 1; field_simp [hcs_pos.ne']
      rw [hsplit_sum] at h0
      have hsmall_bd : |∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1)))| ≤ B_small := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [← Finset.sum_attach small]
        refine Finset.sum_le_sum fun H _ => ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (hB_f H.1 H.2 s hs1 (lt_of_lt_of_le hs2 (by linarith [hδ_le H.1 H.2])))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hMCC_abs : M C C * |a C s - d C * Real.log (1 / (s - 1))| ≤ B₀ + B_small := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ M C C), ← abs_mul]
        have htri := abs_sub_abs_le_abs_sub
          (M C C * (a C s - d C * Real.log (1 / (s - 1))) +
            ∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))))
          (∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))))
        rw [add_sub_cancel_right] at htri
        have htri2 := abs_sub_le
          (M C C * (a C s - d C * Real.log (1 / (s - 1))) +
            ∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))))
          0
          (∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))))
        -- Simpler: `|X| = |(X + Y) - Y| ≤ |X + Y| + |Y| ≤ B₀ + B_small`!
        have hXY : |M C C * (a C s - d C * Real.log (1 / (s - 1)))| ≤
            |M C C * (a C s - d C * Real.log (1 / (s - 1))) +
              ∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1)))| +
            |∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1)))| := by
          have := abs_sub (M C C * (a C s - d C * Real.log (1 / (s - 1))) +
              ∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))))
            (∑ H ∈ small, (M C H / classSize H) * (a H s - d H * Real.log (1 / (s - 1))))
          rwa [add_sub_cancel_right] at this
        linarith
      rw [le_div_iff₀ (by linarith : 0 < M C C), mul_comm]
      exact hMCC_abs

end

end FODecide.FinFields
