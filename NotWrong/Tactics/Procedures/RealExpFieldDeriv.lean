/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpCofactorDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section

set_option maxHeartbeats 2400000

/-!
# Cofactor Derivations on Finitely Generated Exponential Fields

Given any models `M ↪[ringUnaryLang] N` of `mwAxioms` and any tuple `u : Fin r → N`, let
`C := (embRingHom hM hN ι).fieldRange` and
`F := Subfield.closure (C.carrier ∪ Set.range u ∪ Set.range (mExp ∘ u))`.

This module proves **`cofactor_deriv_on_expField`**:
either `u` is an `r`-dimensional Khovanskii point over `M`, or there exists a `d < r`, an
embedding `dep : Fin d ↪ Fin r`, and for every `l ∉ Set.range dep` a `FieldDeriv (C.comap F.subtype)`
`D_l` on `F` satisfying:
- `∀ j : Fin r, D_l (mExp (u j)) = mExp (u j) * D_l (u j)`,
- `D_l (u l) ≠ 0`,
- `∀ l' ∉ Set.range dep, l' ≠ l → D_l (u l') = 0`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section CofactorDeriv

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Helper: lift a polynomial over `C = (embRingHom hM hN ι).fieldRange` back to `M`. -/
private lemma lift_mvPoly_from_fieldRange (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {k : ℕ}
    (P : letI := mwField hM; letI := mwField hN;
      MvPolynomial (Fin k) (embRingHom hM hN ι).fieldRange) :
    letI := mwField hM; letI := mwField hN
    ∃ PM : MvPolynomial (Fin k) M,
      MvPolynomial.map (embRingHom hM hN ι) PM =
        MvPolynomial.map (embRingHom hM hN ι).fieldRange.subtype P := by
  classical
  letI := mwField hM; letI := mwField hN
  let C := (embRingHom hM hN ι).fieldRange
  choose coeffM hcoeffM using fun α : Fin k →₀ ℕ => (P.coeff α).2
  let PM : MvPolynomial (Fin k) M := ∑ α ∈ P.support, MvPolynomial.monomial α (coeffM α)
  refine ⟨PM, ?_⟩
  ext α
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  dsimp only [PM]
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, hcoeffM α]; rfl
    · intro β _ hβα; rw [MvPolynomial.coeff_monomial, if_neg hβα]
    · intro h; exact absurd hα h
  · rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
    have h0 : ∑ x ∈ P.support, (MvPolynomial.monomial x (coeffM x)).coeff α = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        rw [MvPolynomial.coeff_monomial, if_neg (show β ≠ α from fun h => hα (h ▸ hβ))]
    rw [h0, map_zero]

/-- Helper: `expPDerivRing` commutes with `MvPolynomial.map f`. -/
private lemma expPDerivRing_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ℕ) (j : Fin r) (P : MvPolynomial (Fin (r + r)) R) :
    expPDerivRing r j (MvPolynomial.map f P) = MvPolynomial.map f (expPDerivRing r j P) := by
  simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]

/-- Helper: `aeval` on `MvPolynomial.map C.subtype P` agrees with `aeval` on `P` over `C`. -/
private lemma aeval_map_subtype {K : Type*} [Field K] (C : Subfield K) {k : ℕ}
    (v : Fin k → K) (P : MvPolynomial (Fin k) C) :
    MvPolynomial.aeval v (MvPolynomial.map C.subtype P) = MvPolynomial.aeval v P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]; rfl
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih => simp [map_mul, ih]

/-- **General Cofactor Derivation Dichotomy on Finitely Generated Exponential Fields**:
For any field `K`, subfield `C : Subfield K`, function `expFn : K → K`, and tuple `u : Fin r → K`,
either there exist `Q : Fin r → MvPolynomial (Fin (r + r)) C` with `Q(u, expFn u) = 0` and
`det J_Q(u) ≠ 0`, or there exist `d < r`, `dep : Fin d ↪ Fin r`, and for every `l ∉ Set.range dep`
a `C`-derivation `D_l` on `F = C(u, expFn u)` satisfying `D_l (expFn (u j)) = expFn (u j) * D_l (u j)`,
`D_l (u l) ≠ 0`, and `D_l (u l') = 0` for all `l' ∉ Set.range dep` with `l' ≠ l`. -/
theorem cofactor_deriv_on_field {K : Type*} [Field K] (C : Subfield K) (expFn : K → K)
    {r : ℕ} (u : Fin r → K) :
    let F : Subfield K := Subfield.closure (C.carrier ∪ Set.range u ∪ Set.range (expFn ∘ u))
    (∃ Q : Fin r → MvPolynomial (Fin (r + r)) C,
      (∀ i : Fin r, aeval (expLiftRing expFn r u) (Q i) = 0) ∧
      (Matrix.of fun i j : Fin r =>
        aeval (expLiftRing expFn r u) (expPDerivRing r j (Q i))).det ≠ 0) ∨
    (∃ (d : ℕ) (_ : d < r) (dep : Fin d ↪ Fin r),
      ∀ l : Fin r, l ∉ Set.range dep →
        ∃ D : FieldDeriv (C.comap F.subtype),
          (∀ j : Fin r,
            D ⟨expFn (u j), Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩ =
              ⟨expFn (u j), Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩ *
              D ⟨u j, Subfield.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))⟩) ∧
          D ⟨u l, Subfield.subset_closure (Or.inl (Or.inr ⟨l, rfl⟩))⟩ ≠ 0 ∧
          (∀ l' : Fin r, l' ∉ Set.range dep → l' ≠ l →
            D ⟨u l', Subfield.subset_closure (Or.inl (Or.inr ⟨l', rfl⟩))⟩ = 0)) := by
  classical
  let F : Subfield K := Subfield.closure (C.carrier ∪ Set.range u ∪ Set.range (expFn ∘ u))
  let ev : MvPolynomial (Fin (r + r)) C →ₐ[C] K := MvPolynomial.aeval (expLiftRing expFn r u)
  let I : Ideal (MvPolynomial (Fin (r + r)) C) := RingHom.ker ev.toRingHom
  let S : Set (Fin r → K) := { v | ∃ P ∈ I, v = fun j => ev (expPDerivRing r j P) }
  let W : Submodule K (Fin r → K) := Submodule.span K S
  -- Pick a maximal linearly independent subset `t ⊆ S` spanning `W`!
  obtain ⟨t, ht_sub, hspan_t, ht_li⟩ := exists_linearIndependent K S
  have ht_fin : Finite t := by
    have hcard : Cardinal.mk t ≤ Module.rank K (Fin r → K) := by
      simpa using ht_li.cardinal_lift_le_rank
    have hlt : Cardinal.mk t < Cardinal.aleph0 :=
      lt_of_le_of_lt hcard (Module.rank_lt_aleph0 K (Fin r → K))
    exact Cardinal.lt_aleph0_iff_finite.mp hlt
  letI : Fintype t := Fintype.ofFinite t
  let d : ℕ := Fintype.card t
  let et : Fin d ≃ t := (Fintype.equivFin t).symm
  have hd_le : d ≤ r := by
    have hli_fin : LinearIndependent K (fun i : Fin d => (et i).1) :=
      ht_li.comp et et.injective
    have hle := hli_fin.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using hle
  -- Choose polynomials `Q_C : Fin d → MvPolynomial (Fin (r + r)) C` in `I` with gradients `(et i).1`!
  have hQ_ex : ∀ i : Fin d, ∃ P ∈ I, (fun j => ev (expPDerivRing r j P)) = (et i).1 := fun i => by
    obtain ⟨P, hPI, hPeq⟩ := ht_sub (et i).2
    exact ⟨P, hPI, hPeq.symm⟩
  choose Q_C hQ_I hQ_grad using hQ_ex
  have hrow_li : LinearIndependent K (fun i : Fin d => fun j : Fin r => ev (expPDerivRing r j (Q_C i))) := by
    have hli_fin : LinearIndependent K (fun i : Fin d => (et i).1) :=
      ht_li.comp et et.injective
    have heq : (fun i : Fin d => fun j : Fin r => ev (expPDerivRing r j (Q_C i))) = fun i => (et i).1 :=
      funext hQ_grad
    rw [heq]; exact hli_fin
  by_cases hdr : d = r
  · -- **Case 1 (`d = r`)**: `u` is an `r`-dimensional Khovanskii point over `C`!
    left
    let Q_C' : Fin r → MvPolynomial (Fin (r + r)) C := fun i => Q_C (finCongr hdr.symm i)
    refine ⟨Q_C', fun i => hQ_I (finCongr hdr.symm i), ?_⟩
    have hrows_li' : LinearIndependent K (fun i : Fin r =>
        (Matrix.of fun k j : Fin r => ev (expPDerivRing r j (Q_C' k))) i) := by
      have heq : (fun i : Fin r => (Matrix.of fun k j : Fin r => ev (expPDerivRing r j (Q_C' k))) i) =
          (fun i : Fin d => fun j : Fin r => ev (expPDerivRing r j (Q_C i))) ∘ finCongr hdr.symm := by
        ext i j; rfl
      rw [heq]
      exact hrow_li.comp (finCongr hdr.symm) (finCongr hdr.symm).injective
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    apply hv_ne; funext i
    exact Fintype.linearIndependent_iff.mp hrows_li' v (by
      ext j; simpa [Matrix.vecMul, dotProduct] using congr_fun hv0 j) i
  · -- **Case 2 (`d < r`)**: construct the cofactor derivations `D_l` on `F`!
    right
    have hd_lt : d < r := lt_of_le_of_ne hd_le hdr
    let J_N : Matrix (Fin d) (Fin r) K := Matrix.of fun i j => ev (expPDerivRing r j (Q_C i))
    -- The columns of `J_N` span `Fin d → K`:
    let cols : Set (Fin d → K) := Set.range (fun j : Fin r => fun i : Fin d => J_N i j)
    have hcols_span : Submodule.span K cols = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
        Submodule.exists_le_ker_of_lt_top (Submodule.span K cols) (lt_top_iff_ne_top.mpr hne)
      let v : Fin d → K := fun i => φ (Pi.single i 1)
      have hv_ne : v ≠ 0 := by
        intro h0; apply hφ_ne; apply LinearMap.ext; intro w
        have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : K) := by
          ext k; simp [Pi.single_apply]
        rw [hw, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, show φ (Pi.single i 1) = v i from rfl, h0, Pi.zero_apply, smul_zero]
      have hv_sum : ∑ i : Fin d, v i • (fun j : Fin r => ev (expPDerivRing r j (Q_C i))) = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hcol_mem : (fun i : Fin d => J_N i j) ∈ Submodule.span K cols :=
          Submodule.subset_span ⟨j, rfl⟩
        have hφ0 : φ (fun i : Fin d => J_N i j) = 0 := hφ_ker hcol_mem
        have hdecomp : (fun i : Fin d => J_N i j) = ∑ i : Fin d, J_N i j • Pi.single i (1 : K) := by
          ext k; simp [Pi.single_apply]
        rw [hdecomp, map_sum] at hφ0
        rw [← hφ0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      exact hv_ne (funext fun i => Fintype.linearIndependent_iff.mp hrow_li v hv_sum i)
    -- Pick `d` linearly independent columns `dep : Fin d ↪ Fin r`!
    obtain ⟨tc, htc_sub, hspan_tc, htc_li⟩ := exists_linearIndependent K cols
    have htc_fin : Finite tc := by
      have hcard : Cardinal.mk tc ≤ Module.rank K (Fin d → K) := by
        simpa using htc_li.cardinal_lift_le_rank
      exact Cardinal.lt_aleph0_iff_finite.mp
        (lt_of_le_of_lt hcard (Module.rank_lt_aleph0 K (Fin d → K)))
    letI : Fintype tc := Fintype.ofFinite tc
    have htc_card : Fintype.card tc = d := by
      have htop : Submodule.span K (Set.range ((↑) : tc → Fin d → K)) = ⊤ := by
        rw [Subtype.range_coe_subtype, Set.setOf_mem_eq]; exact hspan_tc.trans hcols_span
      have hbasis := Module.Basis.mk htc_li (le_of_eq htop.symm)
      have := Module.finrank_eq_card_basis hbasis
      simpa [Module.finrank_fin_fun] using this.symm
    let etc' : Fin d ≃ tc := (finCongr htc_card.symm).trans (Fintype.equivFin tc).symm
    choose dep_fun hdep_eq using fun k : Fin d => htc_sub (etc' k).2
    have hdep_inj : Function.Injective dep_fun := by
      intro k₁ k₂ h
      apply etc'.injective
      apply Subtype.ext
      rw [← hdep_eq k₁, ← hdep_eq k₂, h]
    let dep : Fin d ↪ Fin r := ⟨dep_fun, hdep_inj⟩
    have hA_N_det : (Matrix.of fun i k : Fin d => J_N i (dep k)).det ≠ 0 := by
      have hli_cols : LinearIndependent K (fun k : Fin d => fun i : Fin d => J_N i (dep k)) := by
        have h1 : (fun k : Fin d => fun i : Fin d => J_N i (dep k)) = fun k => (etc' k).1 := by
          ext k i; exact congr_fun (hdep_eq k) i
        rw [h1]
        exact htc_li.comp etc' etc'.injective
      intro h0
      obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      apply hw_ne; funext k
      exact Fintype.linearIndependent_iff.mp hli_cols w (by
        ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hw0 i) k
    refine ⟨d, hd_lt, dep, fun l hl => ?_⟩
    -- Build the polynomial cofactor vector `c_poly : Fin r → MvPolynomial (Fin (r + r)) C`!
    let A_poly : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (r + r)) C) :=
      Matrix.of fun i k => expPDerivRing r (dep k) (Q_C i)
    let b_poly : Fin d → MvPolynomial (Fin (r + r)) C := fun i => expPDerivRing r l (Q_C i)
    let c_poly : Fin r → MvPolynomial (Fin (r + r)) C := fun j =>
      if j = l then A_poly.det
      else if h : ∃ k : Fin d, dep k = j then -(A_poly.adjugate *ᵥ b_poly) (Classical.choose h)
      else 0
    let D_poly : MvPolynomial (Fin (r + r)) C → MvPolynomial (Fin (r + r)) C :=
      fun P => ∑ j : Fin r, c_poly j * expPDerivRing r j P
    have hD_add : ∀ P₁ P₂, D_poly (P₁ + P₂) = D_poly P₁ + D_poly P₂ := fun P₁ P₂ => by
      dsimp only [D_poly]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        simp only [expPDerivRing, map_add]; ring
    have hD_mul : ∀ P₁ P₂, D_poly (P₁ * P₂) = P₁ * D_poly P₂ + P₂ * D_poly P₁ := fun P₁ P₂ => by
      dsimp only [D_poly]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        simp only [expPDerivRing, Derivation.leibniz, smul_eq_mul]; ring
    have hD_C : ∀ a : C, D_poly (MvPolynomial.C a) = 0 := fun a => by
      dsimp only [D_poly]
      refine Finset.sum_eq_zero fun j _ => by simp [expPDerivRing]
    have hD_Xcast : ∀ j : Fin r, D_poly (MvPolynomial.X (Fin.castAdd r j)) = c_poly j := fun j => by
      dsimp only [D_poly]
      rw [Finset.sum_eq_single j]
      · have hne : Fin.castAdd r j ≠ Fin.natAdd r j := by
          intro h; have := congr_arg Fin.val h; simp at this; omega
        rw [expPDerivRing, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hne,
          mul_zero, add_zero, mul_one]
      · intro j' _ hj'
        have hne1 : Fin.castAdd r j ≠ Fin.castAdd r j' := fun h => hj' (Fin.castAdd_injective r r h).symm
        have hne2 : Fin.castAdd r j ≠ Fin.natAdd r j' := by
          intro h; have := congr_arg Fin.val h; simp at this; omega
        rw [expPDerivRing, MvPolynomial.pderiv_X_of_ne hne1, MvPolynomial.pderiv_X_of_ne hne2,
          mul_zero, add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hD_Xnat : ∀ j : Fin r,
        D_poly (MvPolynomial.X (Fin.natAdd r j)) = MvPolynomial.X (Fin.natAdd r j) * c_poly j := fun j => by
      dsimp only [D_poly]
      rw [Finset.sum_eq_single j]
      · have hne : Fin.natAdd r j ≠ Fin.castAdd r j := by
          intro h; have := congr_arg Fin.val h; simp at this; omega
        rw [expPDerivRing, MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_self,
          zero_add, mul_one, mul_comm]
      · intro j' _ hj'
        have hne1 : Fin.natAdd r j ≠ Fin.castAdd r j' := by
          intro h; have := congr_arg Fin.val h; simp at this; omega
        have hne2 : Fin.natAdd r j ≠ Fin.natAdd r j' := fun h => hj' (Fin.natAdd_injective r r h).symm
        rw [expPDerivRing, MvPolynomial.pderiv_X_of_ne hne1, MvPolynomial.pderiv_X_of_ne hne2,
          mul_zero, add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    -- `D_poly (Q_C i) = 0` identically by `Matrix.mul_adjugate A_poly`!
    have hD_Q : ∀ i : Fin d, D_poly (Q_C i) = 0 := fun i => by
      dsimp only [D_poly]
      let Sdep : Finset (Fin r) := Finset.univ.image dep
      have hl_not : l ∉ Sdep := by
        simp only [Sdep, Finset.mem_image, Finset.mem_univ, true_and]
        exact fun ⟨k, hk⟩ => hl ⟨k, hk⟩
      have hsplit : ∑ j : Fin r, c_poly j * expPDerivRing r j (Q_C i) =
          ∑ j ∈ insert l Sdep, c_poly j * expPDerivRing r j (Q_C i) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [Finset.mem_insert, Sdep, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hj
        have hno : ¬∃ k : Fin d, dep k = j := fun ⟨k, hk⟩ => hj.2 ⟨k, hk⟩
        simp [c_poly, hj.1, hno]
      rw [hsplit, Finset.sum_insert hl_not, Finset.sum_image (fun a _ b _ h => dep.injective h)]
      have hcl : c_poly l = A_poly.det := by simp [c_poly]
      have hck : ∀ k : Fin d, c_poly (dep k) = -(A_poly.adjugate *ᵥ b_poly) k := fun k => by
        have hne : dep k ≠ l := fun h => hl ⟨k, h⟩
        have hex : ∃ k' : Fin d, dep k' = dep k := ⟨k, rfl⟩
        simp only [c_poly, if_neg hne, dif_pos hex]
        rw [dep.injective (Classical.choose_spec hex)]
      rw [hcl]
      have hsum_k : ∑ k : Fin d, c_poly (dep k) * expPDerivRing r (dep k) (Q_C i) =
          -((A_poly * A_poly.adjugate) *ᵥ b_poly) i := by
        rw [← Matrix.mulVec_mulVec]
        change _ = -(∑ k : Fin d, A_poly i k * (A_poly.adjugate *ᵥ b_poly) k)
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hck k]; dsimp only [A_poly, Matrix.of_apply]; ring
      rw [hsum_k, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      dsimp only [b_poly]
      ring
    -- Hence `ev (D_poly P) = 0` for EVERY `P ∈ I`!
    have hD_I : ∀ P ∈ I, ev (D_poly P) = 0 := by
      intro P hPI
      have hgrad_W : (fun j : Fin r => ev (expPDerivRing r j P)) ∈ Submodule.span K S :=
        Submodule.subset_span ⟨P, hPI, rfl⟩
      rw [← hspan_t] at hgrad_W
      have hlin : ∀ v ∈ Submodule.span K t, ∑ j : Fin r, ev (c_poly j) * v j = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro x hx
          let i : Fin d := et.symm ⟨x, hx⟩
          have hx_eq : x = (et i).1 := by simp [i]
          rw [hx_eq, ← hQ_grad i]
          have h0 := congr_arg ev (hD_Q i)
          rw [map_zero] at h0
          simpa only [D_poly, map_sum, map_mul] using h0
        · simp
        · intro x y _ _ ihx ihy
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ihx, ihy, add_zero]
        · intro a x _ ihx
          simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ j : Fin r, ev (c_poly j) * (a * x j) = a * ∑ j : Fin r, ev (c_poly j) * x j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, ihx, mul_zero]
      have h0 := hlin _ hgrad_W
      simpa only [D_poly, map_sum, map_mul] using h0
    -- Every element of `F` is a quotient `ev P / ev Q` with `ev Q ≠ 0`!
    have hF_frac : ∀ x : F, ∃ P Q : MvPolynomial (Fin (r + r)) C,
        ev Q ≠ 0 ∧ x.1 * ev Q = ev P := by
      let fracSub : Subfield K :=
        { carrier := { x : K | ∃ P Q : MvPolynomial (Fin (r + r)) C, ev Q ≠ 0 ∧ x * ev Q = ev P }
          zero_mem' := ⟨0, 1, by simp, by simp⟩
          one_mem' := ⟨1, 1, by simp, by simp⟩
          add_mem' := fun ⟨p1, q1, hq1, h1⟩ ⟨p2, q2, hq2, h2⟩ =>
            ⟨p1 * q2 + p2 * q1, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2, by
              simp only [map_add, map_mul]; linear_combination ev q2 * h1 + ev q1 * h2⟩
          neg_mem' := fun ⟨p, q, hq, h⟩ => ⟨-p, q, hq, by simp only [map_neg]; linear_combination -h⟩
          mul_mem' := fun {x y} ⟨p1, q1, hq1, h1⟩ ⟨p2, q2, hq2, h2⟩ =>
            ⟨p1 * p2, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2, by
              simp only [map_mul]; linear_combination (y * ev q2) * h1 + (ev p1) * h2⟩
          inv_mem' := fun {x} ⟨p, q, hq, h⟩ => by
            by_cases hx0 : x = 0
            · subst hx0; exact ⟨0, 1, by simp, by simp⟩
            · have hp_ne : ev p ≠ 0 := by rw [← h]; exact mul_ne_zero hx0 hq
              exact ⟨q, p, hp_ne, by rw [inv_mul_eq_iff_eq_mul₀ hx0]; exact h.symm⟩ }
      have hF_le : F ≤ fracSub := Subfield.closure_le.mpr fun x hx => by
        rcases hx with (hxC | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · exact ⟨MvPolynomial.C ⟨x, hxC⟩, 1, by simp, by simp [ev]; rfl⟩
        · refine ⟨MvPolynomial.X (Fin.castAdd r j), 1, by simp, ?_⟩
          simp [ev, expLiftRing]
        · refine ⟨MvPolynomial.X (Fin.natAdd r j), 1, by simp, ?_⟩
          have hlt : ¬((Fin.natAdd r j).1 < r) := by simp
          have hidx : (⟨(Fin.natAdd r j).1 - r, by omega⟩ : Fin r) = j := by ext; simp
          simp only [ev, map_one, mul_one, MvPolynomial.aeval_X, expLiftRing, hlt, ↓reduceDIte, hidx]
          rfl
      intro x; exact hF_le x.2
    -- Every `ev P` lies in `F`!
    have hev_mem_F : ∀ P : MvPolynomial (Fin (r + r)) C, ev P ∈ F := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a =>
          rw [MvPolynomial.aeval_C]
          exact Subfield.subset_closure (Or.inl (Or.inl a.2))
      | add p q ihp ihq => rw [map_add]; exact F.add_mem ihp ihq
      | mul_X p k ih =>
          rw [map_mul, MvPolynomial.aeval_X]
          refine F.mul_mem ih ?_
          dsimp only [expLiftRing]
          split_ifs with hk
          · exact Subfield.subset_closure (Or.inl (Or.inr ⟨⟨k.1, hk⟩, rfl⟩))
          · exact Subfield.subset_closure (Or.inr ⟨⟨k.1 - r, by omega⟩, rfl⟩)
    -- Well-definedness of quotient derivation `(ev Q * ev (D_poly P) - ev P * ev (D_poly Q)) / (ev Q)^2`!
    have hquot_wd : ∀ P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin (r + r)) C,
        ev Q₁ ≠ 0 → ev Q₂ ≠ 0 → ev P₁ * ev Q₂ = ev P₂ * ev Q₁ →
        (ev Q₁ * ev (D_poly P₁) - ev P₁ * ev (D_poly Q₁)) / (ev Q₁) ^ 2 =
          (ev Q₂ * ev (D_poly P₂) - ev P₂ * ev (D_poly Q₂)) / (ev Q₂) ^ 2 := by
      intro P₁ Q₁ P₂ Q₂ hq1 hq2 heq
      have hdiff_I : P₁ * Q₂ - P₂ * Q₁ ∈ I := by
        change ev (P₁ * Q₂ - P₂ * Q₁) = 0
        rw [map_sub, map_mul, map_mul, heq, sub_self]
      have hD0 := hD_I _ hdiff_I
      have hsub : D_poly (P₁ * Q₂ - P₂ * Q₁) =
          (P₁ * D_poly Q₂ + Q₂ * D_poly P₁) - (P₂ * D_poly Q₁ + Q₁ * D_poly P₂) := by
        have h1 : D_poly (P₁ * Q₂ - P₂ * Q₁) + D_poly (P₂ * Q₁) = D_poly (P₁ * Q₂) := by
          rw [← hD_add, sub_add_cancel]
        rw [hD_mul, hD_mul] at h1
        exact eq_sub_of_add_eq h1
      rw [hsub, map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul] at hD0
      have hq1_sq : (ev Q₁) ^ 2 ≠ 0 := pow_ne_zero 2 hq1
      have hq2_sq : (ev Q₂) ^ 2 ≠ 0 := pow_ne_zero 2 hq2
      rw [div_eq_div_iff hq1_sq hq2_sq]
      linear_combination (ev Q₁ * ev Q₂) * hD0 - (ev (D_poly Q₁) * ev Q₂ + ev Q₁ * ev (D_poly Q₂)) * heq
    -- Define `D : FieldDeriv (C.comap F.subtype)` on `F`!
    let dVal (x : F) : K :=
      let P := (hF_frac x).choose
      let Q := (hF_frac x).choose_spec.choose
      (ev Q * ev (D_poly P) - ev P * ev (D_poly Q)) / (ev Q) ^ 2
    have hdVal_eq : ∀ (x : F) (P Q : MvPolynomial (Fin (r + r)) C),
        ev Q ≠ 0 → x.1 * ev Q = ev P →
        dVal x = (ev Q * ev (D_poly P) - ev P * ev (D_poly Q)) / (ev Q) ^ 2 := by
      intro x P Q hq hxq
      dsimp only [dVal]
      let P₀ := (hF_frac x).choose
      let Q₀ := (hF_frac x).choose_spec.choose
      have hq0 : ev Q₀ ≠ 0 := (hF_frac x).choose_spec.choose_spec.1
      have hxq0 : x.1 * ev Q₀ = ev P₀ := (hF_frac x).choose_spec.choose_spec.2
      exact hquot_wd P₀ Q₀ P Q hq0 hq (by linear_combination -ev Q * hxq0 + ev Q₀ * hxq)
    have hdVal_mem : ∀ x : F, dVal x ∈ F := fun x => by
      dsimp only [dVal]
      exact F.div_mem (F.sub_mem (F.mul_mem (hev_mem_F _) (hev_mem_F _))
        (F.mul_mem (hev_mem_F _) (hev_mem_F _))) (F.pow_mem (hev_mem_F _) 2)
    have hdVal_poly : ∀ P : MvPolynomial (Fin (r + r)) C,
        dVal ⟨ev P, hev_mem_F P⟩ = ev (D_poly P) := fun P => by
      rw [hdVal_eq ⟨ev P, hev_mem_F P⟩ P 1 (by simp) (by simp)]
      have hD1 : D_poly 1 = 0 := hD_C 1
      simp [hD1]
    let D : FieldDeriv (C.comap F.subtype) :=
      { toFun := fun x => ⟨dVal x, hdVal_mem x⟩
        map_add' := fun x y => by
          apply Subtype.ext
          obtain ⟨p1, q1, hq1, h1⟩ := hF_frac x
          obtain ⟨p2, q2, hq2, h2⟩ := hF_frac y
          have hq12 : ev (q1 * q2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq1 hq2
          have hadd : (x + y).1 * ev (q1 * q2) = ev (p1 * q2 + p2 * q1) := by
            change (x.1 + y.1) * ev (q1 * q2) = _
            simp only [map_add, map_mul]; linear_combination ev q2 * h1 + ev q1 * h2
          change dVal (x + y) = dVal x + dVal y
          rw [hdVal_eq (x + y) (p1 * q2 + p2 * q1) (q1 * q2) hq12 hadd,
            hdVal_eq x p1 q1 hq1 h1, hdVal_eq y p2 q2 hq2 h2]
          simp only [hD_add, hD_mul, map_add, map_mul]
          field_simp [hq1, hq2]; ring
        map_mul' := fun x y => by
          apply Subtype.ext
          obtain ⟨p1, q1, hq1, h1⟩ := hF_frac x
          obtain ⟨p2, q2, hq2, h2⟩ := hF_frac y
          have hq12 : ev (q1 * q2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq1 hq2
          have hmul : (x * y).1 * ev (q1 * q2) = ev (p1 * p2) := by
            change (x.1 * y.1) * ev (q1 * q2) = _
            simp only [map_mul]; linear_combination (y.1 * ev q2) * h1 + ev p1 * h2
          change dVal (x * y) = x.1 * dVal y + y.1 * dVal x
          rw [hdVal_eq (x * y) (p1 * p2) (q1 * q2) hq12 hmul,
            hdVal_eq x p1 q1 hq1 h1, hdVal_eq y p2 q2 hq2 h2, hD_mul, hD_mul]
          have hx_eq : x.1 = ev p1 / ev q1 := eq_div_of_mul_eq hq1 h1
          have hy_eq : y.1 = ev p2 / ev q2 := eq_div_of_mul_eq hq2 h2
          rw [hx_eq, hy_eq]
          simp only [map_add, map_mul]
          field_simp [hq1, hq2]; ring
        map_const' := fun c hc => by
          apply Subtype.ext
          change dVal c = 0
          have hcC : c.1 ∈ C := hc
          have heq : c = ⟨ev (MvPolynomial.C ⟨c.1, hcC⟩), hev_mem_F _⟩ := by
            apply Subtype.ext; simp [ev]; rfl
          rw [heq, hdVal_poly, hD_C, map_zero] }
    have hD_u : ∀ j : Fin r,
        (D ⟨u j, Subfield.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))⟩).1 = ev (c_poly j) := fun j => by
      have heq : (⟨u j, Subfield.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))⟩ : F) =
          ⟨ev (MvPolynomial.X (Fin.castAdd r j)), hev_mem_F _⟩ := by
        apply Subtype.ext; simp [ev, expLiftRing]
      change dVal _ = _
      rw [heq, hdVal_poly, hD_Xcast]
    have hD_expu : ∀ j : Fin r,
        (D ⟨expFn (u j), Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩).1 = expFn (u j) * ev (c_poly j) := fun j => by
      have hlt : ¬((Fin.natAdd r j).1 < r) := by simp
      have hidx : (⟨(Fin.natAdd r j).1 - r, by omega⟩ : Fin r) = j := by ext; simp
      have hev_nat : ev (MvPolynomial.X (Fin.natAdd r j)) = expFn (u j) := by
        simp only [ev, MvPolynomial.aeval_X, expLiftRing, hlt, ↓reduceDIte, hidx]
      have heq : (⟨expFn (u j), Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩ : F) =
          ⟨ev (MvPolynomial.X (Fin.natAdd r j)), hev_mem_F _⟩ :=
        Subtype.ext hev_nat.symm
      change dVal _ = _
      rw [heq, hdVal_poly, hD_Xnat, map_mul, hev_nat]
    refine ⟨D, ?_, ?_, ?_⟩
    · intro j
      apply Subtype.ext
      change (D ⟨expFn (u j), _⟩).1 = expFn (u j) * (D ⟨u j, _⟩).1
      rw [hD_expu j, hD_u j]
    · intro h0
      have h1 : (D ⟨u l, Subfield.subset_closure (Or.inl (Or.inr ⟨l, rfl⟩))⟩).1 = 0 :=
        congr_arg Subtype.val h0
      rw [hD_u l] at h1
      have hcl : c_poly l = A_poly.det := by simp [c_poly]
      rw [hcl] at h1
      have hdet_eq : ev A_poly.det = (Matrix.of fun i k : Fin d => J_N i (dep k)).det := by
        change ev.toRingHom A_poly.det = _
        rw [RingHom.map_det]
        rfl
      rw [hdet_eq] at h1
      exact hA_N_det h1
    · intro l' hl' hne
      apply Subtype.ext
      change (D ⟨u l', _⟩).1 = 0
      rw [hD_u l']
      have hno : ¬∃ k : Fin d, dep k = l' := fun ⟨k, hk⟩ => hl' ⟨k, hk⟩
      simp [c_poly, hne, hno]

/-- **Cofactor Derivation Dichotomy on Finitely Generated Exponential Fields**:
For any `u : Fin r → N`, either `u` is an `r`-dimensional Khovanskii point over `M`, or there
exist `d < r`, `dep : Fin d ↪ Fin r`, and for every `l ∉ Set.range dep` a `C`-derivation `D_l`
on `F = C(u, e^u)` satisfying `D_l (e^{u_j}) = e^{u_j} D_l (u_j)`, `D_l (u_l) ≠ 0`, and
`D_l (u_{l'}) = 0` for all `l' ∉ Set.range dep` with `l' ≠ l`. -/
theorem cofactor_deriv_on_expField (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {r : ℕ} (u : Fin r → N) :
    letI := mwField hM; letI := mwField hN
    let C : Subfield N := (embRingHom hM hN ι).fieldRange
    let F : Subfield N := Subfield.closure (C.carrier ∪ Set.range u ∪ Set.range (mExp (M := N) ∘ u))
    (∃ Q : Fin r → MvPolynomial (Fin (r + r)) M,
      (∀ i : Fin r, aeval (expLiftRing (mExp (M := N)) r u)
        (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) r
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) u).det ≠ 0) ∨
    (∃ (d : ℕ) (_ : d < r) (dep : Fin d ↪ Fin r),
      ∀ l : Fin r, l ∉ Set.range dep →
        ∃ D : FieldDeriv (C.comap F.subtype),
          (∀ j : Fin r,
            D ⟨mExp (u j), Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩ =
              ⟨mExp (u j), Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩ *
              D ⟨u j, Subfield.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))⟩) ∧
          D ⟨u l, Subfield.subset_closure (Or.inl (Or.inr ⟨l, rfl⟩))⟩ ≠ 0 ∧
          (∀ l' : Fin r, l' ∉ Set.range dep → l' ≠ l →
            D ⟨u l', Subfield.subset_closure (Or.inl (Or.inr ⟨l', rfl⟩))⟩ = 0)) := by
  classical
  letI := mwField hM; letI := mwField hN
  let C : Subfield N := (embRingHom hM hN ι).fieldRange
  rcases cofactor_deriv_on_field C (mExp (M := N)) u with ⟨Q_C, hQ_0, hQ_det⟩ | hderiv
  · left
    choose Q_M hQ_M using fun i : Fin r => lift_mvPoly_from_fieldRange hM hN ι (Q_C i)
    refine ⟨Q_M, fun i => ?_, ?_⟩
    · rw [hQ_M i, aeval_map_subtype]; exact hQ_0 i
    · have hJ_eq : expSysJacRing (mExp (M := N)) r
          (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q_M i)) u =
          Matrix.of fun i j : Fin r => aeval (expLiftRing (mExp (M := N)) r u) (expPDerivRing r j (Q_C i)) := by
        ext i j; dsimp only [expSysJacRing, Matrix.of_apply]
        rw [hQ_M i, expPDerivRing_map, aeval_map_subtype]
      rw [hJ_eq]; exact hQ_det
  · exact Or.inr hderiv

end CofactorDeriv

end FODecide.RealExp
