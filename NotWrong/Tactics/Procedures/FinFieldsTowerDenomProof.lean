/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerStratSem
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Structural Denominators, Monotonicity, `evalInTower_complete`, and Resultant Specialization

Proves the core algebraic infrastructure for `FinFieldsTowerOpsProof.lean`:
1. `TowerSpec_mono`, `ElemDefinedAt_mono`, `TowerStratum.PointOn_mono`, `TowerStratum.Holds_mono`:
   monotonicity of specialization and stratum semantics as `bound` increases.
2. `elemDenoms_valid`, `elemDenoms_spec`, `polyDenoms_spec`:
   exact characterization of `ElemDefinedAt` via `elemDenoms` (for `elemHeightTower ≤ bound`).
3. `evalInTower_complete`, `evalPolyInTower_complete`, `evalListInTower_complete`:
   whenever `ElemDefinedAt engM hK B_src a_src e` holds, `evalInTower` succeeds (`some (res, dens)`)
   with `ElemDefinedAt` on `res` and all `d ∈ dens` nonzero at `a_dst`.
4. `polyResultant_spec_subring`: for monic `p` and arbitrary `q` over `R ⊆ F`,
   `polyResultant K p q` lies in `R`, and `φ (polyResultant K p q) ≠ 0` iff `p^φ` and `q^φ` have
   no common root in `AlgebraicClosure K` (and for `q = p'`, iff `(p^φ).Separable`).
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: Monotonicity of `TowerSpec`, `ElemDefinedAt`, `PointOn`, `Holds` in `bound` -/

lemma TowerSpec_mono {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂)
    {hK₂ : engM.validFinField K b₂}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R₁ : Subring F} {φ₁ : R₁ →+* K}
    (hsp₁ : TowerSpec engM (engM.validFinField_mono hle hK₂) hB a R₁ φ₁) :
    ∃ (R₂ : Subring F) (φ₂ : R₂ →+* K),
      TowerSpec engM hK₂ hB a R₂ φ₂ ∧
      ∃ hleR : R₁ ≤ R₂,
        ∀ (x : F) (hx : x ∈ R₁), φ₂ ⟨x, hleR hx⟩ = φ₁ ⟨x, hx⟩ := by
  induction hsp₁ with
  | base a' =>
      have hleR : specLocSubring (engM.specHom K b₁ (engM.validFinField_mono hle hK₂)) ≤
          specLocSubring (engM.specHom K b₂ hK₂) := by
        rintro x ⟨p, q, hp, hq, hne, rfl⟩
        refine ⟨p, q, engM.baseSubring_mono hle hp, engM.baseSubring_mono hle hq, ?_, rfl⟩
        rw [engM.specHom_mono K hle hK₂ q hq]; exact hne
      refine ⟨specLocSubring (engM.specHom K b₂ hK₂), specLocHom (engM.specHom K b₂ hK₂),
        TowerSpec.base a', hleR, ?_⟩
      intro x hx
      rcases hx with ⟨p, q, hp, hq, hne, rfl⟩
      have hne₂ : engM.specHom K b₂ hK₂ ⟨q, engM.baseSubring_mono hle hq⟩ ≠ 0 := by
        rw [engM.specHom_mono K hle hK₂ q hq]; exact hne
      obtain ⟨hm₁, he₁⟩ := specLocHom_div (engM.specHom K b₁ (engM.validFinField_mono hle hK₂)) hp hq hne
      obtain ⟨hm₂, he₂⟩ := specLocHom_div (engM.specHom K b₂ hK₂)
        (engM.baseSubring_mono hle hp) (engM.baseSubring_mono hle hq) hne₂
      rw [show (⟨p / q, hleR hm₁⟩ : specLocSubring (engM.specHom K b₂ hK₂)) = ⟨p / q, hm₂⟩ from rfl, he₂,
        show (⟨p / q, hm₁⟩ : specLocSubring (engM.specHom K b₁ (engM.validFinField_mono hle hK₂))) = ⟨p / q, hm₁⟩ from rfl,
        he₁, engM.specHom_mono K hle hK₂ p hp, engM.specHom_mono K hle hK₂ q hq]
  | @free n' s' B' F' _ M' hB' a' R₁' φ₁' hsp₁' ih =>
      obtain ⟨R₂', φ₂', hsp₂', hleR', hagree'⟩ := ih
      have hleR : ratFuncSpecSubring φ₁' (a' 0) ≤ ratFuncSpecSubring φ₂' (a' 0) := by
        rintro z ⟨p, q, hp, hq, hne, rfl⟩
        have hp₂ : ∀ j, p.coeff j ∈ R₂' := fun j => hleR' (hp j)
        have hq₂ : ∀ j, q.coeff j ∈ R₂' := fun j => hleR' (hq j)
        have hq_eq : polyMapSubring φ₂' q hq₂ = polyMapSubring φ₁' q hq := by
          ext j; change (polyMapSubring φ₂' q hq₂).coeff j = (polyMapSubring φ₁' q hq).coeff j
          rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree' _ (hq j)
        exact ⟨p, q, hp₂, hq₂, hq_eq.symm ▸ hne, rfl⟩
      refine ⟨ratFuncSpecSubring φ₂' (a' 0), ratFuncSpecHom φ₂' (a' 0),
        TowerSpec.free hsp₂', hleR, ?_⟩
      intro z hz
      rcases hz with ⟨p, q, hp, hq, hne, rfl⟩
      have hp₂ : ∀ j, p.coeff j ∈ R₂' := fun j => hleR' (hp j)
      have hq₂ : ∀ j, q.coeff j ∈ R₂' := fun j => hleR' (hq j)
      have hp_eq : polyMapSubring φ₂' p hp₂ = polyMapSubring φ₁' p hp := by
        ext j; change (polyMapSubring φ₂' p hp₂).coeff j = (polyMapSubring φ₁' p hp).coeff j
        rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree' _ (hp j)
      have hq_eq : polyMapSubring φ₂' q hq₂ = polyMapSubring φ₁' q hq := by
        ext j; change (polyMapSubring φ₂' q hq₂).coeff j = (polyMapSubring φ₁' q hq).coeff j
        rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree' _ (hq j)
      have hne₂ : (polyMapSubring φ₂' q hq₂).eval (a' 0) ≠ 0 := hq_eq.symm ▸ hne
      obtain ⟨hm₁, he₁⟩ := ratFuncSpecHom_div φ₁' (a' 0) hp hq hne
      obtain ⟨hm₂, he₂⟩ := ratFuncSpecHom_div φ₂' (a' 0) hp₂ hq₂ hne₂
      rw [show (⟨polyToRF F' p / polyToRF F' q, _⟩ : ratFuncSpecSubring φ₂' (a' 0)) = ⟨_, hm₂⟩ from rfl, he₂,
        show (⟨polyToRF F' p / polyToRF F' q, _⟩ : ratFuncSpecSubring φ₁' (a' 0)) = ⟨_, hm₁⟩ from rfl, he₁,
        hp_eq, hq_eq]
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R₁' φ₁' hsp₁' hg_R₁ hroot₁ ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      obtain ⟨R₂', φ₂', hsp₂', hleR', hagree'⟩ := ih
      have hg_R₂ : ∀ j, (M'.polyToF g).coeff j ∈ R₂' := fun j => hleR' (hg_R₁ j)
      have hg_eq : polyMapSubring φ₂' (M'.polyToF g) hg_R₂ = polyMapSubring φ₁' (M'.polyToF g) hg_R₁ := by
        ext j; change (polyMapSubring φ₂' _ hg_R₂).coeff j = (polyMapSubring φ₁' _ hg_R₁).coeff j
        rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree' _ (hg_R₁ j)
      have hroot₂ : (polyMapSubring φ₂' (M'.polyToF g) hg_R₂).eval (frobPowK eng.charP fpow (a' 0)) = 0 :=
        hg_eq.symm ▸ hroot₁
      let ψ₁ := adjoinRootSpecHom φ₁' hg_mon hg_R₁ hroot₁
      let ψ₂ := adjoinRootSpecHom φ₂' hg_mon hg_R₂ hroot₂
      have hle_ar : adjoinRootSpecSubring R₁' (M'.polyToF g) ≤ adjoinRootSpecSubring R₂' (M'.polyToF g) := by
        rintro z ⟨p, hp, rfl⟩; exact ⟨p, fun j => hleR' (hp j), rfl⟩
      have hagree_ar : ∀ (z : AdjoinRoot (M'.polyToF g)) (hz : z ∈ adjoinRootSpecSubring R₁' (M'.polyToF g)),
          ψ₂ ⟨z, hle_ar hz⟩ = ψ₁ ⟨z, hz⟩ := by
        intro z hz
        rcases hz with ⟨p, hp, rfl⟩
        have hp₂ : ∀ j, p.coeff j ∈ R₂' := fun j => hleR' (hp j)
        obtain ⟨hm₁, he₁⟩ := adjoinRootSpecHom_mk φ₁' hg_mon hg_R₁ hroot₁ hp
        obtain ⟨hm₂, he₂⟩ := adjoinRootSpecHom_mk φ₂' hg_mon hg_R₂ hroot₂ hp₂
        have hp_eq : polyMapSubring φ₂' p hp₂ = polyMapSubring φ₁' p hp := by
          ext j; change (polyMapSubring φ₂' p hp₂).coeff j = (polyMapSubring φ₁' p hp).coeff j
          rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree' _ (hp j)
        rw [show (⟨AdjoinRoot.mk _ p, _⟩ : adjoinRootSpecSubring R₂' _) = ⟨_, hm₂⟩ from rfl, he₂,
          show (⟨AdjoinRoot.mk _ p, _⟩ : adjoinRootSpecSubring R₁' _) = ⟨_, hm₁⟩ from rfl, he₁, hp_eq]
      have hleR : specLocSubring ψ₁ ≤ specLocSubring ψ₂ := by
        rintro z ⟨u, v, hu, hv, hne, rfl⟩
        exact ⟨u, v, hle_ar hu, hle_ar hv, by rw [hagree_ar v hv]; exact hne, rfl⟩
      refine ⟨specLocSubring ψ₂, specLocHom ψ₂,
        TowerSpec.alg (hg_irred := hg_irred) (hg_sep := hg_sep) hsp₂' hg_R₂ hroot₂, hleR, ?_⟩
      intro z hz
      rcases hz with ⟨u, v, hu, hv, hne, rfl⟩
      have hne₂ : ψ₂ ⟨v, hle_ar hv⟩ ≠ 0 := by rw [hagree_ar v hv]; exact hne
      obtain ⟨hm₁, he₁⟩ := specLocHom_div ψ₁ hu hv hne
      obtain ⟨hm₂, he₂⟩ := specLocHom_div ψ₂ (hle_ar hu) (hle_ar hv) hne₂
      rw [show (⟨u / v, _⟩ : specLocSubring ψ₂) = ⟨_, hm₂⟩ from rfl, he₂,
        show (⟨u / v, _⟩ : specLocSubring ψ₁) = ⟨_, hm₁⟩ from rfl, he₁,
        hagree_ar u hu, hagree_ar v hv]

lemma ElemDefinedAt_mono {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂)
    {hK₂ : engM.validFinField K b₂}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R₁ : Subring F} {φ₁ : R₁ →+* K}
    (hsp₁ : TowerSpec engM (engM.validFinField_mono hle hK₂) hB a R₁ φ₁) :
    ∀ e : s.Elem α₀,
      ElemDefinedAt engM (engM.validFinField_mono hle hK₂) B a e →
      ElemDefinedAt engM hK₂ B a e := by
  induction hsp₁ with
  | base _ =>
      intro e ⟨hv, hmem⟩
      exact ⟨hv, engM.baseSubring_mono hle hmem⟩
  | @free n' s' B' F' _ M' hB' a' R₁' φ₁' hsp₁' ih =>
      intro e ⟨hnum, hden, hden_ne⟩
      refine ⟨fun c hc => ih c (hnum c hc), fun c hc => ih c (hden c hc), ?_⟩
      intro F₂' _ M₂' hB₂' R₂' φ₂' hsp₂'
      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB₂'
      cases hinst; cases hM
      obtain ⟨R₂_m, φ₂_m, hsp₂_m, hleR', hagree'⟩ := TowerSpec_mono hle hsp₁'
      obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp₂_m hsp₂'
      cases hφ
      obtain ⟨hden_R₁, hne₁⟩ := hden_ne F' M' hB' R₁' φ₁' hsp₁'
      have hden_R₂ : ∀ j, (M'.polyToF e.den).coeff j ∈ R₂_m := fun j => hleR' (hden_R₁ j)
      refine ⟨hden_R₂, ?_⟩
      have heq : polyMapSubring φ₂_m (M'.polyToF e.den) hden_R₂ =
          polyMapSubring φ₁' (M'.polyToF e.den) hden_R₁ := by
        ext j; change (polyMapSubring φ₂_m _ hden_R₂).coeff j = (polyMapSubring φ₁' _ hden_R₁).coeff j
        rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree' _ (hden_R₁ j)
      rw [heq]; exact hne₁
  | @alg n' s' B' F' _ M' hB' g _ _ _ _ _ a' R₁' φ₁' hsp₁' _ _ ih =>
      intro e h c hc
      exact ih c (h c hc)

lemma TowerStratum.PointOn_mono {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂)
    {hK₂ : engM.validFinField K b₂} {n : ℕ} {st : TowerStratum α₀ n} {a : Fin n → K}
    (hpt : st.PointOn engM (engM.validFinField_mono hle hK₂) a) :
    st.PointOn engM hK₂ a := by
  obtain ⟨F, instF, M, hB, R₁, φ₁, hsp₁, hnz, hcov, hgal, hcov_R₁, hsep₁⟩ := hpt
  obtain ⟨R₂, φ₂, hsp₂, hleR, hagree⟩ := TowerSpec_mono hle hsp₁
  have hcov_R₂ : ∀ j, (M.polyToF st.coverPoly).coeff j ∈ R₂ := fun j => hleR (hcov_R₁ j)
  have hcov_eq : polyMapSubring φ₂ (M.polyToF st.coverPoly) hcov_R₂ =
      polyMapSubring φ₁ (M.polyToF st.coverPoly) hcov_R₁ := by
    ext j; change (polyMapSubring φ₂ _ hcov_R₂).coeff j = (polyMapSubring φ₁ _ hcov_R₁).coeff j
    rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree _ (hcov_R₁ j)
  refine ⟨F, instF, M, hB, R₂, φ₂, hsp₂, ?_, ?_, ?_, hcov_R₂, hcov_eq.symm ▸ hsep₁⟩
  · intro u hu
    obtain ⟨hdef, hu₁, hne₁⟩ := hnz u hu
    exact ⟨ElemDefinedAt_mono hle hsp₁ u hdef, hleR hu₁, by rw [hagree _ hu₁]; exact hne₁⟩
  · intro c hc; exact ElemDefinedAt_mono hle hsp₁ c (hcov c hc)
  · intro g hg c hc; exact ElemDefinedAt_mono hle hsp₁ c (hgal g hg c hc)

lemma TowerStratum.Holds_mono {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂)
    {hK₂ : engM.validFinField K b₂} {n : ℕ} {st : TowerStratum α₀ n} {a : Fin n → K}
    (hh : st.Holds engM (engM.validFinField_mono hle hK₂) a) :
    st.Holds engM hK₂ a := by
  obtain ⟨F, instF, M, hB, R₁, φ₁, hsp₁, hnz, hcov, hgal, hcov_R₁, hsep₁,
    α, i, hi_R₁, hα, hi_eq, hcon⟩ := hh
  obtain ⟨R₂, φ₂, hsp₂, hleR, hagree⟩ := TowerSpec_mono hle hsp₁
  have hcov_R₂ : ∀ j, (M.polyToF st.coverPoly).coeff j ∈ R₂ := fun j => hleR (hcov_R₁ j)
  have hi_R₂ : ∀ j, (M.polyToF st.galElems[i]).coeff j ∈ R₂ := fun j => hleR (hi_R₁ j)
  have hcov_eq : polyMapSubring φ₂ (M.polyToF st.coverPoly) hcov_R₂ =
      polyMapSubring φ₁ (M.polyToF st.coverPoly) hcov_R₁ := by
    ext j; change (polyMapSubring φ₂ _ hcov_R₂).coeff j = (polyMapSubring φ₁ _ hcov_R₁).coeff j
    rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree _ (hcov_R₁ j)
  have hi_poly_eq : polyMapSubring φ₂ (M.polyToF st.galElems[i]) hi_R₂ =
      polyMapSubring φ₁ (M.polyToF st.galElems[i]) hi_R₁ := by
    ext j; change (polyMapSubring φ₂ _ hi_R₂).coeff j = (polyMapSubring φ₁ _ hi_R₁).coeff j
    rw [polyMapSubring_coeff, polyMapSubring_coeff]; exact hagree _ (hi_R₁ j)
  refine ⟨F, instF, M, hB, R₂, φ₂, hsp₂, ?_, ?_, ?_, hcov_R₂, hcov_eq.symm ▸ hsep₁,
    α, i, hi_R₂, hcov_eq.symm ▸ hα, hi_poly_eq.symm ▸ hi_eq, hcon⟩
  · intro u hu
    obtain ⟨hdef, hu₁, hne₁⟩ := hnz u hu
    exact ⟨ElemDefinedAt_mono hle hsp₁ u hdef, hleR hu₁, by rw [hagree _ hu₁]; exact hne₁⟩
  · intro c hc; exact ElemDefinedAt_mono hle hsp₁ c (hcov c hc)
  · intro g hg c hc; exact ElemDefinedAt_mono hle hsp₁ c (hgal g hg c hc)

/-! ## Section 2: `elemDenoms` and `polyDenoms` Specification -/

private lemma foldl_max_spec {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_refl _, fun _ h => by simp at h⟩
  | cons a rest ih =>
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx

private lemma elemDenoms_free {α₀ : Type} (K₀ : CompField α₀) {n' : ℕ} {s' : TowerShape n'}
    (B' : BaseTower α₀ s') (e : s'.free.Elem α₀) :
    elemDenoms K₀ B'.free e =
      ((e.num ++ e.den).flatMap (fun c => (elemDenoms K₀ B' c).map (B'.liftFree K₀)) : List (s'.free.Elem α₀)) ++
      ([rfOfPoly (B'.field K₀) e.den] : List (s'.free.Elem α₀)) := rfl

private lemma elemDenoms_alg {α₀ : Type} (K₀ : CompField α₀) {n' : ℕ} {s' : TowerShape n'}
    (B' : BaseTower α₀ s') (g : Poly (s'.Elem α₀)) (fpow : ℕ) (e : s'.alg.Elem α₀) :
    elemDenoms K₀ (B'.alg g fpow) e =
      (e : List (s'.Elem α₀)).flatMap (fun c => (elemDenoms K₀ B' c).map (B'.liftAlg K₀)) := rfl

lemma elemDenoms_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} (hB : TowerWF M₀ B F M) :
    ∀ (e : s.Elem α₀), M.valid e →
      ∀ d ∈ elemDenoms K₀ B e, M.valid d ∧ M.toF d ≠ 0 := by
  induction hB with
  | base =>
      intro _ _ _ hd; simp [elemDenoms] at hd
  | @free n' s' B' F' _ M' hB' ih =>
      intro e he d hd
      rw [elemDenoms_free] at hd
      rcases List.mem_append.mp hd with hd1 | hd2
      · obtain ⟨c, hc, hd1'⟩ := List.mem_flatMap.mp hd1
        obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd1'
        have hc_v := (List.mem_append.mp hc).elim (he.1 c) (he.2.1 c)
        obtain ⟨hd'_v, hd'_ne⟩ := ih c hc_v d' hd'
        have hrf := rfC_spec M' hd'_v
        refine ⟨hrf.1, ?_⟩
        change (ratFuncModel M').toF (rfC (B'.field K₀) d') ≠ 0
        rw [hrf.2]
        exact mt (polyToRF_eq_zero_iff _).mp (Polynomial.C_ne_zero.mpr hd'_ne)
      · rcases List.mem_singleton.mp hd2 with rfl
        have hrf := rfOfPoly_spec M' he.2.1
        refine ⟨hrf.1, ?_⟩
        change (ratFuncModel M').toF (rfOfPoly (B'.field K₀) e.den) ≠ 0
        rw [hrf.2]
        exact mt (polyToRF_eq_zero_iff _).mp he.2.2
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred _ fpow ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro e he d hd
      rw [elemDenoms_alg] at hd
      obtain ⟨c, hc, hd1⟩ := List.mem_flatMap.mp hd
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd1
      obtain ⟨hd'_v, hd'_ne⟩ := ih c (he.1 c hc) d' hd'
      have hg_pos : 0 < (M'.polyToF g).natDegree := by
        by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      refine ⟨⟨M'.polyValid_C hd'_v,
        Or.inr (by dsimp only [BaseTower.liftAlg]; rw [M'.polyToF_C hd'_v, Polynomial.natDegree_C]; exact hg_pos)⟩, ?_⟩
      change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field K₀) d')) ≠ 0
      rw [M'.polyToF_C hd'_v, AdjoinRoot.mk_C]
      exact mt (fun h => (AdjoinRoot.of (M'.polyToF g)).injective (h.trans (map_zero _).symm)) hd'_ne

set_option maxHeartbeats 600000 in
/-- `ElemDefinedAt` holds for any valid `e` of height `≤ bound` whenever every `d ∈ elemDenoms`
specializes to a nonzero element of `K`. -/
lemma elemDefinedAt_of_elemDenoms {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) :
    ∀ (e : s.Elem α₀), M.valid e → elemHeightTower eng.elemHeight e ≤ bound →
      (∀ d ∈ elemDenoms eng.K₀ B e, ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0) →
      ElemDefinedAt engM hK B a e := by
  induction hsp with
  | base _ =>
      intro e he hh _
      exact ⟨he, engM.mem_baseSubring he hh⟩
  | @free n' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro e he hh hdens
      dsimp only [elemHeightTower] at hh
      have hnum_le : e.num.foldl (fun acc c => max acc (elemHeightTower eng.elemHeight c)) 1 ≤ bound :=
        le_trans (foldl_max_spec (elemHeightTower eng.elemHeight) e.den _).1 hh
      have hnum_h : ∀ c ∈ e.num, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
        le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e.num 1).2 c hc) hnum_le
      have hden_h : ∀ c ∈ e.den, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
        le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e.den _).2 c hc) hh
      have hsub_nz : ∀ c ∈ e.num ++ e.den, ∀ d' ∈ elemDenoms eng.K₀ B' c,
          ∃ hd' : M'.toF d' ∈ R', φ' ⟨M'.toF d', hd'⟩ ≠ 0 := by
        intro c hc d' hd'
        have hc_v := (List.mem_append.mp hc).elim (he.1 c) (he.2.1 c)
        have hd'_v := (elemDenoms_valid hB' c hc_v d' hd').1
        have hmem_den : B'.liftFree eng.K₀ d' ∈ elemDenoms eng.K₀ B'.free e := by
          rw [elemDenoms_free]
          exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d', hd', rfl⟩⟩))
        obtain ⟨hd_R, hd_ne⟩ := hdens _ hmem_den
        -- Wait: `hd_R : polyToRF F' (C (M'.toF d')) ∈ ratFuncSpecSubring φ' (a' 0)`.
        -- By induction, `d'` is defined if we know `M'.toF d' ∈ R'`, which actually follows from
        -- `ratFuncSpecSubring`! Wait: let's check if `polyToRF F' (C x) ∈ ratFuncSpecSubring φ' x₀`
        -- implies `x ∈ R'`!
        -- Even better: `ratFuncSpecSubring` contains `p/q` with `q(a' 0) ≠ 0`, and if `p/q = C x`
        -- then `p = C x * q`, so `p(a' 0) / q(a' 0) = x` — wait `x` might be `p_j / q_j` in `R'`
        -- because `R'` is LOCAL (`TowerSpec.inv_mem`)!
        have hrf := rfC_spec M' hd'_v
        have hmem_rf : polyToRF F' (Polynomial.C (M'.toF d')) ∈ ratFuncSpecSubring φ' (a' 0) := by
          change (ratFuncModel M').toF (rfC (B'.field eng.K₀) d') ∈ _ at hd_R
          rwa [hrf.2] at hd_R
        rcases hmem_rf with ⟨p, q, hp, hq, hq_ne, heq_pq⟩
        have hq_nz : q ≠ 0 := fun h0 => hq_ne (by
          have : polyMapSubring φ' q hq = 0 := by
            ext j; change (polyMapSubring φ' q hq).coeff j = 0
            rw [polyMapSubring_coeff, show (⟨q.coeff j, hq j⟩ : R') = 0 from Subtype.ext (by simp [h0]), map_zero]
          rw [this, Polynomial.eval_zero])
        have hq_rf_nz : polyToRF F' q ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hq_nz
        have hmul_rf : polyToRF F' (Polynomial.C (M'.toF d') * q) = polyToRF F' p := by
          rw [map_mul, heq_pq, div_mul_cancel₀ _ hq_rf_nz]
        have hmul_p : Polynomial.C (M'.toF d') * q = p := polyToRF_injective hmul_rf
        -- Since `q^φ'(a' 0) ≠ 0`, some coefficient `q.coeff j₀` has `φ' (q.coeff j₀) ≠ 0`!
        have hex_j : ∃ j₀ : ℕ, φ' ⟨q.coeff j₀, hq j₀⟩ ≠ 0 := by
          by_contra hall
          push_neg at hall
          have hq0 : polyMapSubring φ' q hq = 0 := by
            ext j; change (polyMapSubring φ' q hq).coeff j = 0
            rw [polyMapSubring_coeff]; exact hall j
          exact hq_ne (by rw [hq0, Polynomial.eval_zero])
        obtain ⟨j₀, hj₀_ne⟩ := hex_j
        have hcoeff : M'.toF d' * q.coeff j₀ = p.coeff j₀ := by
          have := congr_arg (fun f : Polynomial F' => f.coeff j₀) hmul_p
          simpa [Polynomial.coeff_C_mul] using this
        have hq_j0_nz : q.coeff j₀ ≠ 0 := fun h0 => hj₀_ne (by
          rw [show (⟨q.coeff j₀, hq j₀⟩ : R') = 0 from Subtype.ext h0, map_zero])
        obtain ⟨hinv_R, hinv_eq⟩ := hsp'.inv_mem (hq j₀) hj₀_ne
        have hd'_R : M'.toF d' ∈ R' := by
          have : M'.toF d' = p.coeff j₀ * (q.coeff j₀)⁻¹ := by
            rw [← hcoeff, mul_inv_cancel_right₀ hq_j0_nz]
          rw [this]; exact R'.mul_mem (hp j₀) hinv_R
        refine ⟨hd'_R, ?_⟩
        obtain ⟨hC_R, hC_eq⟩ := ratFuncSpecHom_C φ' (a' 0) hd'_R
        have hsub : (⟨(ratFuncModel M').toF (B'.liftFree eng.K₀ d'), hd_R⟩ : ratFuncSpecSubring φ' (a' 0)) =
            ⟨polyToRF F' (Polynomial.C (M'.toF d')), hC_R⟩ := Subtype.ext hrf.2
        rw [hsub, hC_eq] at hd_ne
        exact hd_ne
      have hnum_def : ∀ c ∈ e.num, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c := fun c hc =>
        ih c (he.1 c hc) (hnum_h c hc) (hsub_nz c (List.mem_append_left _ hc))
      have hden_def : ∀ c ∈ e.den, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c := fun c hc =>
        ih c (he.2.1 c hc) (hden_h c hc) (hsub_nz c (List.mem_append_right _ hc))
      refine ⟨hnum_def, hden_def, ?_⟩
      intro F₂' _ M₂' hB₂' R₂' φ₂' hsp₂'
      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB₂'
      cases hinst; cases hM
      obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp' hsp₂'
      cases hφ
      have hden_R : ∀ j, (M'.polyToF e.den).coeff j ∈ R' := by
        intro j; rw [M'.polyToF_coeff]
        by_cases hj : j < e.den.length
        · rw [List.getElem?_eq_getElem hj]
          exact ElemDefinedAt.mem_subring hsp' (hden_def _ (List.getElem_mem hj))
        · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
      refine ⟨hden_R, ?_⟩
      have hmem_last : (rfOfPoly (B'.field eng.K₀) e.den : (TowerShape.free s').Elem α₀) ∈
          elemDenoms eng.K₀ B'.free e := by
        rw [elemDenoms_free]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      obtain ⟨hd_R, hd_ne⟩ := hdens _ hmem_last
      obtain ⟨hpol_R, hpol_eq⟩ := ratFuncSpecHom_poly φ' (a' 0) hden_R
      have hrf := rfOfPoly_spec M' he.2.1
      have hsub : (⟨(ratFuncModel M').toF (rfOfPoly (B'.field eng.K₀) e.den), hd_R⟩ :
          ratFuncSpecSubring φ' (a' 0)) = ⟨polyToRF F' (M'.polyToF e.den), hpol_R⟩ :=
        Subtype.ext hrf.2
      rw [hsub, hpol_eq] at hd_ne
      exact hd_ne
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro e he hh hdens c hc
      have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
        le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e 1).2 c hc) hh
      apply ih c (he.1 c hc) hc_h
      intro d' hd'
      have hd'_v := (elemDenoms_valid hB' c (he.1 c hc) d' hd').1
      have hmem_den : B'.liftAlg eng.K₀ d' ∈ elemDenoms eng.K₀ (BaseTower.alg B' g fpow) e := by
        rw [elemDenoms_alg]
        exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d', hd', rfl⟩⟩
      obtain ⟨hd_R, hd_ne⟩ := hdens _ hmem_den
      have hC_eq : (M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d') =
          AdjoinRoot.of (M'.polyToF g) (M'.toF d') := by
        change AdjoinRoot.mk _ (M'.polyToF (polyC _ d')) = _
        rw [M'.polyToF_C hd'_v, AdjoinRoot.mk_C]
      have hmem_loc : AdjoinRoot.of (M'.polyToF g) (M'.toF d') ∈
          specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot) := hC_eq ▸ hd_R
      rcases hmem_loc with ⟨u, v, hu, hv, hv_ne, heq_uv⟩
      rcases hu with ⟨p, hp, rfl⟩
      rcases hv with ⟨q, hq, rfl⟩
      -- Reduce `p` and `q` mod monic `g` in `R'[X]` via `polyLiftSubring`:
      have hg_lift_mon : (polyLiftSubring (M'.polyToF g) hg_R).Monic := by
        have h1 := polyLiftSubring_map_subtype (M'.polyToF g) hg_R
        have hdeg : (polyLiftSubring (M'.polyToF g) hg_R).natDegree = (M'.polyToF g).natDegree := by
          rw [← Polynomial.natDegree_map_eq_of_injective (f := R'.subtype) Subtype.val_injective, h1]
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
        apply Subtype.ext
        change R'.subtype ((polyLiftSubring (M'.polyToF g) hg_R).coeff (M'.polyToF g).natDegree) = 1
        rw [← Polynomial.coeff_map, h1]; exact hg_mon.leadingCoeff
      set pR := p %ₘ M'.polyToF g
      set qR := q %ₘ M'.polyToF g
      have hpR_R : ∀ j, pR.coeff j ∈ R' := by
        intro j
        have h1 : (polyLiftSubring p hp %ₘ polyLiftSubring (M'.polyToF g) hg_R).map R'.subtype = pR := by
          rw [Polynomial.map_modByMonic R'.subtype hg_lift_mon,
            polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
        rw [← h1, Polynomial.coeff_map]; exact ((polyLiftSubring p hp %ₘ polyLiftSubring (M'.polyToF g) hg_R).coeff j).2
      have hqR_R : ∀ j, qR.coeff j ∈ R' := by
        intro j
        have h1 : (polyLiftSubring q hq %ₘ polyLiftSubring (M'.polyToF g) hg_R).map R'.subtype = qR := by
          rw [Polynomial.map_modByMonic R'.subtype hg_lift_mon,
            polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
        rw [← h1, Polynomial.coeff_map]; exact ((polyLiftSubring q hq %ₘ polyLiftSubring (M'.polyToF g) hg_R).coeff j).2
      have hpR_mk : AdjoinRoot.mk (M'.polyToF g) pR = AdjoinRoot.mk (M'.polyToF g) p := by
        have hdm := Polynomial.modByMonic_add_div p (M'.polyToF g)
        have := congr_arg (AdjoinRoot.mk (M'.polyToF g)) hdm
        simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at this
        exact this
      have hqR_mk : AdjoinRoot.mk (M'.polyToF g) qR = AdjoinRoot.mk (M'.polyToF g) q := by
        have hdm := Polynomial.modByMonic_add_div q (M'.polyToF g)
        have := congr_arg (AdjoinRoot.mk (M'.polyToF g)) hdm
        simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at this
        exact this
      obtain ⟨hmq, heq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot hq
      have hqR_ne : (polyMapSubring φ' qR hqR_R).eval (frobPowK eng.charP fpow (a' 0)) ≠ 0 := by
        obtain ⟨hmqR, heqR⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot hqR_R
        have hsub : (⟨AdjoinRoot.mk (M'.polyToF g) qR, hmqR⟩ : adjoinRootSpecSubring R' (M'.polyToF g)) =
            ⟨AdjoinRoot.mk (M'.polyToF g) q, hmq⟩ := Subtype.ext hqR_mk
        rw [← heqR, hsub]; exact hv_ne
      have hv_nz : AdjoinRoot.mk (M'.polyToF g) q ≠ 0 := fun h0 => hv_ne (by
        rw [show (⟨AdjoinRoot.mk _ q, hmq⟩ : adjoinRootSpecSubring R' _) = 0 from Subtype.ext h0, map_zero])
      have hmul_mk : AdjoinRoot.mk (M'.polyToF g) (Polynomial.C (M'.toF d') * qR) =
          AdjoinRoot.mk (M'.polyToF g) pR := by
        rw [map_mul, AdjoinRoot.mk_C, hpR_mk, hqR_mk, heq_uv, div_mul_cancel₀ _ hv_nz]
      have hdeg_g : 0 < (M'.polyToF g).natDegree := by
        by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      have hdeg_pR : pR.degree < (M'.polyToF g).degree := Polynomial.degree_modByMonic_lt p hg_mon
      have hdeg_qR : qR.degree < (M'.polyToF g).degree := Polynomial.degree_modByMonic_lt q hg_mon
      have hdeg_CqR : (Polynomial.C (M'.toF d') * qR).degree < (M'.polyToF g).degree :=
        lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (add_le_of_nonpos_left Polynomial.degree_C_le)) hdeg_qR
      have hdvd_diff : M'.polyToF g ∣ Polynomial.C (M'.toF d') * qR - pR := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, hmul_mk, sub_self]
      have hpoly_eq : Polynomial.C (M'.toF d') * qR = pR := by
        by_contra hne_p
        have hsub_ne : Polynomial.C (M'.toF d') * qR - pR ≠ 0 := sub_ne_zero.mpr hne_p
        have hle := Polynomial.degree_le_of_dvd hdvd_diff hsub_ne
        have hlt := lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg_CqR hdeg_pR)
        exact not_lt_of_ge hle hlt
      have hex_j : ∃ j₀ : ℕ, φ' ⟨qR.coeff j₀, hqR_R j₀⟩ ≠ 0 := by
        by_contra hall; push_neg at hall
        have hq0 : polyMapSubring φ' qR hqR_R = 0 := by
          ext j; change (polyMapSubring φ' qR hqR_R).coeff j = 0
          rw [polyMapSubring_coeff]; exact hall j
        exact hqR_ne (by rw [hq0, Polynomial.eval_zero])
      obtain ⟨j₀, hj₀_ne⟩ := hex_j
      have hcoeff : M'.toF d' * qR.coeff j₀ = pR.coeff j₀ := by
        have := congr_arg (fun f : Polynomial F' => f.coeff j₀) hpoly_eq
        simpa [Polynomial.coeff_C_mul] using this
      have hq_j0_nz : qR.coeff j₀ ≠ 0 := fun h0 => hj₀_ne (by
        rw [show (⟨qR.coeff j₀, hqR_R j₀⟩ : R') = 0 from Subtype.ext h0, map_zero])
      obtain ⟨hinv_R, _⟩ := hsp'.inv_mem (hqR_R j₀) hj₀_ne
      have hd'_R : M'.toF d' ∈ R' := by
        have : M'.toF d' = pR.coeff j₀ * (qR.coeff j₀)⁻¹ := by
          rw [← hcoeff, mul_inv_cancel_right₀ hq_j0_nz]
        rw [this]; exact R'.mul_mem (hpR_R j₀) hinv_R
      refine ⟨hd'_R, ?_⟩
      obtain ⟨h_of_R, h_of_eq⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R hroot hd'_R
      obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) h_of_R
      have hsub : (⟨(M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d'), hd_R⟩ :
          specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
          ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF d'), h_loc_R⟩ := Subtype.ext hC_eq
      rw [hsub, h_loc_eq, h_of_eq] at hd_ne
      exact hd_ne

/-- `(B.field eng.K₀).one` satisfies `ElemDefinedAt` at every point `a`. -/
lemma elemDefinedAt_one {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound) :
    ∀ {n : ℕ} {s : TowerShape n} (B : BaseTower α₀ s) (a : Fin n → K),
      ElemDefinedAt engM hK B a (B.field eng.K₀).one
  | _, _, .base, _ => ⟨M₀.valid_one, M₀.toF_one ▸ (engM.baseSubring bound).one_mem⟩
  | _, _, .free B', a => by
      refine ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩
      · change c ∈ [((B'.field eng.K₀).one)] at hc
        rcases List.mem_singleton.mp hc with rfl
        exact elemDefinedAt_one engM hK B' (a ∘ Fin.succ)
      · change c ∈ [((B'.field eng.K₀).one)] at hc
        rcases List.mem_singleton.mp hc with rfl
        exact elemDefinedAt_one engM hK B' (a ∘ Fin.succ)
      · intro F' _ M' hB' R' φ' _
        have h1 : M'.polyToF (polyOne (B'.field eng.K₀)) = 1 := M'.polyToF_one
        have hR : ∀ j, (M'.polyToF (polyOne (B'.field eng.K₀))).coeff j ∈ R' := by
          intro j; rw [h1, Polynomial.coeff_one]; split_ifs; exact R'.one_mem; exact R'.zero_mem
        refine ⟨hR, ?_⟩
        have hmap1 : polyMapSubring φ' (M'.polyToF (polyOne (B'.field eng.K₀))) hR = 1 := by
          ext j; change (polyMapSubring φ' _ hR).coeff j = (1 : Polynomial K).coeff j
          rw [polyMapSubring_coeff, Polynomial.coeff_one]
          split_ifs with hj
          · have hcj : (M'.polyToF (polyOne (B'.field eng.K₀))).coeff j = 1 := by
              rw [h1, Polynomial.coeff_one, if_pos hj]
            rw [show (⟨(M'.polyToF (polyOne (B'.field eng.K₀))).coeff j, hR j⟩ : R') = 1 from Subtype.ext hcj, map_one]
          · have hcj : (M'.polyToF (polyOne (B'.field eng.K₀))).coeff j = 0 := by
              rw [h1, Polynomial.coeff_one, if_neg hj]
            rw [show (⟨(M'.polyToF (polyOne (B'.field eng.K₀))).coeff j, hR j⟩ : R') = 0 from Subtype.ext hcj, map_zero]
        dsimp only [BaseTower.field, ratFuncField, rfOne]
        rw [hmap1, Polynomial.eval_one]; exact one_ne_zero
  | _, _, .alg B' g _, a => by
      intro c hc
      change c ∈ [((B'.field eng.K₀).one)] at hc
      rcases List.mem_singleton.mp hc with rfl
      exact elemDefinedAt_one engM hK B' (a ∘ Fin.succ)

lemma elemDefinedAt_liftFree {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s' : TowerShape n} (B' : BaseTower α₀ s') (a : Fin (n + 1) → K)
    {x : s'.Elem α₀} (hx : ElemDefinedAt engM hK B' (a ∘ Fin.succ) x) :
    ElemDefinedAt engM hK B'.free a (B'.liftFree eng.K₀ x) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩
  · dsimp only [BaseTower.liftFree, rfC, polyC] at hc
    split_ifs at hc
    · simp at hc
    · rcases List.mem_singleton.mp hc with rfl; exact hx
  · change c ∈ [(B'.field eng.K₀).one] at hc
    rcases List.mem_singleton.mp hc with rfl
    exact elemDefinedAt_one engM hK B' (a ∘ Fin.succ)
  · intro F' _ M' hB' R' φ' _
    have h1 : M'.polyToF (polyOne (B'.field eng.K₀)) = 1 := M'.polyToF_one
    have hR : ∀ j, (M'.polyToF (polyOne (B'.field eng.K₀))).coeff j ∈ R' := by
      intro j; rw [h1, Polynomial.coeff_one]; split_ifs; exact R'.one_mem; exact R'.zero_mem
    refine ⟨hR, ?_⟩
    have hmap1 : polyMapSubring φ' (M'.polyToF (polyOne (B'.field eng.K₀))) hR = 1 := by
      ext j; change (polyMapSubring φ' _ hR).coeff j = (1 : Polynomial K).coeff j
      rw [polyMapSubring_coeff, Polynomial.coeff_one]
      split_ifs with hj
      · have hcj : (M'.polyToF (polyOne (B'.field eng.K₀))).coeff j = 1 := by
          rw [h1, Polynomial.coeff_one, if_pos hj]
        rw [show (⟨(M'.polyToF (polyOne (B'.field eng.K₀))).coeff j, hR j⟩ : R') = 1 from Subtype.ext hcj, map_one]
      · have hcj : (M'.polyToF (polyOne (B'.field eng.K₀))).coeff j = 0 := by
          rw [h1, Polynomial.coeff_one, if_neg hj]
        rw [show (⟨(M'.polyToF (polyOne (B'.field eng.K₀))).coeff j, hR j⟩ : R') = 0 from Subtype.ext hcj, map_zero]
    dsimp only [BaseTower.liftFree, rfC]
    rw [hmap1, Polynomial.eval_one]; exact one_ne_zero

lemma elemDefinedAt_liftAlg {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s' : TowerShape n} (B' : BaseTower α₀ s') (g : Poly (s'.Elem α₀)) (fpow : ℕ)
    (a : Fin (n + 1) → K)
    {x : s'.Elem α₀} (hx : ElemDefinedAt engM hK B' (a ∘ Fin.succ) x) :
    ElemDefinedAt engM hK (BaseTower.alg B' g fpow) a (B'.liftAlg eng.K₀ x) := by
  intro c hc
  dsimp only [BaseTower.liftAlg, polyC] at hc
  split_ifs at hc
  · simp at hc
  · rcases List.mem_singleton.mp hc with rfl; exact hx

private lemma mem_of_mem_polyTrim {α : Type} {K : CompField α} :
    ∀ {p : Poly α} {c : α}, c ∈ polyTrim K p → c ∈ p
  | [], _, hc => by simp [polyTrim] at hc
  | a :: rest, c, hc => by
      dsimp only [polyTrim] at hc
      split_ifs at hc
      · simp at hc
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (mem_of_mem_polyTrim hc')

set_option maxHeartbeats 600000 in
/-- Converse: if `ElemDefinedAt engM hK B a e` holds, then every `d ∈ elemDenoms eng.K₀ B e`
also satisfies `ElemDefinedAt engM hK B a d` and specializes to a nonzero element of `K`. -/
lemma elemDenoms_of_elemDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) :
    ∀ (e : s.Elem α₀), M.valid e → ElemDefinedAt engM hK B a e →
      ∀ d ∈ elemDenoms eng.K₀ B e,
        ElemDefinedAt engM hK B a d ∧ ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0 := by
  induction hsp with
  | base _ =>
      intro e _ _ d hd; simp [elemDenoms] at hd
  | @free n' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro e he ⟨hnum, hden, hden_ne⟩ d hd
      rw [elemDenoms_free] at hd
      rcases List.mem_append.mp hd with hd1 | hd2
      · obtain ⟨c, hc, hd1'⟩ := List.mem_flatMap.mp hd1
        obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd1'
        have hc_v := (List.mem_append.mp hc).elim (he.1 c) (he.2.1 c)
        have hc_def := (List.mem_append.mp hc).elim (hnum c) (hden c)
        obtain ⟨hd'_def, hd'_R, hd'_ne⟩ := ih c hc_v hc_def d' hd'
        have hd'_v := (elemDenoms_valid hB' c hc_v d' hd').1
        have hrf := rfC_spec M' hd'_v
        obtain ⟨hC_R, hC_eq⟩ := ratFuncSpecHom_C φ' (a' 0) hd'_R
        refine ⟨elemDefinedAt_liftFree B' a' hd'_def, ?_⟩
        have hmem : (ratFuncModel M').toF (B'.liftFree eng.K₀ d') ∈ ratFuncSpecSubring φ' (a' 0) := by
          change (ratFuncModel M').toF (rfC _ d') ∈ _; rw [hrf.2]; exact hC_R
        refine ⟨hmem, ?_⟩
        have hsub : (⟨(ratFuncModel M').toF (B'.liftFree eng.K₀ d'), hmem⟩ :
            ratFuncSpecSubring φ' (a' 0)) = ⟨polyToRF F' (Polynomial.C (M'.toF d')), hC_R⟩ :=
          Subtype.ext hrf.2
        rw [hsub, hC_eq]; exact hd'_ne
      · rcases List.mem_singleton.mp hd2 with rfl
        obtain ⟨hden_R, hden_ev_ne⟩ := hden_ne F' M' hB' R' φ' hsp'
        have hrf := rfOfPoly_spec M' he.2.1
        obtain ⟨hpol_R, hpol_eq⟩ := ratFuncSpecHom_poly φ' (a' 0) hden_R
        refine ⟨⟨fun c hc => hden c (mem_of_mem_polyTrim hc), fun c hc => ?_, ?_⟩, ?_⟩
        · change c ∈ [(B'.field eng.K₀).one] at hc
          rcases List.mem_singleton.mp hc with rfl
          exact elemDefinedAt_one engM hK B' (a' ∘ Fin.succ)
        · intro F₂' _ M₂' hB₂' R₂' φ₂' _
          have h1 : M₂'.polyToF (polyOne (B'.field eng.K₀)) = 1 := M₂'.polyToF_one
          have hR : ∀ j, (M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j ∈ R₂' := by
            intro j; rw [h1, Polynomial.coeff_one]; split_ifs; exact R₂'.one_mem; exact R₂'.zero_mem
          refine ⟨hR, ?_⟩
          have hmap1 : polyMapSubring φ₂' (M₂'.polyToF (polyOne (B'.field eng.K₀))) hR = 1 := by
            ext j; change (polyMapSubring φ₂' _ hR).coeff j = (1 : Polynomial K).coeff j
            rw [polyMapSubring_coeff, Polynomial.coeff_one]
            split_ifs with hj
            · have hcj : (M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j = 1 := by
                rw [h1, Polynomial.coeff_one, if_pos hj]
              rw [show (⟨(M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j, hR j⟩ : R₂') = 1 from Subtype.ext hcj, map_one]
            · have hcj : (M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j = 0 := by
                rw [h1, Polynomial.coeff_one, if_neg hj]
              rw [show (⟨(M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j, hR j⟩ : R₂') = 0 from Subtype.ext hcj, map_zero]
          dsimp only [rfOfPoly]
          rw [hmap1, Polynomial.eval_one]; exact one_ne_zero
        · have hmem : (ratFuncModel M').toF (rfOfPoly (B'.field eng.K₀) e.den) ∈
              ratFuncSpecSubring φ' (a' 0) := by
            rw [hrf.2]; exact hpol_R
          refine ⟨hmem, ?_⟩
          have hsub : (⟨(ratFuncModel M').toF (rfOfPoly (B'.field eng.K₀) e.den), hmem⟩ :
              ratFuncSpecSubring φ' (a' 0)) = ⟨polyToRF F' (M'.polyToF e.den), hpol_R⟩ :=
            Subtype.ext hrf.2
          rw [hsub, hpol_eq]; exact hden_ev_ne
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro e he he_def d hd
      rw [elemDenoms_alg] at hd
      obtain ⟨c, hc, hd1⟩ := List.mem_flatMap.mp hd
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd1
      obtain ⟨hd'_def, hd'_R, hd'_ne⟩ := ih c (he.1 c hc) (he_def c hc) d' hd'
      have hd'_v := (elemDenoms_valid hB' c (he.1 c hc) d' hd').1
      have hC_eq : (M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d') =
          AdjoinRoot.of (M'.polyToF g) (M'.toF d') := by
        change AdjoinRoot.mk _ (M'.polyToF (polyC _ d')) = _
        rw [M'.polyToF_C hd'_v, AdjoinRoot.mk_C]
      obtain ⟨h_of_R, h_of_eq⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R hroot hd'_R
      obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) h_of_R
      refine ⟨elemDefinedAt_liftAlg B' g fpow a' hd'_def, ?_⟩
      have hmem : (M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d') ∈
          specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot) := hC_eq ▸ h_loc_R
      refine ⟨hmem, ?_⟩
      have hsub : (⟨(M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d'), hmem⟩ :
          specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
          ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF d'), h_loc_R⟩ := Subtype.ext hC_eq
      rw [hsub, h_loc_eq, h_of_eq]; exact hd'_ne

set_option maxHeartbeats 600000 in
/-- **Minimal Bad Denominator Theorem**: for any valid `e : s.Elem α₀` with height `≤ bound`,
either `ElemDefinedAt engM hK B a e` holds, OR there exists a structural denominator
`d ∈ elemDenoms eng.K₀ B e` such that `ElemDefinedAt engM hK B a d` AND `φ(d) = 0`! -/
lemma elemDefinedAt_or_exists_denom_zero {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) :
    ∀ (e : s.Elem α₀), M.valid e → elemHeightTower eng.elemHeight e ≤ bound →
      ElemDefinedAt engM hK B a e ∨
        ∃ d ∈ elemDenoms eng.K₀ B e,
          ElemDefinedAt engM hK B a d ∧ ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ = 0 := by
  induction hsp with
  | base _ =>
      intro e he hh
      exact Or.inl ⟨he, engM.mem_baseSubring he hh⟩
  | @free n' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro e he hh
      dsimp only [elemHeightTower] at hh
      have hnum_le : e.num.foldl (fun acc c => max acc (elemHeightTower eng.elemHeight c)) 1 ≤ bound :=
        le_trans (foldl_max_spec (elemHeightTower eng.elemHeight) e.den _).1 hh
      have hnum_h : ∀ c ∈ e.num, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
        le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e.num 1).2 c hc) hnum_le
      have hden_h : ∀ c ∈ e.den, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
        le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e.den _).2 c hc) hh
      by_cases hall : ∀ c ∈ e.num ++ e.den, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c
      · -- All coefficients of `e.num` and `e.den` are `ElemDefinedAt` on `B'`!
        have hden_R : ∀ j, (M'.polyToF e.den).coeff j ∈ R' := by
          intro j; rw [M'.polyToF_coeff]
          by_cases hj : j < e.den.length
          · rw [List.getElem?_eq_getElem hj]
            exact ElemDefinedAt.mem_subring hsp'
              (hall _ (List.mem_append.mpr (Or.inr (List.getElem_mem hj))))
          · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
        by_cases hev0 : (polyMapSubring φ' (M'.polyToF e.den) hden_R).eval (a' 0) = 0
        · -- Then `d := rfOfPoly (B'.field eng.K₀) e.den` is `ElemDefinedAt` and vanishes at `a'`!
          right
          refine ⟨rfOfPoly (B'.field eng.K₀) e.den, ?_, ?_, ?_⟩
          · rw [elemDenoms_free]
            exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          · refine ⟨fun c hc => hall c (List.mem_append.mpr (Or.inr (mem_of_mem_polyTrim hc))),
              fun c hc => ?_, ?_⟩
            · change c ∈ [(B'.field eng.K₀).one] at hc
              rcases List.mem_singleton.mp hc with rfl
              exact elemDefinedAt_one engM hK B' (a' ∘ Fin.succ)
            · intro F₂' _ M₂' hB₂' R₂' φ₂' _
              have h1 : M₂'.polyToF (polyOne (B'.field eng.K₀)) = 1 := M₂'.polyToF_one
              have hR : ∀ j, (M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j ∈ R₂' := by
                intro j; rw [h1, Polynomial.coeff_one]; split_ifs; exact R₂'.one_mem; exact R₂'.zero_mem
              refine ⟨hR, ?_⟩
              have hmap1 : polyMapSubring φ₂' (M₂'.polyToF (polyOne (B'.field eng.K₀))) hR = 1 := by
                ext j; change (polyMapSubring φ₂' _ hR).coeff j = (1 : Polynomial K).coeff j
                rw [polyMapSubring_coeff, Polynomial.coeff_one]
                split_ifs with hj
                · have hcj : (M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j = 1 := by
                    rw [h1, Polynomial.coeff_one, if_pos hj]
                  rw [show (⟨(M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j, hR j⟩ : R₂') = 1 from Subtype.ext hcj, map_one]
                · have hcj : (M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j = 0 := by
                    rw [h1, Polynomial.coeff_one, if_neg hj]
                  rw [show (⟨(M₂'.polyToF (polyOne (B'.field eng.K₀))).coeff j, hR j⟩ : R₂') = 0 from Subtype.ext hcj, map_zero]
              dsimp only [rfOfPoly]
              rw [hmap1, Polynomial.eval_one]; exact one_ne_zero
          · have hrf := rfOfPoly_spec M' he.2.1
            obtain ⟨hpol_R, hpol_eq⟩ := ratFuncSpecHom_poly φ' (a' 0) hden_R
            have hmem : (ratFuncModel M').toF (rfOfPoly (B'.field eng.K₀) e.den) ∈
                ratFuncSpecSubring φ' (a' 0) := by rw [hrf.2]; exact hpol_R
            refine ⟨hmem, ?_⟩
            have hsub : (⟨(ratFuncModel M').toF (rfOfPoly (B'.field eng.K₀) e.den), hmem⟩ :
                ratFuncSpecSubring φ' (a' 0)) = ⟨polyToRF F' (M'.polyToF e.den), hpol_R⟩ :=
              Subtype.ext hrf.2
            rw [hsub, hpol_eq]; exact hev0
        · -- `e.den(a' 0) ≠ 0`, so `ElemDefinedAt` holds for `e`!
          left
          refine ⟨fun c hc => hall c (List.mem_append.mpr (Or.inl hc)),
            fun c hc => hall c (List.mem_append.mpr (Or.inr hc)), ?_⟩
          intro F₂' _ M₂' hB₂' R₂' φ₂' hsp₂'
          obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB' hB₂'
          obtain ⟨rfl, rfl⟩ := TowerSpec.det hsp' hsp₂'
          exact ⟨hden_R, hev0⟩
      · -- Some `c ∈ e.num ++ e.den` fails `ElemDefinedAt` on `B'`!
        push Not at hall
        obtain ⟨c, hc, hc_ndef⟩ := hall
        have hc_v := (List.mem_append.mp hc).elim (he.1 c) (he.2.1 c)
        have hc_h := (List.mem_append.mp hc).elim (hnum_h c) (hden_h c)
        rcases ih c hc_v hc_h with hc_def | ⟨d', hd', hd'_def, hd'_R, hd'_0⟩
        · exact absurd hc_def hc_ndef
        · right
          have hd'_v := (elemDenoms_valid hB' c hc_v d' hd').1
          have hrf := rfC_spec M' hd'_v
          obtain ⟨hC_R, hC_eq⟩ := ratFuncSpecHom_C φ' (a' 0) hd'_R
          refine ⟨B'.liftFree eng.K₀ d', ?_, elemDefinedAt_liftFree B' a' hd'_def, ?_⟩
          · rw [elemDenoms_free]
            exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d', hd', rfl⟩⟩))
          · have hmem : (ratFuncModel M').toF (B'.liftFree eng.K₀ d') ∈ ratFuncSpecSubring φ' (a' 0) := by
              change (ratFuncModel M').toF (rfC _ d') ∈ _; rw [hrf.2]; exact hC_R
            refine ⟨hmem, ?_⟩
            have hsub : (⟨(ratFuncModel M').toF (B'.liftFree eng.K₀ d'), hmem⟩ :
                ratFuncSpecSubring φ' (a' 0)) = ⟨polyToRF F' (Polynomial.C (M'.toF d')), hC_R⟩ :=
              Subtype.ext hrf.2
            rw [hsub, hC_eq]; exact hd'_0
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro e he hh
      let eL : List (s'.Elem α₀) := e
      by_cases hall : ∀ c ∈ eL, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c
      · exact Or.inl hall
      · push Not at hall
        obtain ⟨c, hc, hc_ndef⟩ := hall
        have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
          le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e 1).2 c hc) hh
        rcases ih c (he.1 c hc) hc_h with hc_def | ⟨d', hd', hd'_def, hd'_R, hd'_0⟩
        · exact absurd hc_def hc_ndef
        · right
          have hd'_v := (elemDenoms_valid hB' c (he.1 c hc) d' hd').1
          have hC_eq : (M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d') =
              AdjoinRoot.of (M'.polyToF g) (M'.toF d') := by
            change AdjoinRoot.mk _ (M'.polyToF (polyC _ d')) = _
            rw [M'.polyToF_C hd'_v, AdjoinRoot.mk_C]
          obtain ⟨h_of_R, h_of_eq⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R hroot hd'_R
          obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) h_of_R
          refine ⟨B'.liftAlg eng.K₀ d', ?_, elemDefinedAt_liftAlg B' g fpow a' hd'_def, ?_⟩
          · rw [elemDenoms_alg]
            exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d', hd', rfl⟩⟩
          · have hmem : (M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d') ∈
                specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot) := hC_eq ▸ h_loc_R
            refine ⟨hmem, ?_⟩
            have hsub : (⟨(M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d'), hmem⟩ :
                specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
                ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF d'), h_loc_R⟩ := Subtype.ext hC_eq
            rw [hsub, h_loc_eq, h_of_eq]; exact hd'_0

/-! ## Section 3: `evalInTower_complete`, `evalPolyInTower_complete`, `evalListInTower_complete` -/

/-- Completeness of `evalInTower`: if `ElemDefinedAt engM hK B_src a_src e` holds and `vars`
specialize to `frobPowK M_exp (frobPowK e_i (a_src i))`, then `evalInTower` succeeds with
`some (res, dens)`, where every `d ∈ dens` is valid and nonzero at `a_dst`, and `res`
specializes to `frobPowK M_exp (φ_src e)`! -/
lemma evalInTower_complete {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src) :
    ∀ (vars : List (s_dst.Elem α₀)) (hlen : vars.length = k),
      (∀ (i : Fin k),
        M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
        ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
          φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
            frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) →
      ∀ (e : s_src.Elem α₀), M_src.valid e → ElemDefinedAt engM hK B_src a_src e →
        ∃ (res : s_dst.Elem α₀) (dens : List (s_dst.Elem α₀)),
          evalInTower eng.K₀ B_dst vars e = some (res, dens) ∧
          M_dst.valid res ∧
          (∀ d ∈ dens, M_dst.valid d ∧ ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) ∧
          ∃ (hres : M_dst.toF res ∈ R_dst) (he_src : M_src.toF e ∈ R_src),
            φ_dst ⟨M_dst.toF res, hres⟩ =
              frobPowK eng.charP M_exp (φ_src ⟨M_src.toF e, he_src⟩) := by
  have hcharK : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP K eng.charP) := engM.charP_K hK
  induction hsp_src with
  | base _ =>
      intro vars _ _ e he_v he_def
      refine ⟨B_dst.const eng.K₀ e, [], rfl, ?_⟩
      obtain ⟨hv, hmem, heq⟩ := hsp_dst.const_spec he_v he_def.2
      obtain ⟨hsrc_mem, hsrc_eq⟩ := specLocHom_mem (engM.specHom K bound hK) he_def.2
      refine ⟨hv, fun _ h => by simp at h, hmem, hsrc_mem, ?_⟩
      rw [heq, hsrc_eq, engM.frobPowK_specHom hK]
  | @free k' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro vars hlen hvars e he_v ⟨hnum_def, hden_def, hden_ne⟩
      cases vars with
      | nil => simp at hlen
      | cons v₀ vs =>
          have hlen_vs : vs.length = k' := by simp at hlen; omega
          have hvars_vs : ∀ (i : Fin k'),
              M_dst.valid (vs[i.val]'(hlen_vs.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vs[i.val]'(hlen_vs.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vs[i.val]'(hlen_vs.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) := by
            intro i
            simpa [BaseTower.frobPows] using hvars i.succ
          have hv₀ := hvars 0
          simp only [Fin.val_zero, List.getElem_cons_zero, BaseTower.frobPows,
            List.getD_cons_zero, frobPowK_zero_exp] at hv₀
          -- Helper for `mapOptWithDens`:
          have hevalList : ∀ (l : List (s'.Elem α₀)), (∀ c ∈ l, M'.valid c) →
              (∀ c ∈ l, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c) →
              ∃ (cs : List (s_dst.Elem α₀)) (ds : List (s_dst.Elem α₀)),
                mapOptWithDens (evalInTower eng.K₀ B_dst vs) l = some (cs, ds) ∧
                cs.length = l.length ∧
                (∀ c ∈ cs, M_dst.valid c) ∧
                (∀ d ∈ ds, M_dst.valid d ∧ ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) ∧
                ∀ (j : ℕ) (hj : j < l.length) (hj' : j < cs.length),
                  ∃ (hc : M_dst.toF cs[j] ∈ R_dst)
                    (hc_src : M'.toF l[j] ∈ R'),
                    φ_dst ⟨M_dst.toF cs[j], hc⟩ =
                      frobPowK eng.charP M_exp (φ' ⟨M'.toF l[j], hc_src⟩) := by
            intro l
            induction l with
            | nil =>
                intro _ _
                exact ⟨[], [], rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h,
                  fun _ hj _ => by simp at hj⟩
            | cons c rest ihr =>
                intro hl_v hl_def
                obtain ⟨cD, d1, hc_eq, hc_v, hd1_ok, hc_R, hc_src_R, hc_val⟩ :=
                  ih vs hlen_vs hvars_vs c (hl_v c (by simp)) (hl_def c (by simp))
                obtain ⟨cs', d2, hrest_eq, hrest_len, hcs'_v, hd2_ok, hrest_val⟩ :=
                  ihr (fun x hx => hl_v x (by simp [hx])) (fun x hx => hl_def x (by simp [hx]))
                refine ⟨cD :: cs', d1 ++ d2, ?_, by simp [hrest_len], ?_, ?_, ?_⟩
                · simp only [mapOptWithDens, hc_eq, hrest_eq]
                · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
                  · exact hc_v
                  · exact hcs'_v x hx
                · intro d hd; rcases List.mem_append.mp hd with h1 | h2
                  · exact hd1_ok d h1
                  · exact hd2_ok d h2
                · intro j hj hj'
                  cases j with
                  | zero => exact ⟨hc_R, hc_src_R, hc_val⟩
                  | succ j' => exact hrest_val j' (by simpa using hj) (by simpa using hj')
          obtain ⟨numD, d1, hnum_eq, hnum_len, hnumD_v, hd1_ok, hnum_val⟩ :=
            hevalList e.num he_v.1 hnum_def
          obtain ⟨denD, d2, hden_eq, hden_len, hdenD_v, hd2_ok, hden_val⟩ :=
            hevalList e.den he_v.2.1 hden_def
          -- Show `denVal := polyEval (B_dst.field eng.K₀) denD v₀` specializes to `frobPowK M_exp ((e.den)^φ'(a' 0)) ≠ 0`!
          have hdenD_R : ∀ j, (M_dst.polyToF denD).coeff j ∈ R_dst := by
            intro j; rw [M_dst.polyToF_coeff]
            by_cases hj : j < e.den.length
            · rw [List.getElem?_eq_getElem (hden_len.symm ▸ hj)]
              exact (hden_val j hj (hden_len.symm ▸ hj)).choose
            · rw [List.getElem?_eq_none (by omega)]; exact R_dst.zero_mem
          obtain ⟨hden_R_src, hden_ev_ne⟩ := hden_ne F' M' hB' R' φ' hsp'
          obtain ⟨hv₀_R, hv₀_eq⟩ := hv₀.2
          obtain ⟨hdenVal_v, hdenVal_R, hdenVal_eq⟩ :=
            polyEval_spec_subring φ_dst hdenD_v hdenD_R hv₀.1 hv₀_R
          have hden_poly_eq : polyMapSubring φ_dst (M_dst.polyToF denD) hdenD_R =
              polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF e.den) hden_R_src := by
            ext j
            change (polyMapSubring φ_dst (M_dst.polyToF denD) hdenD_R).coeff j =
              (polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF e.den) hden_R_src).coeff j
            rw [polyMapSubring_coeff, polyMapSubring_coeff]
            by_cases hj : j < e.den.length
            · obtain ⟨hc_R, hc_src_R, hc_eq⟩ := hden_val j hj (hden_len.symm ▸ hj)
              have hc1 : (M_dst.polyToF denD).coeff j = M_dst.toF (denD[j]'(hden_len.symm ▸ hj)) := by
                rw [M_dst.polyToF_coeff, List.getElem?_eq_getElem (hden_len.symm ▸ hj)]
              have hc2 : (M'.polyToF e.den).coeff j = M'.toF e.den[j] := by
                rw [M'.polyToF_coeff, List.getElem?_eq_getElem hj]
              rw [show (⟨(M_dst.polyToF denD).coeff j, hdenD_R j⟩ : R_dst) = ⟨_, hc_R⟩ from Subtype.ext hc1,
                show (⟨(M'.polyToF e.den).coeff j, hden_R_src j⟩ : R') = ⟨_, hc_src_R⟩ from Subtype.ext hc2]
              exact hc_eq
            · have hc1 : (M_dst.polyToF denD).coeff j = 0 := by
                rw [M_dst.polyToF_coeff, List.getElem?_eq_none (by omega)]
              have hc2 : (M'.polyToF e.den).coeff j = 0 := by
                rw [M'.polyToF_coeff, List.getElem?_eq_none (by omega)]
              rw [show (⟨(M_dst.polyToF denD).coeff j, hdenD_R j⟩ : R_dst) = 0 from Subtype.ext hc1,
                show (⟨(M'.polyToF e.den).coeff j, hden_R_src j⟩ : R') = 0 from Subtype.ext hc2,
                map_zero, map_zero]
          have hdenVal_φ_ne : φ_dst ⟨M_dst.toF (polyEval (B_dst.field eng.K₀) denD v₀), hdenVal_R⟩ ≠ 0 := by
            rw [hdenVal_eq, hv₀_eq, hden_poly_eq,
              polyMapSubring_comp_frobPowHom φ' eng.charP M_exp hcharK hden_R_src (a' 0)]
            intro h0
            have : (polyMapSubring φ' (M'.polyToF e.den) hden_R_src).eval (a' 0) = 0 := by
              rcases hcharK with h0c | ⟨hp, _⟩
              · simpa [frobPowK, h0c] using h0
              · simp only [frobPowK, hp.ne_zero, ↓reduceIte] at h0
                exact eq_zero_of_pow_eq_zero h0
            exact hden_ev_ne this
          have hdenVal_ne_zero : M_dst.toF (polyEval (B_dst.field eng.K₀) denD v₀) ≠ 0 := fun h0 =>
            hdenVal_φ_ne (by rw [show (⟨M_dst.toF _, hdenVal_R⟩ : R_dst) = 0 from Subtype.ext h0, map_zero])
          have hdenVal_isZero_f : (B_dst.field eng.K₀).isZero (polyEval (B_dst.field eng.K₀) denD v₀) = false := by
            rw [Bool.eq_false_iff]; intro h0
            exact hdenVal_ne_zero ((M_dst.isZero_iff hdenVal_v).mp h0)
          -- Therefore `evalInTower` returns `some (res, denVal :: (d1 ++ d2))`!
          set denVal := polyEval (B_dst.field eng.K₀) denD v₀
          set numVal := polyEval (B_dst.field eng.K₀) numD v₀
          set res := (B_dst.field eng.K₀).mul numVal ((B_dst.field eng.K₀).inv denVal)
          have heval_eq : evalInTower eng.K₀ B_dst (v₀ :: vs) e = some (res, denVal :: (d1 ++ d2)) := by
            change (match mapOptWithDens (evalInTower eng.K₀ B_dst vs) e.num,
                          mapOptWithDens (evalInTower eng.K₀ B_dst vs) e.den with
                    | some (nC, d1), some (dC, d2) =>
                        let K_dst := B_dst.field eng.K₀
                        let nv := polyEval K_dst nC v₀
                        let dv := polyEval K_dst dC v₀
                        if K_dst.isZero dv then none
                        else some (K_dst.mul nv (K_dst.inv dv), dv :: (d1 ++ d2))
                    | _, _ => none) = some (res, denVal :: (d1 ++ d2))
            rw [hnum_eq, hden_eq]
            dsimp only
            rw [hdenVal_isZero_f]
            rfl
          have hsound := evalInTower_sound hsp_dst M_exp hM_char0 (TowerSpec.free hsp')
            (v₀ :: vs) hlen hvars e he_v res (denVal :: (d1 ++ d2)) heval_eq
          have hdens_ok : ∀ d ∈ denVal :: (d1 ++ d2),
              M_dst.valid d ∧ ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0 := by
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · exact ⟨hdenVal_v, hdenVal_R, hdenVal_φ_ne⟩
            · rcases List.mem_append.mp hd with h1 | h2
              · exact hd1_ok d h1
              · exact hd2_ok d h2
          obtain ⟨hres_R, he_src_R, hres_eq⟩ :=
            hsound.2.2 (fun d hd => (hdens_ok d hd).2) ⟨hnum_def, hden_def, hden_ne⟩
          exact ⟨res, denVal :: (d1 ++ d2), heval_eq, hsound.1, hdens_ok, hres_R, he_src_R, hres_eq⟩
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro vars hlen hvars e he_v he_def
      cases vars with
      | nil => simp at hlen
      | cons v₀ vs =>
          have hlen_vs : vs.length = k' := by simp at hlen; omega
          have hvars_vs : ∀ (i : Fin k'),
              M_dst.valid (vs[i.val]'(hlen_vs.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vs[i.val]'(hlen_vs.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vs[i.val]'(hlen_vs.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) := by
            intro i
            simpa [BaseTower.frobPows] using hvars i.succ
          have hevalList : ∀ (l : List (s'.Elem α₀)), (∀ c ∈ l, M'.valid c) →
              (∀ c ∈ l, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c) →
              ∃ (cs : List (s_dst.Elem α₀)) (ds : List (s_dst.Elem α₀)),
                mapOptWithDens (evalInTower eng.K₀ B_dst vs) l = some (cs, ds) ∧
                (∀ d ∈ ds, M_dst.valid d ∧ ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) := by
            intro l
            induction l with
            | nil => intro _ _; exact ⟨[], [], rfl, fun _ h => by simp at h⟩
            | cons c rest ihr =>
                intro hl_v hl_def
                obtain ⟨cD, d1, hc_eq, _, hd1_ok, _, _, _⟩ :=
                  ih vs hlen_vs hvars_vs c (hl_v c (by simp)) (hl_def c (by simp))
                obtain ⟨cs', d2, hrest_eq, hd2_ok⟩ :=
                  ihr (fun x hx => hl_v x (by simp [hx])) (fun x hx => hl_def x (by simp [hx]))
                refine ⟨cD :: cs', d1 ++ d2, ?_, ?_⟩
                · simp only [mapOptWithDens, hc_eq, hrest_eq]
                · intro d hd; rcases List.mem_append.mp hd with h1 | h2
                  · exact hd1_ok d h1
                  · exact hd2_ok d h2
          obtain ⟨cs, ds, hlist_eq, hds_ok⟩ := hevalList e he_v.1 he_def
          set res := polyEval (B_dst.field eng.K₀) cs v₀
          have heval_eq : evalInTower eng.K₀ B_dst (v₀ :: vs) e = some (res, ds) := by
            change (match mapOptWithDens (evalInTower eng.K₀ B_dst vs) e with
                    | some (pC, ds) => some (polyEval (B_dst.field eng.K₀) pC v₀, ds)
                    | none => none) = some (res, ds)
            rw [hlist_eq]
          have hsound := evalInTower_sound hsp_dst M_exp hM_char0
            (TowerSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp' hg_R hroot)
            (v₀ :: vs) hlen hvars e he_v res ds heval_eq
          obtain ⟨hres_R, he_src_R, hres_eq⟩ :=
            hsound.2.2 (fun d hd => (hds_ok d hd).2) he_def
          exact ⟨res, ds, heval_eq, hsound.1, hds_ok, hres_R, he_src_R, hres_eq⟩

lemma evalListInTower_complete {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    (vars : List (s_dst.Elem α₀)) (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) :
    ∀ (l : List (s_src.Elem α₀)), (∀ e ∈ l, M_src.valid e) →
      (∀ e ∈ l, ElemDefinedAt engM hK B_src a_src e) →
      ∃ (res : List (s_dst.Elem α₀)) (dens : List (s_dst.Elem α₀)),
        evalListInTower eng.K₀ B_dst vars l = some (res, dens) ∧
        res.length = l.length ∧
        (∀ x ∈ res, M_dst.valid x) ∧
        (∀ d ∈ dens, M_dst.valid d ∧ ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) ∧
        ∀ (j : ℕ) (hj : j < l.length) (hj' : j < res.length),
          ∃ (hr : M_dst.toF res[j] ∈ R_dst) (he : M_src.toF l[j] ∈ R_src),
            φ_dst ⟨M_dst.toF res[j], hr⟩ =
              frobPowK eng.charP M_exp (φ_src ⟨M_src.toF l[j], he⟩) := by
  intro l
  induction l with
  | nil =>
      intro _ _
      exact ⟨[], [], rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ hj _ => by simp at hj⟩
  | cons e rest ih =>
      intro hl_v hl_def
      obtain ⟨r, d1, he_eq, hr_v, hd1_ok, hr_R, he_R, hr_val⟩ :=
        evalInTower_complete hsp_dst M_exp hM_char0 hsp_src vars hlen hvars e
          (hl_v e (by simp)) (hl_def e (by simp))
      obtain ⟨rs, d2, hrest_eq, hrest_len, hrs_v, hd2_ok, hrest_val⟩ :=
        ih (fun x hx => hl_v x (by simp [hx])) (fun x hx => hl_def x (by simp [hx]))
      refine ⟨r :: rs, d1 ++ d2, ?_, by simp [hrest_len], ?_, ?_, ?_⟩
      · simp only [evalListInTower, mapOptWithDens] at hrest_eq ⊢
        rw [he_eq, hrest_eq]
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hr_v
        · exact hrs_v x hx
      · intro d hd; rcases List.mem_append.mp hd with h1 | h2
        · exact hd1_ok d h1
        · exact hd2_ok d h2
      · intro j hj hj'
        cases j with
        | zero => exact ⟨hr_R, he_R, hr_val⟩
        | succ j' => exact hrest_val j' (by simpa using hj) (by simpa using hj')

lemma evalPolyInTower_complete {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    (vars : List (s_dst.Elem α₀)) (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i)))
    (p : Poly (s_src.Elem α₀)) (hp_v : M_src.PolyValid p)
    (hp_def : ∀ c ∈ p, ElemDefinedAt engM hK B_src a_src c) :
    ∃ (pD : Poly (s_dst.Elem α₀)) (dens : List (s_dst.Elem α₀)),
      evalPolyInTower eng.K₀ B_dst vars p = some (pD, dens) ∧
      M_dst.PolyValid pD ∧
      (∀ d ∈ dens, M_dst.valid d ∧ ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) ∧
      ∃ (hpD_R : ∀ j, (M_dst.polyToF pD).coeff j ∈ R_dst)
        (hp_R : ∀ j, (M_src.polyToF p).coeff j ∈ R_src),
        polyMapSubring φ_dst (M_dst.polyToF pD) hpD_R =
          polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ_src) (M_src.polyToF p) hp_R := by
  have hev_eq : ∃ (pD : Poly (s_dst.Elem α₀)) (dens : List (s_dst.Elem α₀)),
      evalPolyInTower eng.K₀ B_dst vars p = some (pD, dens) ∧
      (∀ d ∈ dens, M_dst.valid d ∧ ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) := by
    induction p with
    | nil => exact ⟨[], [], rfl, fun _ h => by simp at h⟩
    | cons c rest ihp =>
        obtain ⟨vc, dc, hc_eq, _, hdc_ok, _, _, _⟩ :=
          evalInTower_complete hsp_dst M_exp hM_char0 hsp_src vars hlen hvars c
            (hp_v c (by simp)) (hp_def c (by simp))
        obtain ⟨vcs, dcs, hrest_eq, hdcs_ok⟩ :=
          ihp (fun x hx => hp_v x (by simp [hx])) (fun x hx => hp_def x (by simp [hx]))
        refine ⟨vc :: vcs, dc ++ dcs, ?_, ?_⟩
        · simp only [evalPolyInTower, hc_eq, hrest_eq]
        · intro d hd; rcases List.mem_append.mp hd with h1 | h2
          · exact hdc_ok d h1
          · exact hdcs_ok d h2
  obtain ⟨pD, dens, hev_eq, hdens_ok⟩ := hev_eq
  have hsound := evalPolyInTower_sound hsp_dst M_exp hM_char0 hsp_src hlen hvars p hp_v pD dens hev_eq
  obtain ⟨hpD_R, hp_R, hpoly_eq⟩ := hsound.2.2.2 (fun d hd => (hdens_ok d hd).2) hp_def
  exact ⟨pD, dens, hev_eq, hsound.1, hdens_ok, hpD_R, hp_R, hpoly_eq⟩

/-! ## Section 4: Resultant Specialization (`polyResultant_spec_subring`) -/

private lemma coeff_finset_sum {S ι : Type*} [Semiring S] (s : Finset ι) (f : ι → Polynomial S)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa using (Polynomial.lcoeff S n).map_sum (f := f) (s := s)

/-- Companion-matrix / `AdjoinRoot` multiplication matrix for a monic polynomial `p ∈ S[X]`
of degree `d`: `mulMat p q` is the `d × d` matrix of multiplication by `q` in the power basis
`1, X, …, X^{d-1}` of `S[X]/(p)`. -/
private noncomputable def mulModMat {S : Type*} [CommRing S] (p q : Polynomial S)
    (d : ℕ) : Matrix (Fin d) (Fin d) S :=
  fun i j => ((q * Polynomial.X ^ j.val) %ₘ p).coeff i.val

private lemma mulModMat_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    {p q : Polynomial S} (hp_mon : p.Monic) (d : ℕ) :
    (mulModMat p q d).map f = mulModMat (p.map f) (q.map f) d := by
  ext i j
  simp only [Matrix.map_apply, mulModMat]
  have hmod : ((q * Polynomial.X ^ j.val) %ₘ p).map f =
      ((q.map f * Polynomial.X ^ j.val) %ₘ (p.map f)) := by
    have h1 := Polynomial.map_modByMonic f hp_mon (p := q * Polynomial.X ^ j.val)
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] using h1
  rw [← Polynomial.coeff_map, hmod]

/-- Over an algebraically closed field `Ω`, for monic `p ∈ Ω[X]` of degree `d` and any `q ∈ Ω[X]`,
`(mulModMat p q d).det = (p.roots.map fun r => q.eval r).prod`! -/
private lemma mulModMat_det_eq_prod_roots {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (p q : Polynomial Ω) (hp_mon : p.Monic) :
    (mulModMat p q p.natDegree).det = (p.roots.map fun r => q.eval r).prod := by
  -- Prove by strong induction on `p.natDegree`!
  -- Wait: for `p = 1` (`d = 0`), `det` of `0 × 0` matrix is `1 = ∏∅`.
  -- For `d ≥ 1`, `p` has a root `r : Ω`, so `p = (X - C r) * p₁` with `p₁` monic of degree `d - 1`!
  -- In the basis `{ (X - C r) * 1, …, (X - C r) * X^{d-2}, 1 }` of `Ω[X]/(p)` (change-of-basis
  -- matrix has determinant `±1` / invertible!), multiplication by `q` is block upper triangular:
  --   top-left `(d-1) × (d-1)` block = `mulModMat p₁ q (d-1)`,
  --   bottom-right `1 × 1` entry = `q.eval r`!
  -- So `det(mulModMat p q d) = det(mulModMat p₁ q (d-1)) * q.eval r`!
  generalize hd : p.natDegree = d
  induction d generalizing p with
  | zero =>
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hd
      subst hp1
      simp [Matrix.det_isEmpty]
  | succ d' ih =>
      have hp_deg_pos : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (ne_of_gt hp_deg_pos)
      obtain ⟨p₁, hp_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hp₁_mon : p₁.Monic := by
        have hlc := congr_arg Polynomial.leadingCoeff hp_eq
        rw [hp_mon.leadingCoeff, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C r).leadingCoeff,
          one_mul] at hlc
        exact hlc.symm
      have hp₁_deg : p₁.natDegree = d' := by
        have h1 := congr_arg Polynomial.natDegree hp_eq
        rw [hd, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hp₁_mon.ne_zero,
          Polynomial.natDegree_X_sub_C] at h1
        omega
      have hroots_p : p.roots = r ::ₘ p₁.roots := by
        rw [hp_eq, Polynomial.roots_mul (mul_ne_zero (Polynomial.monic_X_sub_C r).ne_zero hp₁_mon.ne_zero),
          Polynomial.roots_X_sub_C]
        simp
      rw [hroots_p, Multiset.map_cons, Multiset.prod_cons, ← ih p₁ hp₁_mon hp₁_deg]
      -- Build the explicit change-of-basis matrix `B : Matrix (Fin (d'+1)) (Fin (d'+1)) Ω`:
      -- Column `j` (`j < d'`): coefficients of `(X - C r) * X^j` (i.e. `X^{j+1} - r * X^j`).
      -- Column `d'`: `[1, 0, …, 0]` (constant polynomial `1`).
      -- Notice `B` is lower-triangular with `-r`? No, upper/lower triangular with `1`s on the anti-diagonal,
      -- OR better: put column `0` = `[1, 0, …, 0]` (`1`) and column `j+1` = `(X - C r) * X^j` (`X^{j+1} - r X^j`)!
      -- Then `B` is **UPPER TRIANGULAR WITH ALL `1`s ON THE DIAGONAL**!!
      -- Check:
      --   col 0: `1` -> coeff 0 is `1`, coeff `i > 0` is `0`!
      --   col `j+1`: `X^{j+1} - r * X^j` -> coeff `j+1` is `1`, coeff `j` is `-r`, coeff `i > j+1` is `0`!
      -- So `B` is UPPER TRIANGULAR with `B i i = 1` -> `B.det = 1`!!
      let B : Matrix (Fin (d' + 1)) (Fin (d' + 1)) Ω := fun i j =>
        if j.val = 0 then (if i.val = 0 then 1 else 0)
        else ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1)).coeff i.val
      have hB_ut : B.BlockTriangular id := by
        intro i j hij
        dsimp only [B]
        split_ifs with hj0 hi0
        · have hj_lt : j.val < i.val := hij
          omega
        · rfl
        · have hj_pos : 1 ≤ j.val := by omega
          have hdeg : ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1)).natDegree ≤ j.val := by
            refine (Polynomial.natDegree_mul_le).trans ?_
            rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]; omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hij)
      have hB_diag : ∀ i : Fin (d' + 1), B i i = 1 := by
        intro i; dsimp only [B]
        split_ifs with hi0
        · simp [hi0]
        · have hi_eq : i.val = (i.val - 1) + 1 := by omega
          rw [sub_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_sub,
            hi_eq, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
          have h2 : i.val - 1 ≠ i.val - 1 + 1 := by omega
          simp [h2]
      have hB_det : B.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hB_ut]
        exact Finset.prod_eq_one fun i _ => hB_diag i
      -- Now define the block-upper-triangular matrix `T` with `T 0 0 = q.eval r`,
      -- `T (i+1) 0 = 0`, and `T (i+1) (j+1) = mulModMat p₁ q d' i j`!
      -- Specifically, for column `0` (`1`): `q * 1 %ₘ p = q.eval r * 1 + (X - C r) * u_0` (deg `u_0 < d'`),
      -- so `mulModMat p q (d'+1) * B` on column `0` has `T 0 0 = q.eval r` and `T (i+1) 0 = u_0.coeff i`!
      -- WAIT: `T` is LOWER-block-triangular (row 0 has `q.eval r` at `(0,0)` and `0` at `(0, j+1)`!), because:
      -- For `j ≥ 1`, `q * ((X - C r) * X^{j-1}) %ₘ ((X - C r) * p₁) = (X - C r) * ((q * X^{j-1}) %ₘ p₁)`!
      -- So its expansion in the basis `{1, (X - C r), …, (X - C r) X^{d'-1}}` has **ZERO** in row `0`
      -- and `(mulModMat p₁ q d' i (j-1))` in row `i+1`!
      -- So `T` is **BLOCK LOWER TRIANGULAR** (`T 0 (j+1) = 0`), with `T 0 0 = q.eval r` and
      -- bottom-right block = `mulModMat p₁ q d'`!!
      -- And `mulModMat p q (d' + 1) * B = B * T`!
      -- Taking `.det` on both sides: `det(mulModMat) * 1 = 1 * det(T) = q.eval r * det(mulModMat p₁ q d')`!!
      obtain ⟨u₀, hu₀⟩ := Polynomial.dvd_iff_isRoot.mpr
        (show (q %ₘ p - Polynomial.C (q.eval r)).IsRoot r by
          change (q %ₘ p - Polynomial.C (q.eval r)).eval r = 0
          rw [Polynomial.eval_sub, Polynomial.eval_C]
          have hdm := Polynomial.modByMonic_add_div q p
          have hev := congr_arg (Polynomial.eval r) hdm
          rw [Polynomial.eval_add, Polynomial.eval_mul, hr, zero_mul, add_zero] at hev
          rw [hev, sub_self])
      have hu₀_eq : q %ₘ p = Polynomial.C (q.eval r) + (Polynomial.X - Polynomial.C r) * u₀ := by
        have := eq_add_of_sub_eq hu₀; rw [add_comm]; exact this
      have hu₀_deg : u₀.natDegree < d' ∨ u₀ = 0 := by
        by_cases h0 : u₀ = 0
        · exact Or.inr h0
        · left
          have hdeg_q : (q %ₘ p).degree < p.degree := Polynomial.degree_modByMonic_lt q hp_mon
          have hdeg_sub : (q %ₘ p - Polynomial.C (q.eval r)).degree < p.degree :=
            lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg_q
              (lt_of_le_of_lt Polynomial.degree_C_le hp_deg_pos))
          rw [hu₀, Polynomial.degree_mul, Polynomial.degree_X_sub_C,
            Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hp_mon.ne_zero, hd] at hdeg_sub
          have h1 : (1 : WithBot ℕ) + (u₀.natDegree : WithBot ℕ) = ((1 + u₀.natDegree : ℕ) : WithBot ℕ) := rfl
          rw [h1] at hdeg_sub
          have h2 : 1 + u₀.natDegree < d' + 1 := by exact_mod_cast hdeg_sub
          omega
      let T : Matrix (Fin (d' + 1)) (Fin (d' + 1)) Ω := fun i j =>
        if hj0 : j.val = 0 then
          if i.val = 0 then q.eval r else u₀.coeff (i.val - 1)
        else
          if hi0 : i.val = 0 then 0 else mulModMat p₁ q d' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
      -- Helper: for any polynomial `f` with `f.degree < p.degree`, `M * vec(f) = vec((q * f) %ₘ p)`:
      have hmul_vec : ∀ (f : Polynomial Ω), (∀ k ≥ d' + 1, f.coeff k = 0) →
          ∀ i : Fin (d' + 1),
            (∑ k : Fin (d' + 1), mulModMat p q (d' + 1) i k * f.coeff k.val) =
              ((q * f) %ₘ p).coeff i.val := by
        intro f hf_deg i
        have hf_sum : f = ∑ k : Fin (d' + 1), Polynomial.C (f.coeff k.val) * Polynomial.X ^ k.val := by
          ext n
          rw [coeff_finset_sum]
          by_cases hn : n < d' + 1
          · rw [Finset.sum_eq_single ⟨n, hn⟩]
            · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            · intro k _ hk
              have hne : n ≠ k.val := fun h => hk (Fin.ext h.symm)
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [hf_deg n (by omega)]
            symm
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : n ≠ k.val := by omega
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        have hqf : (q * f) %ₘ p =
            ∑ k : Fin (d' + 1), Polynomial.C (f.coeff k.val) * ((q * Polynomial.X ^ k.val) %ₘ p) := by
          conv_lhs => rw [hf_sum, Finset.mul_sum]
          have hmod_sum : ∀ (s : Finset (Fin (d' + 1))) (g : Fin (d' + 1) → Polynomial Ω),
              (∑ k ∈ s, g k) %ₘ p = ∑ k ∈ s, (g k %ₘ p) := by
            intro s g
            classical
            induction s using Finset.induction_on with
            | empty => simp [Polynomial.zero_modByMonic]
            | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ihs]
          rw [hmod_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : q * (Polynomial.C (f.coeff k.val) * Polynomial.X ^ k.val) =
              Polynomial.C (f.coeff k.val) * (q * Polynomial.X ^ k.val) := by ring
          rw [h1]
          -- `(C c * g) %ₘ p = C c * (g %ₘ p)` since `p` is monic:
          have hdm := Polynomial.modByMonic_add_div (q * Polynomial.X ^ k.val) p
          have hdeg_lt : (Polynomial.C (f.coeff k.val) * ((q * Polynomial.X ^ k.val) %ₘ p)).degree < p.degree :=
            lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (add_le_of_nonpos_left Polynomial.degree_C_le))
              (Polynomial.degree_modByMonic_lt _ hp_mon)
          have heq_m : Polynomial.C (f.coeff k.val) * (q * Polynomial.X ^ k.val) =
              Polynomial.C (f.coeff k.val) * ((q * Polynomial.X ^ k.val) %ₘ p) +
                p * (Polynomial.C (f.coeff k.val) * ((q * Polynomial.X ^ k.val) /ₘ p)) := by
            conv_lhs => rw [← hdm]
            ring
          rw [heq_m, Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_zero_iff_dvd hp_mon).mpr (dvd_mul_right p _), add_zero,
            (Polynomial.modByMonic_eq_self_iff hp_mon).mpr hdeg_lt]
        rw [hqf, coeff_finset_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_C_mul, mul_comm]; rfl
      -- Verify `mulModMat p q (d' + 1) * B = B * T`:
      have hconj : mulModMat p q (d' + 1) * B = B * T := by
        ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        by_cases hj0 : j.val = 0
        · -- Column 0: `B _ j` is `1`, so LHS = `(q * 1 %ₘ p).coeff i`:
          have hB_col0 : ∀ k : Fin (d' + 1), B k j = (1 : Polynomial Ω).coeff k.val := by
            intro k; simp only [B, hj0, ↓reduceIte, Polynomial.coeff_one]
          have hLHS : ∑ k : Fin (d' + 1), mulModMat p q (d' + 1) i k * B k j = (q %ₘ p).coeff i.val := by
            simp_rw [hB_col0]
            have := hmul_vec 1 (fun k hk => by rw [Polynomial.coeff_one, if_neg (by omega)]) i
            simpa using this
          rw [hLHS, hu₀_eq, Polynomial.coeff_add, Polynomial.coeff_C]
          -- RHS: `B i 0 * q.eval r + ∑_{k ≥ 1} B i k * u₀.coeff (k-1)`:
          have hRHS : ∑ k : Fin (d' + 1), B i k * T k j =
              (if i.val = 0 then q.eval r else 0) + ((Polynomial.X - Polynomial.C r) * u₀).coeff i.val := by
            rw [Fin.sum_univ_succ]
            simp only [T, hj0, ↓reduceIte, ↓reduceDIte, Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, Nat.add_sub_cancel]
            congr 1
            · simp only [B, Fin.val_zero, ↓reduceIte]; split_ifs <;> simp
            · have hu₀_sum : u₀ = ∑ k : Fin d', Polynomial.C (u₀.coeff k.val) * Polynomial.X ^ k.val := by
                ext n
                rw [coeff_finset_sum]
                by_cases hn : n < d'
                · rw [Finset.sum_eq_single ⟨n, hn⟩]
                  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                  · intro k _ hk; have hne : n ≠ k.val := fun h => hk (Fin.ext h.symm)
                    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · have h0 : u₀.coeff n = 0 := by
                    rcases hu₀_deg with hlt | rfl
                    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                    · simp
                  rw [h0]; symm
                  refine Finset.sum_eq_zero fun k _ => ?_
                  have hne : n ≠ k.val := by omega
                  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
              conv_rhs => rw [hu₀_sum, Finset.mul_sum, coeff_finset_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hB_succ : B i k.succ = ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ k.val).coeff i.val := by
                simp only [B, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel]
              rw [hB_succ, show (Polynomial.X - Polynomial.C r) * (Polynomial.C (u₀.coeff k.val) * Polynomial.X ^ k.val) =
                Polynomial.C (u₀.coeff k.val) * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ k.val) by ring,
                Polynomial.coeff_C_mul, mul_comm]
          rw [hRHS]
        · -- Column `j ≥ 1`: `B _ j` is `(X - C r) * X^{j-1}`!
          have hB_colj : ∀ k : Fin (d' + 1),
              B k j = ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1)).coeff k.val := by
            intro k; simp only [B, hj0, ↓reduceIte]
          have hdeg_bj : ∀ k ≥ d' + 1,
              ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1)).coeff k = 0 := by
            intro k hk
            refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (by omega : j.val < k))
            refine Polynomial.natDegree_mul_le.trans ?_
            rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]; omega
          have hLHS : ∑ k : Fin (d' + 1), mulModMat p q (d' + 1) i k * B k j =
              ((q * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1))) %ₘ p).coeff i.val := by
            simp_rw [hB_colj]
            exact hmul_vec _ hdeg_bj i
          -- Note: `(q * ((X - C r) * X^{j-1})) %ₘ ((X - C r) * p₁) = (X - C r) * ((q * X^{j-1}) %ₘ p₁)`!
          set rem := (q * Polynomial.X ^ (j.val - 1)) %ₘ p₁
          have hmod_fac : (q * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1))) %ₘ p =
              (Polynomial.X - Polynomial.C r) * rem := by
            have hdm := Polynomial.modByMonic_add_div (q * Polynomial.X ^ (j.val - 1)) p₁
            have hdeg_lt : ((Polynomial.X - Polynomial.C r) * rem).degree < p.degree := by
              rw [hp_eq, Polynomial.degree_mul, Polynomial.degree_mul]
              exact WithBot.add_lt_add_left (by rw [Polynomial.degree_X_sub_C]; exact WithBot.coe_ne_bot)
                (Polynomial.degree_modByMonic_lt _ hp₁_mon)
            have heq_m : q * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1)) =
                (Polynomial.X - Polynomial.C r) * rem +
                  p * ((q * Polynomial.X ^ (j.val - 1)) /ₘ p₁) := by
              rw [hp_eq]
              calc q * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1))
                  = (Polynomial.X - Polynomial.C r) * (q * Polynomial.X ^ (j.val - 1)) := by ring
                _ = (Polynomial.X - Polynomial.C r) * (rem + p₁ * ((q * Polynomial.X ^ (j.val - 1)) /ₘ p₁)) := by
                    rw [hdm]
                _ = (Polynomial.X - Polynomial.C r) * rem +
                    (Polynomial.X - Polynomial.C r) * p₁ * ((q * Polynomial.X ^ (j.val - 1)) /ₘ p₁) := by ring
            rw [heq_m, Polynomial.add_modByMonic,
              (Polynomial.modByMonic_eq_zero_iff_dvd hp_mon).mpr (dvd_mul_right p _), add_zero,
              (Polynomial.modByMonic_eq_self_iff hp_mon).mpr hdeg_lt]
          rw [hLHS, hmod_fac]
          -- RHS = `∑_{k ≥ 1} B i k * rem.coeff (k - 1) = ((X - C r) * rem).coeff i`:
          rw [Fin.sum_univ_succ]
          simp only [T, hj0, ↓reduceDIte, Fin.val_zero, mul_zero, zero_add, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          have hrem_sum : rem = ∑ k : Fin d', Polynomial.C (rem.coeff k.val) * Polynomial.X ^ k.val := by
            ext n
            rw [coeff_finset_sum]
            by_cases hn : n < d'
            · rw [Finset.sum_eq_single ⟨n, hn⟩]
              · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              · intro k _ hk; have hne : n ≠ k.val := fun h => hk (Fin.ext h.symm)
                simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hdeg_r : rem.degree < (d' : WithBot ℕ) := by
                rw [← hp₁_deg, ← Polynomial.degree_eq_natDegree hp₁_mon.ne_zero]
                exact Polynomial.degree_modByMonic_lt _ hp₁_mon
              have h0 : rem.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt
                (lt_of_lt_of_le hdeg_r (by exact_mod_cast (by omega : d' ≤ n)))
              rw [h0]; symm
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : n ≠ k.val := by omega
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
          conv_lhs => rw [hrem_sum, Finset.mul_sum, coeff_finset_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hB_succ : B i k.succ = ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ k.val).coeff i.val := by
            simp only [B, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
          rw [hB_succ, show (Polynomial.X - Polynomial.C r) * (Polynomial.C (rem.coeff k.val) * Polynomial.X ^ k.val) =
            Polynomial.C (rem.coeff k.val) * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ k.val) by ring,
            Polynomial.coeff_C_mul, mul_comm]
          rfl
      -- Now take `.det` of `hconj`: `det(mulModMat p q (d'+1)) = det(T) = q.eval r * det(mulModMat p₁ q d')`!
      have hdet_eq : (mulModMat p q (d' + 1)).det = T.det := by
        have h1 := congr_arg Matrix.det hconj
        rw [Matrix.det_mul, Matrix.det_mul, hB_det, mul_one, one_mul] at h1
        exact h1
      rw [hdet_eq, Matrix.det_succ_row_zero]
      rw [Fin.sum_univ_succ]
      have hrest0 : ∑ j : Fin d', (-1 : Ω) ^ j.succ.val * T 0 j.succ * (T.submatrix Fin.succ j.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hT0 : T 0 j.succ = 0 := by
          simp only [T, Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        rw [hT0, mul_zero, zero_mul]
      rw [hrest0, add_zero]
      have hT00 : T 0 0 = q.eval r := by simp [T]
      have hsub : T.submatrix Fin.succ (Fin.succAbove 0) = mulModMat p₁ q d' := by
        ext i j
        change T i.succ j.succ = mulModMat p₁ q d' i j
        simp only [T, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
      rw [hT00, hsub, Fin.val_zero, pow_zero, one_mul]

/-- **Resultant Specialization Theorem**: for any monic polynomial `p` and arbitrary polynomial `q`
with coefficients in `R ⊆ F` and ring hom `φ : R →+* K`, `M.toF (polyResultant K_c p q)` lies in `R`,
and `φ (polyResultant K_c p q)` equals `∏_{β ∈ roots(p^φ)} (q^φ)(β)` in `AlgebraicClosure K`!
In particular:
- `φ (polyResultant K_c p q) ≠ 0 ↔ ∀ β : AlgebraicClosure K, (p^φ)(β) = 0 → (q^φ)(β) ≠ 0`
- For `q = polyDeriv K_c p`: `φ (polyResultant K_c p (polyDeriv K_c p)) ≠ 0 ↔ (p^φ).Separable`! -/
lemma polyResultant_spec_subring {α : Type} {K_c : CompField α} {F K : Type*}
    [Field F] [Field K] {M : CompFieldModel K_c F} {R : Subring F} (φ : R →+* K)
    {p q : Poly α} (hp_v : M.PolyValid p) (hq_v : M.PolyValid q)
    (hp_mon : (M.polyToF p).Monic) (hp_deg : 1 ≤ (M.polyToF p).natDegree)
    (hp_R : ∀ j, (M.polyToF p).coeff j ∈ R) (hq_R : ∀ j, (M.polyToF q).coeff j ∈ R) :
    M.valid (polyResultant K_c p q) ∧
    ∃ hres_R : M.toF (polyResultant K_c p q) ∈ R,
      (φ ⟨M.toF (polyResultant K_c p q), hres_R⟩ ≠ 0 ↔
        ∀ β : AlgebraicClosure K,
          ((polyMapSubring φ (M.polyToF p) hp_R).map (algebraMap K (AlgebraicClosure K))).eval β = 0 →
          ((polyMapSubring φ (M.polyToF q) hq_R).map (algebraMap K (AlgebraicClosure K))).eval β ≠ 0) := by
  let ΩF := AlgebraicClosure F
  let ιF : F →+* ΩF := algebraMap F ΩF
  obtain ⟨hres_v, hres_alg⟩ := M.polyResultant_spec ιF hp_v hq_v
  set pR := polyLiftSubring (M.polyToF p) hp_R
  set qR := polyLiftSubring (M.polyToF q) hq_R
  set d := (M.polyToF p).natDegree
  have hpR_mon : pR.Monic := by
    have h1 : pR.map R.subtype = M.polyToF p := polyLiftSubring_map_subtype (M.polyToF p) hp_R
    have hdeg : pR.natDegree = d := by
      rw [← Polynomial.natDegree_map_eq_of_injective (f := R.subtype) Subtype.val_injective, h1]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    change R.subtype (pR.coeff d) = 1
    rw [← Polynomial.coeff_map, h1]
    exact hp_mon.leadingCoeff
  let detR : R := (mulModMat pR qR d).det
  -- Show `detR.1 = M.toF (polyResultant K_c p q)` by mapping into `ΩF`!
  have hdet_eq : detR.1 = M.toF (polyResultant K_c p q) := by
    apply ιF.injective
    rw [hres_alg]
    have hmap_det : ιF detR.1 = ((mulModMat pR qR d).map (ιF.comp R.subtype)).det := by
      change (ιF.comp R.subtype) (mulModMat pR qR d).det = _
      exact RingHom.map_det (ιF.comp R.subtype) (mulModMat pR qR d)
    rw [hmap_det, mulModMat_map (ιF.comp R.subtype) hpR_mon d]
    have hp_map : pR.map (ιF.comp R.subtype) = (M.polyToF p).map ιF := by
      rw [← Polynomial.map_map, polyLiftSubring_map_subtype]
    have hq_map : qR.map (ιF.comp R.subtype) = (M.polyToF q).map ιF := by
      rw [← Polynomial.map_map, polyLiftSubring_map_subtype]
    have hd_map : ((M.polyToF p).map ιF).natDegree = d :=
      Polynomial.natDegree_map_eq_of_injective ιF.injective (M.polyToF p)
    rw [hp_map, hq_map, ← hd_map, mulModMat_det_eq_prod_roots _ _ (hp_mon.map ιF)]
    unfold CompFieldModel.algResultant
    by_cases hq0 : M.polyToF q = 0
    · rw [if_pos (Or.inr hq0), hq0, Polynomial.map_zero]
      have hpos : 0 < ((M.polyToF p).map ιF).degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ (ne_of_gt hpos)
      have hr_mem : r ∈ ((M.polyToF p).map ιF).roots :=
        (Polynomial.mem_roots (hp_mon.map ιF).ne_zero).mpr hr
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr_mem, Polynomial.eval_zero⟩)
    · rw [if_neg (not_or.mpr ⟨hp_mon.ne_zero, hq0⟩), hp_mon.leadingCoeff, map_one, one_pow, one_mul]
  have hres_R : M.toF (polyResultant K_c p q) ∈ R := hdet_eq ▸ detR.2
  refine ⟨hres_v, hres_R, ?_⟩
  let ΩK := AlgebraicClosure K
  let ιK : K →+* ΩK := algebraMap K ΩK
  have hsub_det : (⟨M.toF (polyResultant K_c p q), hres_R⟩ : R) = detR := Subtype.ext hdet_eq.symm
  rw [hsub_det]
  -- Map `φ detR` into `ΩK`:
  have hφ_det : ιK (φ detR) =
      (((polyMapSubring φ (M.polyToF p) hp_R).map ιK).roots.map fun β =>
        ((polyMapSubring φ (M.polyToF q) hq_R).map ιK).eval β).prod := by
    have h1 : ιK (φ detR) = ((mulModMat pR qR d).map (ιK.comp φ)).det := by
      change (ιK.comp φ) (mulModMat pR qR d).det = _
      exact RingHom.map_det (ιK.comp φ) (mulModMat pR qR d)
    rw [h1, mulModMat_map (ιK.comp φ) hpR_mon d]
    have hpK : pR.map (ιK.comp φ) = (polyMapSubring φ (M.polyToF p) hp_R).map ιK := by
      rw [← Polynomial.map_map]; rfl
    have hqK : qR.map (ιK.comp φ) = (polyMapSubring φ (M.polyToF q) hq_R).map ιK := by
      rw [← Polynomial.map_map]; rfl
    have hpK_mon : ((polyMapSubring φ (M.polyToF p) hp_R).map ιK).Monic :=
      (polyMapSubring_monic φ hp_R hp_mon).1.map ιK
    have hdK : ((polyMapSubring φ (M.polyToF p) hp_R).map ιK).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective ιK.injective,
        (polyMapSubring_monic φ hp_R hp_mon).2]
    rw [hpK, hqK, ← hdK, mulModMat_det_eq_prod_roots _ _ hpK_mon]
  have hpK_nz : (polyMapSubring φ (M.polyToF p) hp_R).map ιK ≠ 0 :=
    ((polyMapSubring_monic φ hp_R hp_mon).1.map ιK).ne_zero
  constructor
  · intro hne β hβ hqβ
    have hprod_ne : (((polyMapSubring φ (M.polyToF p) hp_R).map ιK).roots.map fun β =>
        ((polyMapSubring φ (M.polyToF q) hq_R).map ιK).eval β).prod ≠ 0 := by
      rw [← hφ_det]; exact mt (fun h => ιK.injective (h.trans (map_zero _).symm)) hne
    have hβ_mem : β ∈ ((polyMapSubring φ (M.polyToF p) hp_R).map ιK).roots :=
      (Polynomial.mem_roots hpK_nz).mpr hβ
    have h0_mem : (0 : ΩK) ∈ ((polyMapSubring φ (M.polyToF p) hp_R).map ιK).roots.map fun β =>
        ((polyMapSubring φ (M.polyToF q) hq_R).map ιK).eval β :=
      Multiset.mem_map.mpr ⟨β, hβ_mem, hqβ⟩
    exact hprod_ne (Multiset.prod_eq_zero h0_mem)
  · intro hall h0
    have hprod_0 : (((polyMapSubring φ (M.polyToF p) hp_R).map ιK).roots.map fun β =>
        ((polyMapSubring φ (M.polyToF q) hq_R).map ιK).eval β).prod = 0 := by
      rw [← hφ_det, h0, map_zero]
    obtain ⟨β, hβ_mem, hqβ⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_0)
    exact hall β ((Polynomial.mem_roots hpK_nz).mp hβ_mem) hqβ

/-- Corollary: for monic `p` with coefficients in `R`, `φ (polyResultant K_c p (polyDeriv K_c p)) ≠ 0`
iff `(polyMapSubring φ (M.polyToF p) hp_R).Separable`! -/
lemma polyResultant_deriv_sep_iff {α : Type} {K_c : CompField α} {F K : Type*}
    [Field F] [Field K] {M : CompFieldModel K_c F} {R : Subring F} (φ : R →+* K)
    {p : Poly α} (hp_v : M.PolyValid p) (hp_mon : (M.polyToF p).Monic)
    (hp_deg : 1 ≤ (M.polyToF p).natDegree)
    (hp_R : ∀ j, (M.polyToF p).coeff j ∈ R) :
    M.valid (polyResultant K_c p (polyDeriv K_c p)) ∧
    ∃ hres_R : M.toF (polyResultant K_c p (polyDeriv K_c p)) ∈ R,
      (φ ⟨M.toF (polyResultant K_c p (polyDeriv K_c p)), hres_R⟩ ≠ 0 ↔
        (polyMapSubring φ (M.polyToF p) hp_R).Separable) := by
  have hd_v : M.PolyValid (polyDeriv K_c p) := M.polyValid_deriv hp_v
  have hd_eq : M.polyToF (polyDeriv K_c p) = Polynomial.derivative (M.polyToF p) :=
    M.polyToF_deriv hp_v
  have hd_R : ∀ j, (M.polyToF (polyDeriv K_c p)).coeff j ∈ R := by
    intro j; rw [hd_eq, Polynomial.coeff_derivative]
    exact R.mul_mem (hp_R (j + 1)) (R.add_mem (natCast_mem R j) R.one_mem)
  obtain ⟨hres_v, hres_R, hiff⟩ := polyResultant_spec_subring φ hp_v hd_v hp_mon hp_deg hp_R hd_R
  refine ⟨hres_v, hres_R, hiff.trans ?_⟩
  let ΩK := AlgebraicClosure K
  let ιK : K →+* ΩK := algebraMap K ΩK
  have hderiv_map : polyMapSubring φ (M.polyToF (polyDeriv K_c p)) hd_R =
      Polynomial.derivative (polyMapSubring φ (M.polyToF p) hp_R) := by
    ext j
    change (polyMapSubring φ _ hd_R).coeff j = (Polynomial.derivative (polyMapSubring φ _ hp_R)).coeff j
    rw [polyMapSubring_coeff, Polynomial.coeff_derivative, polyMapSubring_coeff]
    have h1 : (M.polyToF (polyDeriv K_c p)).coeff j = (M.polyToF p).coeff (j + 1) * ((j + 1 : ℕ) : F) := by
      rw [hd_eq, Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
    have hsub : (⟨(M.polyToF (polyDeriv K_c p)).coeff j, hd_R j⟩ : R) =
        ⟨(M.polyToF p).coeff (j + 1), hp_R (j + 1)⟩ * ((j + 1 : ℕ) : R) := Subtype.ext h1
    rw [hsub, map_mul, map_natCast, Nat.cast_add, Nat.cast_one]
  rw [hderiv_map, ← Polynomial.derivative_map]
  set f := (polyMapSubring φ (M.polyToF p) hp_R).map ιK
  rw [← Polynomial.separable_map ιK]
  -- Over `ΩK` (algebraically closed), `f.Separable ↔ ∀ β, f.eval β = 0 → f.derivative.eval β ≠ 0`!
  constructor
  · intro hall
    classical
    -- If `¬ f.Separable`, then `gcd f f.derivative` has degree `≥ 1`, hence has a root `β` in `ΩK`!
    by_contra hnot
    have hgcd_deg : 0 < (EuclideanDomain.gcd f f.derivative).degree := by
      by_contra hle
      have hunit : IsUnit (EuclideanDomain.gcd f f.derivative) := by
        have hnz : EuclideanDomain.gcd f f.derivative ≠ 0 := by
          intro h0
          have := EuclideanDomain.gcd_eq_zero_iff.mp h0
          exact ((polyMapSubring_monic φ hp_R hp_mon).1.map ιK).ne_zero this.1
        have hd0 : (EuclideanDomain.gcd f f.derivative).natDegree = 0 := by
          by_contra hpos
          exact hle (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro hc0
        exact hnz (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc0, map_zero])
      obtain ⟨u, hu⟩ := hunit
      have hbez := EuclideanDomain.gcd_eq_gcd_ab f f.derivative
      exact hnot ⟨(↑u⁻¹ : Polynomial ΩK) * EuclideanDomain.gcdA f f.derivative,
        (↑u⁻¹ : Polynomial ΩK) * EuclideanDomain.gcdB f f.derivative, by
          calc (↑u⁻¹ : Polynomial ΩK) * EuclideanDomain.gcdA f f.derivative * f +
                (↑u⁻¹ : Polynomial ΩK) * EuclideanDomain.gcdB f f.derivative * f.derivative
              = (↑u⁻¹ : Polynomial ΩK) * (f * EuclideanDomain.gcdA f f.derivative +
                  f.derivative * EuclideanDomain.gcdB f f.derivative) := by ring
            _ = (↑u⁻¹ : Polynomial ΩK) * ↑u := by rw [← hbez, hu]
            _ = 1 := Units.inv_mul u⟩
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root _ (ne_of_gt hgcd_deg)
    have hβ_f : f.eval β = 0 := by
      obtain ⟨w, hw⟩ := EuclideanDomain.gcd_dvd_left f f.derivative
      rw [hw, Polynomial.eval_mul, hβ, zero_mul]
    have hβ_d : f.derivative.eval β = 0 := by
      obtain ⟨w, hw⟩ := EuclideanDomain.gcd_dvd_right f f.derivative
      rw [hw, Polynomial.eval_mul, hβ, zero_mul]
    exact hall β hβ_f hβ_d
  · intro hsep β hβ hβd
    obtain ⟨u, v, huv⟩ := hsep
    have hev := congr_arg (Polynomial.eval β) huv
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hβ, hβd,
      mul_zero, mul_zero, add_zero, Polynomial.eval_one] at hev
    exact zero_ne_one hev

end FODecide.FinFields

