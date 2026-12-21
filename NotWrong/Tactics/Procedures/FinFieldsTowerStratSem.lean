/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerSepProof

/-!
# Galois Stratum Semantics (`TowerStratumWF`, `PointOn`, `Holds`, `Models`, `towerDecideStrat0`)

Defines the semantic invariants for `TowerStratum` and `TowerStrat`:
1. `TowerSpec.det`: `(R, φ)` is uniquely determined by `(hB, a)`.
2. `TowerStratumWF`: algebraic well-formedness (valid tower, monic irreducible separable Galois
   `coverPoly`, `galElems`, conjugacy-closed `con`).
3. `TowerStratum.PointOn` and `TowerStratum.Holds`: specialization at `a : Fin n → K` and
   Frobenius conjugacy-class membership in `AlgebraicClosure K`.
4. `TowerStratum.holds_iff_forall_root`: independence of the choice of root `α` of `coverPoly^φ`.
5. `TowerStrat.Models`: covering + pointwise equivalence above `S.threshold`.
6. Soundness & completeness of `trivialTowerStratum`, `towerStratBot`, `towerStratTop`,
   `towerNotStrat`, and `towerDecideStrat0_iff` (via `engM.base_chebotarev`).
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: Determinism of `TowerWF` and `TowerSpec` -/

/-- `TowerWF` is deterministic: for fixed `M₀` and `B`, `(F, instField, M)` is unique. -/
lemma TowerWF.det {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F₁ F₂ : Type} [inst1 : Field F₁] [inst2 : Field F₂]
    {M₁ : CompFieldModel (B.field K₀) F₁} {M₂ : CompFieldModel (B.field K₀) F₂}
    (h1 : TowerWF M₀ B F₁ M₁) (h2 : TowerWF M₀ B F₂ M₂) :
    F₁ = F₂ ∧ HEq inst1 inst2 ∧ HEq M₁ M₂ := by
  induction h1 generalizing F₂ inst2 with
  | base =>
      cases h2 with
      | base => exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  | free hB1 ih =>
      cases h2 with
      | free hB2 =>
          obtain ⟨rfl, hinst, hM⟩ := ih hB2
          cases hinst; cases hM
          exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  | alg hB1 hg_v1 hg_mon1 hg_irred1 _ _ ih =>
      cases h2 with
      | alg hB2 hg_v2 hg_mon2 hg_irred2 _ _ =>
          obtain ⟨rfl, hinst, hM⟩ := ih hB2
          cases hinst; cases hM
          exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private lemma TowerSpec.det_aux {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F₁ F₂ : Type} [inst1 : Field F₁] [inst2 : Field F₂]
    {M₁ : CompFieldModel (B.field eng.K₀) F₁} {M₂ : CompFieldModel (B.field eng.K₀) F₂}
    {hB₁ : TowerWF M₀ B F₁ M₁} {hB₂ : TowerWF M₀ B F₂ M₂}
    {a : Fin n → K} {R₁ : Subring F₁} {φ₁ : R₁ →+* K} {R₂ : Subring F₂} {φ₂ : R₂ →+* K}
    (h1 : TowerSpec engM hK hB₁ a R₁ φ₁) (h2 : TowerSpec engM hK hB₂ a R₂ φ₂) :
    F₁ = F₂ ∧ HEq inst1 inst2 ∧ HEq M₁ M₂ ∧ HEq R₁ R₂ ∧ HEq φ₁ φ₂ := by
  induction h1 generalizing F₂ inst2 R₂ φ₂ with
  | base _ =>
      cases h2 with
      | base _ => exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | free hsp1 ih =>
      cases h2 with
      | free hsp2 =>
          obtain ⟨rfl, hinst, hM, hR, hφ⟩ := ih hsp2
          cases hinst; cases hM; cases hR; cases hφ
          exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | alg hsp1 hg_R1 hroot1 ih =>
      cases h2 with
      | alg hsp2 hg_R2 hroot2 =>
          obtain ⟨rfl, hinst, hM, hR, hφ⟩ := ih hsp2
          cases hinst; cases hM; cases hR; cases hφ
          exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- `TowerSpec` is deterministic: for fixed `hB` and `a`, `(R, φ)` is unique. -/
lemma TowerSpec.det {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R₁ R₂ : Subring F} {φ₁ : R₁ →+* K} {φ₂ : R₂ →+* K}
    (h1 : TowerSpec engM hK hB a R₁ φ₁) (h2 : TowerSpec engM hK hB a R₂ φ₂) :
    R₁ = R₂ ∧ HEq φ₁ φ₂ := by
  obtain ⟨_, _, _, hR, hφ⟩ := TowerSpec.det_aux h1 h2
  exact ⟨eq_of_heq hR, hφ⟩

/-! ## Section 2: `TowerStratumWF`, `PointOn`, `Holds`, and `Models` -/

/-- Well-formedness of a `TowerStratum α₀ n` with respect to `(M₀, F, M, hB)`:
- All `nonzeros` are valid and nonzero in `F`.
- `coverPoly` is valid, monic, irreducible, separable of degree `≥ 1`.
- `galElems` are `deg(coverPoly)` distinct roots of `coverPoly` in `L = F[θ]/(coverPoly)`
  (so `L/F` is Galois with `Gal(L/F) ≅ galElems` via `θ ↦ g(θ)`).
- `con` has length `galElems.length` and is closed under conjugation in `Gal(L/F)`. -/
structure TowerStratumWFAt {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) {n : ℕ} (st : TowerStratum α₀ n)
    (F : Type) [Field F] (M : CompFieldModel (st.tower.field K₀) F) : Prop where
  towerWF : TowerWF M₀ st.tower F M
  nonzeros_valid : ∀ u ∈ st.nonzeros, M.valid u
  nonzeros_ne_zero : ∀ u ∈ st.nonzeros, M.toF u ≠ 0
  cover_valid : M.PolyValid st.coverPoly
  cover_monic : (M.polyToF st.coverPoly).Monic
  cover_irred : Irreducible (M.polyToF st.coverPoly)
  cover_sep : (M.polyToF st.coverPoly).Separable
  gal_valid : ∀ g ∈ st.galElems,
    haveI : Fact (Irreducible (M.polyToF st.coverPoly)) := ⟨cover_irred⟩
    (M.extFieldModel st.coverPoly cover_valid).valid g
  gal_splits :
    haveI : Fact (Irreducible (M.polyToF st.coverPoly)) := ⟨cover_irred⟩
    let ML := M.extFieldModel st.coverPoly cover_valid
    (M.polyToF st.coverPoly).map (AdjoinRoot.of (M.polyToF st.coverPoly)) =
      (st.galElems.map fun g =>
        (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF st.coverPoly))) -
          Polynomial.C (ML.toF g)).prod
  gal_nodup :
    haveI : Fact (Irreducible (M.polyToF st.coverPoly)) := ⟨cover_irred⟩
    (st.galElems.map (M.extFieldModel st.coverPoly cover_valid).toF).Nodup
  gal_length : st.galElems.length = (M.polyToF st.coverPoly).natDegree
  con_length : st.con.length = st.galElems.length
  con_closed : ∀ (i j k : Fin st.galElems.length),
    haveI : Fact (Irreducible (M.polyToF st.coverPoly)) := ⟨cover_irred⟩
    let m := M.polyToF st.coverPoly
    AdjoinRoot.mk m ((M.polyToF st.galElems[j]).comp (M.polyToF st.galElems[i])) =
    AdjoinRoot.mk m ((M.polyToF st.galElems[k]).comp (M.polyToF st.galElems[j])) →
    st.con.getD i.val false = st.con.getD k.val false

/-- Existential well-formedness of a `TowerStratum α₀ n`. -/
def TowerStratumWF {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) {n : ℕ} (st : TowerStratum α₀ n) : Prop :=
  ∃ (F : Type) (_ : Field F) (M : CompFieldModel (st.tower.field K₀) F),
    TowerStratumWFAt M₀ st F M

/-- A point `a : Fin n → K` lies on `st` (relative to `engM`, `hK`) if there is a tower
specialization `(R, φ)` at `a` where all `nonzeros` are defined and nonzero, `coverPoly` and
`galElems` are defined, and the specialized cover polynomial `coverPoly^φ` is separable over `K`. -/
def TowerStratum.PointOn {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound)
    {n : ℕ} (st : TowerStratum α₀ n) (a : Fin n → K) : Prop :=
  ∃ (F : Type) (_ : Field F) (M : CompFieldModel (st.tower.field eng.K₀) F)
    (hB : TowerWF M₀ st.tower F M) (R : Subring F) (φ : R →+* K),
    TowerSpec engM hK hB a R φ ∧
    (∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u ∧
      ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) ∧
    (∀ c ∈ st.coverPoly, ElemDefinedAt engM hK st.tower a c) ∧
    (∀ g ∈ st.galElems, ∀ c ∈ g, ElemDefinedAt engM hK st.tower a c) ∧
    ∃ hcov_R : ∀ j, (M.polyToF st.coverPoly).coeff j ∈ R,
      (polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).Separable

/-- Helper: coefficients of a polynomial whose entries are all `ElemDefinedAt` lie in `R`. -/
lemma poly_mem_subring_of_defined {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ)
    {p : Poly (s.Elem α₀)} (hp : ∀ c ∈ p, ElemDefinedAt engM hK B a c) :
    ∀ j, (M.polyToF p).coeff j ∈ R := by
  intro j
  rw [M.polyToF_coeff]
  by_cases hj : j < p.length
  · rw [List.getElem?_eq_getElem hj]
    exact ElemDefinedAt.mem_subring hsp (hp _ (List.getElem_mem hj))
  · rw [List.getElem?_eq_none (by omega)]; exact R.zero_mem

/-- `st.Holds engM hK a` means `a` lies on `st` and the Frobenius automorphism `x ↦ x ^ |K|`
at a root `α : AlgebraicClosure K` of `coverPoly^φ` matches an element `galElems[i]` with
`st.con.getD i false = true`. -/
def TowerStratum.Holds {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound)
    {n : ℕ} (st : TowerStratum α₀ n) (a : Fin n → K) : Prop :=
  ∃ (F : Type) (_ : Field F) (M : CompFieldModel (st.tower.field eng.K₀) F)
    (hB : TowerWF M₀ st.tower F M) (R : Subring F) (φ : R →+* K)
    (hsp : TowerSpec engM hK hB a R φ),
    (∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u ∧
      ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) ∧
    (∀ c ∈ st.coverPoly, ElemDefinedAt engM hK st.tower a c) ∧
    (∀ g ∈ st.galElems, ∀ c ∈ g, ElemDefinedAt engM hK st.tower a c) ∧
    ∃ (hcov_R : ∀ j, (M.polyToF st.coverPoly).coeff j ∈ R),
      (polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).Separable ∧
      ∃ (α : AlgebraicClosure K) (i : Fin st.galElems.length)
        (hg_R : ∀ j, (M.polyToF st.galElems[i]).coeff j ∈ R),
        ((polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).map
          (algebraMap K (AlgebraicClosure K))).eval α = 0 ∧
        α ^ Fintype.card K =
          ((polyMapSubring φ (M.polyToF st.galElems[i]) hg_R).map
            (algebraMap K (AlgebraicClosure K))).eval α ∧
        st.con.getD i.val false = true

lemma TowerStratum.Holds.pointOn {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {st : TowerStratum α₀ n} {a : Fin n → K}
    (h : st.Holds engM hK a) : st.PointOn engM hK a := by
  obtain ⟨F, instF, M, hB, R, φ, hsp, hnz, hcov, hgal, hcov_R, hsep, _⟩ := h
  exact ⟨F, instF, M, hB, R, φ, hsp, hnz, hcov, hgal, hcov_R, hsep⟩

/-- A `TowerStrat α₀ n` models a predicate `P` (over finite fields `K` above `S.threshold`) iff
all its strata are well-formed with height `≤ S.threshold`, they cover `K^n`, and on every stratum
where `a` lies, `st.Holds` is equivalent to `P K a`. -/
def TowerStrat.Models {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} (S : TowerStrat α₀ n)
    (P : (K : Type) → [Field K] → [Fintype K] → (Fin n → K) → Prop) : Prop :=
  (∀ st ∈ S.strata, TowerStratumWF M₀ st ∧ towerStratumHeight eng.elemHeight st ≤ S.threshold) ∧
  ∀ (K : Type) [Field K] [Fintype K] (hK : engM.validFinField K S.threshold) (a : Fin n → K),
    (∃ st ∈ S.strata, st.PointOn engM hK a) ∧
    (∀ st ∈ S.strata, st.PointOn engM hK a → (st.Holds engM hK a ↔ P K a))

/-! ## Section 3: Root-Independence of `TowerStratum.Holds` -/

/-- Key algebraic lemma: given a monic polynomial `m ∈ R[X]` that splits over `AdjoinRoot m` as
`∏_{g ∈ gals} (X - C (AdjoinRoot.mk m g))`, for ANY ring hom `φ : R →+* K`, ANY `K`-algebra field
`Ω`, and ANY root `α : Ω` of `m^φ`, we have
`m^φ = ∏_{g ∈ gals} (X - C (g^φ(α)))` in `Ω[X]`! -/
lemma gal_splits_at_root {F K Ω : Type*} [Field F] [Field K] [Field Ω] [Algebra K Ω]
    {R : Subring F} (φ : R →+* K)
    {m : Polynomial F} (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R)
    (gals : List (Polynomial F)) (hgals_R : ∀ g ∈ gals, ∀ j, g.coeff j ∈ R)
    (hsplits : m.map (AdjoinRoot.of m) =
      (gals.map fun g => (Polynomial.X : Polynomial (AdjoinRoot m)) -
        Polynomial.C (AdjoinRoot.mk m g)).prod)
    {α : Ω} (hα : ((polyMapSubring φ m hm_R).map (algebraMap K Ω)).eval α = 0) :
    (polyMapSubring φ m hm_R).map (algebraMap K Ω) =
      (gals.attach.map fun ⟨g, hg⟩ =>
        (Polynomial.X : Polynomial Ω) -
          Polynomial.C (((polyMapSubring φ g (hgals_R g hg)).map (algebraMap K Ω)).eval α)).prod := by
  -- Build the evaluation homomorphism `ψ : adjoinRootSpecSubring R m →+* Ω` sending `root m ↦ α`:
  let φΩ : R →+* Ω := (algebraMap K Ω).comp φ
  have hm_evalΩ : (polyMapSubring φΩ m hm_R).eval α = 0 := by
    have hmap : polyMapSubring φΩ m hm_R = (polyMapSubring φ m hm_R).map (algebraMap K Ω) := by
      unfold polyMapSubring; rw [Polynomial.map_map]
    rw [hmap]; exact hα
  let ψ : adjoinRootSpecSubring R m →+* Ω := adjoinRootSpecHom φΩ hm_mon hm_R hm_evalΩ
  -- Lift `m.map (AdjoinRoot.of m)` and the RHS product to `(adjoinRootSpecSubring R m)[X]`:
  have hm_of_R : ∀ j, (m.map (AdjoinRoot.of m)).coeff j ∈ adjoinRootSpecSubring R m := by
    intro j; rw [Polynomial.coeff_map]
    exact (adjoinRootSpecHom_of φΩ hm_mon hm_R hm_evalΩ (hm_R j)).1
  -- Show `(polyLiftSubring (m.map (AdjoinRoot.of m)) hm_of_R).map ψ = (polyMapSubring φ m hm_R).map (algebraMap K Ω)`:
  have hlhs : polyMapSubring ψ (m.map (AdjoinRoot.of m)) hm_of_R =
      (polyMapSubring φ m hm_R).map (algebraMap K Ω) := by
    ext j
    change (polyMapSubring ψ (m.map (AdjoinRoot.of m)) hm_of_R).coeff j =
      ((polyMapSubring φ m hm_R).map (algebraMap K Ω)).coeff j
    rw [polyMapSubring_coeff]
    obtain ⟨hmem, heq⟩ := adjoinRootSpecHom_of φΩ hm_mon hm_R hm_evalΩ (hm_R j)
    have hsub : (⟨(m.map (AdjoinRoot.of m)).coeff j, hm_of_R j⟩ : adjoinRootSpecSubring R m) =
        ⟨AdjoinRoot.of m (m.coeff j), hmem⟩ := Subtype.ext (Polynomial.coeff_map (AdjoinRoot.of m) j)
    rw [hsub, heq, Polynomial.coeff_map, polyMapSubring_coeff]
    rfl
  -- Show the same for the RHS product by induction on `gals`:
  have hprod_map : ∀ (l : List (Polynomial F)) (hl_R : ∀ g ∈ l, ∀ j, g.coeff j ∈ R),
      ∃ hl_mem : ∀ j, (l.map fun g => (Polynomial.X : Polynomial (AdjoinRoot m)) -
          Polynomial.C (AdjoinRoot.mk m g)).prod.coeff j ∈ adjoinRootSpecSubring R m,
        polyMapSubring ψ (l.map fun g => (Polynomial.X : Polynomial (AdjoinRoot m)) -
          Polynomial.C (AdjoinRoot.mk m g)).prod hl_mem =
        (l.attach.map fun ⟨g, hg⟩ =>
          (Polynomial.X : Polynomial Ω) -
            Polynomial.C (((polyMapSubring φ g (hl_R g hg)).map (algebraMap K Ω)).eval α)).prod := by
    intro l
    induction l with
    | nil =>
        intro _
        refine ⟨fun j => by rw [List.map_nil, List.prod_nil, Polynomial.coeff_one]; split_ifs; exact (adjoinRootSpecSubring R m).one_mem; exact (adjoinRootSpecSubring R m).zero_mem, ?_⟩
        simp only [List.map_nil, List.prod_nil, List.attach_nil]
        exact (polyMapSubring_proof_irrel ψ _ _ _).trans (polyMapSubring_one ψ)
    | cons g rest ih =>
        intro hl_R
        have hg_R : ∀ j, g.coeff j ∈ R := hl_R g (List.mem_cons_self ..)
        obtain ⟨hrest_mem, hrest_eq⟩ := ih (fun x hx => hl_R x (List.mem_cons_of_mem _ hx))
        obtain ⟨hg_mk_mem, hg_mk_eq⟩ := adjoinRootSpecHom_mk φΩ hm_mon hm_R hm_evalΩ hg_R
        have hlin_mem : ∀ j, ((Polynomial.X : Polynomial (AdjoinRoot m)) -
            Polynomial.C (AdjoinRoot.mk m g)).coeff j ∈ adjoinRootSpecSubring R m := by
          intro j
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          apply (adjoinRootSpecSubring R m).sub_mem
          · split_ifs; exact (adjoinRootSpecSubring R m).one_mem; exact (adjoinRootSpecSubring R m).zero_mem
          · split_ifs; exact hg_mk_mem; exact (adjoinRootSpecSubring R m).zero_mem
        have hlin_eq : polyMapSubring ψ ((Polynomial.X : Polynomial (AdjoinRoot m)) -
            Polynomial.C (AdjoinRoot.mk m g)) hlin_mem =
            Polynomial.X - Polynomial.C (((polyMapSubring φ g hg_R).map (algebraMap K Ω)).eval α) := by
          have h1 := polyMapSubring_sub ψ
            (p := (Polynomial.X : Polynomial (AdjoinRoot m)))
            (q := Polynomial.C (AdjoinRoot.mk m g))
            (fun j => by rw [Polynomial.coeff_X]; split_ifs; exact (adjoinRootSpecSubring R m).one_mem; exact (adjoinRootSpecSubring R m).zero_mem)
            (fun j => by rw [Polynomial.coeff_C]; split_ifs; exact hg_mk_mem; exact (adjoinRootSpecSubring R m).zero_mem)
          rw [polyMapSubring_proof_irrel ψ _ hlin_mem _, h1, polyMapSubring_X ψ,
            polyMapSubring_C ψ (AdjoinRoot.mk m g) hg_mk_mem, hg_mk_eq]
          · have hφΩg : polyMapSubring φΩ g hg_R = (polyMapSubring φ g hg_R).map (algebraMap K Ω) := by
              unfold polyMapSubring; rw [Polynomial.map_map]
            rw [hφΩg]
          · intro j
            rw [Polynomial.coeff_sub]
            exact (adjoinRootSpecSubring R m).sub_mem
              (by rw [Polynomial.coeff_X]; split_ifs; exact (adjoinRootSpecSubring R m).one_mem; exact (adjoinRootSpecSubring R m).zero_mem)
              (by rw [Polynomial.coeff_C]; split_ifs; exact hg_mk_mem; exact (adjoinRootSpecSubring R m).zero_mem)
        have hcons_mem : ∀ j, ((g :: rest).map fun g => (Polynomial.X : Polynomial (AdjoinRoot m)) -
            Polynomial.C (AdjoinRoot.mk m g)).prod.coeff j ∈ adjoinRootSpecSubring R m := by
          intro j; rw [List.map_cons, List.prod_cons, Polynomial.coeff_mul]
          exact (adjoinRootSpecSubring R m).sum_mem fun y _ =>
            (adjoinRootSpecSubring R m).mul_mem (hlin_mem y.1) (hrest_mem y.2)
        refine ⟨hcons_mem, ?_⟩
        have hmul := polyMapSubring_mul ψ hlin_mem hrest_mem
        have hcons_eq : polyMapSubring ψ ((g :: rest).map fun g => (Polynomial.X : Polynomial (AdjoinRoot m)) -
            Polynomial.C (AdjoinRoot.mk m g)).prod hcons_mem =
            polyMapSubring ψ (((Polynomial.X : Polynomial (AdjoinRoot m)) - Polynomial.C (AdjoinRoot.mk m g)) *
              (rest.map fun g => (Polynomial.X : Polynomial (AdjoinRoot m)) -
                Polynomial.C (AdjoinRoot.mk m g)).prod)
              (fun j => by rw [Polynomial.coeff_mul]; exact (adjoinRootSpecSubring R m).sum_mem fun y _ =>
                (adjoinRootSpecSubring R m).mul_mem (hlin_mem y.1) (hrest_mem y.2)) := by
          ext j
          change (polyMapSubring ψ _ hcons_mem).coeff j = (polyMapSubring ψ _ _).coeff j
          rw [polyMapSubring_coeff, polyMapSubring_coeff]
          congr 1
        rw [hcons_eq, hmul, hlin_eq, hrest_eq]
        simp only [List.attach_cons, List.map_cons, List.prod_cons, List.map_map]
        congr 1
  obtain ⟨hrhs_mem, hrhs_eq⟩ := hprod_map gals hgals_R
  rw [← hlhs, ← hrhs_eq]
  ext j
  change (polyMapSubring ψ (m.map (AdjoinRoot.of m)) hm_of_R).coeff j =
    (polyMapSubring ψ (gals.map fun g => (Polynomial.X : Polynomial (AdjoinRoot m)) -
      Polynomial.C (AdjoinRoot.mk m g)).prod hrhs_mem).coeff j
  rw [polyMapSubring_coeff, polyMapSubring_coeff]
  congr 1
  apply Subtype.ext
  exact congr_arg (fun q : Polynomial (AdjoinRoot m) => q.coeff j) hsplits

/-- Helper: composition equality in `AdjoinRoot m` specializes to evaluation equality at any root `α`. -/
lemma gal_comp_spec_at_root {F K Ω : Type*} [Field F] [Field K] [Field Ω] [Algebra K Ω]
    {R : Subring F} (φ : R →+* K)
    {m g₁ g₂ g₃ g₄ : Polynomial F} (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R)
    (hg₁_R : ∀ j, g₁.coeff j ∈ R) (hg₂_R : ∀ j, g₂.coeff j ∈ R)
    (hg₃_R : ∀ j, g₃.coeff j ∈ R) (hg₄_R : ∀ j, g₄.coeff j ∈ R)
    (hcomp : AdjoinRoot.mk m (g₁.comp g₂) = AdjoinRoot.mk m (g₃.comp g₄))
    {α : Ω} (hα : ((polyMapSubring φ m hm_R).map (algebraMap K Ω)).eval α = 0) :
    ((polyMapSubring φ g₁ hg₁_R).map (algebraMap K Ω)).eval
      (((polyMapSubring φ g₂ hg₂_R).map (algebraMap K Ω)).eval α) =
    ((polyMapSubring φ g₃ hg₃_R).map (algebraMap K Ω)).eval
      (((polyMapSubring φ g₄ hg₄_R).map (algebraMap K Ω)).eval α) := by
  let φΩ : R →+* Ω := (algebraMap K Ω).comp φ
  have hmap : ∀ (p : Polynomial F) (hp : ∀ j, p.coeff j ∈ R),
      polyMapSubring φΩ p hp = (polyMapSubring φ p hp).map (algebraMap K Ω) := fun p hp => by
    unfold polyMapSubring; rw [Polynomial.map_map]
  have hm_evalΩ : (polyMapSubring φΩ m hm_R).eval α = 0 := by rw [hmap]; exact hα
  have hcomp_R : ∀ (a b : Polynomial F), (∀ j, a.coeff j ∈ R) → (∀ j, b.coeff j ∈ R) →
      ∀ j, (a.comp b).coeff j ∈ R := by
    intro a b ha hb j
    have heq : a.comp b = ((polyLiftSubring a ha).comp (polyLiftSubring b hb)).map R.subtype := by
      rw [Polynomial.map_comp, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
    rw [heq, Polynomial.coeff_map]
    exact (((polyLiftSubring a ha).comp (polyLiftSubring b hb)).coeff j).2
  have h12_R := hcomp_R g₁ g₂ hg₁_R hg₂_R
  have h34_R := hcomp_R g₃ g₄ hg₃_R hg₄_R
  have hcomp_map : ∀ (a b : Polynomial F) (ha : ∀ j, a.coeff j ∈ R) (hb : ∀ j, b.coeff j ∈ R)
      (hab : ∀ j, (a.comp b).coeff j ∈ R),
      polyMapSubring φΩ (a.comp b) hab = (polyMapSubring φΩ a ha).comp (polyMapSubring φΩ b hb) := by
    intro a b ha hb hab
    have hlift : polyLiftSubring (a.comp b) hab = (polyLiftSubring a ha).comp (polyLiftSubring b hb) := by
      apply Polynomial.map_injective R.subtype Subtype.val_injective
      rw [polyLiftSubring_map_subtype, Polynomial.map_comp, polyLiftSubring_map_subtype,
        polyLiftSubring_map_subtype]
    unfold polyMapSubring; rw [hlift, Polynomial.map_comp]
  obtain ⟨hmem12, heq12⟩ := adjoinRootSpecHom_mk φΩ hm_mon hm_R hm_evalΩ h12_R
  obtain ⟨hmem34, heq34⟩ := adjoinRootSpecHom_mk φΩ hm_mon hm_R hm_evalΩ h34_R
  have hsub : (⟨AdjoinRoot.mk m (g₁.comp g₂), hmem12⟩ : adjoinRootSpecSubring R m) =
      ⟨AdjoinRoot.mk m (g₃.comp g₄), hmem34⟩ := Subtype.ext hcomp
  have hval := (congr_arg (adjoinRootSpecHom φΩ hm_mon hm_R hm_evalΩ) hsub)
  rw [heq12, heq34, hcomp_map g₁ g₂ hg₁_R hg₂_R h12_R, hcomp_map g₃ g₄ hg₃_R hg₄_R h34_R,
    Polynomial.eval_comp, Polynomial.eval_comp, hmap, hmap, hmap, hmap] at hval
  exact hval

/-- Helper: Frobenius `x ↦ x ^ |K|` maps any root of `p.map (algebraMap K Ω)` to a root of `p.map (algebraMap K Ω)`. -/
lemma eval_pow_card_eq_zero {K Ω : Type*} [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
    (p : Polynomial K) {α : Ω} (hα : (p.map (algebraMap K Ω)).eval α = 0) :
    (p.map (algebraMap K Ω)).eval (α ^ Fintype.card K) = 0 := by
  have hpr : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hpr⟩
  obtain ⟨e, _, hcard⟩ := FiniteField.card K (ringChar K)
  have : CharP Ω (ringChar K) :=
    charP_of_injective_algebraMap (R := K) (A := Ω) (algebraMap K Ω).injective (ringChar K)
  have hmap_pow : ∀ (f : Polynomial K),
      (f.map (algebraMap K Ω)).eval (α ^ Fintype.card K) =
      ((f.map (algebraMap K Ω)).eval α) ^ Fintype.card K := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
        rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, ih₁, ih₂, hcard, add_pow_char_pow]
    | monomial k c =>
        simp only [Polynomial.map_monomial, Polynomial.eval_monomial, mul_pow, ← pow_mul, mul_comm]
        congr 1
        rw [← map_pow, FiniteField.pow_card]
  rw [hmap_pow, hα, zero_pow Fintype.card_ne_zero]

/-- Root-independence of `TowerStratum.Holds`: for a well-formed stratum `st` and a point `a`
lying on `st` with `hsp : TowerSpec engM hK hB a R φ`, for EVERY root `α : AlgebraicClosure K`
of `coverPoly^φ`, there is a unique `i : Fin st.galElems.length` with
`α ^ |K| = (galElems[i])^φ(α)`, and `st.Holds engM hK a ↔ st.con.getD i.val false = true`! -/
lemma TowerStratum.holds_iff_at_root {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {st : TowerStratum α₀ n} {F : Type} [Field F]
    {M : CompFieldModel (st.tower.field eng.K₀) F} (hwf : TowerStratumWFAt M₀ st F M)
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hwf.towerWF a R φ)
    (hnz : ∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u ∧
      ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0)
    (hcov : ∀ c ∈ st.coverPoly, ElemDefinedAt engM hK st.tower a c)
    (hgal : ∀ g ∈ st.galElems, ∀ c ∈ g, ElemDefinedAt engM hK st.tower a c)
    (hcov_R : ∀ j, (M.polyToF st.coverPoly).coeff j ∈ R)
    (hsep : (polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).Separable)
    (α : AlgebraicClosure K)
    (hα : ((polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).map
      (algebraMap K (AlgebraicClosure K))).eval α = 0) :
    ∃ (i : Fin st.galElems.length) (hg_R : ∀ j, (M.polyToF st.galElems[i]).coeff j ∈ R),
      α ^ Fintype.card K =
        ((polyMapSubring φ (M.polyToF st.galElems[i]) hg_R).map
          (algebraMap K (AlgebraicClosure K))).eval α ∧
      (∀ (j : Fin st.galElems.length) (hj_R : ∀ k, (M.polyToF st.galElems[j]).coeff k ∈ R),
        α ^ Fintype.card K =
          ((polyMapSubring φ (M.polyToF st.galElems[j]) hj_R).map
            (algebraMap K (AlgebraicClosure K))).eval α → j = i) ∧
      (st.Holds engM hK a ↔ st.con.getD i.val false = true) := by
  haveI : Fact (Irreducible (M.polyToF st.coverPoly)) := ⟨hwf.cover_irred⟩
  let Ω := AlgebraicClosure K
  let mK : Polynomial K := polyMapSubring φ (M.polyToF st.coverPoly) hcov_R
  let mΩ : Polynomial Ω := mK.map (algebraMap K Ω)
  have hgal_R : ∀ g ∈ st.galElems, ∀ j, (M.polyToF g).coeff j ∈ R := fun g hg =>
    poly_mem_subring_of_defined hsp (hgal g hg)
  have hsplits_at : ∀ β : Ω, mΩ.eval β = 0 →
      mΩ = (st.galElems.attach.map fun ⟨g, hg⟩ =>
        (Polynomial.X : Polynomial Ω) -
          Polynomial.C (((polyMapSubring φ (M.polyToF g) (hgal_R g hg)).map
            (algebraMap K Ω)).eval β)).prod := by
    intro β hβ
    have hsp_raw := gal_splits_at_root φ hwf.cover_monic hcov_R
      (st.galElems.map M.polyToF)
      (fun p hp => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp; exact hgal_R g hg)
      (by rw [List.map_map]; exact hwf.gal_splits) hβ
    dsimp only [mΩ, mK]
    rw [hsp_raw]
    -- Re-index `attach` across `List.map M.polyToF`:
    have haux : ∀ (l : List (Poly (st.shape.Elem α₀))) (hl : ∀ g ∈ l, ∀ j, (M.polyToF g).coeff j ∈ R),
        ((l.map M.polyToF).attach.map fun ⟨p, hp⟩ =>
          (Polynomial.X : Polynomial Ω) -
            Polynomial.C (((polyMapSubring φ p (by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp; exact hl g hg)).map
              (algebraMap K Ω)).eval β)).prod =
        (l.attach.map fun ⟨g, hg⟩ =>
          (Polynomial.X : Polynomial Ω) -
            Polynomial.C (((polyMapSubring φ (M.polyToF g) (hl g hg)).map
              (algebraMap K Ω)).eval β)).prod := by
      intro l hl
      congr 1
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_attach]
    exact haux st.galElems hgal_R
  have hroots_nodup : ∀ β : Ω, mΩ.eval β = 0 →
      (st.galElems.attach.map fun ⟨g, hg⟩ =>
        ((polyMapSubring φ (M.polyToF g) (hgal_R g hg)).map (algebraMap K Ω)).eval β).Nodup := by
    intro β hβ
    have hmΩ_sep : mΩ.Separable := hsep.map
    have hsp_β := hsplits_at β hβ
    rw [hsp_β] at hmΩ_sep
    have hnd := Polynomial.nodup_roots hmΩ_sep
    have hroots_eq : ((st.galElems.attach.map (fun x : {g // g ∈ st.galElems} =>
        (Polynomial.X : Polynomial Ω) -
          Polynomial.C (((polyMapSubring φ (M.polyToF x.1) (hgal_R x.1 x.2)).map
            (algebraMap K Ω)).eval β))).prod).roots =
        Multiset.ofList (st.galElems.attach.map (fun x : {g // g ∈ st.galElems} =>
          ((polyMapSubring φ (M.polyToF x.1) (hgal_R x.1 x.2)).map (algebraMap K Ω)).eval β)) := by
      have hlin_roots : ∀ (rs : List Ω),
          (rs.map fun r => (Polynomial.X : Polynomial Ω) - Polynomial.C r).prod.roots =
          Multiset.ofList rs := by
        intro rs
        induction rs with
        | nil => simp
        | cons r rest ih =>
            simp only [List.map_cons, List.prod_cons, Multiset.coe_eq_coe]
            have hne1 : (Polynomial.X : Polynomial Ω) - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
            have hne2 : (rest.map fun r => (Polynomial.X : Polynomial Ω) - Polynomial.C r).prod ≠ 0 := by
              intro h0
              obtain ⟨r', _, hr'⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
              exact Polynomial.X_sub_C_ne_zero r' hr'
            rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C, ih]
            simp
      have hmap_eq : (st.galElems.attach.map (fun x : {g // g ∈ st.galElems} =>
          (Polynomial.X : Polynomial Ω) -
            Polynomial.C (((polyMapSubring φ (M.polyToF x.1) (hgal_R x.1 x.2)).map
              (algebraMap K Ω)).eval β))) =
          (st.galElems.attach.map (fun x : {g // g ∈ st.galElems} =>
            ((polyMapSubring φ (M.polyToF x.1) (hgal_R x.1 x.2)).map (algebraMap K Ω)).eval β)).map
            fun r => (Polynomial.X : Polynomial Ω) - Polynomial.C r := by
        rw [List.map_map]; rfl
      rw [hmap_eq, hlin_roots]
    rw [hroots_eq] at hnd
    exact hnd
  -- For `α`: `α ^ |K|` is a root of `mΩ`, so by `hsplits_at α hα`, it equals `galElems[i]^φ(α)` for some `i`:
  have hfrob_root : mΩ.eval (α ^ Fintype.card K) = 0 := eval_pow_card_eq_zero mK hα
  have hex_i : ∃ i : Fin st.galElems.length,
      α ^ Fintype.card K =
        ((polyMapSubring φ (M.polyToF st.galElems[i]) (hgal_R _ (List.getElem_mem i.isLt))).map
          (algebraMap K Ω)).eval α := by
    rw [hsplits_at α hα] at hfrob_root
    rw [Polynomial.eval_list_prod] at hfrob_root
    obtain ⟨q, hq, hq0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hfrob_root)
    obtain ⟨⟨g, hg⟩, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
    refine ⟨⟨idx, hidx⟩, ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact hq0
  obtain ⟨i, hi_eq⟩ := hex_i
  have hi_R := hgal_R _ (List.getElem_mem i.isLt)
  have huniq : ∀ (j : Fin st.galElems.length) (hj_R : ∀ k, (M.polyToF st.galElems[j]).coeff k ∈ R),
      α ^ Fintype.card K =
        ((polyMapSubring φ (M.polyToF st.galElems[j]) hj_R).map (algebraMap K Ω)).eval α → j = i := by
    intro j hj_R hj_eq
    have hnd := hroots_nodup α hα
    have hlen_att : (st.galElems.attach.map fun ⟨g, hg⟩ =>
        ((polyMapSubring φ (M.polyToF g) (hgal_R g hg)).map (algebraMap K Ω)).eval α).length =
        st.galElems.length := by simp
    rw [List.nodup_iff_injective_getElem] at hnd
    have heq_elem : (st.galElems.attach.map fun ⟨g, hg⟩ =>
        ((polyMapSubring φ (M.polyToF g) (hgal_R g hg)).map (algebraMap K Ω)).eval α)[j.val]'(hlen_att.symm ▸ j.isLt) =
        (st.galElems.attach.map fun ⟨g, hg⟩ =>
          ((polyMapSubring φ (M.polyToF g) (hgal_R g hg)).map (algebraMap K Ω)).eval α)[i.val]'(hlen_att.symm ▸ i.isLt) := by
      simp only [List.getElem_map, List.getElem_attach]
      rw [polyMapSubring_proof_irrel φ (M.polyToF st.galElems[j.val]) _ hj_R]
      exact hj_eq.symm.trans hi_eq
    have hfin := @hnd ⟨j.val, hlen_att.symm ▸ j.isLt⟩ ⟨i.val, hlen_att.symm ▸ i.isLt⟩ heq_elem
    exact Fin.ext (Fin.mk.inj hfin)
  refine ⟨i, hi_R, hi_eq, huniq, ?_⟩
  constructor
  · intro hholds
    obtain ⟨F', instF', M', hB', R', φ', hsp', _, _, _, hcov_R', _, β, k, hk_R, hβ, hk_eq, hcon_k⟩ := hholds
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB'
    cases hinst; cases hM
    obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp hsp'
    cases hφ
    have hβ' : mΩ.eval β = 0 := by
      have hpr := polyMapSubring_proof_irrel φ (M.polyToF st.coverPoly) hcov_R' hcov_R
      dsimp only [mΩ, mK]
      rw [← hpr]; exact hβ
    -- Since `β` is a root of `mΩ`, by `hsplits_at α hα` we have `β = galElems[j]^φ(α)` for some `j`:
    have hex_j : ∃ j : Fin st.galElems.length,
        β = ((polyMapSubring φ (M.polyToF st.galElems[j]) (hgal_R _ (List.getElem_mem j.isLt))).map
          (algebraMap K Ω)).eval α := by
      rw [hsplits_at α hα, Polynomial.eval_list_prod] at hβ'
      obtain ⟨q, hq, hq0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hβ')
      obtain ⟨⟨g, hg⟩, _, rfl⟩ := List.mem_map.mp hq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
      refine ⟨⟨idx, hidx⟩, ?_⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
      exact hq0
    obtain ⟨j, hj_eq⟩ := hex_j
    set gj := M.polyToF st.galElems[j]
    set gi := M.polyToF st.galElems[i]
    set gk := M.polyToF st.galElems[k]
    set m := M.polyToF st.coverPoly
    -- Show `AdjoinRoot.mk m (gj.comp gi)` is a root of `m` in `AdjoinRoot m`, hence equals
    -- `AdjoinRoot.mk m (galElems[k'].comp gj)` for some `k'`:
    -- Wait: the `|galElems|` elements `AdjoinRoot.mk m (g.comp gj)` are all roots of `m` and distinct
    -- (since `θ ↦ AdjoinRoot.mk m gj` is an `F`-automorphism of `AdjoinRoot m`!), so one of them equals
    -- `AdjoinRoot.mk m (gj.comp gi)`!
    have hroot_all : ∀ g ∈ st.galElems, Polynomial.aeval (AdjoinRoot.mk m (M.polyToF g)) m = 0 := by
      intro g hg
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hsp_m := hwf.gal_splits
      change (m.map (AdjoinRoot.of m)).eval (AdjoinRoot.mk m (M.polyToF g)) = 0
      rw [hsp_m, Polynomial.eval_list_prod]
      apply List.prod_eq_zero
      refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, CompFieldModel.extFieldModel]
      exact sub_self _
    let σj : AdjoinRoot m →ₐ[F] AdjoinRoot m :=
      AdjoinRoot.liftAlgHom m (Algebra.ofId F (AdjoinRoot m))
        (AdjoinRoot.mk m gj) (hroot_all _ (List.getElem_mem j.isLt))
    have hmk_aeval : ∀ p : Polynomial F, AdjoinRoot.mk m p = Polynomial.aeval (AdjoinRoot.root m) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | monomial n c =>
          rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            AdjoinRoot.mk_C, AdjoinRoot.mk_X]
          rfl
    have hσj_mk : ∀ p : Polynomial F, σj (AdjoinRoot.mk m p) = AdjoinRoot.mk m (p.comp gj) := by
      intro p
      rw [hmk_aeval p, ← Polynomial.aeval_algHom_apply]
      have hσj_root : σj (AdjoinRoot.root m) = AdjoinRoot.mk m gj := AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [hσj_root]
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, Polynomial.add_comp, ih₁, ih₂]
      | monomial n c =>
          simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp, map_mul, map_pow,
            AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    let σi : AdjoinRoot m →ₐ[F] AdjoinRoot m :=
      AdjoinRoot.liftAlgHom m (Algebra.ofId F (AdjoinRoot m))
        (AdjoinRoot.mk m gi) (hroot_all _ (List.getElem_mem i.isLt))
    have hσi_mk : ∀ p : Polynomial F, σi (AdjoinRoot.mk m p) = AdjoinRoot.mk m (p.comp gi) := by
      intro p
      rw [hmk_aeval p, ← Polynomial.aeval_algHom_apply]
      have hσi_root : σi (AdjoinRoot.root m) = AdjoinRoot.mk m gi := AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [hσi_root]
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, Polynomial.add_comp, ih₁, ih₂]
      | monomial n c =>
          simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp, map_mul, map_pow,
            AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    have hgjgi_root : Polynomial.aeval (AdjoinRoot.mk m (gj.comp gi)) m = 0 := by
      rw [← hσi_mk gj, Polynomial.aeval_algHom_apply]
      have hjr : Polynomial.aeval (AdjoinRoot.mk m gj) m = 0 := hroot_all _ (List.getElem_mem j.isLt)
      rw [hjr, map_zero]
    -- Every root `r` of `m` in `AdjoinRoot m` is in `st.galElems.map (AdjoinRoot.mk m ∘ M.polyToF)`:
    have hmem_of_root : ∀ r : AdjoinRoot m, Polynomial.aeval r m = 0 →
        ∃ idx : Fin st.galElems.length, r = AdjoinRoot.mk m (M.polyToF st.galElems[idx]) := by
      intro r hr
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hr
      change (m.map (AdjoinRoot.of m)).eval r = 0 at hr
      rw [hwf.gal_splits, Polynomial.eval_list_prod] at hr
      obtain ⟨q, hq, hq0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hr)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
      exact ⟨⟨idx, hidx⟩, hq0⟩
    -- Define `fσj : Fin st.galElems.length → Fin st.galElems.length` by `σj` acting on `galElems`:
    have hfσj_ex : ∀ idx : Fin st.galElems.length, ∃ idx' : Fin st.galElems.length,
        σj (AdjoinRoot.mk m (M.polyToF st.galElems[idx])) = AdjoinRoot.mk m (M.polyToF st.galElems[idx']) := by
      intro idx
      apply hmem_of_root
      have hidxr : Polynomial.aeval (AdjoinRoot.mk m (M.polyToF st.galElems[idx])) m = 0 :=
        hroot_all _ (List.getElem_mem idx.isLt)
      rw [Polynomial.aeval_algHom_apply, hidxr, map_zero]
    let fσj : Fin st.galElems.length → Fin st.galElems.length := fun idx => (hfσj_ex idx).choose
    have hfσj_inj : Function.Injective fσj := by
      intro a₁ a₂ ha
      have h1 : σj (AdjoinRoot.mk m (M.polyToF st.galElems[a₁])) =
          σj (AdjoinRoot.mk m (M.polyToF st.galElems[a₂])) := by
        rw [(hfσj_ex a₁).choose_spec, (hfσj_ex a₂).choose_spec]
        exact congrArg (fun idx : Fin st.galElems.length => AdjoinRoot.mk m (M.polyToF st.galElems[idx])) ha
      have h2 := σj.toRingHom.injective h1
      have hnd := hwf.gal_nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have hlen_m : (st.galElems.map (M.extFieldModel st.coverPoly hwf.cover_valid).toF).length =
          st.galElems.length := by simp
      have h3 : (st.galElems.map (M.extFieldModel st.coverPoly hwf.cover_valid).toF)[a₁.val]'(hlen_m.symm ▸ a₁.isLt) =
          (st.galElems.map (M.extFieldModel st.coverPoly hwf.cover_valid).toF)[a₂.val]'(hlen_m.symm ▸ a₂.isLt) := by
        simpa [CompFieldModel.extFieldModel] using h2
      have hfin := @hnd ⟨a₁.val, hlen_m.symm ▸ a₁.isLt⟩ ⟨a₂.val, hlen_m.symm ▸ a₂.isLt⟩ h3
      exact Fin.ext (Fin.mk.inj hfin)
    have hfσj_surj : Function.Surjective fσj := Finite.injective_iff_surjective.mp hfσj_inj
    obtain ⟨target, htarget⟩ := hmem_of_root (AdjoinRoot.mk m (gj.comp gi)) hgjgi_root
    obtain ⟨k', hk'⟩ := hfσj_surj target
    have hcomp_eq : AdjoinRoot.mk m (gj.comp gi) = AdjoinRoot.mk m ((M.polyToF st.galElems[k']).comp gj) := by
      rw [← hσj_mk, (hfσj_ex k').choose_spec]
      change AdjoinRoot.mk m (gj.comp gi) = AdjoinRoot.mk m (M.polyToF st.galElems[fσj k'])
      have hfk : fσj k' = target := hk'
      rw [htarget]
      exact congrArg (fun idx : Fin st.galElems.length => AdjoinRoot.mk m (M.polyToF st.galElems[idx])) hfk.symm
    -- Specialize `hcomp_eq` at `α`:
    have hspec_comp := gal_comp_spec_at_root φ hwf.cover_monic hcov_R
      (hgal_R _ (List.getElem_mem j.isLt)) (hgal_R _ (List.getElem_mem i.isLt))
      (hgal_R _ (List.getElem_mem k'.isLt)) (hgal_R _ (List.getElem_mem j.isLt))
      hcomp_eq hα
    -- Also `((polyMapSubring φ gj _).map (algebraMap K Ω)).eval (α ^ |K|) = (β) ^ |K|`:
    have hfrob_comm : ((polyMapSubring φ gj (hgal_R _ (List.getElem_mem j.isLt))).map
        (algebraMap K Ω)).eval (α ^ Fintype.card K) = β ^ Fintype.card K := by
      rw [hj_eq]
      have hpr : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
      have : Fact (ringChar K).Prime := ⟨hpr⟩
      obtain ⟨e, _, hcard⟩ := FiniteField.card K (ringChar K)
      have : CharP Ω (ringChar K) :=
        charP_of_injective_algebraMap (R := K) (A := Ω) (algebraMap K Ω).injective (ringChar K)
      have hmap_pow : ∀ (f : Polynomial K),
          (f.map (algebraMap K Ω)).eval (α ^ Fintype.card K) =
          ((f.map (algebraMap K Ω)).eval α) ^ Fintype.card K := by
        intro f
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ ih₁ ih₂ =>
            rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, ih₁, ih₂, hcard, add_pow_char_pow]
        | monomial n c =>
            simp only [Polynomial.map_monomial, Polynomial.eval_monomial, mul_pow, ← pow_mul, mul_comm]
            congr 1; rw [← map_pow, FiniteField.pow_card]
      exact hmap_pow _
    have hk'_frob : β ^ Fintype.card K =
        ((polyMapSubring φ (M.polyToF st.galElems[k']) (hgal_R _ (List.getElem_mem k'.isLt))).map
          (algebraMap K Ω)).eval β := by
      rw [← hfrob_comm, hi_eq]
      calc ((polyMapSubring φ gj (hgal_R _ (List.getElem_mem j.isLt))).map (algebraMap K Ω)).eval
              (((polyMapSubring φ gi (hgal_R _ (List.getElem_mem i.isLt))).map (algebraMap K Ω)).eval α)
          = ((polyMapSubring φ (M.polyToF st.galElems[k']) (hgal_R _ (List.getElem_mem k'.isLt))).map
              (algebraMap K Ω)).eval
              (((polyMapSubring φ gj (hgal_R _ (List.getElem_mem j.isLt))).map (algebraMap K Ω)).eval α) :=
            hspec_comp
        _ = ((polyMapSubring φ (M.polyToF st.galElems[k']) (hgal_R _ (List.getElem_mem k'.isLt))).map
              (algebraMap K Ω)).eval β := by rw [← hj_eq]
    -- By uniqueness of the Galois root at `β`, `k' = k`:
    have hk'_eq_k : k' = k := by
      have hnd := hroots_nodup β hβ'
      have hlen_att : (st.galElems.attach.map fun ⟨g, hg⟩ =>
          ((polyMapSubring φ (M.polyToF g) (hgal_R g hg)).map (algebraMap K Ω)).eval β).length =
          st.galElems.length := by simp
      rw [List.nodup_iff_injective_getElem] at hnd
      have heq_elem : (st.galElems.attach.map fun ⟨g, hg⟩ =>
          ((polyMapSubring φ (M.polyToF g) (hgal_R g hg)).map (algebraMap K Ω)).eval β)[k'.val]'(hlen_att.symm ▸ k'.isLt) =
          (st.galElems.attach.map fun ⟨g, hg⟩ =>
            ((polyMapSubring φ (M.polyToF g) (hgal_R g hg)).map (algebraMap K Ω)).eval β)[k.val]'(hlen_att.symm ▸ k.isLt) := by
        simp only [List.getElem_map, List.getElem_attach]
        rw [polyMapSubring_proof_irrel φ (M.polyToF st.galElems[k.val]) _ hk_R]
        exact hk'_frob.symm.trans hk_eq
      have hfin := @hnd ⟨k'.val, hlen_att.symm ▸ k'.isLt⟩ ⟨k.val, hlen_att.symm ▸ k.isLt⟩ heq_elem
      exact Fin.ext (Fin.mk.inj hfin)
    rw [hwf.con_closed i j k (hk'_eq_k ▸ hcomp_eq)]
    exact hcon_k
  · intro hcon_i
    exact ⟨F, inferInstance, M, hwf.towerWF, R, φ, hsp, hnz, hcov, hgal, hcov_R, hsep,
      α, i, hi_R, hα, hi_eq, hcon_i⟩

/-! ## Section 4: `trivialTowerStratum`, `towerStratBot`, `towerStratTop`, `towerNotStrat`, `towerDecideStrat0` -/

lemma trivialTowerStratum_wf {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field K₀) F}
    (hB : TowerWF M₀ B F M) {nz : List (s.Elem α₀)}
    (hnz_v : ∀ u ∈ nz, M.valid u) (hnz_ne : ∀ u ∈ nz, M.toF u ≠ 0) (b : Bool) :
    TowerStratumWFAt M₀ (trivialTowerStratum K₀ B nz b) F M where
  towerWF := hB
  nonzeros_valid := hnz_v
  nonzeros_ne_zero := hnz_ne
  cover_valid := M.polyValid_X
  cover_monic := by
    change (M.polyToF (polyX (B.field K₀))).Monic
    rw [M.polyToF_X]; exact Polynomial.monic_X
  cover_irred := by
    change Irreducible (M.polyToF (polyX (B.field K₀)))
    rw [M.polyToF_X]; exact Polynomial.irreducible_X
  cover_sep := by
    change (M.polyToF (polyX (B.field K₀))).Separable
    rw [M.polyToF_X]; exact Polynomial.separable_X
  gal_valid := by
    intro g hg
    change g ∈ ([[]] : List (Poly (s.Elem α₀))) at hg
    rcases List.mem_singleton.mp hg with rfl
    exact ⟨(fun _ h => nomatch h), Or.inl rfl⟩
  gal_splits := by
    change (M.polyToF (polyX (B.field K₀))).map (AdjoinRoot.of (M.polyToF (polyX (B.field K₀)))) =
      ([(Polynomial.X : Polynomial (AdjoinRoot (M.polyToF (polyX (B.field K₀))))) -
        Polynomial.C (AdjoinRoot.mk (M.polyToF (polyX (B.field K₀))) (M.polyToF []))] :
        List (Polynomial (AdjoinRoot (M.polyToF (polyX (B.field K₀)))))).prod
    conv_lhs => arg 2; rw [M.polyToF_X]
    rw [Polynomial.map_X, List.prod_singleton]
    simp only [CompFieldModel.polyToF, map_zero, Polynomial.C_0, sub_zero]
  gal_nodup := by simp [trivialTowerStratum]
  gal_length := by simp [trivialTowerStratum, M.polyToF_X]
  con_length := by simp [trivialTowerStratum]
  con_closed := by
    intro i j k _
    have hi : i.val = 0 := by have := i.isLt; simp [trivialTowerStratum] at this; omega
    have hk : k.val = 0 := by have := k.isLt; simp [trivialTowerStratum] at this; omega
    simp only [hi, hk]
    intro _; trivial

lemma trivialTowerStratum_holds_iff {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} (hB : TowerWF M₀ B F M)
    {nz : List (s.Elem α₀)} (hnz_v : ∀ u ∈ nz, M.valid u) (hnz_ne : ∀ u ∈ nz, M.toF u ≠ 0)
    (b : Bool) {a : Fin n → K}
    (hpt : (trivialTowerStratum eng.K₀ B nz b).PointOn engM hK a) :
    (trivialTowerStratum eng.K₀ B nz b).Holds engM hK a ↔ b = true := by
  have hwf := trivialTowerStratum_wf hB hnz_v hnz_ne b
  obtain ⟨F', instF', M', hB', R, φ, hsp, hnz_p, hcov_p, hgal_p, hcov_R, hsep⟩ := hpt
  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB hB'
  cases hinst; cases hM
  have hcov_R' : ∀ j, (M.polyToF (polyX (B.field eng.K₀))).coeff j ∈ R := hcov_R
  have hcov_X : polyMapSubring φ (M.polyToF (polyX (B.field eng.K₀))) hcov_R' = Polynomial.X := by
    have h1 : M.polyToF (polyX (B.field eng.K₀)) = Polynomial.X := M.polyToF_X
    ext j
    change (polyMapSubring φ (M.polyToF (polyX (B.field eng.K₀))) hcov_R').coeff j = (Polynomial.X : Polynomial K).coeff j
    rw [polyMapSubring_coeff]
    rw [Polynomial.coeff_X]
    split_ifs with hj
    · have hcj : (M.polyToF (polyX (B.field eng.K₀))).coeff j = 1 := by rw [h1, Polynomial.coeff_X, if_pos hj]
      rw [show (⟨(M.polyToF (polyX (B.field eng.K₀))).coeff j, hcov_R' j⟩ : R) = 1 from Subtype.ext hcj, map_one]
    · have hcj : (M.polyToF (polyX (B.field eng.K₀))).coeff j = 0 := by rw [h1, Polynomial.coeff_X, if_neg hj]
      rw [show (⟨(M.polyToF (polyX (B.field eng.K₀))).coeff j, hcov_R' j⟩ : R) = 0 from Subtype.ext hcj, map_zero]
  have h0_root : ((polyMapSubring φ (M.polyToF (trivialTowerStratum eng.K₀ B nz b).coverPoly) hcov_R).map
      (algebraMap K (AlgebraicClosure K))).eval 0 = 0 := by
    change ((polyMapSubring φ (M.polyToF (polyX (B.field eng.K₀))) hcov_R').map _).eval 0 = 0
    rw [hcov_X, Polynomial.map_X, Polynomial.eval_X]
  obtain ⟨i, _, _, _, hiff⟩ :=
    TowerStratum.holds_iff_at_root hwf hsp hnz_p hcov_p hgal_p hcov_R hsep 0 h0_root
  have hi0 : i.val = 0 := by have := i.isLt; simp [trivialTowerStratum] at this; omega
  rw [hiff, hi0]
  simp [trivialTowerStratum]

lemma towerNotStrat_models {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {n : ℕ} {S : TowerStrat α₀ n}
    {P : (K : Type) → [Field K] → [Fintype K] → (Fin n → K) → Prop}
    (hS : S.Models engM P) :
    (towerNotStrat S).Models engM (fun K _ _ a => ¬ P K a) := by
  obtain ⟨hwf_all, hmod⟩ := hS
  refine ⟨?_, ?_⟩
  · intro st hst
    obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
    obtain ⟨⟨F, instF, M, hwf₀⟩, hh₀⟩ := hwf_all st₀ hst₀
    refine ⟨⟨F, instF, M, {
      towerWF := hwf₀.towerWF
      nonzeros_valid := hwf₀.nonzeros_valid
      nonzeros_ne_zero := hwf₀.nonzeros_ne_zero
      cover_valid := hwf₀.cover_valid
      cover_monic := hwf₀.cover_monic
      cover_irred := hwf₀.cover_irred
      cover_sep := hwf₀.cover_sep
      gal_valid := hwf₀.gal_valid
      gal_splits := hwf₀.gal_splits
      gal_nodup := hwf₀.gal_nodup
      gal_length := hwf₀.gal_length
      con_length := by simp [hwf₀.con_length]
      con_closed := fun i j k hcomp => by
        have h1 := hwf₀.con_closed i j k hcomp
        have hi : i.val < st₀.con.length := hwf₀.con_length.symm ▸ i.isLt
        have hk : k.val < st₀.con.length := hwf₀.con_length.symm ▸ k.isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk,
          Option.map_some, Option.getD_some] at h1 ⊢
        rw [h1]
    }⟩, hh₀⟩
  · intro K _ _ hK a
    obtain ⟨⟨st₀, hst₀, hpt₀⟩, heqv⟩ := hmod K hK a
    refine ⟨⟨{ st₀ with con := st₀.con.map (!·) }, List.mem_map_of_mem hst₀, hpt₀⟩, ?_⟩
    intro st hst hpt
    obtain ⟨st₁, hst₁, rfl⟩ := List.mem_map.mp hst
    obtain ⟨⟨F, instF, M, hwf₁⟩, _⟩ := hwf_all st₁ hst₁
    have hpt₁ : st₁.PointOn engM hK a := hpt
    obtain ⟨F', instF', M', hB', R, φ, hsp, hnz, hcov, hgal, hcov_R, hsep⟩ := hpt
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₁.towerWF hB'
    cases hinst; cases hM
    -- Pick a root `α : AlgebraicClosure K` of `coverPoly^φ`:
    have hm_deg_pos : 0 < (polyMapSubring φ (M.polyToF st₁.coverPoly) hcov_R).natDegree := by
      rw [(polyMapSubring_monic φ hcov_R hwf₁.cover_monic).2]
      by_contra h0
      change ¬ 0 < (M.polyToF st₁.coverPoly).natDegree at h0
      have hd0 : (M.polyToF st₁.coverPoly).natDegree = 0 := by omega
      exact hwf₁.cover_irred.not_isUnit
        (by rw [Polynomial.eq_one_of_monic_natDegree_zero hwf₁.cover_monic hd0]; exact isUnit_one)
    have hmap_deg_pos : 0 < ((polyMapSubring φ (M.polyToF st₁.coverPoly) hcov_R).map
        (algebraMap K (AlgebraicClosure K))).degree := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective]
      exact Polynomial.natDegree_pos_iff_degree_pos.mp hm_deg_pos
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ (ne_of_gt hmap_deg_pos)
    obtain ⟨i, _, _, _, hiff₁⟩ :=
      TowerStratum.holds_iff_at_root hwf₁ hsp hnz hcov hgal hcov_R hsep α hα
    have hwf_not : TowerStratumWFAt M₀ { st₁ with con := st₁.con.map (!·) } F M := {
      towerWF := hwf₁.towerWF
      nonzeros_valid := hwf₁.nonzeros_valid
      nonzeros_ne_zero := hwf₁.nonzeros_ne_zero
      cover_valid := hwf₁.cover_valid
      cover_monic := hwf₁.cover_monic
      cover_irred := hwf₁.cover_irred
      cover_sep := hwf₁.cover_sep
      gal_valid := hwf₁.gal_valid
      gal_splits := hwf₁.gal_splits
      gal_nodup := hwf₁.gal_nodup
      gal_length := hwf₁.gal_length
      con_length := by simp [hwf₁.con_length]
      con_closed := fun i' j' k' hcomp => by
        have h1 := hwf₁.con_closed i' j' k' hcomp
        have hi' : i'.val < st₁.con.length := hwf₁.con_length.symm ▸ i'.isLt
        have hk' : k'.val < st₁.con.length := hwf₁.con_length.symm ▸ k'.isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hk',
          Option.map_some, Option.getD_some] at h1 ⊢
        rw [h1]
    }
    obtain ⟨i', _, hi'_eq, huniq', hiff_not⟩ :=
      TowerStratum.holds_iff_at_root hwf_not hsp hnz hcov hgal hcov_R hsep α hα
    -- Notice `i' = i` by uniqueness!
    obtain ⟨i₂, hi₂_R, hi₂_eq, huniq₁, hiff₁'⟩ :=
      TowerStratum.holds_iff_at_root hwf₁ hsp hnz hcov hgal hcov_R hsep α hα
    have hi'_eq_i₂ : i' = i₂ := huniq₁ i' _ hi'_eq
    have heqv₁ : st₁.Holds engM hK a ↔ P K a := heqv st₁ hst₁ hpt₁
    dsimp only
    rw [hiff_not, ← heqv₁, hiff₁', hi'_eq_i₂]
    have hi_lt : i₂.val < st₁.con.length := hwf₁.con_length.symm ▸ i₂.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi_lt, Option.map_some, Option.getD_some]
    cases st₁.con[i₂.val] <;> simp

/-- Base decision (`n = 0`): `towerDecideStrat0 S = true` iff `P K Fin.elim0` holds for ALL
finite fields `K` satisfying `engM.validFinField K S.threshold`! -/
lemma towerDecideStrat0_iff {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {S : TowerStrat α₀ 0}
    {P : (K : Type) → [Field K] → [Fintype K] → (Fin 0 → K) → Prop}
    (hS : S.Models engM P) :
    towerDecideStrat0 S = true ↔
      ∀ (K : Type) [Field K] [Fintype K], engM.validFinField K S.threshold → P K Fin.elim0 := by
  obtain ⟨hwf_all, hmod⟩ := hS
  constructor
  · intro hdec K _ _ hK
    obtain ⟨⟨st, hst, hpt⟩, heqv⟩ := hmod K hK Fin.elim0
    rw [← heqv st hst hpt]
    obtain ⟨⟨F, instF, M, hwf⟩, _⟩ := hwf_all st hst
    obtain ⟨F', instF', M', hB', R, φ, hsp, hnz, hcov, hgal, hcov_R, hsep⟩ := hpt
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB'
    cases hinst; cases hM
    have hm_deg_pos : 0 < (polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).natDegree := by
      rw [(polyMapSubring_monic φ hcov_R hwf.cover_monic).2]
      by_contra h0
      have hd0 : (M.polyToF st.coverPoly).natDegree = 0 := by omega
      exact hwf.cover_irred.not_isUnit
        (by rw [Polynomial.eq_one_of_monic_natDegree_zero hwf.cover_monic hd0]; exact isUnit_one)
    have hmap_deg_pos : 0 < ((polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).map
        (algebraMap K (AlgebraicClosure K))).degree := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective]
      exact Polynomial.natDegree_pos_iff_degree_pos.mp hm_deg_pos
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ (ne_of_gt hmap_deg_pos)
    obtain ⟨i, _, _, _, hiff⟩ :=
      TowerStratum.holds_iff_at_root hwf hsp hnz hcov hgal hcov_R hsep α hα
    rw [hiff]
    have hall : st.con.all id = true := (List.all_eq_true.mp hdec) st hst
    have hi_lt : i.val < st.con.length := hwf.con_length.symm ▸ i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
    exact List.all_eq_true.mp hall st.con[i.val] (List.getElem_mem hi_lt)
  · intro hP
    by_contra hnot
    have hfalse : towerDecideStrat0 S = false := Bool.eq_false_iff.mpr hnot
    unfold towerDecideStrat0 at hfalse
    rw [List.all_eq_false] at hfalse
    obtain ⟨st, hst, hcon_ne⟩ := hfalse
    have hcon_f : st.con.all id = false := Bool.eq_false_iff.mpr hcon_ne
    rw [List.all_eq_false] at hcon_f
    obtain ⟨b, hb_mem, hb_ne⟩ := hcon_f
    obtain ⟨idx, hidx_lt, hb_eq⟩ := List.mem_iff_getElem.mp hb_mem
    have hcon_idx : st.con.getD idx false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      exact Bool.eq_false_iff.mpr (by simpa [hb_eq] using hb_ne)
    obtain ⟨⟨F, instF, M, hwf⟩, hst_h_le⟩ := hwf_all st hst
    -- Since `n = 0`, `st.shape = .base` and `st.tower = .base`, so `F = F₀` and `M = M₀`!
    rcases st with ⟨shape, tower, nonzeros, coverPoly, galElems, con⟩
    cases shape
    cases tower
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det TowerWF.base hwf.towerWF
    cases hinst; cases hM
    have hidx_gal : idx < galElems.length := hwf.con_length ▸ hidx_lt
    -- Compute Bézout cofactors `(g_eg, u_eg, v_eg)` of `(coverPoly, coverPoly')` over `F₀`:
    have hcov_v : M₀.PolyValid coverPoly := hwf.cover_valid
    have hext := M₀.polyExtGcd_spec hcov_v (M₀.polyValid_deriv hcov_v)
    rcases h_eg : polyExtGcd eng.K₀ coverPoly (polyDeriv eng.K₀ coverPoly) with ⟨g_eg, u_eg, v_eg⟩
    rw [h_eg] at hext
    obtain ⟨hg_v, hu_v, hv_v, hbez, hg_dvd_m, hg_dvd_d, hg_max, hg_mon⟩ := hext
    rw [M₀.polyToF_deriv hcov_v] at hg_dvd_d hg_max hbez
    have hg_mon' : (M₀.polyToF g_eg).Monic := hg_mon (Or.inl hwf.cover_monic.ne_zero)
    have hg_eq_one : M₀.polyToF g_eg = 1 := by
      have hg_unit : IsUnit (M₀.polyToF g_eg) := by
        obtain ⟨a, b, hab⟩ := hwf.cover_sep
        have h1 : M₀.polyToF g_eg ∣ 1 := by
          rw [← hab]
          exact dvd_add (dvd_mul_of_dvd_right hg_dvd_m a) (dvd_mul_of_dvd_right hg_dvd_d b)
        exact isUnit_of_dvd_one h1
      have hdeg0 : (M₀.polyToF g_eg).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hg_unit
      exact Polynomial.eq_one_of_monic_natDegree_zero hg_mon' hdeg0
    rw [hg_eq_one] at hbez
    -- Choose `bound'` above `S.threshold`, `u_eg`, and `v_eg`:
    set bound' := max S.threshold (max (polyHeightTower (s := .base) eng.elemHeight u_eg)
      (polyHeightTower (s := .base) eng.elemHeight v_eg))
    have hth_le : S.threshold ≤ bound' := le_max_left _ _
    have hu_h_le : polyHeightTower (s := .base) eng.elemHeight u_eg ≤ bound' :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hv_h_le : polyHeightTower (s := .base) eng.elemHeight v_eg ≤ bound' :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    -- Invoke `engM.base_chebotarev bound'` on `coverPoly` and `galElems[idx]`!
    obtain ⟨K, instK, fintK, hK', L, instL, algKL, α_root, hcheb⟩ :=
      engM.base_chebotarev bound' coverPoly hwf.cover_valid hwf.cover_monic hwf.cover_irred
        hwf.cover_sep galElems hwf.gal_valid hwf.gal_splits hwf.gal_nodup hwf.gal_length
        galElems[idx] (List.getElem_mem hidx_gal)
    have hK : engM.validFinField K S.threshold := engM.validFinField_mono hth_le hK'
    -- Height bounds for `nonzeros`, `coverPoly`, `galElems`, `u_eg`, `v_eg`:
    have hfoldl_max : ∀ (α : Type) (f : α → ℕ) (l : List α) (init : ℕ),
        init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
        ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init := by
      intro α f l
      induction l with
      | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
      | cons a rest ih =>
          intro init
          obtain ⟨h1, h2⟩ := ih (max init (f a))
          refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_trans (le_max_right _ _) h1
          · exact h2 x hx
    let h0 := towerHeight eng.elemHeight BaseTower.base
    let h1 := nonzeros.foldl (fun acc u => max acc (elemHeightTower (s := .base) eng.elemHeight u)) h0
    let h2 := max h1 (polyHeightTower (s := .base) eng.elemHeight coverPoly)
    have hst_h_le' : galElems.foldl (fun acc g => max acc (polyHeightTower (s := .base) eng.elemHeight g)) h2 ≤ S.threshold :=
      hst_h_le
    have hnz_h : ∀ u ∈ nonzeros, eng.elemHeight u ≤ S.threshold := by
      intro u hu
      have ha := (hfoldl_max _ (elemHeightTower (s := .base) eng.elemHeight) nonzeros h0).2 u hu
      have hb := le_max_left h1 (polyHeightTower (s := .base) eng.elemHeight coverPoly)
      have hc := (hfoldl_max _ (polyHeightTower (s := .base) eng.elemHeight) galElems h2).1
      exact le_trans ha (le_trans hb (le_trans hc hst_h_le'))
    have hcov_h : ∀ c ∈ coverPoly, eng.elemHeight c ≤ S.threshold := by
      intro c hc
      have ha := (hfoldl_max _ (elemHeightTower (s := .base) eng.elemHeight) coverPoly 1).2 c hc
      have hb := le_max_right h1 (polyHeightTower (s := .base) eng.elemHeight coverPoly)
      have hc := (hfoldl_max _ (polyHeightTower (s := .base) eng.elemHeight) galElems h2).1
      exact le_trans ha (le_trans hb (le_trans hc hst_h_le'))
    have hgal_h : ∀ g ∈ galElems, ∀ c ∈ g, eng.elemHeight c ≤ S.threshold := by
      intro g hg c hc
      have ha := (hfoldl_max _ (elemHeightTower (s := .base) eng.elemHeight) g 1).2 c hc
      have hb := (hfoldl_max _ (polyHeightTower (s := .base) eng.elemHeight) galElems h2).2 g hg
      exact le_trans ha (le_trans hb hst_h_le')
    have hcov_base_th : ∀ c ∈ coverPoly, M₀.toF c ∈ engM.baseSubring S.threshold := fun c hc =>
      engM.mem_baseSubring (hwf.cover_valid c hc) (hcov_h c hc)
    have hgal_base_th : ∀ g ∈ galElems, ∀ c ∈ g, M₀.toF c ∈ engM.baseSubring S.threshold := fun g hg c hc =>
      engM.mem_baseSubring ((hwf.gal_valid g hg).1 c hc) (hgal_h g hg c hc)
    have hcov_base : ∀ c ∈ coverPoly, M₀.toF c ∈ engM.baseSubring bound' := fun c hc =>
      engM.baseSubring_mono hth_le (hcov_base_th c hc)
    have hgal_base : ∀ g ∈ galElems, ∀ c ∈ g, M₀.toF c ∈ engM.baseSubring bound' := fun g hg c hc =>
      engM.baseSubring_mono hth_le (hgal_base_th g hg c hc)
    obtain ⟨hm_K, hg_K, hm_K_coeff, hg_K_coeff, hα_root, hα_frob⟩ :=
      hcheb ⟨hcov_base, hgal_base _ (List.getElem_mem hidx_gal)⟩
    -- Build `hsp : TowerSpec engM hK TowerWF.base Fin.elim0 _ _` at `S.threshold`:
    let R := specLocSubring (engM.specHom K S.threshold hK)
    let φ : R →+* K := specLocHom (engM.specHom K S.threshold hK)
    have hsp : TowerSpec engM hK TowerWF.base Fin.elim0 R φ := TowerSpec.base Fin.elim0
    let cp : Poly α₀ := coverPoly
    let gp : Poly α₀ := galElems[idx]
    have hcov_R0 : ∀ j, (M₀.polyToF cp).coeff j ∈ engM.baseSubring S.threshold := by
      intro j; rw [M₀.polyToF_coeff]
      by_cases hj : j < cp.length
      · rw [List.getElem?_eq_getElem hj]; exact hcov_base_th _ (List.getElem_mem hj)
      · rw [List.getElem?_eq_none (by omega)]; exact (engM.baseSubring S.threshold).zero_mem
    have hcov_R : ∀ j, (M₀.polyToF coverPoly).coeff j ∈ R := fun j =>
      (specLocHom_mem (engM.specHom K S.threshold hK) (hcov_R0 j)).1
    have hgal_idx_R0 : ∀ j, (M₀.polyToF gp).coeff j ∈ engM.baseSubring S.threshold := by
      intro j; rw [M₀.polyToF_coeff]
      by_cases hj : j < gp.length
      · rw [List.getElem?_eq_getElem hj]
        exact hgal_base_th _ (List.getElem_mem hidx_gal) _ (List.getElem_mem hj)
      · rw [List.getElem?_eq_none (by omega)]; exact (engM.baseSubring S.threshold).zero_mem
    have hgal_idx_R : ∀ j, (M₀.polyToF galElems[idx]).coeff j ∈ R := fun j =>
      (specLocHom_mem (engM.specHom K S.threshold hK) (hgal_idx_R0 j)).1
    -- Show `polyMapSubring φ (M₀.polyToF coverPoly) hcov_R` is separable using `hbez` over `baseSubring bound'`!
    have hcov_sep_K : (polyMapSubring φ (M₀.polyToF coverPoly) hcov_R).Separable := by
      have hu_R' : ∀ j, (M₀.polyToF u_eg).coeff j ∈ engM.baseSubring bound' := by
        intro j; rw [M₀.polyToF_coeff]
        by_cases hj : j < u_eg.length
        · rw [List.getElem?_eq_getElem hj]
          exact engM.mem_baseSubring (hu_v _ (List.getElem_mem hj))
            (le_trans ((hfoldl_max _ (elemHeightTower (s := .base) eng.elemHeight) u_eg 1).2 _ (List.getElem_mem hj)) hu_h_le)
        · rw [List.getElem?_eq_none (by omega)]; exact (engM.baseSubring bound').zero_mem
      have hv_R' : ∀ j, (M₀.polyToF v_eg).coeff j ∈ engM.baseSubring bound' := by
        intro j; rw [M₀.polyToF_coeff]
        by_cases hj : j < v_eg.length
        · rw [List.getElem?_eq_getElem hj]
          exact engM.mem_baseSubring (hv_v _ (List.getElem_mem hj))
            (le_trans ((hfoldl_max _ (elemHeightTower (s := .base) eng.elemHeight) v_eg 1).2 _ (List.getElem_mem hj)) hv_h_le)
        · rw [List.getElem?_eq_none (by omega)]; exact (engM.baseSubring bound').zero_mem
      have hcov_R' : ∀ j, (M₀.polyToF coverPoly).coeff j ∈ engM.baseSubring bound' := fun j =>
        engM.baseSubring_mono hth_le (hcov_R0 j)
      have hcov_eq' : polyMapSubring φ (M₀.polyToF coverPoly) hcov_R =
          polyMapSubring (engM.specHom K bound' hK') (M₀.polyToF coverPoly) hcov_R' := by
        ext j
        change (polyMapSubring φ (M₀.polyToF coverPoly) hcov_R).coeff j =
          (polyMapSubring (engM.specHom K bound' hK') (M₀.polyToF coverPoly) hcov_R').coeff j
        rw [polyMapSubring_coeff, polyMapSubring_coeff, engM.specHom_mono K hth_le hK' _ (hcov_R0 j)]
        exact (specLocHom_mem (engM.specHom K S.threshold hK) (hcov_R0 j)).2
      rw [hcov_eq']
      refine ⟨polyMapSubring (engM.specHom K bound' hK') (M₀.polyToF u_eg) hu_R',
        polyMapSubring (engM.specHom K bound' hK') (M₀.polyToF v_eg) hv_R', ?_⟩
      have hlift_bez : polyLiftSubring (M₀.polyToF u_eg) hu_R' * polyLiftSubring (M₀.polyToF coverPoly) hcov_R' +
          polyLiftSubring (M₀.polyToF v_eg) hv_R' * (polyLiftSubring (M₀.polyToF coverPoly) hcov_R').derivative = 1 := by
        apply Polynomial.map_injective (engM.baseSubring bound').subtype Subtype.val_injective
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
          ← Polynomial.derivative_map, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
          polyLiftSubring_map_subtype]
        linear_combination hbez
      have hmap_bez := congr_arg (Polynomial.map (engM.specHom K bound' hK')) hlift_bez
      simpa [polyMapSubring, Polynomial.derivative_map] using hmap_bez
    -- Show `hm_K = polyMapSubring φ (M₀.polyToF coverPoly) hcov_R` and `hg_K = polyMapSubring φ (M₀.polyToF galElems[idx]) hgal_idx_R`:
    have hm_K_eq : hm_K = polyMapSubring φ (M₀.polyToF coverPoly) hcov_R := by
      ext j
      change hm_K.coeff j = (polyMapSubring φ (M₀.polyToF coverPoly) hcov_R).coeff j
      rw [polyMapSubring_coeff, hm_K_coeff j (engM.baseSubring_mono hth_le (hcov_R0 j)),
        engM.specHom_mono K hth_le hK' _ (hcov_R0 j)]
      exact (specLocHom_mem (engM.specHom K S.threshold hK) (hcov_R0 j)).2.symm
    have hg_K_eq : hg_K = polyMapSubring φ (M₀.polyToF galElems[idx]) hgal_idx_R := by
      ext j
      change hg_K.coeff j = (polyMapSubring φ (M₀.polyToF galElems[idx]) hgal_idx_R).coeff j
      rw [polyMapSubring_coeff, hg_K_coeff j (engM.baseSubring_mono hth_le (hgal_idx_R0 j)),
        engM.specHom_mono K hth_le hK' _ (hgal_idx_R0 j)]
      exact (specLocHom_mem (engM.specHom K S.threshold hK) (hgal_idx_R0 j)).2.symm
    -- Embed `K[α_root] ⊆ L` into `AlgebraicClosure K` via `IsAlgClosed.lift`:
    have hm_K_nz : hm_K ≠ 0 := by
      rw [hm_K_eq]; exact (polyMapSubring_monic φ hcov_R hwf.cover_monic).1.ne_zero
    have hα_int : IsIntegral K α_root := ⟨hm_K, by rw [hm_K_eq]; exact (polyMapSubring_monic φ hcov_R hwf.cover_monic).1,
      by rw [Polynomial.eval₂_eq_eval_map]; exact hα_root⟩
    let Kα := IntermediateField.adjoin K ({α_root} : Set L)
    have : Module.Finite K Kα := IntermediateField.adjoin.finiteDimensional hα_int
    have : Algebra.IsAlgebraic K Kα := Algebra.IsAlgebraic.of_finite K Kα
    let emb : Kα →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    let α_ac : AlgebraicClosure K := emb ⟨α_root, IntermediateField.subset_adjoin K _ (Set.mem_singleton α_root)⟩
    have hα_ac_root : ((polyMapSubring φ (M₀.polyToF coverPoly) hcov_R).map
        (algebraMap K (AlgebraicClosure K))).eval α_ac = 0 := by
      have h1 : Polynomial.aeval (⟨α_root, IntermediateField.subset_adjoin K _ (Set.mem_singleton α_root)⟩ : Kα)
          (polyMapSubring φ (M₀.polyToF coverPoly) hcov_R) = 0 := by
        apply Subtype.ext
        change (Kα.val (Polynomial.aeval _ _)) = 0
        rw [← Polynomial.aeval_algHom_apply]
        change Polynomial.aeval α_root (polyMapSubring φ (M₀.polyToF coverPoly) hcov_R) = 0
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hm_K_eq]
        exact hα_root
      have h2 := congr_arg emb h1
      rw [← Polynomial.aeval_algHom_apply, map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h2
      exact h2
    have hα_ac_frob : α_ac ^ Fintype.card K =
        ((polyMapSubring φ (M₀.polyToF galElems[idx]) hgal_idx_R).map
          (algebraMap K (AlgebraicClosure K))).eval α_ac := by
      have h1 : (⟨α_root, IntermediateField.subset_adjoin K _ (Set.mem_singleton α_root)⟩ : Kα) ^ Fintype.card K =
          Polynomial.aeval (⟨α_root, IntermediateField.subset_adjoin K _ (Set.mem_singleton α_root)⟩ : Kα)
            (polyMapSubring φ (M₀.polyToF galElems[idx]) hgal_idx_R) := by
        apply Subtype.ext
        change α_root ^ Fintype.card K = Kα.val (Polynomial.aeval _ _)
        rw [← Polynomial.aeval_algHom_apply]
        change α_root ^ Fintype.card K = Polynomial.aeval α_root (polyMapSubring φ (M₀.polyToF galElems[idx]) hgal_idx_R)
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hg_K_eq]
        exact hα_frob
      have h2 := congr_arg emb h1
      rw [map_pow, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h2
      exact h2
    -- Build `PointOn` at `K` (threshold `S.threshold`)!
    have hnz_pt : ∀ u ∈ nonzeros, ElemDefinedAt engM hK BaseTower.base Fin.elim0 u ∧
        ∃ hu : M₀.toF u ∈ R, φ ⟨M₀.toF u, hu⟩ ≠ 0 := by
      intro u hu
      have hu_v := hwf.nonzeros_valid u hu
      have hu_R0 := engM.mem_baseSubring hu_v (hnz_h u hu)
      obtain ⟨hu_R, hu_eq⟩ := specLocHom_mem (engM.specHom K S.threshold hK) hu_R0
      refine ⟨⟨hu_v, hu_R0⟩, hu_R, ?_⟩
      rw [hu_eq]
      exact engM.specHom_ne_zero K S.threshold hK hu_v (hnz_h u hu) (hwf.nonzeros_ne_zero u hu)
    have hcov_def : ∀ c ∈ coverPoly, ElemDefinedAt engM hK BaseTower.base Fin.elim0 c := fun c hc =>
      ⟨hwf.cover_valid c hc, hcov_base_th c hc⟩
    have hgal_def : ∀ g ∈ galElems, ∀ c ∈ g, ElemDefinedAt engM hK BaseTower.base Fin.elim0 c :=
      fun g hg c hc => ⟨(hwf.gal_valid g hg).1 c hc, hgal_base_th g hg c hc⟩
    have hpt : TowerStratum.PointOn engM hK
        { shape := .base, tower := .base, nonzeros := nonzeros, coverPoly := coverPoly,
          galElems := galElems, con := con } Fin.elim0 :=
      ⟨F₀, inferInstance, M₀, TowerWF.base, R, φ, hsp, hnz_pt, hcov_def, hgal_def, hcov_R, hcov_sep_K⟩
    -- Now `holds_iff_at_root` at `α_ac` gives `Holds ↔ con.getD idx false = true`, contradiction!
    obtain ⟨i, _, _, huniq, hiff⟩ :=
      TowerStratum.holds_iff_at_root hwf hsp hnz_pt hcov_def hgal_def hcov_R hcov_sep_K α_ac hα_ac_root
    have hi_eq_idx : (⟨idx, hidx_gal⟩ : Fin galElems.length) = i :=
      huniq ⟨idx, hidx_gal⟩ hgal_idx_R hα_ac_frob
    have hholds : TowerStratum.Holds engM hK
        { shape := .base, tower := .base, nonzeros := nonzeros, coverPoly := coverPoly,
          galElems := galElems, con := con } Fin.elim0 :=
      ((hmod K hK Fin.elim0).2 _ hst hpt).mpr (hP K hK)
    have htrue := hiff.mp hholds
    rw [← hi_eq_idx] at htrue
    exact Bool.false_ne_true (hcon_idx.symm.trans htrue)

end FODecide.FinFields

