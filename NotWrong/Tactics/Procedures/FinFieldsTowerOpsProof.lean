/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerRestrictProof

/-!
# Soundness and Completeness of Stratum Operations (`FinFieldsTowerOpsProof`)

Proves well-formedness, soundness, and completeness for all stratum-level operations in
`FinFieldsTowerStrat.lean`:
1. `TowerGenSpec`: generic-point specialization into any field `Ω` (in particular
   `AlgebraicClosure F_dst`), establishing algebraic splitting & conjugacy-closure of
   pulled-back Galois covers.
2. `specializeStratumFuel_spec` and `specializeStratum_spec`.
3. `restrictStratumZero_spec`.
4. `towerOfAtomEq_models`.
5. `restrictStratumByAlgEqFuel_spec` and `restrictStrataByTowerEqs_spec`.
6. `combineSameTowerFuel_spec`, `intersectTowerStrata_spec`, `combineTowerStrat_models`,
   `towerAndStrat_models`, `towerOrStrat_models`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: Generic Specialization (`TowerGenSpec`) and Pullback Splitting -/

/-- Generic specialization of a well-formed tower `B` into an arbitrary field `Ω`
(with base embedding `ι₀ : F₀ →+* Ω` and characteristic `p`), at a point `a : Fin n → Ω`. -/
inductive TowerGenSpec {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} (p : ℕ) {Ω : Type*} [Field Ω] (ι₀ : F₀ →+* Ω) :
    {n : ℕ} → {s : TowerShape n} → {B : BaseTower α₀ s} → {F : Type} → [Field F] →
    {M : CompFieldModel (B.field K₀) F} → TowerWF M₀ B F M →
    (Fin n → Ω) → (R : Subring F) → (R →+* Ω) → Prop
  | base (a : Fin 0 → Ω) :
      TowerGenSpec p ι₀ TowerWF.base a ⊤ (ι₀.comp (⊤ : Subring F₀).subtype)
  | free {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'} {F' : Type} [Field F']
      {M' : CompFieldModel (B'.field K₀) F'} {hB' : TowerWF M₀ B' F' M'}
      {a : Fin (n + 1) → Ω} {R' : Subring F'} {φ' : R' →+* Ω}
      (hsp' : TowerGenSpec p ι₀ hB' (a ∘ Fin.succ) R' φ') :
      TowerGenSpec p ι₀ (TowerWF.free hB') a
        (ratFuncSpecSubring φ' (a 0)) (ratFuncSpecHom φ' (a 0))
  | alg {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'} {F' : Type} [Field F']
      {M' : CompFieldModel (B'.field K₀) F'} {hB' : TowerWF M₀ B' F' M'}
      {g : Poly (s'.Elem α₀)} {hg_v : M'.PolyValid g} {hg_mon : (M'.polyToF g).Monic}
      {hg_irred : Irreducible (M'.polyToF g)} {hg_sep : (M'.polyToF g).Separable}
      {fpow : ℕ} {a : Fin (n + 1) → Ω} {R' : Subring F'} {φ' : R' →+* Ω}
      (hsp' : TowerGenSpec p ι₀ hB' (a ∘ Fin.succ) R' φ')
      (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R')
      (hroot : (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK p fpow (a 0)) = 0) :
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      TowerGenSpec p ι₀ (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep fpow) a
        (specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot))
        (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R hroot))

lemma TowerGenSpec.inv_mem {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω}
    (hsp : TowerGenSpec p ι₀ hB a R φ) :
    ∀ {x : F} (hx : x ∈ R), φ ⟨x, hx⟩ ≠ 0 →
      ∃ hx' : x⁻¹ ∈ R, φ ⟨x⁻¹, hx'⟩ = (φ ⟨x, hx⟩)⁻¹ := by
  induction hsp with
  | base _ =>
      intro x hx hne
      have hx0 : x ≠ 0 := fun h0 => hne (by rw [show (⟨x, hx⟩ : (⊤ : Subring F₀)) = 0 from Subtype.ext h0, map_zero])
      refine ⟨trivial, ?_⟩
      change ι₀ x⁻¹ = (ι₀ x)⁻¹
      exact map_inv₀ ι₀ x
  | free _ =>
      intro x hx hne
      exact ratFuncSpecHom_inv _ _ hx hne
  | @alg _ _ _ _ _ _ _ _ _ _ hg_irred _ _ _ _ _ _ _ _ =>
      have : Fact (Irreducible (_)) := ⟨hg_irred⟩
      intro x hx hne
      exact specLocHom_inv _ hx hne

/-- In an algebraically closed field `Ω` of characteristic `p`, every element has a `p^e`-th root. -/
lemma exists_frobPowK_root {p : ℕ} {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (hchar : p = 0 ∨ (p.Prime ∧ CharP Ω p)) (e : ℕ) (y : Ω) :
    ∃ x : Ω, frobPowK p e x = y := by
  rcases hchar with rfl | ⟨hp, _⟩
  · exact ⟨y, by simp [frobPowK]⟩
  · have hpos : 0 < p ^ e := pow_pos hp.pos e
    have hdeg : (Polynomial.X ^ (p ^ e) - Polynomial.C y : Polynomial Ω).degree ≠ 0 := by
      have hnd : (Polynomial.X ^ (p ^ e) - Polynomial.C y : Polynomial Ω).natDegree = p ^ e := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow _
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hpos
      have hne : (Polynomial.X ^ (p ^ e) - Polynomial.C y : Polynomial Ω) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; omega
      rw [Polynomial.degree_eq_natDegree hne, hnd]
      exact_mod_cast hpos.ne'
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hx
    exact ⟨x, by simp [frobPowK, hp.ne_zero, hx]⟩

/-- Every well-formed tower `B` has a generic specialization into any algebraically closed
field `Ω` extending `F`, where `φ` agrees with `ι` on all of `F`. -/
lemma towerGenSpec_self {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} :
    ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field K₀) F} (hB : TowerWF M₀ B F M)
      (Ω : Type*) [Field Ω] [IsAlgClosed Ω] (hchar : p = 0 ∨ (p.Prime ∧ CharP Ω p))
      (ι : F →+* Ω),
      ∃ (ι₀ : F₀ →+* Ω) (a : Fin n → Ω) (R : Subring F) (φ : R →+* Ω),
        (∀ c : α₀, M₀.valid c → ι₀ (M₀.toF c) = ι (M.toF (B.const K₀ c))) ∧
        TowerGenSpec p ι₀ hB a R φ ∧
        (∀ i : Fin n, frobPowK p (B.frobPows.getD i.val 0) (a i) = ι (M.toF (B.var K₀ i.val))) ∧
        (∀ x : F, ∃ hx : x ∈ R, φ ⟨x, hx⟩ = ι x) := by
  intro n s B F _ M hB
  induction hB with
  | base =>
      intro Ω _ _ _ ι
      refine ⟨ι, Fin.elim0, ⊤, ι.comp (⊤ : Subring F₀).subtype,
        fun _ _ => rfl, TowerGenSpec.base Fin.elim0, fun i => Fin.elim0 i, fun x => ⟨trivial, rfl⟩⟩
  | @free k' s' B' F' _ M' hB' ih =>
      intro Ω _ _ hchar ι
      let ι' : F' →+* Ω := ι.comp (algebraMap F' (RatFunc F'))
      obtain ⟨ι₀, a', R', φ', hι₀, hsp', hvars', hsurj'⟩ := ih Ω hchar ι'
      let xRF : RatFunc F' := polyToRF F' Polynomial.X
      let a : Fin (k' + 1) → Ω := Fin.cons (ι xRF) a'
      have hsucc : a ∘ Fin.succ = a' := by funext i; rfl
      have hsp_free : TowerGenSpec p ι₀ (TowerWF.free hB') a
          (ratFuncSpecSubring φ' (a 0)) (ratFuncSpecHom φ' (a 0)) :=
        TowerGenSpec.free (hsucc.symm ▸ hsp')
      refine ⟨ι₀, a, ratFuncSpecSubring φ' (a 0), ratFuncSpecHom φ' (a 0), ?_, hsp_free, ?_, ?_⟩
      · intro c hc
        rw [hι₀ c hc]
        change ι (algebraMap F' (RatFunc F') (M'.toF (B'.const K₀ c))) =
          ι ((ratFuncModel M').toF (rfC (B'.field K₀) (B'.const K₀ c)))
        rw [(rfC_spec M' (BaseTower.const_valid hB' c hc)).2]; rfl
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [a, Fin.cons_zero, Fin.val_zero, BaseTower.frobPows, List.getD_cons_zero,
            BaseTower.var]
          rw [frobPowK_zero_exp]
          change ι (polyToRF F' Polynomial.X) = ι ((ratFuncModel M').toF (rfX (B'.field K₀)))
          rw [(rfX_spec M').2]
        · intro j
          have hj := hvars' j
          change frobPowK p (B'.frobPows.getD j.val 0) (a' j) =
            ι ((ratFuncModel M').toF (rfC (B'.field K₀) (B'.var K₀ j.val)))
          rw [hj, (rfC_spec M' (BaseTower.var_valid hB' j.val)).2]
          rfl
      · intro x
        have heval_map : ∀ (q : Polynomial F'),
            (q.map ι').eval (ι xRF) = ι (polyToRF F' q) := by
          intro q
          induction q using Polynomial.induction_on' with
          | add p1 p2 ih1 ih2 =>
              rw [Polynomial.map_add, Polynomial.eval_add, ih1, ih2, ← map_add]
              congr 1; exact (map_add (algebraMap (Polynomial F') (RatFunc F')) p1 p2).symm
          | monomial n c =>
              rw [Polynomial.map_monomial, Polynomial.eval_monomial,
                ← Polynomial.C_mul_X_pow_eq_monomial]
              change ι' c * (ι (algebraMap (Polynomial F') (RatFunc F') Polynomial.X)) ^ n =
                ι (algebraMap (Polynomial F') (RatFunc F') (Polynomial.C c * Polynomial.X ^ n))
              rw [map_mul, map_pow, map_mul, map_pow]
              congr 1
        have hpoly_eq : ∀ (q : Polynomial F'),
            ∃ (hq_R : ∀ j, q.coeff j ∈ R'),
              (polyMapSubring φ' q hq_R).eval (a 0) = ι (polyToRF F' q) := by
          intro q
          have hq_R : ∀ j, q.coeff j ∈ R' := fun j => (hsurj' (q.coeff j)).1
          refine ⟨hq_R, ?_⟩
          have hmap : polyMapSubring φ' q hq_R = q.map ι' := by
            ext j; change (polyMapSubring φ' q hq_R).coeff j = (q.map ι').coeff j
            rw [polyMapSubring_coeff, Polynomial.coeff_map]
            exact (hsurj' (q.coeff j)).2
          rw [hmap]
          exact heval_map q
        obtain ⟨hq_R, hq_eq⟩ := hpoly_eq x.denom
        obtain ⟨hp_R, hp_eq⟩ := hpoly_eq x.num
        have hden_ne : (polyMapSubring φ' x.denom hq_R).eval (a 0) ≠ 0 := by
          rw [hq_eq]
          have hne_rf : polyToRF F' x.denom ≠ 0 := fun h0 =>
            x.denom_ne_zero (RatFunc.algebraMap_injective F' (by simpa [polyToRF] using h0))
          exact mt (fun h => ι.injective (h.trans (map_zero _).symm)) hne_rf
        have hx_eq : x = polyToRF F' x.num / polyToRF F' x.denom := (RatFunc.num_div_denom x).symm
        obtain ⟨hdiv_R, hdiv_eq⟩ := ratFuncSpecHom_div φ' (a 0) hp_R hq_R hden_ne
        refine ⟨hx_eq.symm ▸ hdiv_R, ?_⟩
        have hsub : (⟨x, hx_eq.symm ▸ hdiv_R⟩ : ratFuncSpecSubring φ' (a 0)) =
            ⟨polyToRF F' x.num / polyToRF F' x.denom, hdiv_R⟩ := Subtype.ext hx_eq
        rw [hsub, hdiv_eq, hp_eq, hq_eq, ← map_div₀, ← hx_eq]
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow ih =>
      intro Ω _ _ hchar ι
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      let ι' : F' →+* Ω := ι.comp (AdjoinRoot.of (M'.polyToF g))
      obtain ⟨ι₀, a', R', φ', hι₀, hsp', hvars', hsurj'⟩ := ih Ω hchar ι'
      obtain ⟨a0, ha0⟩ := exists_frobPowK_root hchar fpow (ι (AdjoinRoot.root (M'.polyToF g)))
      let a : Fin (k' + 1) → Ω := Fin.cons a0 a'
      have hsucc : a ∘ Fin.succ = a' := by funext i; rfl
      have hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R' := fun j => (hsurj' ((M'.polyToF g).coeff j)).1
      have hg_map : polyMapSubring φ' (M'.polyToF g) hg_R = (M'.polyToF g).map ι' := by
        ext j; change (polyMapSubring φ' _ hg_R).coeff j = ((M'.polyToF g).map ι').coeff j
        rw [polyMapSubring_coeff, Polynomial.coeff_map]; exact (hsurj' _).2
      have hroot : (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK p fpow (a 0)) = 0 := by
        rw [hg_map, show a 0 = a0 from rfl, ha0]
        change ((M'.polyToF g).map (ι.comp (AdjoinRoot.of (M'.polyToF g)))).eval (ι (AdjoinRoot.root (M'.polyToF g))) = 0
        rw [← Polynomial.map_map, Polynomial.eval_map_apply, Polynomial.eval_map,
          AdjoinRoot.eval₂_root, map_zero]
      have hsp_alg : TowerGenSpec p ι₀
          (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep fpow) a
          (specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot))
          (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R hroot)) :=
        TowerGenSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep)
          (hsucc.symm ▸ hsp') hg_R hroot
      refine ⟨ι₀, a, _, _, ?_, hsp_alg, ?_, ?_⟩
      · intro c hc
        rw [hι₀ c hc]
        change ι (AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.const K₀ c))) =
          ι (AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field K₀) (B'.const K₀ c))))
        rw [M'.polyToF_C (BaseTower.const_valid hB' c hc), AdjoinRoot.mk_C]
      · intro i
        refine Fin.cases ?_ ?_ i
        · change frobPowK p fpow a0 =
            ι (AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyMod (B'.field K₀) (polyX (B'.field K₀)) g)))
          rw [ha0]
          obtain ⟨q, hdiv⟩ := (M'.polyMod_spec M'.polyValid_X hg_v hg_mon.ne_zero).2.1
          have hmk : AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyMod (B'.field K₀) (polyX (B'.field K₀)) g)) =
              AdjoinRoot.root (M'.polyToF g) := by
            have h1 := congr_arg (AdjoinRoot.mk (M'.polyToF g)) hdiv
            rw [M'.polyToF_X, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add] at h1
            exact h1.symm
          rw [hmk]
        · intro j
          have hj := hvars' j
          change frobPowK p (B'.frobPows.getD j.val 0) (a' j) =
            ι (AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field K₀) (B'.var K₀ j.val))))
          rw [hj, M'.polyToF_C (BaseTower.var_valid hB' j.val), AdjoinRoot.mk_C]
          rfl
      · intro x
        let ψ := adjoinRootSpecHom φ' hg_mon hg_R hroot
        obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
        have hq_R : ∀ j, q.coeff j ∈ R' := fun j => (hsurj' (q.coeff j)).1
        obtain ⟨hmk_R, hmk_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot hq_R
        obtain ⟨hloc_R, hloc_eq⟩ := specLocHom_mem ψ hmk_R
        refine ⟨hloc_R, ?_⟩
        rw [hloc_eq, hmk_eq]
        have hq_map : polyMapSubring φ' q hq_R = q.map ι' := by
          ext j; change (polyMapSubring φ' q hq_R).coeff j = (q.map ι').coeff j
          rw [polyMapSubring_coeff, Polynomial.coeff_map]; exact (hsurj' _).2
        rw [hq_map, show a 0 = a0 from rfl, ha0]
        change (q.map (ι.comp (AdjoinRoot.of (M'.polyToF g)))).eval (ι (AdjoinRoot.root (M'.polyToF g))) =
          ι (AdjoinRoot.mk (M'.polyToF g) q)
        rw [← Polynomial.map_map, Polynomial.eval_map_apply]
        congr 1
        clear hq_R hmk_R hmk_eq hloc_R hloc_eq hq_map
        induction q using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => simp [Polynomial.map_add, Polynomial.eval_add, map_add, ih1, ih2]
        | monomial n c =>
            rw [Polynomial.map_monomial, Polynomial.eval_monomial,
              ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              AdjoinRoot.mk_C, AdjoinRoot.mk_X]

/-! ### Generic Specialization Helpers (`frobPowKHom`, `GenElemDefinedAt`, `evalInTower_genSound`) -/

/-- `frobPowK p e` as a ring endomorphism of `Ω` when `p = 0 ∨ (p.Prime ∧ CharP Ω p)`. -/
def frobPowKHom (Ω : Type*) [Field Ω] {p : ℕ}
    (hchar : p = 0 ∨ (p.Prime ∧ CharP Ω p)) (e : ℕ) : Ω →+* Ω where
  toFun := frobPowK p e
  map_one' := by simp [frobPowK]
  map_mul' x y := frobPowK_mul_ring p e x y
  map_zero' := by
    unfold frobPowK
    split_ifs with h
    · rfl
    · exact zero_pow (pow_ne_zero e h)
  map_add' x y := frobPowK_add_ring hchar e x y

lemma frobPowKHom_apply (Ω : Type*) [Field Ω] {p : ℕ}
    (hchar : p = 0 ∨ (p.Prime ∧ CharP Ω p)) (e : ℕ) (x : Ω) :
    frobPowKHom Ω hchar e x = frobPowK p e x := rfl

lemma frobPowK_base_fixed {F₀ Ω : Type*} [Field F₀] [Field Ω] {p : ℕ}
    (hF₀_frob : p ≠ 0 → ∀ x : F₀, x ^ p = x) (ι₀ : F₀ →+* Ω) (e : ℕ) (x : F₀) :
    frobPowK p e (ι₀ x) = ι₀ x := by
  by_cases hp : p = 0
  · simp [frobPowK, hp]
  · simp only [frobPowK, hp, ↓reduceIte]
    induction e with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_mul, ih, ← map_pow, hF₀_frob hp x]

lemma TowerGenSpec.comp_frobPowK {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω]
    (hchar : p = 0 ∨ (p.Prime ∧ CharP Ω p))
    (hF₀_frob : p ≠ 0 → ∀ x : F₀, x ^ p = x) {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω}
    (hsp : TowerGenSpec p ι₀ hB a R φ) (e : ℕ) :
    ∃ (R' : Subring F) (φ' : R' →+* Ω),
      TowerGenSpec p ι₀ hB (fun i => frobPowK p e (a i)) R' φ' ∧
      (∀ x : F, x ∈ R' ↔ x ∈ R) ∧
      ∀ {x : F} (hx : x ∈ R), ∃ hx' : x ∈ R', φ' ⟨x, hx'⟩ = frobPowK p e (φ ⟨x, hx⟩) := by
  let fH : Ω →+* Ω := frobPowKHom Ω hchar e
  have hfH_inj : Function.Injective fH := fH.injective
  induction hsp with
  | base a =>
      refine ⟨⊤, ι₀.comp (⊤ : Subring F₀).subtype, TowerGenSpec.base _, fun _ => Iff.rfl, ?_⟩
      intro x hx
      refine ⟨trivial, ?_⟩
      exact (frobPowK_base_fixed hF₀_frob ι₀ e x).symm
  | @free k' s' B' F' _ M' hB' a R' φ' hsp' ih =>
      obtain ⟨R1, φ1, hsp1, hiff1, hrel1⟩ := ih
      have hsucc : (fun i : Fin (k' + 1) => frobPowK p e (a i)) ∘ Fin.succ =
          fun i => frobPowK p e ((a ∘ Fin.succ) i) := rfl
      have hmap_eq : ∀ (r : Polynomial F') (hr : ∀ j, r.coeff j ∈ R') (hr1 : ∀ j, r.coeff j ∈ R1),
          (polyMapSubring φ1 r hr1).eval (frobPowK p e (a 0)) =
            frobPowK p e ((polyMapSubring φ' r hr).eval (a 0)) := by
        intro r hr hr1
        have hm : polyMapSubring φ1 r hr1 = (polyMapSubring φ' r hr).map fH := by
          ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
          exact (hrel1 (hr j)).2
        rw [hm, ← frobPowKHom_apply Ω hchar e, Polynomial.eval_map_apply]
        rfl
      refine ⟨ratFuncSpecSubring φ1 (frobPowK p e (a 0)),
        ratFuncSpecHom φ1 (frobPowK p e (a 0)),
        TowerGenSpec.free (hsucc.symm ▸ hsp1), ?_, ?_⟩
      · intro x; constructor
        · intro hx1
          obtain ⟨p1, q1, hp1_R1, hq1_R1, hq1_ne1, hxeq⟩ := hx1
          have hp1_R : ∀ j, p1.coeff j ∈ R' := fun j => (hiff1 _).mp (hp1_R1 j)
          have hq1_R : ∀ j, q1.coeff j ∈ R' := fun j => (hiff1 _).mp (hq1_R1 j)
          have hq1_ne : (polyMapSubring φ' q1 hq1_R).eval (a 0) ≠ 0 := by
            intro h0; apply hq1_ne1; rw [hmap_eq q1 hq1_R hq1_R1, h0]; exact map_zero fH
          exact ⟨p1, q1, hp1_R, hq1_R, hq1_ne, hxeq⟩
        · intro hx
          obtain ⟨p1, q1, hp1_R, hq1_R, hq1_ne, hxeq⟩ := hx
          have hp1_R1 : ∀ j, p1.coeff j ∈ R1 := fun j => (hiff1 _).mpr (hp1_R j)
          have hq1_R1 : ∀ j, q1.coeff j ∈ R1 := fun j => (hiff1 _).mpr (hq1_R j)
          have hq1_ne1 : (polyMapSubring φ1 q1 hq1_R1).eval (frobPowK p e (a 0)) ≠ 0 := by
            rw [hmap_eq q1 hq1_R hq1_R1]
            intro h0; exact hq1_ne (hfH_inj (h0.trans (map_zero fH).symm))
          exact ⟨p1, q1, hp1_R1, hq1_R1, hq1_ne1, hxeq⟩
      · intro x hx
        have hx0 := hx
        obtain ⟨p1, q1, hp1_R, hq1_R, hq1_ne, hxeq⟩ := hx0
        have hp1_R1 : ∀ j, p1.coeff j ∈ R1 := fun j => (hrel1 (hp1_R j)).1
        have hq1_R1 : ∀ j, q1.coeff j ∈ R1 := fun j => (hrel1 (hq1_R j)).1
        have hq1_ne1 : (polyMapSubring φ1 q1 hq1_R1).eval (frobPowK p e (a 0)) ≠ 0 := by
          rw [hmap_eq q1 hq1_R hq1_R1]
          intro h0
          exact hq1_ne (hfH_inj (h0.trans (map_zero fH).symm))
        obtain ⟨hdiv_R1, hdiv_eq1⟩ := ratFuncSpecHom_div φ1 (frobPowK p e (a 0)) hp1_R1 hq1_R1 hq1_ne1
        obtain ⟨hdiv_R', hdiv_eq'⟩ := ratFuncSpecHom_div φ' (a 0) hp1_R hq1_R hq1_ne
        refine ⟨hxeq.symm ▸ hdiv_R1, ?_⟩
        have hs1 : (⟨x, hxeq.symm ▸ hdiv_R1⟩ : ratFuncSpecSubring φ1 (frobPowK p e (a 0))) =
            ⟨polyToRF F' p1 / polyToRF F' q1, hdiv_R1⟩ := Subtype.ext hxeq
        have hs' : (⟨x, hx⟩ : ratFuncSpecSubring φ' (a 0)) =
            ⟨polyToRF F' p1 / polyToRF F' q1, hdiv_R'⟩ := Subtype.ext hxeq
        rw [hs1, hs', hdiv_eq1, hdiv_eq', hmap_eq p1 hp1_R hp1_R1, hmap_eq q1 hq1_R hq1_R1]
        exact (map_div₀ fH _ _).symm
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      obtain ⟨R1, φ1, hsp1, hiff1, hrel1⟩ := ih
      have hsucc : (fun i : Fin (k' + 1) => frobPowK p e (a i)) ∘ Fin.succ =
          fun i => frobPowK p e ((a ∘ Fin.succ) i) := rfl
      have hg_R1 : ∀ j, (M'.polyToF g).coeff j ∈ R1 := fun j => (hrel1 (hg_R j)).1
      have hmap_eq : ∀ (r : Polynomial F') (hr : ∀ j, r.coeff j ∈ R') (hr1 : ∀ j, r.coeff j ∈ R1),
          (polyMapSubring φ1 r hr1).eval (frobPowK p fpow (frobPowK p e (a 0))) =
            frobPowK p e ((polyMapSubring φ' r hr).eval (frobPowK p fpow (a 0))) := by
        intro r hr hr1
        have hm : polyMapSubring φ1 r hr1 = (polyMapSubring φ' r hr).map fH := by
          ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
          exact (hrel1 (hr j)).2
        have hfpow_comm : frobPowK p fpow (frobPowK p e (a 0)) =
            fH (frobPowK p fpow (a 0)) := by
          rw [frobPowKHom_apply, frobPowK_add, frobPowK_add, Nat.add_comm]
        rw [hm, hfpow_comm, Polynomial.eval_map_apply]
        rfl
      have hroot1 : (polyMapSubring φ1 (M'.polyToF g) hg_R1).eval
          (frobPowK p fpow (frobPowK p e (a 0))) = 0 := by
        rw [hmap_eq _ hg_R hg_R1, hroot]
        exact map_zero fH
      let ψ := adjoinRootSpecHom φ' hg_mon hg_R hroot
      let ψ1 := adjoinRootSpecHom φ1 hg_mon hg_R1 hroot1
      have hψ_iff : ∀ y : AdjoinRoot (M'.polyToF g),
          y ∈ adjoinRootSpecSubring R1 (M'.polyToF g) ↔ y ∈ adjoinRootSpecSubring R' (M'.polyToF g) := by
        intro y; constructor
        · rintro ⟨q, hq1, rfl⟩; exact ⟨q, fun j => (hiff1 _).mp (hq1 j), rfl⟩
        · rintro ⟨q, hq', rfl⟩; exact ⟨q, fun j => (hiff1 _).mpr (hq' j), rfl⟩
      have hψ_rel : ∀ {y : AdjoinRoot (M'.polyToF g)} (hy : y ∈ adjoinRootSpecSubring R' (M'.polyToF g)),
          ∃ hy1 : y ∈ adjoinRootSpecSubring R1 (M'.polyToF g),
            ψ1 ⟨y, hy1⟩ = fH (ψ ⟨y, hy⟩) := by
        intro y hy
        have hy0 := hy
        obtain ⟨q, hq_R, hyq⟩ := hy0
        have hq_R1 : ∀ j, q.coeff j ∈ R1 := fun j => (hrel1 (hq_R j)).1
        obtain ⟨hmk1, hmk1_eq⟩ := adjoinRootSpecHom_mk φ1 hg_mon hg_R1 hroot1 hq_R1
        obtain ⟨hmk', hmk'_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot hq_R
        refine ⟨hyq.symm ▸ hmk1, ?_⟩
        have hs1 : (⟨y, hyq.symm ▸ hmk1⟩ : adjoinRootSpecSubring R1 (M'.polyToF g)) =
            ⟨AdjoinRoot.mk (M'.polyToF g) q, hmk1⟩ := Subtype.ext hyq
        have hs' : (⟨y, hy⟩ : adjoinRootSpecSubring R' (M'.polyToF g)) =
            ⟨AdjoinRoot.mk (M'.polyToF g) q, hmk'⟩ := Subtype.ext hyq
        rw [hs1, hs']
        change (adjoinRootSpecHom φ1 hg_mon hg_R1 hroot1) ⟨AdjoinRoot.mk (M'.polyToF g) q, hmk1⟩ =
          fH ((adjoinRootSpecHom φ' hg_mon hg_R hroot) ⟨AdjoinRoot.mk (M'.polyToF g) q, hmk'⟩)
        rw [hmk1_eq, hmk'_eq]
        exact hmap_eq q hq_R hq_R1
      refine ⟨specLocSubring ψ1, specLocHom ψ1,
        TowerGenSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep)
          (hsucc.symm ▸ hsp1) hg_R1 hroot1, ?_, ?_⟩
      · intro x; constructor
        · intro hx1
          obtain ⟨a1, b1, ha1', hb1', hb1'_ne, hxeq⟩ := hx1
          have ha1 := (hψ_iff a1).mp ha1'
          have hb1 := (hψ_iff b1).mp hb1'
          obtain ⟨_, hb1_eq⟩ := hψ_rel hb1
          have hb1_ne : ψ ⟨b1, hb1⟩ ≠ 0 := by
            intro h0; apply hb1'_ne; rw [hb1_eq, h0]; exact map_zero fH
          exact ⟨a1, b1, ha1, hb1, hb1_ne, hxeq⟩
        · intro hx
          obtain ⟨a1, b1, ha1, hb1, hb1_ne, hxeq⟩ := hx
          obtain ⟨ha1', _⟩ := hψ_rel ha1
          obtain ⟨hb1', hb1_eq⟩ := hψ_rel hb1
          have hb1'_ne : ψ1 ⟨b1, hb1'⟩ ≠ 0 := by
            rw [hb1_eq]; intro h0; exact hb1_ne (hfH_inj (h0.trans (map_zero fH).symm))
          exact ⟨a1, b1, ha1', hb1', hb1'_ne, hxeq⟩
      · intro x hx
        have hx0 := hx
        obtain ⟨a1, b1, ha1, hb1, hb1_ne, hxeq⟩ := hx0
        obtain ⟨ha1', ha1_eq⟩ := hψ_rel ha1
        obtain ⟨hb1', hb1_eq⟩ := hψ_rel hb1
        have hb1'_ne : ψ1 ⟨b1, hb1'⟩ ≠ 0 := by
          rw [hb1_eq]; intro h0; exact hb1_ne (hfH_inj (h0.trans (map_zero fH).symm))
        obtain ⟨hdiv1, hdiv1_eq⟩ := specLocHom_div ψ1 ha1' hb1' hb1'_ne
        obtain ⟨hdiv', hdiv'_eq⟩ := specLocHom_div ψ ha1 hb1 hb1_ne
        refine ⟨hxeq.symm ▸ hdiv1, ?_⟩
        have hs1 : (⟨x, hxeq.symm ▸ hdiv1⟩ : specLocSubring ψ1) = ⟨a1 / b1, hdiv1⟩ := Subtype.ext hxeq
        have hs' : (⟨x, hx⟩ : specLocSubring ψ) = ⟨a1 / b1, hdiv'⟩ := Subtype.ext hxeq
        rw [hs1, hs', hdiv1_eq, hdiv'_eq, ha1_eq, hb1_eq]
        exact (map_div₀ fH _ _).symm

lemma TowerGenSpec.const_mem {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω}
    (hsp : TowerGenSpec p ι₀ hB a R φ) (c : α₀) (hc : M₀.valid c) :
    ∃ hc_R : M.toF (B.const K₀ c) ∈ R, φ ⟨M.toF (B.const K₀ c), hc_R⟩ = ι₀ (M₀.toF c) := by
  induction hsp with
  | base _ => exact ⟨trivial, rfl⟩
  | @free k' s' B' F' _ M' hB' a R' φ' hsp' ih =>
      obtain ⟨hc_R', hc_eq'⟩ := ih
      have hc_v' := BaseTower.const_valid hB' c hc
      have hrf := (rfC_spec M' hc_v').2
      have hp_R : ∀ j, (Polynomial.C (M'.toF (B'.const K₀ c))).coeff j ∈ R' := by
        intro j; rw [Polynomial.coeff_C]; split_ifs; exact hc_R'; exact R'.zero_mem
      have hq_R : ∀ j, (1 : Polynomial F').coeff j ∈ R' := by
        intro j; rw [Polynomial.coeff_one]; split_ifs; exact R'.one_mem; exact R'.zero_mem
      have hq_eq : polyMapSubring φ' 1 hq_R = 1 :=
        (polyMapSubring_proof_irrel φ' 1 hq_R _).trans (polyMapSubring_one φ')
      have hp_eq : polyMapSubring φ' (Polynomial.C (M'.toF (B'.const K₀ c))) hp_R =
          Polynomial.C (φ' ⟨M'.toF (B'.const K₀ c), hc_R'⟩) :=
        (polyMapSubring_proof_irrel φ' (Polynomial.C _) hp_R _).trans (polyMapSubring_C φ' _ hc_R')
      have hq_ne : (polyMapSubring φ' 1 hq_R).eval (a 0) ≠ 0 := by
        rw [hq_eq, Polynomial.eval_one]; exact one_ne_zero
      obtain ⟨hdiv_R, hdiv_eq⟩ := ratFuncSpecHom_div φ' (a 0) hp_R hq_R hq_ne
      have hxeq : (ratFuncModel M').toF (BaseTower.const K₀ (.free B') c) =
          polyToRF F' (Polynomial.C (M'.toF (B'.const K₀ c))) / polyToRF F' 1 := by
        change (ratFuncModel M').toF (rfC (B'.field K₀) (B'.const K₀ c)) = _
        rw [hrf, show polyToRF F' 1 = 1 from map_one (algebraMap (Polynomial F') (RatFunc F')), div_one]
      refine ⟨hxeq.symm ▸ hdiv_R, ?_⟩
      have hsub : (⟨(ratFuncModel M').toF (BaseTower.const K₀ (.free B') c), hxeq.symm ▸ hdiv_R⟩ :
          ratFuncSpecSubring φ' (a 0)) =
          ⟨polyToRF F' (Polynomial.C (M'.toF (B'.const K₀ c))) / polyToRF F' 1, hdiv_R⟩ :=
        Subtype.ext hxeq
      rw [hsub, hdiv_eq, hp_eq, Polynomial.eval_C, hq_eq, Polynomial.eval_one, div_one, hc_eq']
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      obtain ⟨hc_R', hc_eq'⟩ := ih
      have hc_v' := BaseTower.const_valid hB' c hc
      have hxeq : (M'.extFieldModel g hg_v).toF (BaseTower.const K₀ (.alg B' g fpow) c) =
          AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.const K₀ c)) := by
        change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field K₀) (B'.const K₀ c))) = _
        rw [M'.polyToF_C hc_v', AdjoinRoot.mk_C]
      obtain ⟨hof_R, hof_eq⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R hroot hc_R'
      obtain ⟨hloc_R, hloc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) hof_R
      refine ⟨hxeq.symm ▸ hloc_R, ?_⟩
      have hsub : (⟨(M'.extFieldModel g hg_v).toF (BaseTower.const K₀ (.alg B' g fpow) c),
          hxeq.symm ▸ hloc_R⟩ : specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
          ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.const K₀ c)), hloc_R⟩ := Subtype.ext hxeq
      rw [hsub, hloc_eq, hof_eq, hc_eq']

private lemma mapOptWithDens_genSound {α β F_src F_dst : Type} {Ω : Type*}
    [Field F_src] [Field F_dst] [Field Ω]
    {K_src : CompField α} {K_dst : CompField β}
    {M_src : CompFieldModel K_src F_src} {M_dst : CompFieldModel K_dst F_dst}
    {R_src : Subring F_src} {φ_src : R_src →+* Ω}
    {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω}
    {f : α → Option (β × List β)}
    (hf : ∀ c cD dc, M_src.valid c → f c = some (cD, dc) →
      (∀ d ∈ dc, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      M_dst.valid cD ∧
      ∃ (hc_R : M_src.toF c ∈ R_src) (hcD_R : M_dst.toF cD ∈ R_dst),
        φ_src ⟨M_src.toF c, hc_R⟩ = φ_dst ⟨M_dst.toF cD, hcD_R⟩) :
    ∀ (q : Poly α) (qD : Poly β) (dQ : List β),
      M_src.PolyValid q →
      mapOptWithDens f q = some (qD, dQ) →
      (∀ d ∈ dQ, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      M_dst.PolyValid qD ∧
      ∃ (hq_R : ∀ j, (M_src.polyToF q).coeff j ∈ R_src)
        (hqD_R : ∀ j, (M_dst.polyToF qD).coeff j ∈ R_dst),
        polyMapSubring φ_src (M_src.polyToF q) hq_R = polyMapSubring φ_dst (M_dst.polyToF qD) hqD_R := by
  intro q
  induction q with
  | nil =>
      intro qD dQ _ hq _
      simp only [mapOptWithDens, Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have hq_R : ∀ j, (M_src.polyToF []).coeff j ∈ R_src := fun j => by
        rw [M_src.polyToF_nil, Polynomial.coeff_zero]; exact R_src.zero_mem
      have hqD_R : ∀ j, (M_dst.polyToF []).coeff j ∈ R_dst := fun j => by
        rw [M_dst.polyToF_nil, Polynomial.coeff_zero]; exact R_dst.zero_mem
      refine ⟨(fun _ hc => nomatch hc), hq_R, hqD_R, ?_⟩
      ext j
      rw [polyMapSubring_coeff, polyMapSubring_coeff,
        show (⟨(M_src.polyToF []).coeff j, hq_R j⟩ : R_src) = 0 from Subtype.ext (by simp [M_src.polyToF_nil]),
        show (⟨(M_dst.polyToF []).coeff j, hqD_R j⟩ : R_dst) = 0 from Subtype.ext (by simp [M_dst.polyToF_nil]),
        map_zero, map_zero]
  | cons c cs ihq =>
      intro qD dQ hq_v hq hdQ
      simp only [mapOptWithDens] at hq
      cases hc_ev : f c with
      | none => rw [hc_ev] at hq; simp at hq
      | some p1 =>
          rcases p1 with ⟨cD, dc⟩
          rw [hc_ev] at hq
          cases hcs_ev : mapOptWithDens f cs with
          | none => rw [hcs_ev] at hq; simp at hq
          | some p2 =>
              rcases p2 with ⟨csD, dcs⟩
              rw [hcs_ev] at hq
              simp only [Option.some.injEq, Prod.mk.injEq] at hq
              obtain ⟨rfl, rfl⟩ := hq
              obtain ⟨hcD_v, hc_R, hcD_R, hc_eq⟩ := hf c cD dc (hq_v c (List.mem_cons_self ..)) hc_ev
                (fun d hd => hdQ d (List.mem_append_left _ hd))
              obtain ⟨hcsD_v, hcs_R, hcsD_R, hcs_eq⟩ := ihq csD dcs
                (fun x hx => hq_v x (List.mem_cons_of_mem _ hx)) hcs_ev
                (fun d hd => hdQ d (List.mem_append_right _ hd))
              have hq_R : ∀ j, (M_src.polyToF (c :: cs)).coeff j ∈ R_src := by
                intro j; rw [M_src.polyToF_coeff]
                cases j with
                | zero => exact hc_R
                | succ j' => simp only [List.getElem?_cons_succ]; rw [← M_src.polyToF_coeff]; exact hcs_R j'
              have hqD_R : ∀ j, (M_dst.polyToF (cD :: csD)).coeff j ∈ R_dst := by
                intro j; rw [M_dst.polyToF_coeff]
                cases j with
                | zero => exact hcD_R
                | succ j' => simp only [List.getElem?_cons_succ]; rw [← M_dst.polyToF_coeff]; exact hcsD_R j'
              refine ⟨fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hcD_v
                · exact hcsD_v x hx', hq_R, hqD_R, ?_⟩
              ext j
              rw [polyMapSubring_coeff, polyMapSubring_coeff]
              cases j with
              | zero =>
                  have hs1 : (⟨(M_src.polyToF (c :: cs)).coeff 0, hq_R 0⟩ : R_src) = ⟨M_src.toF c, hc_R⟩ :=
                    Subtype.ext (by dsimp only; rw [M_src.polyToF_coeff]; rfl)
                  have hs2 : (⟨(M_dst.polyToF (cD :: csD)).coeff 0, hqD_R 0⟩ : R_dst) = ⟨M_dst.toF cD, hcD_R⟩ :=
                    Subtype.ext (by dsimp only; rw [M_dst.polyToF_coeff]; rfl)
                  rw [hs1, hs2, hc_eq]
              | succ j' =>
                  have hs1 : (⟨(M_src.polyToF (c :: cs)).coeff (j' + 1), hq_R (j' + 1)⟩ : R_src) =
                      ⟨(M_src.polyToF cs).coeff j', hcs_R j'⟩ :=
                    Subtype.ext (by dsimp only; rw [M_src.polyToF_coeff, M_src.polyToF_coeff]; rfl)
                  have hs2 : (⟨(M_dst.polyToF (cD :: csD)).coeff (j' + 1), hqD_R (j' + 1)⟩ : R_dst) =
                      ⟨(M_dst.polyToF csD).coeff j', hcsD_R j'⟩ :=
                    Subtype.ext (by dsimp only; rw [M_dst.polyToF_coeff, M_dst.polyToF_coeff]; rfl)
                  rw [hs1, hs2]
                  have hcj := congr_arg (fun P => P.coeff j') hcs_eq
                  simpa [polyMapSubring_coeff] using hcj

/-- Generic soundness of `evalInTower`: if `B_src` and `B_dst` have `TowerGenSpec` at compatible
points `a_src` and `a_dst` (with `vars` in `R_dst` mapping to `frobPowK p e_src (a_src i)`), and
`evalInTower K₀ B_dst vars e = some (res, dens)` with `dens` in `R_dst` and nonzero under `φ_dst`,
then `e ∈ R_src`, `res ∈ R_dst`, and `φ_src(e) = φ_dst(res)`. -/
lemma evalInTower_genSound {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n_dst : ℕ} {s_dst : TowerShape n_dst} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin n_dst → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω}
    (hsp_dst : TowerGenSpec p ι₀ hB_dst a_dst R_dst φ_dst) :
    ∀ {n_src : ℕ} {s_src : TowerShape n_src} {B_src : BaseTower α₀ s_src}
      {F_src : Type} [Field F_src] {M_src : CompFieldModel (B_src.field K₀) F_src}
      {hB_src : TowerWF M₀ B_src F_src M_src}
      {a_src : Fin n_src → Ω} {R_src : Subring F_src} {φ_src : R_src →+* Ω},
      TowerGenSpec p ι₀ hB_src a_src R_src φ_src →
      ∀ (vars : List (s_dst.Elem α₀)) (hlen : vars.length = n_src),
        (∀ v ∈ vars, M_dst.valid v) →
        (∀ i : Fin n_src, ∃ hv : M_dst.toF (vars[i.val]'(by omega)) ∈ R_dst,
          φ_dst ⟨M_dst.toF (vars[i.val]'(by omega)), hv⟩ =
            frobPowK p (B_src.frobPows.getD i.val 0) (a_src i)) →
        ∀ (e : s_src.Elem α₀) (res : s_dst.Elem α₀) (dens : List (s_dst.Elem α₀)),
          M_src.valid e →
          evalInTower K₀ B_dst vars e = some (res, dens) →
          (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
          ∃ (he_R : M_src.toF e ∈ R_src) (hres_R : M_dst.toF res ∈ R_dst),
            φ_src ⟨M_src.toF e, he_R⟩ = φ_dst ⟨M_dst.toF res, hres_R⟩ := by
  intro n_src s_src B_src F_src _ M_src hB_src a_src R_src φ_src hsp_src
  induction hsp_src with
  | base a_src =>
      intro vars _ _ _ e res dens he_v hev _
      simp only [evalInTower, Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      obtain ⟨hc_R, hc_eq⟩ := hsp_dst.const_mem e he_v
      exact ⟨trivial, hc_R, hc_eq.symm⟩
  | @free k' s' B' F' _ M' hB' a_src R' φ' hsp' ih =>
      intro vars hlen hvars_v hvars_eq e res dens he_v hev hdens
      cases vars with
      | nil => simp at hlen
      | cons v0 rest =>
          have hlen' : rest.length = k' := by simpa using hlen
          have hrest_v : ∀ v ∈ rest, M_dst.valid v := fun v hv => hvars_v v (List.mem_cons_of_mem _ hv)
          have hrest_eq : ∀ i : Fin k', ∃ hv : M_dst.toF (rest[i.val]'(by omega)) ∈ R_dst,
              φ_dst ⟨M_dst.toF (rest[i.val]'(by omega)), hv⟩ =
                frobPowK p (B'.frobPows.getD i.val 0) ((a_src ∘ Fin.succ) i) := fun i =>
            hvars_eq i.succ
          have hv0_v : M_dst.valid v0 := hvars_v v0 (List.mem_cons_self ..)
          obtain ⟨hv0_R, hv0_eq⟩ := hvars_eq 0
          simp only [List.getElem_cons_zero, Fin.val_zero, BaseTower.frobPows,
            List.getD_cons_zero, frobPowK_zero_exp] at hv0_eq
          have hf_step : ∀ c cD dc, M'.valid c → evalInTower K₀ B_dst rest c = some (cD, dc) →
              (∀ d ∈ dc, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
              M_dst.valid cD ∧
              ∃ (hc_R : M'.toF c ∈ R') (hcD_R : M_dst.toF cD ∈ R_dst),
                φ' ⟨M'.toF c, hc_R⟩ = φ_dst ⟨M_dst.toF cD, hcD_R⟩ := fun c cD dc hc_v hc_ev hdc =>
            ⟨(evalInTower_valid_wf hB_dst hB' rest hrest_v c hc_v cD dc hc_ev).1,
              ih rest hlen' hrest_v hrest_eq c cD dc hc_v hc_ev hdc⟩
          simp only [evalInTower] at hev
          cases hnum_ev : mapOptWithDens (evalInTower K₀ B_dst rest) e.num with
          | none => rw [hnum_ev] at hev; simp at hev
          | some p1 =>
              rcases p1 with ⟨numD, d1⟩
              rw [hnum_ev] at hev
              cases hden_ev : mapOptWithDens (evalInTower K₀ B_dst rest) e.den with
              | none => rw [hden_ev] at hev; simp at hev
              | some p2 =>
                  rcases p2 with ⟨denD, d2⟩
                  rw [hden_ev] at hev
                  dsimp only at hev
                  by_cases hdz : (B_dst.field K₀).isZero (polyEval (B_dst.field K₀) denD v0) = true
                  · simp [hdz] at hev
                  · simp only [hdz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                    obtain ⟨rfl, rfl⟩ := hev
                    let numVal := polyEval (B_dst.field K₀) numD v0
                    let denVal := polyEval (B_dst.field K₀) denD v0
                    obtain ⟨hnumD_v, hnum_R, hnumD_R, hnum_map⟩ :=
                      mapOptWithDens_genSound (M_src := M') (M_dst := M_dst) hf_step e.num numD d1
                        he_v.1 hnum_ev (fun d hd => hdens d (List.mem_cons_of_mem _ (List.mem_append_left _ hd)))
                    obtain ⟨hdenD_v, hden_R, hdenD_R, hden_map⟩ :=
                      mapOptWithDens_genSound (M_src := M') (M_dst := M_dst) hf_step e.den denD d2
                        he_v.2.1 hden_ev (fun d hd => hdens d (List.mem_cons_of_mem _ (List.mem_append_right _ hd)))
                    obtain ⟨hnumVal_v, hnumVal_R, hnumVal_eq⟩ := polyEval_spec_subring φ_dst hnumD_v hnumD_R hv0_v hv0_R
                    obtain ⟨hdenVal_v, hdenVal_R, hdenVal_eq⟩ := polyEval_spec_subring φ_dst hdenD_v hdenD_R hv0_v hv0_R
                    obtain ⟨_, hdenVal_ne⟩ := hdens denVal (List.mem_cons_self ..)
                    have hdenVal_ne' : φ_dst ⟨M_dst.toF denVal, hdenVal_R⟩ ≠ 0 := hdenVal_ne
                    have hden_eval_ne : (polyMapSubring φ' (M'.polyToF e.den) hden_R).eval (a_src 0) ≠ 0 := by
                      rw [hden_map, ← hv0_eq, ← hdenVal_eq]; exact hdenVal_ne'
                    obtain ⟨hdiv_src_R, hdiv_src_eq⟩ := ratFuncSpecHom_div φ' (a_src 0) hnum_R hden_R hden_eval_ne
                    obtain ⟨hinv_dst_R, hinv_dst_eq⟩ := hsp_dst.inv_mem hdenVal_R hdenVal_ne'
                    have hdenVal_ne0 : M_dst.toF denVal ≠ 0 := by
                      intro h0; exact hdenVal_ne' (by
                        rw [show (⟨M_dst.toF denVal, hdenVal_R⟩ : R_dst) = 0 from Subtype.ext h0, map_zero])
                    have hinv_v := M_dst.valid_inv hdenVal_v
                    have hinv_toF := M_dst.toF_inv hdenVal_v
                    have hmul_toF := M_dst.toF_mul hnumVal_v hinv_v
                    have hres_R : M_dst.toF ((B_dst.field K₀).mul numVal ((B_dst.field K₀).inv denVal)) ∈ R_dst := by
                      rw [hmul_toF, hinv_toF]; exact R_dst.mul_mem hnumVal_R hinv_dst_R
                    refine ⟨hdiv_src_R, hres_R, ?_⟩
                    have hsub_dst : (⟨M_dst.toF ((B_dst.field K₀).mul numVal ((B_dst.field K₀).inv denVal)),
                        hres_R⟩ : R_dst) =
                        ⟨M_dst.toF numVal, hnumVal_R⟩ * ⟨(M_dst.toF denVal)⁻¹, hinv_dst_R⟩ :=
                      Subtype.ext (by dsimp only; rw [hmul_toF, hinv_toF]; rfl)
                    change ratFuncSpecHom φ' (a_src 0)
                        ⟨polyToRF F' (M'.polyToF e.num) / polyToRF F' (M'.polyToF e.den), hdiv_src_R⟩ = _
                    rw [hsub_dst, map_mul, hinv_dst_eq, ← div_eq_mul_inv, hdiv_src_eq,
                      hnumVal_eq, hdenVal_eq, hnum_map, hden_map, hv0_eq]
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a_src R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro vars hlen hvars_v hvars_eq e res dens he_v hev hdens
      cases vars with
      | nil => simp at hlen
      | cons v0 rest =>
          have hlen' : rest.length = k' := by simpa using hlen
          have hrest_v : ∀ v ∈ rest, M_dst.valid v := fun v hv => hvars_v v (List.mem_cons_of_mem _ hv)
          have hrest_eq : ∀ i : Fin k', ∃ hv : M_dst.toF (rest[i.val]'(by omega)) ∈ R_dst,
              φ_dst ⟨M_dst.toF (rest[i.val]'(by omega)), hv⟩ =
                frobPowK p (B'.frobPows.getD i.val 0) ((a_src ∘ Fin.succ) i) := fun i =>
            hvars_eq i.succ
          have hv0_v : M_dst.valid v0 := hvars_v v0 (List.mem_cons_self ..)
          obtain ⟨hv0_R, hv0_eq⟩ := hvars_eq 0
          simp only [List.getElem_cons_zero, Fin.val_zero, BaseTower.frobPows,
            List.getD_cons_zero] at hv0_eq
          let eL : Poly (s'.Elem α₀) := e
          have hf_step : ∀ c cD dc, M'.valid c → evalInTower K₀ B_dst rest c = some (cD, dc) →
              (∀ d ∈ dc, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
              M_dst.valid cD ∧
              ∃ (hc_R : M'.toF c ∈ R') (hcD_R : M_dst.toF cD ∈ R_dst),
                φ' ⟨M'.toF c, hc_R⟩ = φ_dst ⟨M_dst.toF cD, hcD_R⟩ := fun c cD dc hc_v hc_ev hdc =>
            ⟨(evalInTower_valid_wf hB_dst hB' rest hrest_v c hc_v cD dc hc_ev).1,
              ih rest hlen' hrest_v hrest_eq c cD dc hc_v hc_ev hdc⟩
          simp only [evalInTower] at hev
          cases he_ev : mapOptWithDens (evalInTower K₀ B_dst rest) eL with
          | none => rw [he_ev] at hev; simp at hev
          | some p1 =>
              rcases p1 with ⟨eD, d1⟩
              rw [he_ev] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              obtain ⟨heD_v, he_R, heD_R, he_map⟩ :=
                mapOptWithDens_genSound (M_src := M') (M_dst := M_dst) hf_step eL eD d1 he_v.1 he_ev hdens
              obtain ⟨_, hres_R, hres_eq⟩ := polyEval_spec_subring φ_dst heD_v heD_R hv0_v hv0_R
              obtain ⟨hmk_R, hmk_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot he_R
              let ψ := adjoinRootSpecHom φ' hg_mon hg_R hroot
              obtain ⟨hloc_R, hloc_eq⟩ := specLocHom_mem ψ hmk_R
              refine ⟨hloc_R, hres_R, ?_⟩
              change specLocHom ψ ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF eL), hloc_R⟩ = _
              rw [hloc_eq]
              change (adjoinRootSpecHom φ' hg_mon hg_R hroot) ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF eL), hmk_R⟩ = _
              rw [hmk_eq, hres_eq, he_map, hv0_eq]

lemma evalPolyInTower_genSound {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n_dst : ℕ} {s_dst : TowerShape n_dst} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin n_dst → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω}
    (hsp_dst : TowerGenSpec p ι₀ hB_dst a_dst R_dst φ_dst)
    {n_src : ℕ} {s_src : TowerShape n_src} {B_src : BaseTower α₀ s_src}
    {F_src : Type} [Field F_src] {M_src : CompFieldModel (B_src.field K₀) F_src}
    {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin n_src → Ω} {R_src : Subring F_src} {φ_src : R_src →+* Ω}
    (hsp_src : TowerGenSpec p ι₀ hB_src a_src R_src φ_src)
    (vars : List (s_dst.Elem α₀)) (hlen : vars.length = n_src)
    (hvars_v : ∀ v ∈ vars, M_dst.valid v)
    (hvars_eq : ∀ i : Fin n_src, ∃ hv : M_dst.toF (vars[i.val]'(by omega)) ∈ R_dst,
      φ_dst ⟨M_dst.toF (vars[i.val]'(by omega)), hv⟩ =
        frobPowK p (B_src.frobPows.getD i.val 0) (a_src i)) :
    ∀ (q : Poly (s_src.Elem α₀)) (qD : Poly (s_dst.Elem α₀)) (dens : List (s_dst.Elem α₀)),
      M_src.PolyValid q →
      evalPolyInTower K₀ B_dst vars q = some (qD, dens) →
      (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      ∃ (hq_R : ∀ j, (M_src.polyToF q).coeff j ∈ R_src)
        (hqD_R : ∀ j, (M_dst.polyToF qD).coeff j ∈ R_dst),
        polyMapSubring φ_src (M_src.polyToF q) hq_R = polyMapSubring φ_dst (M_dst.polyToF qD) hqD_R := by
  intro q
  induction q with
  | nil =>
      intro qD dens _ hq _
      simp only [evalPolyInTower, Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have hq_R : ∀ j, (M_src.polyToF []).coeff j ∈ R_src := fun j => by
        rw [M_src.polyToF_nil, Polynomial.coeff_zero]; exact R_src.zero_mem
      have hqD_R : ∀ j, (M_dst.polyToF []).coeff j ∈ R_dst := fun j => by
        rw [M_dst.polyToF_nil, Polynomial.coeff_zero]; exact R_dst.zero_mem
      refine ⟨hq_R, hqD_R, ?_⟩
      ext j
      rw [polyMapSubring_coeff, polyMapSubring_coeff,
        show (⟨(M_src.polyToF []).coeff j, hq_R j⟩ : R_src) = 0 from Subtype.ext (by simp [M_src.polyToF_nil]),
        show (⟨(M_dst.polyToF []).coeff j, hqD_R j⟩ : R_dst) = 0 from Subtype.ext (by simp [M_dst.polyToF_nil]),
        map_zero, map_zero]
  | cons c cs ih =>
      intro qD dens hq_v hq hdens
      simp only [evalPolyInTower] at hq
      cases hc_ev : evalInTower K₀ B_dst vars c with
      | none => rw [hc_ev] at hq; simp at hq
      | some p1 =>
          rcases p1 with ⟨cD, dc⟩
          rw [hc_ev] at hq
          cases hcs_ev : evalPolyInTower K₀ B_dst vars cs with
          | none => rw [hcs_ev] at hq; simp at hq
          | some p2 =>
              rcases p2 with ⟨csD, dcs⟩
              rw [hcs_ev] at hq
              simp only [Option.some.injEq, Prod.mk.injEq] at hq
              obtain ⟨rfl, rfl⟩ := hq
              obtain ⟨hc_R, hcD_R, hc_eq⟩ := evalInTower_genSound hsp_dst hsp_src vars hlen hvars_v
                hvars_eq c cD dc (hq_v c (List.mem_cons_self ..)) hc_ev
                (fun d hd => hdens d (List.mem_append_left _ hd))
              obtain ⟨hcs_R, hcsD_R, hcs_eq⟩ := ih csD dcs
                (fun x hx => hq_v x (List.mem_cons_of_mem _ hx)) hcs_ev
                (fun d hd => hdens d (List.mem_append_right _ hd))
              have hq_R : ∀ j, (M_src.polyToF (c :: cs)).coeff j ∈ R_src := by
                intro j; rw [M_src.polyToF_coeff]
                cases j with
                | zero => exact hc_R
                | succ j' => simp only [List.getElem?_cons_succ]; rw [← M_src.polyToF_coeff]; exact hcs_R j'
              have hqD_R : ∀ j, (M_dst.polyToF (cD :: csD)).coeff j ∈ R_dst := by
                intro j; rw [M_dst.polyToF_coeff]
                cases j with
                | zero => exact hcD_R
                | succ j' => simp only [List.getElem?_cons_succ]; rw [← M_dst.polyToF_coeff]; exact hcsD_R j'
              refine ⟨hq_R, hqD_R, ?_⟩
              ext j
              rw [polyMapSubring_coeff, polyMapSubring_coeff]
              cases j with
              | zero =>
                  have hs1 : (⟨(M_src.polyToF (c :: cs)).coeff 0, hq_R 0⟩ : R_src) = ⟨M_src.toF c, hc_R⟩ :=
                    Subtype.ext (by dsimp only; rw [M_src.polyToF_coeff]; rfl)
                  have hs2 : (⟨(M_dst.polyToF (cD :: csD)).coeff 0, hqD_R 0⟩ : R_dst) = ⟨M_dst.toF cD, hcD_R⟩ :=
                    Subtype.ext (by dsimp only; rw [M_dst.polyToF_coeff]; rfl)
                  rw [hs1, hs2, hc_eq]
              | succ j' =>
                  have hs1 : (⟨(M_src.polyToF (c :: cs)).coeff (j' + 1), hq_R (j' + 1)⟩ : R_src) =
                      ⟨(M_src.polyToF cs).coeff j', hcs_R j'⟩ :=
                    Subtype.ext (by dsimp only; rw [M_src.polyToF_coeff, M_src.polyToF_coeff]; rfl)
                  have hs2 : (⟨(M_dst.polyToF (cD :: csD)).coeff (j' + 1), hqD_R (j' + 1)⟩ : R_dst) =
                      ⟨(M_dst.polyToF csD).coeff j', hcsD_R j'⟩ :=
                    Subtype.ext (by dsimp only; rw [M_dst.polyToF_coeff, M_dst.polyToF_coeff]; rfl)
                  rw [hs1, hs2]
                  have hcj := congr_arg (fun P => P.coeff j') hcs_eq
                  simpa [polyMapSubring_coeff] using hcj

lemma evalListInTower_genSound {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n_dst : ℕ} {s_dst : TowerShape n_dst} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin n_dst → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω}
    (hsp_dst : TowerGenSpec p ι₀ hB_dst a_dst R_dst φ_dst)
    {n_src : ℕ} {s_src : TowerShape n_src} {B_src : BaseTower α₀ s_src}
    {F_src : Type} [Field F_src] {M_src : CompFieldModel (B_src.field K₀) F_src}
    {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin n_src → Ω} {R_src : Subring F_src} {φ_src : R_src →+* Ω}
    (hsp_src : TowerGenSpec p ι₀ hB_src a_src R_src φ_src)
    (vars : List (s_dst.Elem α₀)) (hlen : vars.length = n_src)
    (hvars_v : ∀ v ∈ vars, M_dst.valid v)
    (hvars_eq : ∀ i : Fin n_src, ∃ hv : M_dst.toF (vars[i.val]'(by omega)) ∈ R_dst,
      φ_dst ⟨M_dst.toF (vars[i.val]'(by omega)), hv⟩ =
        frobPowK p (B_src.frobPows.getD i.val 0) (a_src i)) :
    ∀ (ls : List (s_src.Elem α₀)) (lsD : List (s_dst.Elem α₀)) (dens : List (s_dst.Elem α₀)),
      (∀ u ∈ ls, M_src.valid u) →
      evalListInTower K₀ B_dst vars ls = some (lsD, dens) →
      (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      ∃ hlen_ls : lsD.length = ls.length,
        ∀ i : Fin ls.length,
          ∃ (hu_R : M_src.toF ls[i] ∈ R_src)
            (huD_R : M_dst.toF (lsD[i.val]'(by omega)) ∈ R_dst),
            φ_src ⟨M_src.toF ls[i], hu_R⟩ = φ_dst ⟨M_dst.toF (lsD[i.val]'(by omega)), huD_R⟩ := by
  intro ls
  induction ls with
  | nil =>
      intro lsD dens _ hev _
      simp only [evalListInTower, mapOptWithDens, Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      exact ⟨rfl, fun i => Fin.elim0 i⟩
  | cons u us ih =>
      intro lsD dens hls_v hev hdens
      simp only [evalListInTower] at hev
      cases hu_ev : evalInTower K₀ B_dst vars u with
      | none => rw [hu_ev] at hev; simp at hev
      | some p1 =>
          rcases p1 with ⟨uD, d1⟩
          rw [hu_ev] at hev
          cases hus_ev : evalListInTower K₀ B_dst vars us with
          | none => rw [hus_ev] at hev; simp at hev
          | some p2 =>
              rcases p2 with ⟨usD, d2⟩
              rw [hus_ev] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              obtain ⟨hu_R, huD_R, hu_eq⟩ := evalInTower_genSound hsp_dst hsp_src vars hlen hvars_v
                hvars_eq u uD d1 (hls_v u (List.mem_cons_self ..)) hu_ev
                (fun d hd => hdens d (List.mem_append_left _ hd))
              obtain ⟨hlen_us, hus_eq⟩ := ih usD d2
                (fun x hx => hls_v x (List.mem_cons_of_mem _ hx)) hus_ev
                (fun d hd => hdens d (List.mem_append_right _ hd))
              refine ⟨by simp [hlen_us], fun i => ?_⟩
              refine Fin.cases ?_ ?_ i
              · exact ⟨hu_R, huD_R, hu_eq⟩
              · intro j; exact hus_eq j

set_option maxHeartbeats 400000 in
lemma TowerGenSpec.mem_of_elemDenoms {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω}
    (hsp : TowerGenSpec p ι₀ hB a R φ) :
    ∀ (e : s.Elem α₀), M.valid e →
      (∀ d ∈ elemDenoms K₀ B e, ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0) →
      M.toF e ∈ R := by
  induction hsp with
  | base _ => intro _ _ _; trivial
  | @free k' s' B' F' _ M' hB' a R' φ' hsp' ih =>
      intro e he_v hdens
      have hlift_den : ∀ (d' : s'.Elem α₀),
          (∃ hd : (ratFuncModel M').toF (B'.liftFree K₀ d') ∈ ratFuncSpecSubring φ' (a 0),
            ratFuncSpecHom φ' (a 0) ⟨_, hd⟩ ≠ 0) →
          M'.valid d' →
          (∃ hd' : M'.toF d' ∈ R', φ' ⟨M'.toF d', hd'⟩ ≠ 0) := by
        intro d' ⟨hd, hne⟩ hd'_v
        have hrf := (rfC_spec M' hd'_v).2
        have hxeq : (ratFuncModel M').toF (B'.liftFree K₀ d') = polyToRF F' (Polynomial.C (M'.toF d')) := hrf
        have hmem : polyToRF F' (Polynomial.C (M'.toF d')) ∈ ratFuncSpecSubring φ' (a 0) := hxeq ▸ hd
        have hne' : ratFuncSpecHom φ' (a 0) ⟨polyToRF F' (Polynomial.C (M'.toF d')), hmem⟩ ≠ 0 := by
          have hsub : (⟨polyToRF F' (Polynomial.C (M'.toF d')), hmem⟩ : ratFuncSpecSubring φ' (a 0)) =
              ⟨(ratFuncModel M').toF (B'.liftFree K₀ d'), hd⟩ := Subtype.ext hxeq.symm
          rw [hsub]; exact hne
        exact ratFuncSpecSubring_C_extract φ' hsp'.inv_mem (a 0) hmem hne'
      have hnum_R : ∀ j, (M'.polyToF e.num).coeff j ∈ R' := by
        intro j; rw [M'.polyToF_coeff]
        by_cases hj : j < e.num.length
        · rw [List.getElem?_eq_getElem hj]
          apply ih _ (he_v.1 _ (List.getElem_mem hj))
          intro d' hd'
          have hd'_v : M'.valid d' := (elemDenoms_valid hB' _ (he_v.1 _ (List.getElem_mem hj)) d' hd').1
          apply hlift_den d' _ hd'_v
          apply hdens (B'.liftFree K₀ d')
          change B'.liftFree K₀ d' ∈
            (((e.num ++ e.den).flatMap fun c => (elemDenoms K₀ B' c).map (B'.liftFree K₀)) :
              List (RatFuncPoly (s'.Elem α₀))) ++ [rfOfPoly (B'.field K₀) e.den]
          exact List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨e.num[j], List.mem_append_left _ (List.getElem_mem hj), List.mem_map.mpr ⟨d', hd', rfl⟩⟩)
        · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
      have hden_R : ∀ j, (M'.polyToF e.den).coeff j ∈ R' := by
        intro j; rw [M'.polyToF_coeff]
        by_cases hj : j < e.den.length
        · rw [List.getElem?_eq_getElem hj]
          apply ih _ (he_v.2.1 _ (List.getElem_mem hj))
          intro d' hd'
          have hd'_v : M'.valid d' := (elemDenoms_valid hB' _ (he_v.2.1 _ (List.getElem_mem hj)) d' hd').1
          apply hlift_den d' _ hd'_v
          apply hdens (B'.liftFree K₀ d')
          change B'.liftFree K₀ d' ∈
            (((e.num ++ e.den).flatMap fun c => (elemDenoms K₀ B' c).map (B'.liftFree K₀)) :
              List (RatFuncPoly (s'.Elem α₀))) ++ [rfOfPoly (B'.field K₀) e.den]
          exact List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨e.den[j], List.mem_append_right _ (List.getElem_mem hj), List.mem_map.mpr ⟨d', hd', rfl⟩⟩)
        · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
      obtain ⟨hd0_R, hd0_ne⟩ := hdens (rfOfPoly (B'.field K₀) e.den)
        (List.mem_append_right _ (List.mem_singleton_self _))
      have hden_ne : (polyMapSubring φ' (M'.polyToF e.den) hden_R).eval (a 0) ≠ 0 := by
        intro h0
        apply hd0_ne
        have hq_R : ∀ j, (1 : Polynomial F').coeff j ∈ R' := by
          intro j; rw [Polynomial.coeff_one]; split_ifs; exact R'.one_mem; exact R'.zero_mem
        have hq_eq : polyMapSubring φ' 1 hq_R = 1 :=
          (polyMapSubring_proof_irrel φ' 1 hq_R _).trans (polyMapSubring_one φ')
        have hq_ne : (polyMapSubring φ' 1 hq_R).eval (a 0) ≠ 0 := by
          rw [hq_eq, Polynomial.eval_one]; exact one_ne_zero
        obtain ⟨hdiv_R, hdiv_eq⟩ := ratFuncSpecHom_div φ' (a 0) hden_R hq_R hq_ne
        have hxeq : (ratFuncModel M').toF (rfOfPoly (B'.field K₀) e.den) =
            polyToRF F' (M'.polyToF e.den) / polyToRF F' 1 := by
          rw [(rfOfPoly_spec M' he_v.2.1).2,
            show polyToRF F' 1 = 1 from map_one (algebraMap (Polynomial F') (RatFunc F')), div_one]
        have hsub : (⟨(ratFuncModel M').toF (rfOfPoly (B'.field K₀) e.den), hd0_R⟩ :
            ratFuncSpecSubring φ' (a 0)) =
            ⟨polyToRF F' (M'.polyToF e.den) / polyToRF F' 1, hdiv_R⟩ := Subtype.ext hxeq
        rw [hsub, hdiv_eq, h0, zero_div]
      exact (ratFuncSpecHom_div φ' (a 0) hnum_R hden_R hden_ne).1
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro e he_v hdens
      let eL : Poly (s'.Elem α₀) := e
      have he_v1 : M'.PolyValid eL := he_v.1
      have he_R : ∀ j, (M'.polyToF eL).coeff j ∈ R' := by
        intro j; rw [M'.polyToF_coeff]
        by_cases hj : j < eL.length
        · rw [List.getElem?_eq_getElem hj]
          apply ih _ (he_v1 _ (List.getElem_mem hj))
          intro d' hd'
          have hd'_v : M'.valid d' := (elemDenoms_valid hB' _ (he_v1 _ (List.getElem_mem hj)) d' hd').1
          have hmem_den : B'.liftAlg K₀ d' ∈ elemDenoms K₀ (.alg B' g fpow) e := by
            change B'.liftAlg K₀ d' ∈ eL.flatMap fun c => (elemDenoms K₀ B' c).map (B'.liftAlg K₀)
            exact List.mem_flatMap.mpr ⟨eL[j], List.getElem_mem hj, List.mem_map.mpr ⟨d', hd', rfl⟩⟩
          obtain ⟨hd_R, hd_ne⟩ := hdens (B'.liftAlg K₀ d') hmem_den
          have hxeq : (M'.extFieldModel g hg_v).toF (B'.liftAlg K₀ d') =
              AdjoinRoot.of (M'.polyToF g) (M'.toF d') := by
            change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field K₀) d')) = _
            rw [M'.polyToF_C hd'_v, AdjoinRoot.mk_C]
          let ψ := adjoinRootSpecHom φ' hg_mon hg_R hroot
          have hof_mem : AdjoinRoot.of (M'.polyToF g) (M'.toF d') ∈ specLocSubring ψ := hxeq ▸ hd_R
          have hof_ne : specLocHom ψ ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF d'), hof_mem⟩ ≠ 0 := by
            have hsub : (⟨AdjoinRoot.of (M'.polyToF g) (M'.toF d'), hof_mem⟩ : specLocSubring ψ) =
                ⟨(M'.extFieldModel g hg_v).toF (B'.liftAlg K₀ d'), hd_R⟩ := Subtype.ext hxeq.symm
            rw [hsub]; exact hd_ne
          exact adjoinRootSpecSubring_of_extract φ' hsp'.inv_mem hg_mon hg_R hroot hof_mem hof_ne
        · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
      obtain ⟨hmk_R, _⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot he_R
      exact (specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) hmk_R).1

lemma TowerGenSpec.var_mem {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω}
    (hsp : TowerGenSpec p ι₀ hB a R φ) :
    ∀ i : Fin n, ∃ hv : M.toF (B.var K₀ i.val) ∈ R,
      φ ⟨M.toF (B.var K₀ i.val), hv⟩ = frobPowK p (B.frobPows.getD i.val 0) (a i) := by
  induction hsp with
  | base _ => intro i; exact Fin.elim0 i
  | @free k' s' B' F' _ M' hB' a R' φ' hsp' ih =>
      intro i
      refine Fin.cases ?_ ?_ i
      · have hp_R : ∀ j, (Polynomial.X : Polynomial F').coeff j ∈ R' := by
          intro j; rw [Polynomial.coeff_X]; split_ifs
          · exact R'.one_mem
          · exact R'.zero_mem
        have hq_R : ∀ j, (1 : Polynomial F').coeff j ∈ R' := by
          intro j; rw [Polynomial.coeff_one]; split_ifs
          · exact R'.one_mem
          · exact R'.zero_mem
        have hp_eq : polyMapSubring φ' Polynomial.X hp_R = Polynomial.X :=
          (polyMapSubring_proof_irrel φ' Polynomial.X hp_R _).trans (polyMapSubring_X φ')
        have hq_eq : polyMapSubring φ' 1 hq_R = 1 :=
          (polyMapSubring_proof_irrel φ' 1 hq_R _).trans (polyMapSubring_one φ')
        have hq_ne : (polyMapSubring φ' 1 hq_R).eval (a 0) ≠ 0 := by
          rw [hq_eq, Polynomial.eval_one]; exact one_ne_zero
        obtain ⟨hdiv_R, hdiv_eq⟩ := ratFuncSpecHom_div φ' (a 0) hp_R hq_R hq_ne
        have hxeq : (ratFuncModel M').toF (BaseTower.var K₀ (.free B') 0) =
            polyToRF F' Polynomial.X / polyToRF F' 1 := by
          change (ratFuncModel M').toF (rfX (B'.field K₀)) = _
          rw [(rfX_spec M').2,
            show polyToRF F' 1 = 1 from map_one (algebraMap (Polynomial F') (RatFunc F')), div_one]
        refine ⟨hxeq.symm ▸ hdiv_R, ?_⟩
        have hsub : (⟨(ratFuncModel M').toF (BaseTower.var K₀ (.free B') (0 : Fin (k' + 1)).val),
            hxeq.symm ▸ hdiv_R⟩ : ratFuncSpecSubring φ' (a 0)) =
            ⟨polyToRF F' Polynomial.X / polyToRF F' 1, hdiv_R⟩ := Subtype.ext hxeq
        change ratFuncSpecHom φ' (a 0) ⟨(ratFuncModel M').toF (BaseTower.var K₀ (.free B') (0 : Fin (k' + 1)).val),
          hxeq.symm ▸ hdiv_R⟩ = frobPowK p (B'.free.frobPows.getD (0 : Fin (k' + 1)).val 0) (a 0)
        rw [hsub, hdiv_eq, hp_eq, Polynomial.eval_X, hq_eq, Polynomial.eval_one, div_one]
        simp [BaseTower.frobPows, frobPowK_zero_exp]
      · intro j
        obtain ⟨hv', hv_eq'⟩ := ih j
        have hv_v' := BaseTower.var_valid hB' j.val
        have hp_R : ∀ m, (Polynomial.C (M'.toF (B'.var K₀ j.val))).coeff m ∈ R' := by
          intro m; rw [Polynomial.coeff_C]; split_ifs
          · exact hv'
          · exact R'.zero_mem
        have hq_R : ∀ m, (1 : Polynomial F').coeff m ∈ R' := by
          intro m; rw [Polynomial.coeff_one]; split_ifs
          · exact R'.one_mem
          · exact R'.zero_mem
        have hp_eq : polyMapSubring φ' (Polynomial.C (M'.toF (B'.var K₀ j.val))) hp_R =
            Polynomial.C (φ' ⟨M'.toF (B'.var K₀ j.val), hv'⟩) :=
          (polyMapSubring_proof_irrel φ' (Polynomial.C _) hp_R _).trans (polyMapSubring_C φ' _ hv')
        have hq_eq : polyMapSubring φ' 1 hq_R = 1 :=
          (polyMapSubring_proof_irrel φ' 1 hq_R _).trans (polyMapSubring_one φ')
        have hq_ne : (polyMapSubring φ' 1 hq_R).eval (a 0) ≠ 0 := by
          rw [hq_eq, Polynomial.eval_one]; exact one_ne_zero
        obtain ⟨hdiv_R, hdiv_eq⟩ := ratFuncSpecHom_div φ' (a 0) hp_R hq_R hq_ne
        have hxeq : (ratFuncModel M').toF (BaseTower.var K₀ (.free B') j.succ.val) =
            polyToRF F' (Polynomial.C (M'.toF (B'.var K₀ j.val))) / polyToRF F' 1 := by
          change (ratFuncModel M').toF (rfC (B'.field K₀) (B'.var K₀ j.val)) = _
          rw [(rfC_spec M' hv_v').2,
            show polyToRF F' 1 = 1 from map_one (algebraMap (Polynomial F') (RatFunc F')), div_one]
        refine ⟨hxeq.symm ▸ hdiv_R, ?_⟩
        have hsub : (⟨(ratFuncModel M').toF (BaseTower.var K₀ (.free B') j.succ.val),
            hxeq.symm ▸ hdiv_R⟩ : ratFuncSpecSubring φ' (a 0)) =
            ⟨polyToRF F' (Polynomial.C (M'.toF (B'.var K₀ j.val))) / polyToRF F' 1, hdiv_R⟩ :=
          Subtype.ext hxeq
        change ratFuncSpecHom φ' (a 0) ⟨(ratFuncModel M').toF (BaseTower.var K₀ (.free B') j.succ.val),
          hxeq.symm ▸ hdiv_R⟩ = frobPowK p (B'.frobPows.getD j.val 0) ((a ∘ Fin.succ) j)
        rw [hsub, hdiv_eq, hp_eq, Polynomial.eval_C, hq_eq, Polynomial.eval_one, div_one, hv_eq']
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a R' φ' hsp' hg_R hroot ih =>
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · have hp_R : ∀ j, (Polynomial.X : Polynomial F').coeff j ∈ R' := by
          intro j; rw [Polynomial.coeff_X]; split_ifs
          · exact R'.one_mem
          · exact R'.zero_mem
        have hp_eq : polyMapSubring φ' Polynomial.X hp_R = Polynomial.X :=
          (polyMapSubring_proof_irrel φ' Polynomial.X hp_R _).trans (polyMapSubring_X φ')
        let ψ := adjoinRootSpecHom φ' hg_mon hg_R hroot
        obtain ⟨hmk_R, hmk_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot hp_R
        obtain ⟨hloc_R, hloc_eq⟩ := specLocHom_mem ψ hmk_R
        obtain ⟨q, hdiv⟩ := (M'.polyMod_spec M'.polyValid_X hg_v hg_mon.ne_zero).2.1
        have hxeq : (M'.extFieldModel g hg_v).toF (BaseTower.var K₀ (.alg B' g fpow) (0 : Fin (k' + 1)).val) =
            AdjoinRoot.mk (M'.polyToF g) Polynomial.X := by
          change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyMod (B'.field K₀) (polyX (B'.field K₀)) g)) = _
          have h1 := congr_arg (AdjoinRoot.mk (M'.polyToF g)) hdiv
          rw [M'.polyToF_X, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add] at h1
          exact h1.symm
        refine ⟨hxeq.symm ▸ hloc_R, ?_⟩
        have hsub : (⟨(M'.extFieldModel g hg_v).toF (BaseTower.var K₀ (.alg B' g fpow) (0 : Fin (k' + 1)).val),
            hxeq.symm ▸ hloc_R⟩ : specLocSubring ψ) =
            ⟨AdjoinRoot.mk (M'.polyToF g) Polynomial.X, hloc_R⟩ := Subtype.ext hxeq
        change specLocHom ψ ⟨(M'.extFieldModel g hg_v).toF (BaseTower.var K₀ (.alg B' g fpow) (0 : Fin (k' + 1)).val),
          hxeq.symm ▸ hloc_R⟩ = frobPowK p fpow (a 0)
        rw [hsub, hloc_eq, hmk_eq, hp_eq, Polynomial.eval_X]
      · intro j
        obtain ⟨hv', hv_eq'⟩ := ih j
        have hv_v' := BaseTower.var_valid hB' j.val
        let ψ := adjoinRootSpecHom φ' hg_mon hg_R hroot
        obtain ⟨hof_R, hof_eq⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R hroot hv'
        obtain ⟨hloc_R, hloc_eq⟩ := specLocHom_mem ψ hof_R
        have hxeq : (M'.extFieldModel g hg_v).toF (BaseTower.var K₀ (.alg B' g fpow) j.succ.val) =
            AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.var K₀ j.val)) := by
          change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field K₀) (B'.var K₀ j.val))) = _
          rw [M'.polyToF_C hv_v', AdjoinRoot.mk_C]
        refine ⟨hxeq.symm ▸ hloc_R, ?_⟩
        have hsub : (⟨(M'.extFieldModel g hg_v).toF (BaseTower.var K₀ (.alg B' g fpow) j.succ.val),
            hxeq.symm ▸ hloc_R⟩ : specLocSubring ψ) =
            ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.var K₀ j.val)), hloc_R⟩ := Subtype.ext hxeq
        change specLocHom ψ ⟨(M'.extFieldModel g hg_v).toF (BaseTower.var K₀ (.alg B' g fpow) j.succ.val),
          hxeq.symm ▸ hloc_R⟩ = frobPowK p (B'.frobPows.getD j.val 0) ((a ∘ Fin.succ) j)
        rw [hsub, hloc_eq, hof_eq, hv_eq']

lemma varsForSrc_genSpec {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s_src s_dst : TowerShape n}
    (B_src : BaseTower α₀ s_src) {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a : Fin n → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω}
    (hsp_dst : TowerGenSpec p ι₀ hB_dst a R_dst φ_dst) :
    let M_pow := if p == 0 then 0 else B_dst.maxFrobPow
    let vars := B_src.varsForSrc K₀ p B_dst
    ∃ hlen : vars.length = n,
      (∀ v ∈ vars, M_dst.valid v) ∧
      ∀ i : Fin n, ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK p (B_src.frobPows.getD i.val 0) (frobPowK p M_pow (a i)) := by
  intro M_pow vars
  have hval : ∀ v ∈ vars, M_dst.valid v := varsForSrc_valid p B_src hB_dst
  by_cases hp : p = 0
  · subst hp
    have hvars_eq : vars = (List.range n).map (B_dst.var K₀) := by simp [vars, BaseTower.varsForSrc]
    have hlen : vars.length = n := by rw [hvars_eq]; simp
    refine ⟨hlen, hval, fun i => ?_⟩
    obtain ⟨hv_raw, hv_eq⟩ := hsp_dst.var_mem i
    have hvi : vars[i.val]'(hlen.symm ▸ i.isLt) = B_dst.var K₀ i.val := by
      simp [hvars_eq]
    refine ⟨hvi.symm ▸ hv_raw, ?_⟩
    have hsub : (⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hvi.symm ▸ hv_raw⟩ : R_dst) =
        ⟨M_dst.toF (B_dst.var K₀ i.val), hv_raw⟩ := Subtype.ext (congr_arg M_dst.toF hvi)
    rw [hsub, hv_eq]; simp [frobPowK]
  · have hbe : (p == 0) = false := beq_false_of_ne hp
    have hM_eq : M_pow = B_dst.maxFrobPow := by simp [M_pow, hbe]
    have hlen_fd : B_dst.frobPows.length = n := BaseTower.frobPows_length B_dst
    have hlen_fs : B_src.frobPows.length = n := BaseTower.frobPows_length B_src
    have hlen : vars.length = n := by
      simp [vars, BaseTower.varsForSrc, hbe, hlen_fd, hlen_fs]
    refine ⟨hlen, hval, fun i => ?_⟩
    obtain ⟨hv_raw, hv_eq⟩ := hsp_dst.var_mem i
    have hle : B_dst.frobPows.getD i.val 0 ≤ B_dst.maxFrobPow :=
      BaseTower.frobPows_getD_le_maxFrobPow B_dst i.val
    have hvi : vars[i.val]'(hlen.symm ▸ i.isLt) =
        (B_dst.field K₀).pow (B_dst.var K₀ i.val)
          (p ^ (B_dst.maxFrobPow - B_dst.frobPows.getD i.val 0 + B_src.frobPows.getD i.val 0)) := by
      simp only [vars, BaseTower.varsForSrc, hbe, Bool.false_eq_true, ↓reduceIte,
        List.getElem_map, List.getElem_zip, List.getElem_range]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < B_dst.frobPows.length),
        List.getElem?_eq_getElem (by omega : i.val < B_src.frobPows.length), Option.getD_some]
    have hpow_toF := M_dst.toF_pow (BaseTower.var_valid hB_dst i.val)
      (p ^ (B_dst.maxFrobPow - B_dst.frobPows.getD i.val 0 + B_src.frobPows.getD i.val 0))
    have hv_mem : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst := by
      rw [hvi, hpow_toF]; exact R_dst.pow_mem hv_raw _
    refine ⟨hv_mem, ?_⟩
    have hsub : (⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv_mem⟩ : R_dst) =
        ⟨M_dst.toF (B_dst.var K₀ i.val), hv_raw⟩ ^
          (p ^ (B_dst.maxFrobPow - B_dst.frobPows.getD i.val 0 + B_src.frobPows.getD i.val 0)) :=
      Subtype.ext (by dsimp only; rw [hvi, hpow_toF]; rfl)
    rw [hsub, map_pow, hv_eq, hM_eq]
    simp only [frobPowK, hp, ↓reduceIte]
    rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    congr 1; congr 1; omega

/-! ### Generic Soundness of `restrictBaseTowerZero` -/

/-- Generic-point soundness invariant for a recursive base-tower restriction function `recBase`. -/
def RecBaseGenSpec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x) {n : ℕ}
    (recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))) : Prop :=
  ∀ {s' : TowerShape n} (B' : BaseTower α₀ s') {F' : Type} [Field F']
    {M' : CompFieldModel (B'.field eng.K₀) F'} (hB' : TowerWF M₀ B' F' M')
    (u : s'.Elem α₀) (hu_v : M'.valid u)
    (br : Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀)),
    br ∈ (recBase B' u).2 →
    ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
      (hB'' : TowerWF M₀ br.2.1 F'' M'')
      {Ω : Type} [Field Ω] (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
      {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R'' : Subring F''} {φ'' : R'' →+* Ω},
      TowerGenSpec eng.charP ι₀ hB'' a R'' φ'' →
      (∀ v ∈ br.2.2, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
      ∃ (R' : Subring F') (φ' : R' →+* Ω),
        TowerGenSpec eng.charP ι₀ hB' a R' φ' ∧
        ((∀ d ∈ elemDenoms eng.K₀ B' u, ∃ hd : M'.toF d ∈ R', φ' ⟨M'.toF d, hd⟩ ≠ 0) →
          ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ = 0)

lemma evalAncestorsNZ_genSound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
    (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
    {Ω : Type} [Field Ω] (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
    {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω}
    (hsp_dst : TowerGenSpec eng.charP ι₀ hB_dst a R_dst φ_dst) :
    ∀ (ancestors : List (Σ s : TowerShape n, BaseTower α₀ s × List (s.Elem α₀)))
      (ancD dens : List (s_dst.Elem α₀)),
      AncestorsWF M₀ ancestors →
      evalAncestorsNZ eng B_dst ancestors = some (ancD, dens) →
      (∀ u ∈ ancD, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
      (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      ∀ anc ∈ ancestors,
        ∀ {F_i : Type} [Field F_i] {M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i}
          {hB_i : TowerWF M₀ anc.2.1 F_i M_i} {R_i : Subring F_i} {φ_i : R_i →+* Ω},
          TowerGenSpec eng.charP ι₀ hB_i a R_i φ_i →
          ∀ u ∈ anc.2.2, ∃ hu : M_i.toF u ∈ R_i, φ_i ⟨M_i.toF u, hu⟩ ≠ 0 := by
  intro ancestors
  induction ancestors with
  | nil => intro _ _ _ _ _ _ _ h; exact nomatch h
  | cons hd tl ih =>
      intro ancD dens hwf hev hancD hdens anc hanc
      obtain ⟨F_hd, instF_hd, M_hd, hB_hd, hnz_hd⟩ := hwf hd (List.mem_cons_self ..)
      have hwf_tl : AncestorsWF M₀ tl := fun a ha => hwf a (List.mem_cons_of_mem _ ha)
      simp only [evalAncestorsNZ] at hev
      cases h1 : evalListInTower eng.K₀ B_dst (hd.2.1.varsForSrc eng.K₀ eng.charP B_dst) hd.2.2 with
      | none => rw [h1] at hev; simp at hev
      | some p1 =>
          rcases p1 with ⟨nD, d1⟩
          rw [h1] at hev
          cases h2 : evalAncestorsNZ eng B_dst tl with
          | none => rw [h2] at hev; simp at hev
          | some p2 =>
              rcases p2 with ⟨rD, d2⟩
              rw [h2] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              rcases List.mem_cons.mp hanc with hEq | htl
              · subst hEq
                intro F_i _ M_i hB_i R_i φ_i hsp_i u hu
                obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_hd hB_i
                cases hinst; cases hM
                let M_pow := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                obtain ⟨hlen_v, hval_v, hvars_eq⟩ := varsForSrc_genSpec anc.2.1 hsp_dst
                obtain ⟨R_sh, φ_sh, hsp_sh, hiff_sh, hrel_sh⟩ := hsp_i.comp_frobPowK hchar hF₀_frob M_pow
                obtain ⟨hlen_ls, hls_eq⟩ := evalListInTower_genSound hsp_dst hsp_sh
                  (anc.2.1.varsForSrc eng.K₀ eng.charP B_dst) hlen_v hval_v hvars_eq
                  anc.2.2 nD d1 (fun x hx => hnz_hd x hx) h1
                  (fun d hd' => hdens d (List.mem_append_left _ hd'))
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
                obtain ⟨hu_sh, huD_R, hu_eq⟩ := hls_eq ⟨j, hj⟩
                obtain ⟨_, huD_ne⟩ := hancD _ (List.mem_append_left _ (List.getElem_mem (hlen_ls.symm ▸ hj)))
                have hu_R : M_hd.toF anc.2.2[j] ∈ R_i := (hiff_sh _).mp hu_sh
                obtain ⟨hu_sh', hφ_sh_eq⟩ := hrel_sh hu_R
                refine ⟨hu_R, fun h0 => huD_ne ?_⟩
                have hφD0 : φ_dst ⟨M_dst.toF (nD[j]'(by omega)), huD_R⟩ = 0 := by
                  refine hu_eq.symm.trans ?_
                  change φ_sh ⟨M_hd.toF anc.2.2[j], hu_sh'⟩ = 0
                  rw [hφ_sh_eq, h0]
                  exact (frobPowK_eq_zero_iff hchar M_pow 0).mpr rfl
                exact hφD0
              · intro F_i _ M_i hB_i R_i φ_i hsp_i u hu
                exact ih rD d2 hwf_tl h2
                  (fun u hu => hancD u (List.mem_append_right _ hu))
                  (fun d hd' => hdens d (List.mem_append_right _ hd'))
                  anc htl hsp_i u hu

lemma refineEval2Fuel_genSound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ}
    {recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))}
    (hrec : RecBaseSpec engM recBase) (hrecGen : RecBaseGenSpec engM hF₀_frob recBase)
    {s_src : TowerShape n} (B_src : BaseTower α₀ s_src)
    {F_src : Type} [Field F_src] {M_src : CompFieldModel (B_src.field eng.K₀) F_src}
    (hB_src : TowerWF M₀ B_src F_src M_src)
    (p₁ p₂ : Poly (s_src.Elem α₀)) (hp₁_v : M_src.PolyValid p₁) (hp₂_v : M_src.PolyValid p₂)
    (ls : List (s_src.Elem α₀)) (hls_v : ∀ u ∈ ls, M_src.valid u) :
    ∀ (dimFuel : ℕ) {s_dst : TowerShape n} (B_dst : BaseTower α₀ s_dst)
      {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
      (_hB_dst : TowerWF M₀ B_dst F_dst M_dst)
      (ancestors : List (Σ s : TowerShape n, BaseTower α₀ s × List (s.Elem α₀))),
      AncestorsWF M₀ ancestors →
      (∀ {Ω : Type} [Field Ω] (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω},
        TowerGenSpec eng.charP ι₀ _hB_dst a R_dst φ_dst →
        (∀ anc ∈ ancestors,
          ∀ {F_i : Type} [Field F_i] {M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i}
            {hB_i : TowerWF M₀ anc.2.1 F_i M_i} {R_i : Subring F_i} {φ_i : R_i →+* Ω},
            TowerGenSpec eng.charP ι₀ hB_i a R_i φ_i →
            ∀ u ∈ anc.2.2, ∃ hu : M_i.toF u ∈ R_i, φ_i ⟨M_i.toF u, hu⟩ ≠ 0) →
        ∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω),
          TowerGenSpec eng.charP ι₀ hB_src a R_src φ_src) →
      ∀ br ∈ (refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B_dst ancestors).2,
        ∀ {F_br : Type} [Field F_br] {M_br : CompFieldModel (br.2.1.field eng.K₀) F_br}
          (hB_br : TowerWF M₀ br.2.1 F_br M_br)
          {Ω : Type} [Field Ω] (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
          {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R_br : Subring F_br} {φ_br : R_br →+* Ω},
          TowerGenSpec eng.charP ι₀ hB_br a R_br φ_br →
          (∀ u ∈ br.2.2.1, ∃ hu : M_br.toF u ∈ R_br, φ_br ⟨M_br.toF u, hu⟩ ≠ 0) →
          let M_pow := if eng.charP == 0 then 0 else br.2.1.maxFrobPow
          ∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω)
            (R_sh : Subring F_src) (φ_sh : R_sh →+* Ω),
            TowerGenSpec eng.charP ι₀ hB_src a R_src φ_src ∧
            TowerGenSpec eng.charP ι₀ hB_src (fun i => frobPowK eng.charP M_pow (a i)) R_sh φ_sh ∧
            (∀ x : F_src, x ∈ R_sh ↔ x ∈ R_src) ∧
            (∀ {x : F_src} (hx : x ∈ R_src), ∃ hx' : x ∈ R_sh, φ_sh ⟨x, hx'⟩ = frobPowK eng.charP M_pow (φ_src ⟨x, hx⟩)) ∧
            (∃ (hp₁_R : ∀ j, (M_src.polyToF p₁).coeff j ∈ R_sh)
               (hp₁D_R : ∀ j, (M_br.polyToF br.2.2.2.1).coeff j ∈ R_br),
              polyMapSubring φ_sh (M_src.polyToF p₁) hp₁_R = polyMapSubring φ_br (M_br.polyToF br.2.2.2.1) hp₁D_R) ∧
            (∃ (hp₂_R : ∀ j, (M_src.polyToF p₂).coeff j ∈ R_sh)
               (hp₂D_R : ∀ j, (M_br.polyToF br.2.2.2.2).coeff j ∈ R_br),
              polyMapSubring φ_sh (M_src.polyToF p₂) hp₂_R = polyMapSubring φ_br (M_br.polyToF br.2.2.2.2) hp₂D_R) ∧
            (∀ u ∈ ls, ∃ hu : M_src.toF u ∈ R_src, φ_src ⟨M_src.toF u, hu⟩ ≠ 0) ∧
            (∃ (R_d : Subring F_dst) (φ_d : R_d →+* Ω),
              TowerGenSpec eng.charP ι₀ _hB_dst a R_d φ_d ∧
              ∀ anc ∈ ancestors,
                ∀ {F_i : Type} [Field F_i] {M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i}
                  {hB_i : TowerWF M₀ anc.2.1 F_i M_i} {R_i : Subring F_i} {φ_i : R_i →+* Ω},
                  TowerGenSpec eng.charP ι₀ hB_i a R_i φ_i →
                  ∀ u ∈ anc.2.2, ∃ hu : M_i.toF u ∈ R_i, φ_i ⟨M_i.toF u, hu⟩ ≠ 0) := by
  intro dimFuel
  induction dimFuel with
  | zero =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors hanc_wf hanc_imp br hbr
      simp [refineEval2Fuel] at hbr
  | succ df ih =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors hanc_wf hanc_imp br hbr
        F_br _ M_br hB_br Ω _ hchar ι₀ a R_br φ_br hsp_br hnz_br
      simp only [refineEval2Fuel] at hbr
      cases hp1_ev : evalPolyInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) p₁ with
      | none => rw [hp1_ev] at hbr; simp at hbr
      | some p1_res =>
          rcases p1_res with ⟨p₁D, d1⟩
          rw [hp1_ev] at hbr
          cases hp2_ev : evalPolyInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) p₂ with
          | none => rw [hp2_ev] at hbr; simp at hbr
          | some p2_res =>
              rcases p2_res with ⟨p₂D, d2⟩
              rw [hp2_ev] at hbr
              cases hls_ev : evalListInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) ls with
              | none => rw [hls_ev] at hbr; simp at hbr
              | some ls_res =>
                  rcases ls_res with ⟨lsD, d3⟩
                  rw [hls_ev] at hbr
                  cases hanc_ev : evalAncestorsNZ eng B_dst ancestors with
                  | none => rw [hanc_ev] at hbr; simp at hbr
                  | some anc_res =>
                      rcases anc_res with ⟨ancD, d4⟩
                      rw [hanc_ev] at hbr
                      dsimp only at hbr
                      split_ifs at hbr with hzero
                      · simp at hbr
                      · rcases List.mem_cons.mp hbr with rfl | hbad
                        · obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_dst hB_br
                          cases hinst; cases hM
                          have hcore : ∀ u ∈ ancD ++ lsD ++ d1 ++ d2 ++ d3 ++ d4,
                              ∃ hu : M_dst.toF u ∈ R_br, φ_br ⟨M_dst.toF u, hu⟩ ≠ 0 :=
                            fun u hu => hnz_br u (List.mem_append_right _ hu)
                          have hanc_nz := evalAncestorsNZ_genSound hF₀_frob hB_dst hchar hsp_br
                            ancestors ancD d4 hanc_wf hanc_ev
                            (fun u hu => hcore u (by simp [hu]))
                            (fun d hd => hcore d (by simp [hd]))
                          obtain ⟨R_src, φ_src, hsp_src⟩ := hanc_imp hchar hsp_br hanc_nz
                          let M_pow := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                          obtain ⟨R_sh, φ_sh, hsp_sh, hiff_sh, hrel_sh⟩ :=
                            hsp_src.comp_frobPowK hchar hF₀_frob M_pow
                          obtain ⟨hlen_v, hval_v, hvars_eq⟩ := varsForSrc_genSpec B_src hsp_br
                          obtain ⟨hp₁_R, hp₁D_R, hp₁_eq⟩ := evalPolyInTower_genSound hsp_br hsp_sh
                            _ hlen_v hval_v hvars_eq p₁ p₁D d1 hp₁_v hp1_ev
                            (fun d hd => hcore d (by simp [hd]))
                          obtain ⟨hp₂_R, hp₂D_R, hp₂_eq⟩ := evalPolyInTower_genSound hsp_br hsp_sh
                            _ hlen_v hval_v hvars_eq p₂ p₂D d2 hp₂_v hp2_ev
                            (fun d hd => hcore d (by simp [hd]))
                          obtain ⟨hlen_ls, hls_eq⟩ := evalListInTower_genSound hsp_br hsp_sh
                            _ hlen_v hval_v hvars_eq ls lsD d3 hls_v hls_ev
                            (fun d hd => hcore d (by simp [hd]))
                          refine ⟨R_src, φ_src, R_sh, φ_sh, hsp_src, hsp_sh, hiff_sh, hrel_sh,
                            ⟨hp₁_R, hp₁D_R, hp₁_eq⟩, ⟨hp₂_R, hp₂D_R, hp₂_eq⟩, ?_,
                            ⟨R_br, φ_br, hsp_br, hanc_nz⟩⟩
                          intro u hu
                          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
                          obtain ⟨hu_sh, huD_R, hu_eq⟩ := hls_eq ⟨j, hj⟩
                          obtain ⟨_, huD_ne⟩ := hcore _ (by
                            simp only [List.mem_append]; left; left; left; left; right
                            exact List.getElem_mem (hlen_ls.symm ▸ hj))
                          have hu_R : M_src.toF ls[j] ∈ R_src := (hiff_sh _).mp hu_sh
                          obtain ⟨hu_sh', hφ_sh_eq⟩ := hrel_sh hu_R
                          refine ⟨hu_R, fun h0 => huD_ne ?_⟩
                          have hφD0 : φ_br ⟨M_dst.toF (lsD[j]'(by omega)), huD_R⟩ = 0 := by
                            refine hu_eq.symm.trans ?_
                            change φ_sh ⟨M_src.toF ls[j], hu_sh'⟩ = 0
                            rw [hφ_sh_eq, h0]
                            exact (frobPowK_eq_zero_iff hchar M_pow 0).mpr rfl
                          exact hφD0
                        · rw [concatWithH_mem] at hbad
                          obtain ⟨⟨h1, bs1⟩, hmem1, hbr_in⟩ := hbad
                          obtain ⟨d, hd_mem, heq1⟩ := List.mem_map.mp hmem1
                          have hbr_sub : br ∈ (concatWithH <|
                              (recBase B_dst d).2.map fun ⟨s'', B'', nz''⟩ =>
                                refineEval2Fuel eng recBase B_src p₁ p₂ ls df B''
                                  (⟨s'', B'', nz''⟩ :: ancestors)).2 := by
                            have := congr_arg Prod.snd heq1; exact this ▸ hbr_in
                          rw [concatWithH_mem] at hbr_sub
                          obtain ⟨⟨h2, bs2⟩, hmem2, hbr_in2⟩ := hbr_sub
                          obtain ⟨rec_br, hrec_mem, heq2⟩ := List.mem_map.mp hmem2
                          have hbr_in3 : br ∈ (refineEval2Fuel eng recBase B_src p₁ p₂ ls df
                              rec_br.2.1 (rec_br :: ancestors)).2 := by
                            have := congr_arg Prod.snd heq2; exact this ▸ hbr_in2
                          have hd_v : M_dst.valid d := by
                            have hd_mem' := (List.mem_filter.mp hd_mem).1
                            have hp1D_v := (evalPolyInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hp₁_v hp1_ev).1
                            have hp2D_v := (evalPolyInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hp₂_v hp2_ev).1
                            have hlsD_v := (evalListInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hls_v hls_ev).1
                            have hancD_v := evalAncestorsNZ_valid_wf (eng := eng) hB_dst hanc_wf hanc_ev
                            have hd1_v := (evalPolyInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hp₁_v hp1_ev).2
                            have hd2_v := (evalPolyInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hp₂_v hp2_ev).2
                            have hd3_v := (evalListInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hls_v hls_ev).2
                            simp only [List.mem_append, List.mem_flatMap, polyDenoms] at hd_mem'
                            rcases hd_mem' with (⟨c, hc, hd'⟩ | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩
                            · exact (elemDenoms_valid hB_dst c (hp1D_v c hc) d hd').1
                            · exact (elemDenoms_valid hB_dst c (hp2D_v c hc) d hd').1
                            · have hc_v : M_dst.valid c := by
                                rcases hc with ((((h | h) | h) | h) | h) | h
                                · exact hancD_v.1 c h
                                · exact hlsD_v c h
                                · exact (hd1_v c h).1
                                · exact (hd2_v c h).1
                                · exact (hd3_v c h).1
                                · exact (hancD_v.2 c h).1
                              exact (elemDenoms_valid hB_dst c hc_v d hd').1
                          obtain ⟨_, _, F'', instF'', M'', hB'', hnz''_wf⟩ :=
                            (hrec B_dst hB_dst d hd_v).1 rec_br hrec_mem
                          have hanc_wf' : AncestorsWF M₀ (rec_br :: ancestors) := by
                            intro a ha
                            rcases List.mem_cons.mp ha with rfl | ha'
                            · exact ⟨F'', instF'', M'', hB'', fun v hv => (hnz''_wf v hv).1⟩
                            · exact hanc_wf a ha'
                          obtain ⟨R_src, φ_src, R_sh, φ_sh, hsp_src, hsp_sh, hiff_sh, hrel_sh,
                            hp1_res, hp2_res, hls_nz, ⟨R_d', φ_d', hsp_d', hanc_nz'⟩⟩ :=
                            ih rec_br.2.1 hB'' (rec_br :: ancestors) hanc_wf' (by
                              intro Ω' _ hchar' ι₀' a' R'' φ'' hsp'' hanc_nz''
                              have hnz'' := hanc_nz'' rec_br (List.mem_cons_self ..) hsp''
                              obtain ⟨R_dst, φ_dst, hsp_dst, _⟩ :=
                                hrecGen B_dst hB_dst d hd_v rec_br hrec_mem hB'' hchar' hsp'' hnz''
                              exact hanc_imp hchar' hsp_dst (fun anc hanc => hanc_nz'' anc (List.mem_cons_of_mem _ hanc)))
                              br hbr_in3 hB_br hchar hsp_br hnz_br
                          have hnz'' := hanc_nz' rec_br (List.mem_cons_self ..) hsp_d'
                          obtain ⟨R_d, φ_d, hsp_d, _⟩ :=
                            hrecGen B_dst hB_dst d hd_v rec_br hrec_mem hB'' hchar hsp_d' hnz''
                          exact ⟨R_src, φ_src, R_sh, φ_sh, hsp_src, hsp_sh, hiff_sh, hrel_sh,
                            hp1_res, hp2_res, hls_nz,
                            ⟨R_d, φ_d, hsp_d, fun anc hanc => hanc_nz' anc (List.mem_cons_of_mem _ hanc)⟩⟩

lemma towerGenSpec_free_inv {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'}
    {F' : Type} [Field F'] {M' : CompFieldModel (B'.field K₀) F'}
    {hB' : TowerWF M₀ B' F' M'} {a : Fin (n + 1) → Ω}
    {R : Subring (RatFunc F')} {φ : R →+* Ω}
    (hsp : TowerGenSpec p ι₀ (TowerWF.free hB') a R φ) :
    ∃ (R' : Subring F') (φ' : R' →+* Ω),
      TowerGenSpec p ι₀ hB' (a ∘ Fin.succ) R' φ' ∧
      R = ratFuncSpecSubring φ' (a 0) ∧ HEq φ (ratFuncSpecHom φ' (a 0)) := by
  have haux : ∀ {B0 : BaseTower α₀ (.free s')} {F0 : Type} [Field F0]
      {M0 : CompFieldModel (B0.field K₀) F0} {hB0 : TowerWF M₀ B0 F0 M0}
      {R0 : Subring F0} {φ0 : R0 →+* Ω},
      TowerGenSpec p ι₀ hB0 a R0 φ0 → B0 = .free B' →
      ∃ (R' : Subring F') (φ' : R' →+* Ω),
        TowerGenSpec p ι₀ hB' (a ∘ Fin.succ) R' φ' ∧
        HEq R0 (ratFuncSpecSubring φ' (a 0)) ∧ HEq φ0 (ratFuncSpecHom φ' (a 0)) := by
    intro B0 F0 _ M0 hB0 R0 φ0 hsp0 hBeq
    cases hsp0 with
    | @free _ _ _ F1 inst1 M1 hB1 _ R1 φ1 hsp1 =>
        cases hBeq
        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB1 hB'
        cases hinst; cases hM
        exact ⟨R1, φ1, hsp1, HEq.rfl, HEq.rfl⟩
  obtain ⟨R', φ', hsp', hR, hφ⟩ := haux hsp rfl
  exact ⟨R', φ', hsp', eq_of_heq hR, hφ⟩

set_option maxHeartbeats 600000 in
-- Dependent inversion on `TowerGenSpec.alg` requires unifying `AdjoinRoot` instances.
lemma towerGenSpec_alg_inv {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'}
    {F' : Type} [Field F'] {M' : CompFieldModel (B'.field K₀) F'}
    {hB' : TowerWF M₀ B' F' M'} {g : Poly (s'.Elem α₀)}
    {hg_v : M'.PolyValid g} {hg_mon : (M'.polyToF g).Monic}
    {hg_irred : Irreducible (M'.polyToF g)} {hg_sep : (M'.polyToF g).Separable}
    [Fact (Irreducible (M'.polyToF g))]
    {fpow : ℕ} {a : Fin (n + 1) → Ω}
    {R : Subring (AdjoinRoot (M'.polyToF g))} {φ : R →+* Ω}
    (hsp : TowerGenSpec p ι₀ (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep fpow) a R φ) :
    ∃ (R' : Subring F') (φ' : R' →+* Ω)
      (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R')
      (hroot : (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK p fpow (a 0)) = 0),
      TowerGenSpec p ι₀ hB' (a ∘ Fin.succ) R' φ' ∧
      R = specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot) ∧
      HEq φ (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R hroot)) := by
  have haux : ∀ {B0 : BaseTower α₀ (.alg s')} {F0 : Type} [Field F0]
      {M0 : CompFieldModel (B0.field K₀) F0} {hB0 : TowerWF M₀ B0 F0 M0}
      {R0 : Subring F0} {φ0 : R0 →+* Ω},
      TowerGenSpec p ι₀ hB0 a R0 φ0 → B0 = .alg B' g fpow →
      ∃ (R' : Subring F') (φ' : R' →+* Ω)
        (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R')
        (hroot : (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK p fpow (a 0)) = 0),
        TowerGenSpec p ι₀ hB' (a ∘ Fin.succ) R' φ' ∧
        HEq R0 (specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) ∧
        HEq φ0 (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R hroot)) := by
    intro B0 F0 _ M0 hB0 R0 φ0 hsp0 hBeq
    cases hsp0 with
    | @alg _ _ _ F1 inst1 M1 hB1 g1 _ hg_mon1 hg_irred1 _ fpow1 _ R1 φ1 hsp1 hg_R1 hroot1 =>
        cases hBeq
        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB1 hB'
        cases hinst; cases hM
        exact ⟨R1, φ1, hg_R1, hroot1, hsp1, HEq.rfl, HEq.rfl⟩
  obtain ⟨R', φ', hg_R, hroot, hsp', hR, hφ⟩ := haux hsp rfl
  exact ⟨R', φ', hg_R, hroot, hsp', eq_of_heq hR, hφ⟩

lemma TowerGenSpec.det {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → Ω} {R₁ R₂ : Subring F} {φ₁ : R₁ →+* Ω} {φ₂ : R₂ →+* Ω}
    (h1 : TowerGenSpec p ι₀ hB a R₁ φ₁) (h2 : TowerGenSpec p ι₀ hB a R₂ φ₂) :
    R₁ = R₂ ∧ HEq φ₁ φ₂ := by
  induction h1 with
  | base _ =>
      cases h2
      exact ⟨rfl, HEq.rfl⟩
  | free _ ih =>
      obtain ⟨R₂', φ₂', h2', hR, hφ⟩ := towerGenSpec_free_inv h2
      obtain ⟨rfl, hφ'⟩ := ih h2'
      cases hφ'
      exact ⟨hR.symm, hφ.symm⟩
  | @alg _ _ _ _ _ _ _ _ _ hg_mon hg_irred hg_sep _ _ _ _ _ _ _ ih =>
      haveI : Fact (Irreducible _) := ⟨hg_irred⟩
      obtain ⟨R₂', φ₂', hg_R2, hroot2, h2', hR, hφ⟩ :=
        towerGenSpec_alg_inv (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) h2
      obtain ⟨rfl, hφ'⟩ := ih h2'
      cases hφ'
      exact ⟨hR.symm, hφ.symm⟩

lemma sepDecomp_factor_root_imp_root_gen {p : ℕ} {F Ω : Type*} [Field F] [Field Ω]
    (hchar : p = 0 ∨ (p.Prime ∧ CharP Ω p))
    {R : Subring F} (φ : R →+* Ω)
    {g f : Polynomial F} (hg_mon : g.Monic) (fpow : ℕ)
    (hdvd : g.comp (Polynomial.X ^ (if p = 0 then 1 else p ^ fpow)) ∣ f)
    (hg_R : ∀ j, g.coeff j ∈ R) (hf_R : ∀ j, f.coeff j ∈ R) {x : Ω}
    (hroot : (polyMapSubring φ g hg_R).eval (frobPowK p fpow x) = 0) :
    (polyMapSubring φ f hf_R).eval x = 0 := by
  let m : ℕ := if p = 0 then 1 else p ^ fpow
  have hm_pos : 0 < m := by
    dsimp only [m]
    rcases hchar with rfl | ⟨hp_pr, _⟩
    · simp
    · simp [hp_pr.ne_zero, pow_pos hp_pr.pos]
  let gc : Polynomial F := g.comp (Polynomial.X ^ m)
  have hgc_mon : gc.Monic :=
    hg_mon.comp (Polynomial.monic_X_pow m) (by
      rw [Polynomial.natDegree_X_pow]; exact hm_pos.ne')
  have hgc_R : ∀ j, gc.coeff j ∈ R := fun j => by
    have heq : gc = ((polyLiftSubring g hg_R).comp (Polynomial.X ^ m)).map R.subtype := by
      rw [Polynomial.map_comp, polyLiftSubring_map_subtype, Polynomial.map_pow, Polynomial.map_X]
    rw [heq, Polynomial.coeff_map]; exact (((polyLiftSubring g hg_R).comp (Polynomial.X ^ m)).coeff j).2
  have hgc_lift_mon : (polyLiftSubring gc hgc_R).Monic := by
    have h1 := polyLiftSubring_map_subtype gc hgc_R
    have hdeg : (polyLiftSubring gc hgc_R).natDegree = gc.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (f := R.subtype) Subtype.val_injective, h1]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext; change R.subtype ((polyLiftSubring gc hgc_R).coeff gc.natDegree) = 1
    rw [← Polynomial.coeff_map, h1]; exact hgc_mon.leadingCoeff
  obtain ⟨q, hq_eq⟩ := hdvd
  have hq_R : ∀ j, q.coeff j ∈ R := by
    have hdiv_map : (polyLiftSubring f hf_R /ₘ polyLiftSubring gc hgc_R).map R.subtype = q := by
      have hmod0 : (polyLiftSubring f hf_R %ₘ polyLiftSubring gc hgc_R).map R.subtype = 0 := by
        rw [Polynomial.map_modByMonic R.subtype hgc_lift_mon,
          polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
          Polynomial.modByMonic_eq_zero_iff_dvd hgc_mon]
        exact ⟨q, hq_eq⟩
      have h1 := congr_arg (Polynomial.map R.subtype)
        (Polynomial.modByMonic_add_div (polyLiftSubring f hf_R) (polyLiftSubring gc hgc_R))
      rw [Polynomial.map_add, Polynomial.map_mul, hmod0, zero_add,
        polyLiftSubring_map_subtype, polyLiftSubring_map_subtype] at h1
      have h2 : gc * ((polyLiftSubring f hf_R /ₘ polyLiftSubring gc hgc_R).map R.subtype - q) = 0 := by
        rw [mul_sub, h1, ← hq_eq, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hgc_mon.ne_zero)
    intro j; rw [← hdiv_map, Polynomial.coeff_map]
    exact ((polyLiftSubring f hf_R /ₘ polyLiftSubring gc hgc_R).coeff j).2
  have hmap_mul : polyMapSubring φ f hf_R = polyMapSubring φ gc hgc_R * polyMapSubring φ q hq_R := by
    have hlift : polyLiftSubring f hf_R = polyLiftSubring gc hgc_R * polyLiftSubring q hq_R := by
      apply Polynomial.map_injective R.subtype Subtype.val_injective
      rw [Polynomial.map_mul, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
        polyLiftSubring_map_subtype, hq_eq]
    unfold polyMapSubring; rw [hlift, Polynomial.map_mul]
  rw [hmap_mul, Polynomial.eval_mul]
  have hgc_eval : (polyMapSubring φ gc hgc_R).eval x = 0 := by
    have hgc_eq : polyMapSubring φ gc hgc_R = (polyMapSubring φ g hg_R).comp (Polynomial.X ^ m) := by
      have h1 : polyLiftSubring gc hgc_R = (polyLiftSubring g hg_R).comp (Polynomial.X ^ m) := by
        apply Polynomial.map_injective R.subtype Subtype.val_injective
        rw [polyLiftSubring_map_subtype, Polynomial.map_comp, polyLiftSubring_map_subtype,
          Polynomial.map_pow, Polynomial.map_X]
      unfold polyMapSubring
      rw [h1, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    rw [hgc_eq, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    have hxm : x ^ m = frobPowK p fpow x := by
      dsimp only [m, frobPowK]; split_ifs <;> simp
    rw [hxm]; exact hroot
  rw [hgc_eval, zero_mul]

lemma restrictFreePolyZero_genSound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x) {n : ℕ}
    {recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))}
    (hrec : RecBaseSpec engM recBase) (hrecGen : RecBaseGenSpec engM hF₀_frob recBase) :
    ∀ (dimFuel polyFuel : ℕ) {s' : TowerShape n} (B' : BaseTower α₀ s')
      {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
      (_hB' : TowerWF M₀ B' F' M')
      (num den : Poly (s'.Elem α₀)) (_hnum_v : M'.PolyValid num) (_hden_v : M'.PolyValid den)
      (e_base : ℕ) (extraNZ : List (s'.Elem α₀)) (_hex_v : ∀ u ∈ extraNZ, M'.valid u),
      ∀ br ∈ (restrictFreePolyZero eng recBase dimFuel polyFuel B' num den e_base extraNZ).2,
        ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
          (hB'' : TowerWF M₀ br.2.1 F'' M'')
          {Ω : Type} [Field Ω] (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
          {ι₀ : F₀ →+* Ω} {a : Fin (n + 1) → Ω} {R'' : Subring F''} {φ'' : R'' →+* Ω},
          TowerGenSpec eng.charP ι₀ hB'' a R'' φ'' →
          (∀ v ∈ br.2.2, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
          ∃ (R' : Subring F') (φ' : R' →+* Ω),
            TowerGenSpec eng.charP ι₀ _hB' (a ∘ Fin.succ) R' φ' ∧
            (∀ u ∈ extraNZ, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) ∧
            ∀ (hnum_R : ∀ j, (M'.polyToF num).coeff j ∈ R'),
              (polyMapSubring φ' (M'.polyToF num) hnum_R).eval (frobPowK eng.charP e_base (a 0)) = 0 := by
  intro dimFuel
  induction dimFuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ br hbr; simp [restrictFreePolyZero] at hbr
  | succ df ih_dim =>
      intro polyFuel
      induction polyFuel with
      | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ br hbr; simp [restrictFreePolyZero] at hbr
      | succ pf ih_poly =>
          intro s' B' F' _ M' hB' num den hnum_v hden_v e_base extraNZ hex_v br hbr
            F'' _ M'' hB'' Ω _ hchar ι₀ a R'' φ'' hsp'' hnz''
          let K' := B'.field eng.K₀
          let numT := polyTrim K' num
          have hnumT_v : M'.PolyValid numT := M'.polyValid_trim hnum_v
          have hnumT_eq : M'.polyToF numT = M'.polyToF num := M'.polyToF_trim hnum_v
          simp only [restrictFreePolyZero] at hbr
          by_cases hzero : polyIsZero (B'.field eng.K₀) (polyTrim (B'.field eng.K₀) num) = true
          · simp only [hzero, ↓reduceIte, List.mem_singleton] at hbr
            subst hbr
            obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB'' (TowerWF.free hB')
            cases hinst; cases hM
            obtain ⟨R', φ', hsp', hR_eq, hφ_eq⟩ := towerGenSpec_free_inv hsp''
            subst hR_eq; cases hφ_eq
            have hnum0 : M'.polyToF num = 0 := by
              rw [← hnumT_eq]; exact (M'.polyIsZero_iff hnumT_v).mp hzero
            refine ⟨R', φ', hsp', ?_, ?_⟩
            · intro u hu
              obtain ⟨hv, hne⟩ := hnz'' (B'.liftFree eng.K₀ u) (List.mem_map.mpr ⟨u, hu, rfl⟩)
              have hrf := (rfC_spec M' (hex_v u hu)).2
              have hmem : polyToRF F' (Polynomial.C (M'.toF u)) ∈ ratFuncSpecSubring φ' (a 0) :=
                hrf ▸ hv
              have hne' : ratFuncSpecHom φ' (a 0) ⟨polyToRF F' (Polynomial.C (M'.toF u)), hmem⟩ ≠ 0 := by
                have hs : (⟨polyToRF F' (Polynomial.C (M'.toF u)), hmem⟩ : ratFuncSpecSubring φ' (a 0)) =
                    ⟨(ratFuncModel M').toF (B'.liftFree eng.K₀ u), hv⟩ := Subtype.ext hrf.symm
                rw [hs]; exact hne
              exact ratFuncSpecSubring_C_extract φ' hsp'.inv_mem (a 0) hmem hne'
            · intro hnum_R
              have hm0 : polyMapSubring φ' (M'.polyToF num) hnum_R = 0 := by
                ext j; rw [polyMapSubring_coeff, Polynomial.coeff_zero]
                rw [show (⟨(M'.polyToF num).coeff j, hnum_R j⟩ : R') = 0 from Subtype.ext (by simp [hnum0]), map_zero]
              rw [hm0, Polynomial.eval_zero]
          · simp only [hzero, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hbr
            have hnumT_ne : M'.polyToF numT ≠ 0 := mt (M'.polyIsZero_iff hnumT_v).mpr hzero
            have hnum_ne : M'.polyToF num ≠ 0 := hnumT_eq ▸ hnumT_ne
            rcases hbr with (halg | hlc) | hden
            · -- Branch 1: `algBranches`
              obtain ⟨⟨g1, fpow1, denMod⟩, hmem_ad, hsome⟩ := List.mem_filterMap.mp halg
              dsimp only at hsome
              by_cases hdmz : polyIsZero (B'.field eng.K₀) denMod = true
              · simp [hdmz] at hsome
              · simp only [hdmz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
                subst hsome
                obtain ⟨⟨g, fpow⟩, hfac_mem, hpair⟩ := List.mem_map.mp hmem_ad
                simp only [Prod.mk.injEq] at hpair
                obtain ⟨rfl, rfl, rfl⟩ := hpair
                have hsep_spec := sepDecompTower_spec engM hB' hnumT_v hnumT_ne
                obtain ⟨hg_v, hg_mon, hg_irred, hg_sep⟩ := hsep_spec.1 (g, fpow) hfac_mem
                haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
                obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB''
                  (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep (e_base + fpow))
                cases hinst; cases hM
                obtain ⟨R', φ', hg_R, hroot, hsp', hR_eq, hφ_eq⟩ :=
                  towerGenSpec_alg_inv (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp''
                cases hR_eq; cases hφ_eq
                refine ⟨R', φ', hsp', ?_, ?_⟩
                · intro u hu
                  have hmem_nz : B'.liftAlg eng.K₀ u ∈
                      polyC K' (polyLC K' numT) :: polyMod K' (polyFrobPow K' eng.charP fpow den) g ::
                        ((polyDenoms eng.K₀ B' g ++ polyDenoms eng.K₀ B'
                          (polyMod K' (polyFrobPow K' eng.charP fpow den) g)) ++ extraNZ).map
                          (B'.liftAlg eng.K₀) := by
                    right; right; exact List.mem_map.mpr ⟨u, List.mem_append_right _ hu, rfl⟩
                  obtain ⟨hv, hne⟩ := hnz'' _ hmem_nz
                  have hxeq : (M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ u) =
                      AdjoinRoot.of (M'.polyToF g) (M'.toF u) := by
                    change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field eng.K₀) u)) = _
                    rw [M'.polyToF_C (hex_v u hu), AdjoinRoot.mk_C]
                  let ψ := adjoinRootSpecHom φ' hg_mon hg_R hroot
                  have hof_mem : AdjoinRoot.of (M'.polyToF g) (M'.toF u) ∈ specLocSubring ψ := hxeq ▸ hv
                  have hof_ne : specLocHom ψ ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF u), hof_mem⟩ ≠ 0 := by
                    have hs : (⟨AdjoinRoot.of (M'.polyToF g) (M'.toF u), hof_mem⟩ : specLocSubring ψ) =
                        ⟨(M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ u), hv⟩ := Subtype.ext hxeq.symm
                    rw [hs]; exact hne
                  exact adjoinRootSpecSubring_of_extract φ' hsp'.inv_mem hg_mon hg_R hroot hof_mem hof_ne
                · intro hnum_R
                  have hdvd : (M'.polyToF g).comp
                      (Polynomial.X ^ (if eng.charP = 0 then 1 else eng.charP ^ fpow)) ∣ M'.polyToF numT :=
                    hsep_spec.2.1 (g, fpow) hfac_mem
                  have hnumT_R : ∀ j, (M'.polyToF numT).coeff j ∈ R' := hnumT_eq.symm ▸ hnum_R
                  have hroot' : (polyMapSubring φ' (M'.polyToF g) hg_R).eval
                      (frobPowK eng.charP fpow (frobPowK eng.charP e_base (a 0))) = 0 := by
                    rwa [frobPowK_add]
                  have hevT := sepDecomp_factor_root_imp_root_gen hchar φ' hg_mon fpow hdvd hg_R hnumT_R hroot'
                  have heq_map : polyMapSubring φ' (M'.polyToF num) hnum_R =
                      polyMapSubring φ' (M'.polyToF numT) hnumT_R := by
                    ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
                    congr 1; exact Subtype.ext (congr_arg (fun P => P.coeff j) hnumT_eq.symm)
                  rw [heq_map]; exact hevT
            · -- Branch 2: `lcBranches`
              rw [concatWithH_mem] at hlc
              obtain ⟨⟨_, bs1⟩, hmem1, hbr1⟩ := hlc
              obtain ⟨rec_br, hrec_mem, heq1⟩ := List.mem_map.mp hmem1
              obtain ⟨_, rfl⟩ := Prod.mk.inj heq1
              rw [concatWithH_mem] at hbr1
              obtain ⟨⟨_, bs2⟩, hmem2, hbr3⟩ := hbr1
              obtain ⟨ref_br, href_mem, heq2⟩ := List.mem_map.mp hmem2
              have hbr4 : br ∈ (restrictFreePolyZero eng recBase df pf ref_br.2.1
                  ref_br.2.2.2.1 ref_br.2.2.2.2
                  (e_base + (if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow))
                  ref_br.2.2.1).2 := by
                have := congr_arg Prod.snd heq2
                dsimp only at this hbr3
                rw [← this] at hbr3; exact hbr3
              have hlc_v : M'.valid (polyLC K' numT) :=
                hnumT_v _ (polyLC_mem_polyTrim M' hnum_v hnum_ne)
              have htail_v : M'.PolyValid numT.dropLast := fun c hc =>
                hnumT_v c (List.mem_of_mem_dropLast hc)
              have hls_v : ∀ u ∈ elemDenoms eng.K₀ B' (polyLC K' numT) ++ extraNZ, M'.valid u := by
                intro u hu; rcases List.mem_append.mp hu with hu1 | hu2
                · exact (elemDenoms_valid hB' _ hlc_v u hu1).1
                · exact hex_v u hu2
              obtain ⟨_, _, F_r, instF_r, M_r, hB_r, hnz_r_wf⟩ := (hrec B' hB' _ hlc_v).1 rec_br hrec_mem
              have hanc_wf : AncestorsWF M₀ [rec_br] := fun a ha => by
                rw [List.mem_singleton.mp ha]; exact ⟨F_r, instF_r, M_r, hB_r, fun v hv => (hnz_r_wf v hv).1⟩
              have href_spec := refineEval2Fuel_spec hrec B' hB' numT.dropLast den
                (elemDenoms eng.K₀ B' (polyLC K' numT) ++ extraNZ) htail_v hden_v hls_v
                (rec_br.1.dim + 1) rec_br.2.1 hB_r [rec_br] hanc_wf
              obtain ⟨_, _, _, F3, instF3, M3, hB3, hnz3_wf, htailD_v, hdenD_v⟩ := href_spec.1 ref_br href_mem
              obtain ⟨R3, φ3, hsp3, hnz3, hev_tailD⟩ :=
                ih_dim pf ref_br.2.1 hB3 ref_br.2.2.2.1 ref_br.2.2.2.2 htailD_v hdenD_v
                  (e_base + (if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow))
                  ref_br.2.2.1 (fun u hu => (hnz3_wf u hu).1) br hbr4 hB'' hchar hsp'' hnz''
              have hanc_imp : ∀ {Ω' : Type} [Field Ω']
                  (_ : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω' eng.charP))
                  {ι₀' : F₀ →+* Ω'} {a' : Fin n → Ω'} {R_r : Subring F_r} {φ_r : R_r →+* Ω'},
                  TowerGenSpec eng.charP ι₀' hB_r a' R_r φ_r →
                  (∀ anc ∈ ([rec_br] : List _),
                    ∀ {F_i : Type} [Field F_i] {M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i}
                      {hB_i : TowerWF M₀ anc.2.1 F_i M_i} {R_i : Subring F_i} {φ_i : R_i →+* Ω'},
                      TowerGenSpec eng.charP ι₀' hB_i a' R_i φ_i →
                      ∀ u ∈ anc.2.2, ∃ hu : M_i.toF u ∈ R_i, φ_i ⟨M_i.toF u, hu⟩ ≠ 0) →
                  ∃ (R_src : Subring F') (φ_src : R_src →+* Ω'),
                    TowerGenSpec eng.charP ι₀' hB' a' R_src φ_src := by
                intro Ω' _ hchar' ι₀' a' R_r φ_r hsp_r hanc_nz'
                have hnz_r := hanc_nz' rec_br (List.mem_cons_self ..) hsp_r
                obtain ⟨R_src, φ_src, hsp_src, _⟩ :=
                  hrecGen B' hB' _ hlc_v rec_br hrec_mem hB_r hchar' hsp_r hnz_r
                exact ⟨R_src, φ_src, hsp_src⟩
              obtain ⟨R', φ', R_sh, φ_sh, hsp', hsp_sh, hiff_sh, hrel_sh,
                ⟨htail_sh_R, htailD_R, htail_map⟩, _, hls_nz, ⟨R_r, φ_r, hsp_r, hanc_nz_r⟩⟩ :=
                refineEval2Fuel_genSound engM hF₀_frob hrec hrecGen B' hB'
                  numT.dropLast den htail_v hden_v _ hls_v (rec_br.1.dim + 1) rec_br.2.1 hB_r
                  [rec_br] hanc_wf hanc_imp ref_br href_mem hB3 hchar hsp3 hnz3
              have hnz_r := hanc_nz_r rec_br (List.mem_cons_self ..) hsp_r
              obtain ⟨R'_lc, φ'_lc, hsp'_lc, hlc_zero⟩ :=
                hrecGen B' hB' _ hlc_v rec_br hrec_mem hB_r hchar hsp_r hnz_r
              obtain ⟨hR_eq, hφ_eq⟩ := TowerGenSpec.det hsp'_lc hsp'
              subst hR_eq; cases hφ_eq
              obtain ⟨hlc_R, hlc_eq0⟩ :=
                hlc_zero (fun d hd => hls_nz d (List.mem_append_left _ hd))
              refine ⟨R'_lc, φ'_lc, hsp', fun u hu => hls_nz u (List.mem_append_right _ hu), ?_⟩
              intro hnum_R
              let M_pow := if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow
              have htail_R : ∀ j, (M'.polyToF numT.dropLast).coeff j ∈ R'_lc :=
                fun j => (hiff_sh _).mp (htail_sh_R j)
              have htail_eval0 : (polyMapSubring φ'_lc (M'.polyToF numT.dropLast) htail_R).eval
                  (frobPowK eng.charP e_base (a 0)) = 0 := by
                have hsh_eval0 : (polyMapSubring φ_sh (M'.polyToF numT.dropLast) htail_sh_R).eval
                    (frobPowK eng.charP M_pow (frobPowK eng.charP e_base (a 0))) = 0 := by
                  rw [htail_map, frobPowK_add]
                  exact hev_tailD htailD_R
                have hmap_frob : polyMapSubring φ_sh (M'.polyToF numT.dropLast) htail_sh_R =
                    (polyMapSubring φ'_lc (M'.polyToF numT.dropLast) htail_R).map
                      (frobPowKHom Ω hchar M_pow) := by
                  ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
                  obtain ⟨h1, heq1⟩ := hrel_sh (htail_R j)
                  exact heq1
                rw [hmap_frob, ← frobPowKHom_apply Ω hchar M_pow, Polynomial.eval_map_apply] at hsh_eval0
                exact (frobPowK_eq_zero_iff hchar M_pow _).mp hsh_eval0
              have hnumT_R : ∀ j, (M'.polyToF numT).coeff j ∈ R'_lc := hnumT_eq.symm ▸ hnum_R
              have hdrop := (polyTrim_dropLast_spec M' hnum_v hnum_ne).2.2.2
              have hpoly_eq : polyMapSubring φ'_lc (M'.polyToF num) hnum_R =
                  polyMapSubring φ'_lc (M'.polyToF numT.dropLast) htail_R := by
                ext j
                rw [polyMapSubring_coeff, polyMapSubring_coeff]
                have hcj : (M'.polyToF num).coeff j = (M'.polyToF numT.dropLast).coeff j +
                    (if j = (M'.polyToF num).natDegree then M'.toF (polyLC K' numT) else 0) := by
                  conv_lhs => rw [← hnumT_eq, hdrop, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
                by_cases hj : j = (M'.polyToF num).natDegree
                · have hsub : (⟨(M'.polyToF num).coeff j, hnum_R j⟩ : R'_lc) =
                      ⟨(M'.polyToF numT.dropLast).coeff j, htail_R j⟩ +
                        ⟨M'.toF (polyLC K' numT), hlc_R⟩ :=
                    Subtype.ext (by change (M'.polyToF num).coeff j = _ + _; rw [hcj, if_pos hj])
                  rw [hsub, map_add, hlc_eq0, add_zero]
                · congr 1
                  exact Subtype.ext (by change (M'.polyToF num).coeff j = _; rw [hcj, if_neg hj, add_zero])
              rw [hpoly_eq]; exact htail_eval0
            · -- Branch 3: `denBranches`
              rw [concatWithH_mem] at hden
              obtain ⟨⟨_, bs1⟩, hmem1, hbr1⟩ := hden
              obtain ⟨d, hd_mem, heq1⟩ := List.mem_map.mp hmem1
              obtain ⟨_, rfl⟩ := Prod.mk.inj heq1
              rw [concatWithH_mem] at hbr1
              obtain ⟨⟨_, bs2⟩, hmem2, hbr3⟩ := hbr1
              obtain ⟨rec_br, hrec_mem, heq2⟩ := List.mem_map.mp hmem2
              obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
              rw [concatWithH_mem] at hbr3
              obtain ⟨⟨_, bs3⟩, hmem3, hbr5⟩ := hbr3
              obtain ⟨ref_br, href_mem, heq3⟩ := List.mem_map.mp hmem3
              have hbr6 : br ∈ (restrictFreePolyZero eng recBase df (ref_br.2.2.2.1.length + 1)
                  ref_br.2.1 ref_br.2.2.2.1 ref_br.2.2.2.2
                  (e_base + (if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow))
                  ref_br.2.2.1).2 := by
                have := congr_arg Prod.snd heq3
                dsimp only at this hbr5
                rw [← this] at hbr5; exact hbr5
              have hd_v : M'.valid d := by
                obtain ⟨⟨g1, fpow1, dm⟩, hmem_ad, hd_in⟩ := List.mem_flatMap.mp hd_mem
                obtain ⟨⟨g, fpow⟩, hfac_mem, hpair⟩ := List.mem_map.mp hmem_ad
                simp only [Prod.mk.injEq] at hpair
                obtain ⟨rfl, rfl, rfl⟩ := hpair
                have hsep_spec := sepDecompTower_spec engM hB' hnumT_v hnumT_ne
                obtain ⟨hg_v, hg_mon, _, _⟩ := hsep_spec.1 (g, fpow) hfac_mem
                have hdm_v : M'.PolyValid (polyMod K' (polyFrobPow K' eng.charP fpow den) g) :=
                  (M'.polyMod_spec (polyFrobPow_spec M' eng.charP fpow hden_v).1 hg_v hg_mon.ne_zero).1
                rcases List.mem_append.mp hd_in with hd1 | hd2
                · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hd1
                  exact (elemDenoms_valid hB' c (hg_v c hc) d hd').1
                · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hd2
                  exact (elemDenoms_valid hB' c (hdm_v c hc) d hd').1
              obtain ⟨_, _, F_r, instF_r, M_r, hB_r, hnz_r_wf⟩ := (hrec B' hB' d hd_v).1 rec_br hrec_mem
              have hanc_wf : AncestorsWF M₀ [rec_br] := fun a ha => by
                rw [List.mem_singleton.mp ha]; exact ⟨F_r, instF_r, M_r, hB_r, fun v hv => (hnz_r_wf v hv).1⟩
              have href_spec := refineEval2Fuel_spec hrec B' hB' numT den extraNZ hnumT_v hden_v hex_v
                (rec_br.1.dim + 1) rec_br.2.1 hB_r [rec_br] hanc_wf
              obtain ⟨_, _, _, F3, instF3, M3, hB3, hnz3_wf, hnumD_v, hdenD_v⟩ := href_spec.1 ref_br href_mem
              obtain ⟨R3, φ3, hsp3, hnz3, hev_numD⟩ :=
                ih_dim (ref_br.2.2.2.1.length + 1) ref_br.2.1 hB3 ref_br.2.2.2.1 ref_br.2.2.2.2
                  hnumD_v hdenD_v (e_base + (if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow))
                  ref_br.2.2.1 (fun u hu => (hnz3_wf u hu).1) br hbr6 hB'' hchar hsp'' hnz''
              have hanc_imp : ∀ {Ω' : Type} [Field Ω']
                  (_ : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω' eng.charP))
                  {ι₀' : F₀ →+* Ω'} {a' : Fin n → Ω'} {R_r : Subring F_r} {φ_r : R_r →+* Ω'},
                  TowerGenSpec eng.charP ι₀' hB_r a' R_r φ_r →
                  (∀ anc ∈ ([rec_br] : List _),
                    ∀ {F_i : Type} [Field F_i] {M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i}
                      {hB_i : TowerWF M₀ anc.2.1 F_i M_i} {R_i : Subring F_i} {φ_i : R_i →+* Ω'},
                      TowerGenSpec eng.charP ι₀' hB_i a' R_i φ_i →
                      ∀ u ∈ anc.2.2, ∃ hu : M_i.toF u ∈ R_i, φ_i ⟨M_i.toF u, hu⟩ ≠ 0) →
                  ∃ (R_src : Subring F') (φ_src : R_src →+* Ω'),
                    TowerGenSpec eng.charP ι₀' hB' a' R_src φ_src := by
                intro Ω' _ hchar' ι₀' a' R_r φ_r hsp_r hanc_nz'
                have hnz_r := hanc_nz' rec_br (List.mem_cons_self ..) hsp_r
                obtain ⟨R_src, φ_src, hsp_src, _⟩ :=
                  hrecGen B' hB' d hd_v rec_br hrec_mem hB_r hchar' hsp_r hnz_r
                exact ⟨R_src, φ_src, hsp_src⟩
              obtain ⟨R', φ', R_sh, φ_sh, hsp', hsp_sh, hiff_sh, hrel_sh,
                ⟨hnumT_sh_R, hnumD_R, hnumT_map⟩, _, hex_nz, _⟩ :=
                refineEval2Fuel_genSound engM hF₀_frob hrec hrecGen B' hB'
                  numT den hnumT_v hden_v extraNZ hex_v (rec_br.1.dim + 1) rec_br.2.1 hB_r
                  [rec_br] hanc_wf hanc_imp ref_br href_mem hB3 hchar hsp3 hnz3
              refine ⟨R', φ', hsp', hex_nz, ?_⟩
              intro hnum_R
              let M_pow := if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow
              have hnumT_R : ∀ j, (M'.polyToF numT).coeff j ∈ R' := hnumT_eq.symm ▸ hnum_R
              have hsh_eval0 : (polyMapSubring φ_sh (M'.polyToF numT) hnumT_sh_R).eval
                  (frobPowK eng.charP M_pow (frobPowK eng.charP e_base (a 0))) = 0 := by
                rw [hnumT_map, frobPowK_add]
                exact hev_numD hnumD_R
              have hmap_frob : polyMapSubring φ_sh (M'.polyToF numT) hnumT_sh_R =
                  (polyMapSubring φ' (M'.polyToF numT) hnumT_R).map (frobPowKHom Ω hchar M_pow) := by
                ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
                obtain ⟨_, heq1⟩ := hrel_sh (hnumT_R j)
                exact heq1
              rw [hmap_frob, ← frobPowKHom_apply Ω hchar M_pow, Polynomial.eval_map_apply] at hsh_eval0
              have hevT := (frobPowK_eq_zero_iff hchar M_pow _).mp hsh_eval0
              have heq_map : polyMapSubring φ' (M'.polyToF num) hnum_R =
                  polyMapSubring φ' (M'.polyToF numT) hnumT_R := by
                ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
                congr 1; exact Subtype.ext (congr_arg (fun P => P.coeff j) hnumT_eq.symm)
              rw [heq_map]; exact hevT

lemma refineEval2Fuel_polyDenoms1_sub {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀) {n : ℕ}
    {recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))}
    (hrec : RecBaseSpec engM recBase)
    {s_src : TowerShape n} (B_src : BaseTower α₀ s_src)
    {F_src : Type} [Field F_src] {M_src : CompFieldModel (B_src.field eng.K₀) F_src}
    (hB_src : TowerWF M₀ B_src F_src M_src)
    (p₁ p₂ : Poly (s_src.Elem α₀)) (hp₁_v : M_src.PolyValid p₁) (hp₂_v : M_src.PolyValid p₂)
    (ls : List (s_src.Elem α₀)) (hls_v : ∀ u ∈ ls, M_src.valid u) :
    ∀ (dimFuel : ℕ) {s_dst : TowerShape n} (B_dst : BaseTower α₀ s_dst)
      {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
      (_hB_dst : TowerWF M₀ B_dst F_dst M_dst)
      (ancestors : List (Σ s : TowerShape n, BaseTower α₀ s × List (s.Elem α₀))),
      AncestorsWF M₀ ancestors →
      ∀ br ∈ (refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B_dst ancestors).2,
        ∀ {F_br : Type} [Field F_br] {M_br : CompFieldModel (br.2.1.field eng.K₀) F_br}
          (_hB_br : TowerWF M₀ br.2.1 F_br M_br),
          ∀ d ∈ polyDenoms eng.K₀ br.2.1 br.2.2.2.1, d ∈ br.2.2.1 := by
  intro dimFuel
  induction dimFuel with
  | zero =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors hanc_wf br hbr
      simp [refineEval2Fuel] at hbr
  | succ df ih =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors hanc_wf br hbr F_br _ M_br hB_br d hd
      simp only [refineEval2Fuel] at hbr
      cases hp1_ev : evalPolyInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) p₁ with
      | none => rw [hp1_ev] at hbr; simp at hbr
      | some p1_res =>
          rcases p1_res with ⟨p₁D, d1⟩
          rw [hp1_ev] at hbr
          cases hp2_ev : evalPolyInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) p₂ with
          | none => rw [hp2_ev] at hbr; simp at hbr
          | some p2_res =>
              rcases p2_res with ⟨p₂D, d2⟩
              rw [hp2_ev] at hbr
              cases hls_ev : evalListInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) ls with
              | none => rw [hls_ev] at hbr; simp at hbr
              | some ls_res =>
                  rcases ls_res with ⟨lsD, d3⟩
                  rw [hls_ev] at hbr
                  cases hanc_ev : evalAncestorsNZ eng B_dst ancestors with
                  | none => rw [hanc_ev] at hbr; simp at hbr
                  | some anc_res =>
                      rcases anc_res with ⟨ancD, d4⟩
                      rw [hanc_ev] at hbr
                      dsimp only at hbr
                      split_ifs at hbr with hzero
                      · simp at hbr
                      · rcases List.mem_cons.mp hbr with rfl | hbad
                        · obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_dst hB_br
                          cases hinst; cases hM
                          have hp1D_v := (evalPolyInTower_valid_wf hB_dst hB_src
                            (varsForSrc_valid eng.charP B_src hB_dst) hp₁_v hp1_ev).1
                          obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hd
                          have ⟨hd_v, hd_ne⟩ := elemDenoms_valid hB_dst c (hp1D_v c hc) d hd'
                          have hnz_b : !(B_dst.field eng.K₀).isZero d = true := by
                            rw [Bool.not_eq_true', Bool.eq_false_iff]
                            exact mt (M_dst.isZero_iff hd_v).mp hd_ne
                          exact List.mem_append_left _ (List.mem_filter.mpr
                            ⟨List.mem_append_left _ (List.mem_append_left _ hd), hnz_b⟩)
                        · rw [concatWithH_mem] at hbad
                          obtain ⟨⟨_, bs1⟩, hmem1, hbr1⟩ := hbad
                          obtain ⟨d0, hd_mem, heq1⟩ := List.mem_map.mp hmem1
                          have hbr2 : br ∈ (concatWithH <|
                              (recBase B_dst d0).2.map fun ⟨s'', B'', nz''⟩ =>
                                refineEval2Fuel eng recBase B_src p₁ p₂ ls df B''
                                  (⟨s'', B'', nz''⟩ :: ancestors)).2 := by
                            have := congr_arg Prod.snd heq1; exact this ▸ hbr1
                          rw [concatWithH_mem] at hbr2
                          obtain ⟨⟨_, bs2⟩, hmem2, hbr3⟩ := hbr2
                          obtain ⟨rec_br, hrec_mem, heq2⟩ := List.mem_map.mp hmem2
                          have hbr4 : br ∈ (refineEval2Fuel eng recBase B_src p₁ p₂ ls df
                              rec_br.2.1 (rec_br :: ancestors)).2 := by
                            have := congr_arg Prod.snd heq2; exact this ▸ hbr3
                          have hd_v : M_dst.valid d0 := by
                            have hd_mem' := (List.mem_filter.mp hd_mem).1
                            have hp1D_v := (evalPolyInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hp₁_v hp1_ev).1
                            have hp2D_v := (evalPolyInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hp₂_v hp2_ev).1
                            have hlsD_v := (evalListInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hls_v hls_ev).1
                            have hancD_v := evalAncestorsNZ_valid_wf (eng := eng) hB_dst hanc_wf hanc_ev
                            have hd1_v := (evalPolyInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hp₁_v hp1_ev).2
                            have hd2_v := (evalPolyInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hp₂_v hp2_ev).2
                            have hd3_v := (evalListInTower_valid_wf hB_dst hB_src
                              (varsForSrc_valid eng.charP B_src hB_dst) hls_v hls_ev).2
                            simp only [List.mem_append, List.mem_flatMap, polyDenoms] at hd_mem'
                            rcases hd_mem' with (⟨c, hc, hd'⟩ | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩
                            · exact (elemDenoms_valid hB_dst c (hp1D_v c hc) d0 hd').1
                            · exact (elemDenoms_valid hB_dst c (hp2D_v c hc) d0 hd').1
                            · have hc_v : M_dst.valid c := by
                                rcases hc with ((((h | h) | h) | h) | h) | h
                                · exact hancD_v.1 c h
                                · exact hlsD_v c h
                                · exact (hd1_v c h).1
                                · exact (hd2_v c h).1
                                · exact (hd3_v c h).1
                                · exact (hancD_v.2 c h).1
                              exact (elemDenoms_valid hB_dst c hc_v d0 hd').1
                          obtain ⟨_, _, F'', instF'', M'', hB'', hnz''_wf⟩ :=
                            (hrec B_dst hB_dst d0 hd_v).1 rec_br hrec_mem
                          exact ih rec_br.2.1 hB'' (rec_br :: ancestors)
                            (fun a ha => (List.mem_cons.mp ha).elim
                              (fun h => h ▸ ⟨F'', instF'', M'', hB'', fun v hv => (hnz''_wf v hv).1⟩) (hanc_wf a))
                            br hbr4 hB_br d hd

lemma restrictAlgPolyZero_genSound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x) {n : ℕ}
    {recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))}
    (hrec : RecBaseSpec engM recBase) (hrecGen : RecBaseGenSpec engM hF₀_frob recBase) :
    ∀ (dimFuel : ℕ) {s' : TowerShape n} (B' : BaseTower α₀ s')
      {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
      (_hB' : TowerWF M₀ B' F' M')
      (g e : Poly (s'.Elem α₀)) (_hg_v : M'.PolyValid g) (_hg_mon : (M'.polyToF g).Monic)
      (_hg_deg : 0 < (M'.polyToF g).natDegree) (_he_v : M'.PolyValid e)
      (e_base : ℕ) (extraNZ : List (s'.Elem α₀)) (_hex_v : ∀ u ∈ extraNZ, M'.valid u)
      (_hgDens_sub : ∀ d ∈ polyDenoms eng.K₀ B' g, d ∈ extraNZ),
      ∀ br ∈ (restrictAlgPolyZero eng recBase dimFuel B' g e e_base extraNZ).2,
        ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
          (hB'' : TowerWF M₀ br.2.1 F'' M'')
          {Ω : Type} [Field Ω] (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
          {ι₀ : F₀ →+* Ω} {a : Fin (n + 1) → Ω} {R'' : Subring F''} {φ'' : R'' →+* Ω},
          TowerGenSpec eng.charP ι₀ hB'' a R'' φ'' →
          (∀ v ∈ br.2.2, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
          ∃ (R' : Subring F') (φ' : R' →+* Ω),
            TowerGenSpec eng.charP ι₀ _hB' (a ∘ Fin.succ) R' φ' ∧
            (∀ u ∈ extraNZ, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) ∧
            (∃ hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R',
              (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP e_base (a 0)) = 0) ∧
            ∀ (he_R : ∀ j, (M'.polyToF e).coeff j ∈ R'),
              (polyMapSubring φ' (M'.polyToF e) he_R).eval (frobPowK eng.charP e_base (a 0)) = 0 := by
  intro dimFuel
  induction dimFuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ br hbr; simp [restrictAlgPolyZero] at hbr
  | succ df ih =>
      intro s' B' F' _ M' hB' g e hg_v hg_mon hg_deg he_v e_base extraNZ hex_v hgDens_sub br hbr
        F'' _ M'' hB'' Ω _ hchar ι₀ a R'' φ'' hsp'' hnz''
      let K' := B'.field eng.K₀
      have hgcd_spec := M'.polyExtGcd_spec hg_v he_v
      rcases hgcd_eq : polyExtGcd K' g e with ⟨h, u, v⟩
      rw [hgcd_eq] at hgcd_spec
      rcases hgcd_spec with ⟨hh_v, hu_v, hv_v, hbez, hh_dvd_g, hh_dvd_e, hh_univ, hh_mon_imp⟩
      have hh_ne0 : M'.polyToF h ≠ 0 := fun h0 => by
        rw [h0, zero_dvd_iff] at hh_dvd_g; exact hg_mon.ne_zero hh_dvd_g
      have hh_mon : (M'.polyToF h).Monic := hh_mon_imp (Or.inl hg_mon.ne_zero)
      have hrec_branch : ∀ (cands : List (s'.Elem α₀)), (∀ d ∈ cands, M'.valid d) →
          br ∈ (concatWithH <| cands.map fun d =>
            let (hRecD, recDs) := recBase B' d
            let (hSub, subBranches) := concatWithH <| recDs.map fun rec_br =>
              let (hRef, refs) := refineEval2Fuel eng recBase B' g e extraNZ
                (rec_br.1.dim + 1) rec_br.2.1 [rec_br]
              let (hSub2, subBrs2) := concatWithH <| refs.map fun ⟨_, B''', nz''', gD, eD⟩ =>
                let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                restrictAlgPolyZero eng recBase df B''' gD eD (e_base + M''') nz'''
              (max hRef hSub2, subBrs2)
            (max hRecD hSub, subBranches)).2 →
          ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
            (hB'' : TowerWF M₀ br.2.1 F'' M'')
            {Ω : Type} [Field Ω] (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
            {ι₀ : F₀ →+* Ω} {a : Fin (n + 1) → Ω} {R'' : Subring F''} {φ'' : R'' →+* Ω},
            TowerGenSpec eng.charP ι₀ hB'' a R'' φ'' →
            (∀ v ∈ br.2.2, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
            ∃ (R' : Subring F') (φ' : R' →+* Ω),
              TowerGenSpec eng.charP ι₀ hB' (a ∘ Fin.succ) R' φ' ∧
              (∀ u ∈ extraNZ, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) ∧
              (∃ hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R',
                (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP e_base (a 0)) = 0) ∧
              ∀ (he_R : ∀ j, (M'.polyToF e).coeff j ∈ R'),
                (polyMapSubring φ' (M'.polyToF e) he_R).eval (frobPowK eng.charP e_base (a 0)) = 0 := by
        intro cands hcands_v hbr_c
        rw [concatWithH_mem] at hbr_c
        obtain ⟨⟨_, bs1⟩, hmem1, hbr1⟩ := hbr_c
        obtain ⟨d, hd_mem, heq1⟩ := List.mem_map.mp hmem1
        have hbr2 : br ∈ (concatWithH <| (recBase B' d).2.map fun rec_br =>
            let (hRef, refs) := refineEval2Fuel eng recBase B' g e extraNZ
              (rec_br.1.dim + 1) rec_br.2.1 [rec_br]
            let (hSub2, subBrs2) := concatWithH <| refs.map fun ⟨_, B''', nz''', gD, eD⟩ =>
              let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
              restrictAlgPolyZero eng recBase df B''' gD eD (e_base + M''') nz'''
            (max hRef hSub2, subBrs2)).2 := by
          have := congr_arg Prod.snd heq1; exact this ▸ hbr1
        rw [concatWithH_mem] at hbr2
        obtain ⟨⟨_, bs2⟩, hmem2, hbr3⟩ := hbr2
        obtain ⟨rec_br, hrec_mem, heq2⟩ := List.mem_map.mp hmem2
        have hbr4 : br ∈ (concatWithH <| (refineEval2Fuel eng recBase B' g e extraNZ
            (rec_br.1.dim + 1) rec_br.2.1 [rec_br]).2.map fun ⟨_, B''', nz''', gD, eD⟩ =>
              let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
              restrictAlgPolyZero eng recBase df B''' gD eD (e_base + M''') nz''').2 := by
          have := congr_arg Prod.snd heq2; exact this ▸ hbr3
        rw [concatWithH_mem] at hbr4
        obtain ⟨⟨_, bs3⟩, hmem3, hbr5⟩ := hbr4
        obtain ⟨ref_br, href_mem, heq3⟩ := List.mem_map.mp hmem3
        have hbr6 : br ∈ (restrictAlgPolyZero eng recBase df ref_br.2.1
            ref_br.2.2.2.1 ref_br.2.2.2.2
            (e_base + (if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow))
            ref_br.2.2.1).2 := by
          have := congr_arg Prod.snd heq3; exact this ▸ hbr5
        have hd_v := hcands_v d hd_mem
        obtain ⟨_, _, F_r, instF_r, M_r, hB_r, hnz_r_wf⟩ := (hrec B' hB' d hd_v).1 rec_br hrec_mem
        have hanc_wf : AncestorsWF M₀ [rec_br] := fun a ha => by
          rw [List.mem_singleton.mp ha]; exact ⟨F_r, instF_r, M_r, hB_r, fun v hv => (hnz_r_wf v hv).1⟩
        have href_spec := refineEval2Fuel_spec hrec B' hB' g e extraNZ hg_v he_v hex_v
          (rec_br.1.dim + 1) rec_br.2.1 hB_r [rec_br] hanc_wf
        obtain ⟨_, _, _, F3, instF3, M3, hB3, hnz3_wf, hgD_v, heD_v⟩ := href_spec.1 ref_br href_mem
        -- Show `M3.polyToF gD` is monic of degree `> 0` (using `towerGenSpec_self` on `B3`!):
        have hanc_imp : ∀ {Ω' : Type} [Field Ω']
            (_ : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω' eng.charP))
            {ι₀' : F₀ →+* Ω'} {a' : Fin n → Ω'} {R_r : Subring F_r} {φ_r : R_r →+* Ω'},
            TowerGenSpec eng.charP ι₀' hB_r a' R_r φ_r →
            (∀ anc ∈ ([rec_br] : List _),
              ∀ {F_i : Type} [Field F_i] {M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i}
                {hB_i : TowerWF M₀ anc.2.1 F_i M_i} {R_i : Subring F_i} {φ_i : R_i →+* Ω'},
                TowerGenSpec eng.charP ι₀' hB_i a' R_i φ_i →
                ∀ u ∈ anc.2.2, ∃ hu : M_i.toF u ∈ R_i, φ_i ⟨M_i.toF u, hu⟩ ≠ 0) →
            ∃ (R_src : Subring F') (φ_src : R_src →+* Ω'),
              TowerGenSpec eng.charP ι₀' hB' a' R_src φ_src := by
          intro Ω' _ hchar' ι₀' a' R_r φ_r hsp_r hanc_nz'
          have hnz_r := hanc_nz' rec_br (List.mem_cons_self ..) hsp_r
          obtain ⟨R_src, φ_src, hsp_src, _⟩ :=
            hrecGen B' hB' d hd_v rec_br hrec_mem hB_r hchar' hsp_r hnz_r
          exact ⟨R_src, φ_src, hsp_src⟩
        -- Prove `M3.polyToF gD` is monic of degree `= (M'.polyToF g).natDegree > 0`:
        have hgD_mon_deg : (M3.polyToF ref_br.2.2.2.1).Monic ∧ 0 < (M3.polyToF ref_br.2.2.2.1).natDegree := by
          let Ω3 := AlgebraicClosure F3
          have hchar3 : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω3 eng.charP) := by
            rcases engM.charP_spec with ⟨h0, _⟩ | ⟨hp_pr, hcp0, _⟩
            · exact Or.inl h0
            · right; refine ⟨hp_pr, ?_⟩
              obtain ⟨ι₀_3, _, _, _, _, _, _, _⟩ :=
                towerGenSpec_self (p := 0) hB3 Ω3 (Or.inl rfl) (algebraMap F3 Ω3)
              exact (RingHom.charP_iff_charP ι₀_3 eng.charP).mp hcp0
          obtain ⟨ι₀_3, a3, R3_self, φ3_self, _, hsp3_self, _, hsurj3⟩ :=
            towerGenSpec_self (p := eng.charP) hB3 Ω3 hchar3 (algebraMap F3 Ω3)
          have hnz3_self : ∀ u ∈ ref_br.2.2.1, ∃ hu : M3.toF u ∈ R3_self, φ3_self ⟨M3.toF u, hu⟩ ≠ 0 := by
            intro u hu
            obtain ⟨hu_R, hu_eq⟩ := hsurj3 (M3.toF u)
            refine ⟨hu_R, ?_⟩
            rw [hu_eq]
            exact mt (fun h => (algebraMap F3 Ω3).injective (h.trans (map_zero _).symm)) (hnz3_wf u hu).2
          obtain ⟨R'_3, φ'_3, R_sh3, φ_sh3, _, _, _, _, ⟨hg_sh3, hgD_3, hg_map3⟩, _, _, _⟩ :=
            refineEval2Fuel_genSound engM hF₀_frob hrec hrecGen B' hB' g e hg_v he_v extraNZ hex_v
              (rec_br.1.dim + 1) rec_br.2.1 hB_r [rec_br] hanc_wf hanc_imp ref_br href_mem hB3 hchar3
              hsp3_self hnz3_self
          have hgD_map_alg : polyMapSubring φ3_self (M3.polyToF ref_br.2.2.2.1) hgD_3 =
              (M3.polyToF ref_br.2.2.2.1).map (algebraMap F3 Ω3) := by
            ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]; exact (hsurj3 _).2
          have hg_sh_mon : (polyMapSubring φ_sh3 (M'.polyToF g) hg_sh3).Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff]
            have hdeg_sh : (polyMapSubring φ_sh3 (M'.polyToF g) hg_sh3).natDegree = (M'.polyToF g).natDegree := by
              apply le_antisymm
              · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
                  rw [polyMapSubring_coeff,
                    show (⟨(M'.polyToF g).coeff j, hg_sh3 j⟩ : R_sh3) = 0 from
                      Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hj), map_zero]
              · exact Polynomial.le_natDegree_of_ne_zero (by
                  rw [polyMapSubring_coeff,
                    show (⟨(M'.polyToF g).coeff (M'.polyToF g).natDegree, hg_sh3 _⟩ : R_sh3) = 1 from
                      Subtype.ext hg_mon.leadingCoeff, map_one]; exact one_ne_zero)
            rw [hdeg_sh, polyMapSubring_coeff,
              show (⟨(M'.polyToF g).coeff (M'.polyToF g).natDegree, hg_sh3 _⟩ : R_sh3) = 1 from
                Subtype.ext hg_mon.leadingCoeff, map_one]
          rw [hg_map3, hgD_map_alg] at hg_sh_mon
          have hgD_mon : (M3.polyToF ref_br.2.2.2.1).Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff]
            apply (algebraMap F3 Ω3).injective
            rw [map_one, ← Polynomial.coeff_map,
              ← Polynomial.natDegree_map_eq_of_injective (algebraMap F3 Ω3).injective]
            exact hg_sh_mon.leadingCoeff
          have hgD_deg : (M3.polyToF ref_br.2.2.2.1).natDegree = (M'.polyToF g).natDegree := by
            rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F3 Ω3).injective,
              ← hgD_map_alg, ← hg_map3]
            apply le_antisymm
            · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
                rw [polyMapSubring_coeff,
                  show (⟨(M'.polyToF g).coeff j, hg_sh3 j⟩ : R_sh3) = 0 from
                    Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hj), map_zero]
            · exact Polynomial.le_natDegree_of_ne_zero (by
                rw [polyMapSubring_coeff,
                  show (⟨(M'.polyToF g).coeff (M'.polyToF g).natDegree, hg_sh3 _⟩ : R_sh3) = 1 from
                    Subtype.ext hg_mon.leadingCoeff, map_one]; exact one_ne_zero)
          exact ⟨hgD_mon, hgD_deg.symm ▸ hg_deg⟩
        have hgD_dens_sub : ∀ d ∈ polyDenoms eng.K₀ ref_br.2.1 ref_br.2.2.2.1, d ∈ ref_br.2.2.1 :=
          refineEval2Fuel_polyDenoms1_sub engM hrec B' hB' g e hg_v he_v extraNZ hex_v
            (rec_br.1.dim + 1) rec_br.2.1 hB_r [rec_br] hanc_wf ref_br href_mem hB3
        intro F'' _ M'' hB'' Ω _ hchar ι₀ a R'' φ'' hsp'' hnz''
        obtain ⟨R3, φ3, hsp3, hnz3, ⟨hgD_R, hgD_root⟩, hev_eD⟩ :=
          ih ref_br.2.1 hB3 ref_br.2.2.2.1 ref_br.2.2.2.2 hgD_v hgD_mon_deg.1 hgD_mon_deg.2 heD_v
            (e_base + (if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow))
            ref_br.2.2.1 (fun u hu => (hnz3_wf u hu).1) hgD_dens_sub br hbr6 hB'' hchar hsp'' hnz''
        obtain ⟨R', φ', R_sh, φ_sh, hsp', hsp_sh, hiff_sh, hrel_sh,
          ⟨hg_sh_R, hgD_R', hg_map⟩, ⟨he_sh_R, heD_R, he_map⟩, hex_nz, _⟩ :=
          refineEval2Fuel_genSound engM hF₀_frob hrec hrecGen B' hB' g e hg_v he_v extraNZ hex_v
            (rec_br.1.dim + 1) rec_br.2.1 hB_r [rec_br] hanc_wf hanc_imp ref_br href_mem hB3 hchar hsp3 hnz3
        let M_pow := if eng.charP == 0 then 0 else ref_br.2.1.maxFrobPow
        have hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R' := fun j => (hiff_sh _).mp (hg_sh_R j)
        refine ⟨R', φ', hsp', hex_nz, ⟨hg_R, ?_⟩, ?_⟩
        · have hsh0 : (polyMapSubring φ_sh (M'.polyToF g) hg_sh_R).eval
              (frobPowK eng.charP M_pow (frobPowK eng.charP e_base (a 0))) = 0 := by
            rw [hg_map, frobPowK_add, polyMapSubring_proof_irrel φ3 _ hgD_R' hgD_R]
            exact hgD_root
          have hmap_frob : polyMapSubring φ_sh (M'.polyToF g) hg_sh_R =
              (polyMapSubring φ' (M'.polyToF g) hg_R).map (frobPowKHom Ω hchar M_pow) := by
            ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
            exact (hrel_sh (hg_R j)).2
          rw [hmap_frob, ← frobPowKHom_apply Ω hchar M_pow, Polynomial.eval_map_apply] at hsh0
          exact (frobPowK_eq_zero_iff hchar M_pow _).mp hsh0
        · intro he_R
          have hsh0 : (polyMapSubring φ_sh (M'.polyToF e) he_sh_R).eval
              (frobPowK eng.charP M_pow (frobPowK eng.charP e_base (a 0))) = 0 := by
            rw [he_map, frobPowK_add]
            exact hev_eD heD_R
          have hmap_frob : polyMapSubring φ_sh (M'.polyToF e) he_sh_R =
              (polyMapSubring φ' (M'.polyToF e) he_R).map (frobPowKHom Ω hchar M_pow) := by
            ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
            exact (hrel_sh (he_R j)).2
          rw [hmap_frob, ← frobPowKHom_apply Ω hchar M_pow, Polynomial.eval_map_apply] at hsh0
          exact (frobPowK_eq_zero_iff hchar M_pow _).mp hsh0
      dsimp only [restrictAlgPolyZero] at hbr
      rw [hgcd_eq] at hbr
      dsimp only at hbr
      by_cases hdeg0 : (polyDeg (B'.field eng.K₀) h == 0) = true
      · simp only [hdeg0, ↓reduceIte] at hbr
        exact hrec_branch (polyResultant K' g e :: elemDenoms eng.K₀ B' (polyResultant K' g e))
          (fun d hd => by
            have hr_v := (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hg_v he_v).1
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hr_v
            · exact (elemDenoms_valid hB' _ hr_v d hd').1)
          hbr hB'' hchar hsp'' hnz''
      · simp only [hdeg0, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hbr
        rcases hbr with hmain | hden
        · obtain ⟨⟨g', fpow⟩, hfac_mem, hbr_eq⟩ := List.mem_map.mp hmain
          subst hbr_eq
          have hsep_spec := sepDecompTower_spec engM hB' hh_v hh_ne0
          obtain ⟨hg'_v, hg'_mon, hg'_irred, hg'_sep⟩ := hsep_spec.1 (g', fpow) hfac_mem
          haveI : Fact (Irreducible (M'.polyToF g')) := ⟨hg'_irred⟩
          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB''
            (TowerWF.alg hB' hg'_v hg'_mon hg'_irred hg'_sep (e_base + fpow))
          cases hinst; cases hM
          obtain ⟨R', φ', hg'_R, hroot', hsp', hR_eq, hφ_eq⟩ :=
            towerGenSpec_alg_inv (hg_mon := hg'_mon) (hg_irred := hg'_irred) (hg_sep := hg'_sep) hsp''
          cases hR_eq; cases hφ_eq
          have hex_nz : ∀ x ∈ extraNZ, ∃ hx : M'.toF x ∈ R', φ' ⟨M'.toF x, hx⟩ ≠ 0 := by
            intro x hx
            obtain ⟨hv, hne⟩ := hnz'' (B'.liftAlg eng.K₀ x)
              (List.mem_map.mpr ⟨x, List.mem_append_right _ hx, rfl⟩)
            have hxeq : (M'.extFieldModel g' hg'_v).toF (B'.liftAlg eng.K₀ x) =
                AdjoinRoot.of (M'.polyToF g') (M'.toF x) := by
              change AdjoinRoot.mk (M'.polyToF g') (M'.polyToF (polyC (B'.field eng.K₀) x)) = _
              rw [M'.polyToF_C (hex_v x hx), AdjoinRoot.mk_C]
            let ψ := adjoinRootSpecHom φ' hg'_mon hg'_R hroot'
            have hof_mem : AdjoinRoot.of (M'.polyToF g') (M'.toF x) ∈ specLocSubring ψ := hxeq ▸ hv
            have hof_ne : specLocHom ψ ⟨AdjoinRoot.of (M'.polyToF g') (M'.toF x), hof_mem⟩ ≠ 0 := by
              have hs : (⟨AdjoinRoot.of (M'.polyToF g') (M'.toF x), hof_mem⟩ : specLocSubring ψ) =
                  ⟨(M'.extFieldModel g' hg'_v).toF (B'.liftAlg eng.K₀ x), hv⟩ := Subtype.ext hxeq.symm
              rw [hs]; exact hne
            exact adjoinRootSpecSubring_of_extract φ' hsp'.inv_mem hg'_mon hg'_R hroot' hof_mem hof_ne
          have hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R' := by
            intro j; rw [M'.polyToF_coeff]
            by_cases hj : j < g.length
            · rw [List.getElem?_eq_getElem hj]
              exact hsp'.mem_of_elemDenoms _ (hg_v _ (List.getElem_mem hj)) (fun d hd =>
                hex_nz d (hgDens_sub d (List.mem_flatMap.mpr ⟨g[j], List.getElem_mem hj, hd⟩)))
            · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
          have hdvd_h : (M'.polyToF g').comp
              (Polynomial.X ^ (if eng.charP = 0 then 1 else eng.charP ^ fpow)) ∣ M'.polyToF h :=
            hsep_spec.2.1 (g', fpow) hfac_mem
          have hroot'' : (polyMapSubring φ' (M'.polyToF g') hg'_R).eval
              (frobPowK eng.charP fpow (frobPowK eng.charP e_base (a 0))) = 0 := by
            rwa [frobPowK_add]
          refine ⟨R', φ', hsp', hex_nz, ⟨hg_R, ?_⟩, ?_⟩
          · exact sepDecomp_factor_root_imp_root_gen hchar φ' hg'_mon fpow
              (dvd_trans hdvd_h hh_dvd_g) hg'_R hg_R hroot''
          · intro he_R
            exact sepDecomp_factor_root_imp_root_gen hchar φ' hg'_mon fpow
              (dvd_trans hdvd_h hh_dvd_e) hg'_R he_R hroot''
        · exact hrec_branch _ (fun d hd => by
            simp only [List.mem_append, List.mem_flatMap, polyDenoms] at hd
            rcases hd with (((⟨c, hc, hd'⟩ | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨⟨g', fpow⟩, hfac_mem, c, hc, hd'⟩)
            · exact (elemDenoms_valid hB' c (hh_v c hc) d hd').1
            · exact (elemDenoms_valid hB' c (hu_v c hc) d hd').1
            · exact (elemDenoms_valid hB' c (hv_v c hc) d hd').1
            · have hsep_spec := sepDecompTower_spec engM hB' hh_v hh_ne0
              exact (elemDenoms_valid hB' c ((hsep_spec.1 (g', fpow) hfac_mem).1 c hc) d hd').1)
            hden hB'' hchar hsp'' hnz''

/-- Generic-point soundness of `restrictBaseTowerZero` for all heights `n`. -/
lemma restrictBaseTowerZero_genSound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x) :
    ∀ n : ℕ, RecBaseGenSpec engM hF₀_frob (restrictBaseTowerZero eng (n := n)) := by
  intro n
  induction n with
  | zero =>
      intro s B F _ M hB u hu_v br hbr F'' _ M'' hB'' Ω _ hchar ι₀ a R'' φ'' hsp'' _
      cases B with
      | base =>
          cases hB
          simp only [restrictBaseTowerZero] at hbr
          split_ifs at hbr with hzero
          · simp only [List.mem_singleton] at hbr
            subst hbr
            cases hB''
            cases hsp''
            refine ⟨⊤, ι₀.comp (⊤ : Subring F₀).subtype, TowerGenSpec.base a, fun _ => ?_⟩
            have hu0 : M₀.toF u = 0 := (M₀.isZero_iff hu_v).mp hzero
            exact ⟨trivial, by rw [show (⟨M₀.toF u, trivial⟩ : (⊤ : Subring F₀)) = 0 from Subtype.ext hu0, map_zero]⟩
          · simp at hbr
  | succ k ih =>
      intro s B F _ M hB u hu_v br hbr
      cases hB with
      | @free _ s' B' F' _ M' hB' =>
          simp only [restrictBaseTowerZero] at hbr
          let K' := B'.field eng.K₀
          let numT := polyTrim K' u.num
          have hnumT_v : M'.PolyValid numT := M'.polyValid_trim hu_v.1
          have hnumT_eq : M'.polyToF numT = M'.polyToF u.num := M'.polyToF_trim hu_v.1
          intro F'' _ M'' hB'' Ω _ hchar ι₀ a R'' φ'' hsp'' hnz''
          obtain ⟨R', φ', hsp', _, hev_numT⟩ :=
            restrictFreePolyZero_genSound engM hF₀_frob (restrictBaseTowerZero_spec engM k) ih
              (s'.dim + 1) (numT.length + 1) B' hB' numT u.den hnumT_v hu_v.2.1 0 []
              (fun _ h => nomatch h) br hbr hB'' hchar hsp'' hnz''
          refine ⟨ratFuncSpecSubring φ' (a 0), ratFuncSpecHom φ' (a 0), TowerGenSpec.free hsp', ?_⟩
          intro hdens
          have hlift_den : ∀ (d' : s'.Elem α₀),
              (∃ hd : (ratFuncModel M').toF (B'.liftFree eng.K₀ d') ∈ ratFuncSpecSubring φ' (a 0),
                ratFuncSpecHom φ' (a 0) ⟨_, hd⟩ ≠ 0) →
              M'.valid d' →
              ∃ hd' : M'.toF d' ∈ R', φ' ⟨M'.toF d', hd'⟩ ≠ 0 := by
            intro d' ⟨hd, hne⟩ hd'_v
            have hrf := (rfC_spec M' hd'_v).2
            have hmem : polyToRF F' (Polynomial.C (M'.toF d')) ∈ ratFuncSpecSubring φ' (a 0) := hrf ▸ hd
            have hne' : ratFuncSpecHom φ' (a 0) ⟨polyToRF F' (Polynomial.C (M'.toF d')), hmem⟩ ≠ 0 := by
              have hs : (⟨polyToRF F' (Polynomial.C (M'.toF d')), hmem⟩ : ratFuncSpecSubring φ' (a 0)) =
                  ⟨(ratFuncModel M').toF (B'.liftFree eng.K₀ d'), hd⟩ := Subtype.ext hrf.symm
              rw [hs]; exact hne
            exact ratFuncSpecSubring_C_extract φ' hsp'.inv_mem (a 0) hmem hne'
          have hnum_R : ∀ j, (M'.polyToF u.num).coeff j ∈ R' := by
            intro j; rw [M'.polyToF_coeff]
            by_cases hj : j < u.num.length
            · rw [List.getElem?_eq_getElem hj]
              apply hsp'.mem_of_elemDenoms _ (hu_v.1 _ (List.getElem_mem hj))
              intro d' hd'
              have hd'_v := (elemDenoms_valid hB' _ (hu_v.1 _ (List.getElem_mem hj)) d' hd').1
              apply hlift_den d' _ hd'_v
              apply hdens (B'.liftFree eng.K₀ d')
              change B'.liftFree eng.K₀ d' ∈
                (((u.num ++ u.den).flatMap fun c => (elemDenoms eng.K₀ B' c).map (B'.liftFree eng.K₀)) :
                  List (RatFuncPoly (s'.Elem α₀))) ++ [rfOfPoly (B'.field eng.K₀) u.den]
              exact List.mem_append_left _ (List.mem_flatMap.mpr
                ⟨u.num[j], List.mem_append_left _ (List.getElem_mem hj), List.mem_map.mpr ⟨d', hd', rfl⟩⟩)
            · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
          have hden_R : ∀ j, (M'.polyToF u.den).coeff j ∈ R' := by
            intro j; rw [M'.polyToF_coeff]
            by_cases hj : j < u.den.length
            · rw [List.getElem?_eq_getElem hj]
              apply hsp'.mem_of_elemDenoms _ (hu_v.2.1 _ (List.getElem_mem hj))
              intro d' hd'
              have hd'_v := (elemDenoms_valid hB' _ (hu_v.2.1 _ (List.getElem_mem hj)) d' hd').1
              apply hlift_den d' _ hd'_v
              apply hdens (B'.liftFree eng.K₀ d')
              change B'.liftFree eng.K₀ d' ∈
                (((u.num ++ u.den).flatMap fun c => (elemDenoms eng.K₀ B' c).map (B'.liftFree eng.K₀)) :
                  List (RatFuncPoly (s'.Elem α₀))) ++ [rfOfPoly (B'.field eng.K₀) u.den]
              exact List.mem_append_left _ (List.mem_flatMap.mpr
                ⟨u.den[j], List.mem_append_right _ (List.getElem_mem hj), List.mem_map.mpr ⟨d', hd', rfl⟩⟩)
            · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
          obtain ⟨hd0_R, hd0_ne⟩ := hdens (rfOfPoly (B'.field eng.K₀) u.den)
            (List.mem_append_right _ (List.mem_singleton_self _))
          have hden_ne : (polyMapSubring φ' (M'.polyToF u.den) hden_R).eval (a 0) ≠ 0 := by
            intro h0; apply hd0_ne
            have hq_R : ∀ j, (1 : Polynomial F').coeff j ∈ R' := by
              intro j; rw [Polynomial.coeff_one]; split_ifs
              · exact R'.one_mem
              · exact R'.zero_mem
            have hq_eq : polyMapSubring φ' 1 hq_R = 1 :=
              (polyMapSubring_proof_irrel φ' 1 hq_R _).trans (polyMapSubring_one φ')
            have hq_ne : (polyMapSubring φ' 1 hq_R).eval (a 0) ≠ 0 := by
              rw [hq_eq, Polynomial.eval_one]; exact one_ne_zero
            obtain ⟨hdiv_R, hdiv_eq⟩ := ratFuncSpecHom_div φ' (a 0) hden_R hq_R hq_ne
            have hxeq : (ratFuncModel M').toF (rfOfPoly (B'.field eng.K₀) u.den) =
                polyToRF F' (M'.polyToF u.den) / polyToRF F' 1 := by
              rw [(rfOfPoly_spec M' hu_v.2.1).2,
                show polyToRF F' 1 = 1 from map_one (algebraMap (Polynomial F') (RatFunc F')), div_one]
            have hs : (⟨(ratFuncModel M').toF (rfOfPoly (B'.field eng.K₀) u.den), hd0_R⟩ :
                ratFuncSpecSubring φ' (a 0)) =
                ⟨polyToRF F' (M'.polyToF u.den) / polyToRF F' 1, hdiv_R⟩ := Subtype.ext hxeq
            rw [hs, hdiv_eq, h0, zero_div]
          obtain ⟨hdiv_R, hdiv_eq⟩ := ratFuncSpecHom_div φ' (a 0) hnum_R hden_R hden_ne
          refine ⟨hdiv_R, ?_⟩
          change ratFuncSpecHom φ' (a 0) ⟨polyToRF F' (M'.polyToF u.num) / polyToRF F' (M'.polyToF u.den), hdiv_R⟩ = 0
          rw [hdiv_eq]
          have hnumT_R : ∀ j, (M'.polyToF numT).coeff j ∈ R' := hnumT_eq.symm ▸ hnum_R
          have hev0 := hev_numT hnumT_R
          rw [frobPowK_zero_exp] at hev0
          have heq_map : polyMapSubring φ' (M'.polyToF u.num) hnum_R =
              polyMapSubring φ' (M'.polyToF numT) hnumT_R := by
            ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
            congr 1; exact Subtype.ext (congr_arg (fun P => P.coeff j) hnumT_eq.symm)
          rw [heq_map, hev0, zero_div]
      | @alg _ s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep e_old =>
          intro F'' _ M'' hB'' Ω _ hchar ι₀ a R'' φ'' hsp'' hnz''
          have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
          let K' := B'.field eng.K₀
          let eT := polyTrim K' u
          have heT_v : M'.PolyValid eT := M'.polyValid_trim hu_v.1
          have heT_eq : M'.polyToF eT = M'.polyToF u := M'.polyToF_trim hu_v.1
          simp only [restrictBaseTowerZero] at hbr
          split_ifs at hbr with hzero
          · simp only [List.mem_singleton] at hbr
            subst hbr
            obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB''
              (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e_old)
            cases hinst; cases hM
            refine ⟨R'', φ'', hsp'', fun _ => ?_⟩
            have hu0 : (M'.extFieldModel g hg_v).toF u = 0 := by
              change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF u) = 0
              rw [← heT_eq, (M'.polyIsZero_iff heT_v).mp hzero, map_zero]
            exact ⟨hu0.symm ▸ R''.zero_mem, by
              rw [show (⟨(M'.extFieldModel g hg_v).toF u, hu0.symm ▸ R''.zero_mem⟩ : R'') = 0 from Subtype.ext hu0,
                map_zero]⟩
          · have hg_deg : 0 < (M'.polyToF g).natDegree := by
              by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
              exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
            have hgDens_v : ∀ d ∈ polyDenoms eng.K₀ B' g, M'.valid d := fun d hd => by
              obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hd
              exact (elemDenoms_valid hB' c (hg_v c hc) d hd').1
            obtain ⟨R', φ', hsp', _, ⟨hg_R, hg_root⟩, hev_eT⟩ :=
              restrictAlgPolyZero_genSound engM hF₀_frob (restrictBaseTowerZero_spec engM k) ih
                (s'.dim + 1) B' hB' g eT hg_v hg_mon hg_deg heT_v e_old (polyDenoms eng.K₀ B' g)
                hgDens_v (fun _ h => h) br hbr hB'' hchar hsp'' hnz''
            let ψ := adjoinRootSpecHom φ' hg_mon hg_R hg_root
            refine ⟨specLocSubring ψ, specLocHom ψ,
              TowerGenSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep)
                hsp' hg_R hg_root, ?_⟩
            intro hdens
            let uL : Poly (s'.Elem α₀) := u
            have hu_v1 : M'.PolyValid uL := hu_v.1
            have hu_R' : ∀ j, (M'.polyToF uL).coeff j ∈ R' := by
              intro j; rw [M'.polyToF_coeff]
              by_cases hj : j < uL.length
              · rw [List.getElem?_eq_getElem hj]
                apply hsp'.mem_of_elemDenoms _ (hu_v1 _ (List.getElem_mem hj))
                intro d' hd'
                have hd'_v := (elemDenoms_valid hB' _ (hu_v1 _ (List.getElem_mem hj)) d' hd').1
                have hmem_den : B'.liftAlg eng.K₀ d' ∈ elemDenoms eng.K₀ (.alg B' g e_old) u := by
                  change B'.liftAlg eng.K₀ d' ∈ uL.flatMap fun c => (elemDenoms eng.K₀ B' c).map (B'.liftAlg eng.K₀)
                  exact List.mem_flatMap.mpr ⟨uL[j], List.getElem_mem hj, List.mem_map.mpr ⟨d', hd', rfl⟩⟩
                obtain ⟨hd_R, hd_ne⟩ := hdens _ hmem_den
                have hxeq : (M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d') =
                    AdjoinRoot.of (M'.polyToF g) (M'.toF d') := by
                  change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field eng.K₀) d')) = _
                  rw [M'.polyToF_C hd'_v, AdjoinRoot.mk_C]
                have hof_mem : AdjoinRoot.of (M'.polyToF g) (M'.toF d') ∈ specLocSubring ψ := hxeq ▸ hd_R
                have hof_ne : specLocHom ψ ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF d'), hof_mem⟩ ≠ 0 := by
                  have hs : (⟨AdjoinRoot.of (M'.polyToF g) (M'.toF d'), hof_mem⟩ : specLocSubring ψ) =
                      ⟨(M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ d'), hd_R⟩ := Subtype.ext hxeq.symm
                  rw [hs]; exact hd_ne
                exact adjoinRootSpecSubring_of_extract φ' hsp'.inv_mem hg_mon hg_R hg_root hof_mem hof_ne
              · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
            obtain ⟨hmk_R, hmk_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hg_root hu_R'
            obtain ⟨hloc_R, hloc_eq⟩ := specLocHom_mem ψ hmk_R
            refine ⟨hloc_R, ?_⟩
            change specLocHom ψ ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF uL), hloc_R⟩ = 0
            rw [hloc_eq]
            change (adjoinRootSpecHom φ' hg_mon hg_R hg_root) ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF uL), hmk_R⟩ = 0
            rw [hmk_eq]
            have heT_R : ∀ j, (M'.polyToF eT).coeff j ∈ R' := heT_eq.symm ▸ hu_R'
            have heq_map : polyMapSubring φ' (M'.polyToF uL) hu_R' =
                polyMapSubring φ' (M'.polyToF eT) heT_R := by
              ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
              congr 1; exact Subtype.ext (congr_arg (fun P => P.coeff j) heT_eq.symm)
            rw [heq_map]; exact hev_eT heT_R

/-! ## Section 2: `evalPolyListInTower` and Galois Cover Pullback (`galCover_pullback_wf` & `_holds`) -/

lemma CompFieldModel.polyEval_toF {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : Poly α} (hp : M.PolyValid p) {x : α} (hx : M.valid x) :
    M.valid (polyEval K_c p x) ∧ M.toF (polyEval K_c p x) = (M.polyToF p).eval (M.toF x) := by
  induction p with
  | nil =>
      refine ⟨M.valid_zero, ?_⟩
      simp [polyEval, M.toF_zero, M.polyToF_nil]
  | cons a rest ih =>
      have ha : M.valid a := hp a (List.mem_cons_self ..)
      have hrest : M.PolyValid rest := fun c hc => hp c (List.mem_cons_of_mem _ hc)
      obtain ⟨hv_r, heq_r⟩ := ih hrest
      simp only [polyEval, List.foldr_cons]
      change M.valid (K_c.add a (K_c.mul x (polyEval K_c rest x))) ∧
        M.toF (K_c.add a (K_c.mul x (polyEval K_c rest x))) = _
      refine ⟨M.valid_add ha (M.valid_mul hx hv_r), ?_⟩
      rw [M.toF_add ha (M.valid_mul hx hv_r), M.toF_mul hx hv_r, heq_r,
        M.polyToF_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, mul_comm]

lemma CompFieldModel.polyComp_spec {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.PolyValid (polyComp K_c p q) ∧ M.polyToF (polyComp K_c p q) = (M.polyToF p).comp (M.polyToF q) := by
  induction p with
  | nil =>
      refine ⟨M.polyValid_nil, ?_⟩
      simp [polyComp, M.polyToF_nil]
  | cons a rest ih =>
      have ha : M.valid a := hp a (List.mem_cons_self ..)
      have hrest : M.PolyValid rest := fun c hc => hp c (List.mem_cons_of_mem _ hc)
      obtain ⟨hv_r, heq_r⟩ := ih hrest
      simp only [polyComp, List.foldr_cons]
      change M.PolyValid (polyAdd K_c (polyC K_c a) (polyMul K_c q (polyComp K_c rest q))) ∧
        M.polyToF (polyAdd K_c (polyC K_c a) (polyMul K_c q (polyComp K_c rest q))) = _
      have hC_v : M.PolyValid (polyC K_c a) := M.polyValid_C ha
      have hmul_v : M.PolyValid (polyMul K_c q (polyComp K_c rest q)) := M.polyValid_mul hq hv_r
      refine ⟨M.polyValid_add hC_v hmul_v, ?_⟩
      rw [M.polyToF_add hC_v hmul_v, M.polyToF_C ha, M.polyToF_mul hq hv_r, heq_r,
        M.polyToF_cons, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
        Polynomial.X_comp, mul_comm]

lemma poly_comp_mem_subring {F : Type*} [Field F] {R : Subring F}
    {p q : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) (hq : ∀ j, q.coeff j ∈ R) :
    ∀ j, (p.comp q).coeff j ∈ R := by
  have hp_eq : p = (polyLiftSubring p hp).map R.subtype := by
    ext j; rw [Polynomial.coeff_map, polyLiftSubring_coeff]; rfl
  have hq_eq : q = (polyLiftSubring q hq).map R.subtype := by
    ext j; rw [Polynomial.coeff_map, polyLiftSubring_coeff]; rfl
  intro j
  rw [hp_eq, hq_eq, ← Polynomial.map_comp, Polynomial.coeff_map]
  exact (((polyLiftSubring p hp).comp (polyLiftSubring q hq)).coeff j).2

lemma polyMapSubring_comp {F Ω : Type*} [Field F] [Field Ω] {R : Subring F}
    (φ : R →+* Ω) {p q : Polynomial F}
    (hp : ∀ j, p.coeff j ∈ R) (hq : ∀ j, q.coeff j ∈ R)
    (hpq : ∀ j, (p.comp q).coeff j ∈ R) :
    polyMapSubring φ (p.comp q) hpq =
      (polyMapSubring φ p hp).comp (polyMapSubring φ q hq) := by
  have hlift : polyLiftSubring (p.comp q) hpq =
      (polyLiftSubring p hp).comp (polyLiftSubring q hq) := by
    apply Polynomial.map_injective R.subtype Subtype.val_injective
    rw [Polynomial.map_comp]
    have h1 : (polyLiftSubring (p.comp q) hpq).map R.subtype = p.comp q := by
      ext j; rw [Polynomial.coeff_map, polyLiftSubring_coeff]; rfl
    have h2 : (polyLiftSubring p hp).map R.subtype = p := by
      ext j; rw [Polynomial.coeff_map, polyLiftSubring_coeff]; rfl
    have h3 : (polyLiftSubring q hq).map R.subtype = q := by
      ext j; rw [Polynomial.coeff_map, polyLiftSubring_coeff]; rfl
    rw [h1, h2, h3]
  unfold polyMapSubring
  rw [hlift, Polynomial.map_comp]

/-- Top-level mirror of the local `evalGals` recursion in `FinFieldsTowerStrat`. -/
def evalPolyListInTower {α₀ : Type} (K₀ : CompField α₀) {n m : ℕ}
    {s_src : TowerShape m} {s_dst : TowerShape n}
    (B_dst : BaseTower α₀ s_dst) (vars : List (s_dst.Elem α₀)) :
    List (Poly (s_src.Elem α₀)) → Option (List (Poly (s_dst.Elem α₀)) × List (s_dst.Elem α₀))
  | [] => some ([], [])
  | g :: gs =>
      match evalPolyInTower K₀ B_dst vars g, evalPolyListInTower K₀ B_dst vars gs with
      | some (gD, d1), some (gsD, d2) => some (gD :: gsD, d1 ++ d2)
      | _, _ => none

lemma evalPolyListInTower_valid_wf {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {n m : ℕ}
    {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field K₀) F_dst}
    (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
    {s_src : TowerShape m} {B_src : BaseTower α₀ s_src}
    {F_src : Type} [Field F_src] {M_src : CompFieldModel (B_src.field K₀) F_src}
    (hB_src : TowerWF M₀ B_src F_src M_src)
    {vars : List (s_dst.Elem α₀)} (hvars : vars.length = m ∧ ∀ v ∈ vars, M_dst.valid v) :
    ∀ (gs : List (Poly (s_src.Elem α₀))) {gsD : List (Poly (s_dst.Elem α₀))} {dens : List (s_dst.Elem α₀)},
      (∀ g ∈ gs, M_src.PolyValid g) →
      evalPolyListInTower K₀ B_dst vars gs = some (gsD, dens) →
      gsD.length = gs.length ∧
      (∀ g ∈ gsD, M_dst.PolyValid g) ∧
      (∀ d ∈ dens, M_dst.valid d ∧ M_dst.toF d ≠ 0) := by
  intro gs
  induction gs with
  | nil =>
      intro gsD dens _ hev
      simp only [evalPolyListInTower, Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      exact ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons g rest ih =>
      intro gsD dens hgs_v hev
      simp only [evalPolyListInTower] at hev
      cases h1 : evalPolyInTower K₀ B_dst vars g with
      | none => rw [h1] at hev; simp at hev
      | some p1 =>
          rcases p1 with ⟨gD, d1⟩
          rw [h1] at hev
          cases h2 : evalPolyListInTower K₀ B_dst vars rest with
          | none => rw [h2] at hev; simp at hev
          | some p2 =>
              rcases p2 with ⟨gsD', d2⟩
              rw [h2] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              have hg_v := evalPolyInTower_valid_wf hB_dst hB_src hvars.2
                (hgs_v g (List.mem_cons_self ..)) h1
              obtain ⟨hlen, hrest_v, hd2_v⟩ := ih (fun x hx => hgs_v x (List.mem_cons_of_mem _ hx)) h2
              refine ⟨by simp [hlen], ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hg_v.1
                · exact hrest_v x hx'
              · intro d hd
                rcases List.mem_append.mp hd with hd1 | hd2
                · exact hg_v.2 d hd1
                · exact hd2_v d hd2

lemma evalPolyListInTower_genSound {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n m : ℕ} {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin n → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω}
    (hsp_dst : TowerGenSpec p ι₀ hB_dst a_dst R_dst φ_dst)
    {s_src : TowerShape m} {B_src : BaseTower α₀ s_src}
    {F_src : Type} [Field F_src] {M_src : CompFieldModel (B_src.field K₀) F_src}
    {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin m → Ω} {R_src : Subring F_src} {φ_src : R_src →+* Ω}
    (hsp_src : TowerGenSpec p ι₀ hB_src a_src R_src φ_src)
    (vars : List (s_dst.Elem α₀))
    (hlen : vars.length = m) (hval : ∀ v ∈ vars, M_dst.valid v)
    (hvars : ∀ k : Fin m, ∃ hv : M_dst.toF (vars[k.val]'(hlen.symm ▸ k.isLt)) ∈ R_dst,
      φ_dst ⟨M_dst.toF (vars[k.val]'(hlen.symm ▸ k.isLt)), hv⟩ =
        frobPowK p (B_src.frobPows.getD k.val 0) (a_src k)) :
    ∀ (gs : List (Poly (s_src.Elem α₀))) {gsD : List (Poly (s_dst.Elem α₀))} {dens : List (s_dst.Elem α₀)},
      (∀ g ∈ gs, M_src.PolyValid g) →
      evalPolyListInTower K₀ B_dst vars gs = some (gsD, dens) →
      (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      ∃ hlen_gs : gsD.length = gs.length,
        ∀ i : Fin gs.length,
          ∃ (hg_R : ∀ j, (M_src.polyToF gs[i]).coeff j ∈ R_src)
            (hgD_R : ∀ j, (M_dst.polyToF (gsD[i.val]'(hlen_gs.symm ▸ i.isLt))).coeff j ∈ R_dst),
            polyMapSubring φ_src (M_src.polyToF gs[i]) hg_R =
              polyMapSubring φ_dst (M_dst.polyToF (gsD[i.val]'(hlen_gs.symm ▸ i.isLt))) hgD_R := by
  intro gs
  induction gs with
  | nil =>
      intro gsD dens _ hev _
      simp only [evalPolyListInTower, Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      exact ⟨rfl, fun i => Fin.elim0 i⟩
  | cons g rest ih =>
      intro gsD dens hgs_v hev hdens
      simp only [evalPolyListInTower] at hev
      cases h1 : evalPolyInTower K₀ B_dst vars g with
      | none => rw [h1] at hev; simp at hev
      | some p1 =>
          rcases p1 with ⟨gD, d1⟩
          rw [h1] at hev
          cases h2 : evalPolyListInTower K₀ B_dst vars rest with
          | none => rw [h2] at hev; simp at hev
          | some p2 =>
              rcases p2 with ⟨gsD', d2⟩
              rw [h2] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              obtain ⟨hg_R, hgD_R, hg_eq⟩ := evalPolyInTower_genSound hsp_dst hsp_src vars hlen hval hvars
                g gD d1 (hgs_v g (List.mem_cons_self ..)) h1
                (fun d hd => hdens d (List.mem_append_left _ hd))
              obtain ⟨hlen_r, hrest_eq⟩ := ih (fun x hx => hgs_v x (List.mem_cons_of_mem _ hx)) h2
                (fun d hd => hdens d (List.mem_append_right _ hd))
              refine ⟨by simp [hlen_r], ?_⟩
              intro ⟨k, hk⟩
              cases k with
              | zero => exact ⟨hg_R, hgD_R, hg_eq⟩
              | succ k' => exact hrest_eq ⟨k', Nat.lt_of_succ_lt_succ hk⟩

set_option maxHeartbeats 800000 in
/-- Pullback of a Galois cover & conjugacy domain from `st` along a generic specialization
`φ_gen : R_src →+* AlgebraicClosure F_dst` into a splitting field `sd := eng.splitTower B_dst prodF`
where `covD ∣ prodF`. Proves:
1. `sd.roots.find? (isZero ∘ eval covL)` succeeds (`∃ α₁ ∈ sd.roots, ...`).
2. For any root `α₁` of `covD` in `L = AdjoinRoot sd.minpoly`, there is a map
   `ρ : Fin sd.galElems.length → Fin st.galElems.length` matching `findSome?` on `galsD.zipIdx`,
   satisfying `galsD[ρ i](α₁) = α₁(sd.galElems[i])` in `L`, and preserving conjugacy (`con_closed`). -/
lemma galCover_pullback_wf {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n m : ℕ} {st : TowerStratum α₀ m} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (st.tower.field eng.K₀) F_src}
    (hwf : TowerStratumWFAt M₀ st F_src M_src)
    {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
    (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
    (covD : Poly (s_dst.Elem α₀)) (hcovD_v : M_dst.PolyValid covD)
    (hcovD_ne : M_dst.polyToF covD ≠ 0) (hcovD_sep : (M_dst.polyToF covD).Separable)
    (hcovD_deg : 0 < (M_dst.polyToF covD).natDegree)
    (galsD : List (Poly (s_dst.Elem α₀)))
    (hgalsD_len : galsD.length = st.galElems.length)
    (hgalsD_v : ∀ g ∈ galsD, M_dst.PolyValid g)
    (R_src : Subring F_src) (φ_gen : R_src →+* AlgebraicClosure F_dst)
    (hcov_R : ∀ j, (M_src.polyToF st.coverPoly).coeff j ∈ R_src)
    (hcov_map : polyMapSubring φ_gen (M_src.polyToF st.coverPoly) hcov_R =
      (M_dst.polyToF covD).map (algebraMap F_dst (AlgebraicClosure F_dst)))
    (hgals_R : ∀ i : Fin st.galElems.length, ∀ j, (M_src.polyToF st.galElems[i]).coeff j ∈ R_src)
    (hgals_map : ∀ i : Fin st.galElems.length,
      polyMapSubring φ_gen (M_src.polyToF st.galElems[i]) (hgals_R i) =
        (M_dst.polyToF (galsD[i.val]'(hgalsD_len.symm ▸ i.isLt))).map
          (algebraMap F_dst (AlgebraicClosure F_dst)))
    (prodF : Poly (s_dst.Elem α₀)) (hprod_v : M_dst.PolyValid prodF)
    (hprod_ne : M_dst.polyToF prodF ≠ 0) (hprod_sep : (M_dst.polyToF prodF).Separable)
    (hcov_dvd : M_dst.polyToF covD ∣ M_dst.polyToF prodF) :
    let K_dst := B_dst.field eng.K₀
    let sd := eng.splitTower B_dst prodF
    let L_c := extField K_dst sd.minpoly
    let covL := covD.map (polyC K_dst)
    (∃ α₁ ∈ sd.roots, L_c.isZero (polyEval L_c covL α₁) = true) ∧
    ∀ (hm_v : M_dst.PolyValid sd.minpoly) (hm_irred : Irreducible (M_dst.polyToF sd.minpoly)),
      haveI : Fact (Irreducible (M_dst.polyToF sd.minpoly)) := ⟨hm_irred⟩
      let ML := M_dst.extFieldModel sd.minpoly hm_v
      ∀ (α₁ : Poly (s_dst.Elem α₀)), ML.valid α₁ →
        ((M_dst.polyToF covD).map (AdjoinRoot.of (M_dst.polyToF sd.minpoly))).eval (ML.toF α₁) = 0 →
        ∃ ρ : Fin sd.galElems.length → Fin st.galElems.length,
          (∀ i : Fin sd.galElems.length,
            ((galsD.zipIdx).findSome? fun (g, idx) =>
              if L_c.eq (polyMod K_dst (polyComp K_dst g α₁) sd.minpoly)
                  (polyMod K_dst (polyComp K_dst α₁ sd.galElems[i]) sd.minpoly)
              then some idx else none) = some (ρ i).val) ∧
          (∀ i : Fin sd.galElems.length,
            ((M_dst.polyToF (galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt))).map
              (AdjoinRoot.of (M_dst.polyToF sd.minpoly))).eval (ML.toF α₁) =
            ((M_dst.polyToF α₁).map
              (AdjoinRoot.of (M_dst.polyToF sd.minpoly))).eval (ML.toF sd.galElems[i])) ∧
          (∀ i j k : Fin sd.galElems.length,
            AdjoinRoot.mk (M_dst.polyToF sd.minpoly)
              ((M_dst.polyToF sd.galElems[j]).comp (M_dst.polyToF sd.galElems[i])) =
            AdjoinRoot.mk (M_dst.polyToF sd.minpoly)
              ((M_dst.polyToF sd.galElems[k]).comp (M_dst.polyToF sd.galElems[j])) →
            st.con.getD (ρ i).val false = st.con.getD (ρ k).val false) := by
  intro K_dst sd L_c covL
  obtain ⟨hm_v0, hm_irred0, hm_mon0, hroots_v0, hprod_splits0, _, hgal_v0, hsd_splits0, _, _⟩ :=
    engM.splitTower_spec hB_dst prodF hprod_v hprod_ne hprod_sep
  haveI : Fact (Irreducible (M_dst.polyToF sd.minpoly)) := ⟨hm_irred0⟩
  let ML0 := M_dst.extFieldModel sd.minpoly hm_v0
  have hcovL_v : ML0.PolyValid covL := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    refine ⟨M_dst.polyValid_C (hcovD_v a ha), Or.inr ?_⟩
    rw [M_dst.polyToF_C (hcovD_v a ha), Polynomial.natDegree_C]
    exact hm_irred0.natDegree_pos
  have hcovL_toF : ML0.polyToF covL =
      (M_dst.polyToF covD).map (AdjoinRoot.of (M_dst.polyToF sd.minpoly)) := by
    ext j
    rw [ML0.polyToF_coeff, Polynomial.coeff_map, M_dst.polyToF_coeff]
    by_cases hj : j < covD.length
    · have hjL : j < covL.length := by simpa [covL] using hj
      rw [List.getElem?_eq_getElem hjL, List.getElem?_eq_getElem hj]
      simp only [covL, List.getElem_map]
      change AdjoinRoot.mk (M_dst.polyToF sd.minpoly) (M_dst.polyToF (polyC K_dst covD[j])) = _
      rw [M_dst.polyToF_C (hcovD_v _ (List.getElem_mem hj)), AdjoinRoot.mk_C]
    · have hjL : ¬ j < covL.length := by simpa [covL] using hj
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega), map_zero]
  constructor
  · -- Part 1: `covD` has a root among `sd.roots`!
    let Ω := AlgebraicClosure F_dst
    let ι : F_dst →+* Ω := algebraMap F_dst Ω
    have hcov_deg_Ω : ((M_dst.polyToF covD).map ι).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective ι.injective]
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root ((M_dst.polyToF covD).map ι) hcov_deg_Ω
    -- Embed `AdjoinRoot sd.minpoly` into `Ω` via a root `θ` of `sd.minpoly`:
    have hm_deg_Ω : ((M_dst.polyToF sd.minpoly).map ι).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective ι.injective]
      intro h0
      have hdeg0 : (M_dst.polyToF sd.minpoly).natDegree = 0 :=
        Polynomial.natDegree_eq_of_degree_eq_some h0
      exact hm_irred0.natDegree_pos.ne' hdeg0
    obtain ⟨θ, hθ_root⟩ := IsAlgClosed.exists_root ((M_dst.polyToF sd.minpoly).map ι) hm_deg_Ω
    let ιL : AdjoinRoot (M_dst.polyToF sd.minpoly) →+* Ω :=
      AdjoinRoot.lift ι θ (by rwa [← Polynomial.eval_map])
    have hιL_comp : ιL.comp (AdjoinRoot.of (M_dst.polyToF sd.minpoly)) = ι := by
      ext x; simp [ιL]
    have hprod_eval_β : ((M_dst.polyToF prodF).map ι).eval β = 0 := by
      obtain ⟨q, hq⟩ := hcov_dvd
      rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hβ_root, zero_mul]
    have hprod_map_Ω : (M_dst.polyToF prodF).map ι =
        Polynomial.C (ι (M_dst.polyToF prodF).leadingCoeff) *
          (sd.roots.map fun r => (Polynomial.X : Polynomial Ω) - Polynomial.C (ιL (ML0.toF r))).prod := by
      have h1 := congr_arg (Polynomial.map ιL) hprod_splits0
      have hlc_lift : ιL (AdjoinRoot.of (M_dst.polyToF sd.minpoly) (M_dst.polyToF prodF).leadingCoeff) =
          ι (M_dst.polyToF prodF).leadingCoeff := RingHom.congr_fun hιL_comp _
      rw [Polynomial.map_map, hιL_comp, Polynomial.map_mul, Polynomial.map_C, hlc_lift,
        Polynomial.map_list_prod, List.map_map] at h1
      rw [h1]; congr 1; congr 1; apply List.map_congr_left; intro r _
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [hprod_map_Ω, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_list_prod] at hprod_eval_β
    have hlc_ne : ι (M_dst.polyToF prodF).leadingCoeff ≠ 0 :=
      (map_ne_zero ι).mpr (Polynomial.leadingCoeff_ne_zero.mpr hprod_ne)
    have hprod0 := (mul_eq_zero.mp hprod_eval_β).resolve_left hlc_ne
    obtain ⟨f_lin, hf_mem, hf0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0)
    obtain ⟨r', hr'_mem, rfl⟩ := List.mem_map.mp hf_mem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf0
    have hr'_root_Ω : ((M_dst.polyToF covD).map ι).eval (ιL (ML0.toF r')) = 0 := by
      rw [← hf0]; exact hβ_root
    have hr'_root_L : ((M_dst.polyToF covD).map (AdjoinRoot.of (M_dst.polyToF sd.minpoly))).eval
        (ML0.toF r') = 0 := by
      apply ιL.injective
      rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hιL_comp]
      exact hr'_root_Ω
    refine ⟨r', hr'_mem, ?_⟩
    obtain ⟨hv_ev, heq_ev⟩ := ML0.polyEval_toF hcovL_v (hroots_v0 r' hr'_mem)
    exact (ML0.isZero_iff hv_ev).mpr (by rw [heq_ev, hcovL_toF]; exact hr'_root_L)
  · -- Part 2: For any root `α₁` of `covD` in `L`, construct `ρ` and prove all 3 properties!
    intro hm_v hm_irred ML α₁ hα₁_v hα₁_root
    haveI : Fact (Irreducible (M_dst.polyToF sd.minpoly)) := ⟨hm_irred⟩
    -- `ML` and `ML0` have identical `toF` (both are `AdjoinRoot.mk (M_dst.polyToF sd.minpoly) ∘ M_dst.polyToF`).
    let m_sd := M_dst.polyToF sd.minpoly
    let Ω := AlgebraicClosure F_dst
    let ι : F_dst →+* Ω := algebraMap F_dst Ω
    have hm_deg_Ω : (m_sd.map ι).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective ι.injective]
      intro h0
      have hdeg0 : m_sd.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
      exact hm_irred.natDegree_pos.ne' hdeg0
    obtain ⟨θ, hθ_root⟩ := IsAlgClosed.exists_root (m_sd.map ι) hm_deg_Ω
    let ιL : AdjoinRoot m_sd →+* Ω := AdjoinRoot.lift ι θ (by rwa [← Polynomial.eval_map])
    have hιL_comp : ιL.comp (AdjoinRoot.of m_sd) = ι := by ext x; simp [ιL]
    let α : Ω := ιL (ML.toF α₁)
    have hα_root_Ω : ((M_dst.polyToF covD).map ι).eval α = 0 := by
      have h1 := congr_arg ιL hα₁_root
      rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hιL_comp] at h1
      exact h1
    have hα_root_src : (polyMapSubring φ_gen (M_src.polyToF st.coverPoly) hcov_R).eval α = 0 := by
      rw [hcov_map]; exact hα_root_Ω
    -- Apply `gal_splits_at_root` to `st.coverPoly` at `α`:
    haveI : Fact (Irreducible (M_src.polyToF st.coverPoly)) := ⟨hwf.cover_irred⟩
    have hgals_R_mem : ∀ g ∈ st.galElems, ∀ j, (M_src.polyToF g).coeff j ∈ R_src := by
      intro g hg
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
      exact hgals_R ⟨idx, hidx⟩
    have hmap_id : ∀ P : Polynomial Ω, P.map (algebraMap (AlgebraicClosure F_dst) Ω) = P := fun P => by
      change P.map (RingHom.id Ω) = P; exact Polynomial.map_id
    have hsplits_α := gal_splits_at_root (Ω := Ω) φ_gen hwf.cover_monic hcov_R
      (st.galElems.map M_src.polyToF)
      (fun g hg => by obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg; exact hgals_R_mem g0 hg0)
      (by convert hwf.gal_splits using 2; rw [List.map_map]; rfl)
      (by rw [hmap_id]; exact hα_root_src)
    rw [hmap_id] at hsplits_α
    -- Rewrite `hsplits_α` in terms of `galsD` evaluated at `α`:
    have hcov_splits_Ω : (M_dst.polyToF covD).map ι =
        ((List.finRange st.galElems.length).map fun r =>
          (Polynomial.X : Polynomial Ω) -
            Polynomial.C (((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map ι).eval α)).prod := by
      rw [← hcov_map, hsplits_α]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_attach, List.getElem_finRange]
        have hk : k < st.galElems.length := by simpa using hk2
        congr 2
        rw [hmap_id]
        congr 1
        exact (polyMapSubring_proof_irrel φ_gen _ _ (hgals_R ⟨k, hk⟩)).trans (hgals_map ⟨k, hk⟩)
    -- Because `covD` is separable, its roots `{galsD[r](α)}` are pairwise distinct!
    have hcov_sep_Ω : ((M_dst.polyToF covD).map ι).Separable :=
      (Polynomial.separable_map ι).mpr hcovD_sep
    have hroots_nodup_Ω :
        ((List.finRange st.galElems.length).map fun r =>
          ((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map ι).eval α).Nodup := by
      have hnd_roots := Polynomial.nodup_roots (hcov_splits_Ω ▸ hcov_sep_Ω)
      have hroots_prod : ∀ (l : List Ω),
          (l.map fun c => (Polynomial.X : Polynomial Ω) - Polynomial.C c).prod.roots =
            Multiset.ofList l := by
        intro l
        induction l with
        | nil => simp
        | cons c cs ih =>
            have hne1 : ((Polynomial.X : Polynomial Ω) - Polynomial.C c) ≠ 0 := Polynomial.X_sub_C_ne_zero c
            have hne2 : (cs.map fun x => (Polynomial.X : Polynomial Ω) - Polynomial.C x).prod ≠ 0 :=
              List.prod_ne_zero (fun h => by
                obtain ⟨x, _, hx⟩ := List.mem_map.mp h
                exact Polynomial.X_sub_C_ne_zero x hx)
            rw [List.map_cons, List.prod_cons, Polynomial.roots_mul (mul_ne_zero hne1 hne2),
              Polynomial.roots_X_sub_C, ih]
            simp
      have hmap_eq : ((List.finRange st.galElems.length).map fun r =>
          (Polynomial.X : Polynomial Ω) -
            Polynomial.C (((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map ι).eval α)) =
          (((List.finRange st.galElems.length).map fun r =>
            ((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map ι).eval α).map fun c =>
              (Polynomial.X : Polynomial Ω) - Polynomial.C c) := by
        rw [List.map_map]; rfl
      rw [hmap_eq, hroots_prod] at hnd_roots
      exact Multiset.coe_nodup.mp hnd_roots
    have hroots_inj : ∀ r₁ r₂ : Fin st.galElems.length,
        ((M_dst.polyToF (galsD[r₁.val]'(hgalsD_len.symm ▸ r₁.isLt))).map ι).eval α =
        ((M_dst.polyToF (galsD[r₂.val]'(hgalsD_len.symm ▸ r₂.isLt))).map ι).eval α → r₁ = r₂ := by
      intro r₁ r₂ heq
      have hnd := List.nodup_iff_injective_getElem.mp hroots_nodup_Ω
      have h1 : r₁.val < ((List.finRange st.galElems.length).map fun r =>
          ((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map ι).eval α).length := by simp
      have h2 : r₂.val < ((List.finRange st.galElems.length).map fun r =>
          ((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map ι).eval α).length := by simp
      have hfin := hnd (a₁ := ⟨r₁.val, h1⟩) (a₂ := ⟨r₂.val, h2⟩) (by simpa using heq)
      exact Fin.ext (by simpa using congr_arg Fin.val hfin)
    -- Every `sd.galElems[i]` is a root of `m_sd` in `L = AdjoinRoot m_sd`, giving an automorphism `σ_i : L →+* L`:
    have hgal_root : ∀ i : Fin sd.galElems.length,
        (m_sd.map (AdjoinRoot.of m_sd)).eval (ML.toF sd.galElems[i]) = 0 := by
      intro i
      rw [hsd_splits0, Polynomial.eval_list_prod]
      apply List.prod_eq_zero
      refine List.mem_map.mpr ⟨Polynomial.X - Polynomial.C (ML.toF sd.galElems[i]),
        List.mem_map.mpr ⟨sd.galElems[i], List.getElem_mem i.isLt, rfl⟩, ?_⟩
      simp
    let σ : Fin sd.galElems.length → (AdjoinRoot m_sd →+* AdjoinRoot m_sd) := fun i =>
      AdjoinRoot.lift (AdjoinRoot.of m_sd) (ML.toF sd.galElems[i]) (by
        rw [← Polynomial.eval_map]; exact hgal_root i)
    have hσ_of : ∀ i x, σ i (AdjoinRoot.of m_sd x) = AdjoinRoot.of m_sd x := fun i x => by
      simp [σ]
    have hσ_mk : ∀ i (p : Polynomial F_dst),
        σ i (AdjoinRoot.mk m_sd p) = (p.map (AdjoinRoot.of m_sd)).eval (ML.toF sd.galElems[i]) := by
      intro i p
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂,
        Polynomial.eval₂_eq_eval_map]
      have hcomp : (σ i).comp (algebraMap F_dst (AdjoinRoot m_sd)) = AdjoinRoot.of m_sd := by
        ext x; exact hσ_of i x
      rw [hcomp, AdjoinRoot.lift_root]
    -- For each `i`, `σ i (ML.toF α₁)` is a root of `covD` in `L`, hence equals `galsD[r](α₁)` for a unique `r`:
    have hex_ρ : ∀ i : Fin sd.galElems.length, ∃ r : Fin st.galElems.length,
        ((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map (AdjoinRoot.of m_sd)).eval
          (ML.toF α₁) =
        ((M_dst.polyToF α₁).map (AdjoinRoot.of m_sd)).eval (ML.toF sd.galElems[i]) := by
      intro i
      have hroot_σ : ((M_dst.polyToF covD).map (AdjoinRoot.of m_sd)).eval (σ i (ML.toF α₁)) = 0 := by
        have h1 := congr_arg (σ i) hα₁_root
        rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map] at h1
        have hcomp : (σ i).comp (AdjoinRoot.of m_sd) = AdjoinRoot.of m_sd := by
          ext x; exact hσ_of i x
        rwa [hcomp] at h1
      have hroot_Ω : ((M_dst.polyToF covD).map ι).eval (ιL (σ i (ML.toF α₁))) = 0 := by
        have h1 := congr_arg ιL hroot_σ
        rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hιL_comp] at h1
        exact h1
      rw [hcov_splits_Ω, Polynomial.eval_list_prod] at hroot_Ω
      obtain ⟨f_lin, hf_mem, hf0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hroot_Ω)
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf_mem
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf0
      refine ⟨r, ?_⟩
      apply ιL.injective
      rw [← Polynomial.eval_map_apply, Polynomial.map_map, hιL_comp]
      change ((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map ι).eval α = _
      rw [← hf0, ← hσ_mk i (M_dst.polyToF α₁)]
      rfl
    choose ρ hρ using hex_ρ
    refine ⟨ρ, ?_, hρ, ?_⟩
    · -- Property 1: `findSome?` on `galsD.zipIdx` returns `some (ρ i).val`!
      intro i
      have hα₁_pv : M_dst.PolyValid α₁ := hα₁_v.1
      have hτ_pv : M_dst.PolyValid sd.galElems[i] := (hgal_v0 sd.galElems[i] (List.getElem_mem i.isLt)).1
      have hmod_rhs_sp := M_dst.polyMod_spec (M_dst.polyComp_spec hα₁_pv hτ_pv).1 hm_v hm_mon0.ne_zero
      have hmod_rhs_v : ML.valid (polyMod K_dst (polyComp K_dst α₁ sd.galElems[i]) sd.minpoly) :=
        ⟨hmod_rhs_sp.1, hmod_rhs_sp.2.2⟩
      have hmod_rhs_toF : ML.toF (polyMod K_dst (polyComp K_dst α₁ sd.galElems[i]) sd.minpoly) =
          ((M_dst.polyToF α₁).map (AdjoinRoot.of m_sd)).eval (ML.toF sd.galElems[i]) := by
        obtain ⟨q, hdiv⟩ := hmod_rhs_sp.2.1
        have hsub : M_dst.polyToF (polyMod K_dst (polyComp K_dst α₁ sd.galElems[i]) sd.minpoly) =
            M_dst.polyToF (polyComp K_dst α₁ sd.galElems[i]) - q * m_sd := by linear_combination -hdiv
        change AdjoinRoot.mk m_sd (M_dst.polyToF (polyMod K_dst (polyComp K_dst α₁ sd.galElems[i]) sd.minpoly)) = _
        rw [hsub, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero,
          (M_dst.polyComp_spec hα₁_pv hτ_pv).2, ← AdjoinRoot.aeval_eq, Polynomial.aeval_comp,
          Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, AdjoinRoot.aeval_eq]
        rfl
      -- Helper: for any `idx < galsD.length`, the `L_c.eq` test holds iff `idx = (ρ i).val`:
      have htest_iff : ∀ (idx : ℕ) (hidx : idx < galsD.length),
          L_c.eq (polyMod K_dst (polyComp K_dst galsD[idx] α₁) sd.minpoly)
            (polyMod K_dst (polyComp K_dst α₁ sd.galElems[i]) sd.minpoly) = true ↔
          idx = (ρ i).val := by
        intro idx hidx
        have hg_pv : M_dst.PolyValid galsD[idx] := hgalsD_v _ (List.getElem_mem hidx)
        have hmod_lhs_sp := M_dst.polyMod_spec (M_dst.polyComp_spec hg_pv hα₁_pv).1 hm_v hm_mon0.ne_zero
        have hmod_lhs_v : ML.valid (polyMod K_dst (polyComp K_dst galsD[idx] α₁) sd.minpoly) :=
          ⟨hmod_lhs_sp.1, hmod_lhs_sp.2.2⟩
        have hmod_lhs_toF : ML.toF (polyMod K_dst (polyComp K_dst galsD[idx] α₁) sd.minpoly) =
            ((M_dst.polyToF galsD[idx]).map (AdjoinRoot.of m_sd)).eval (ML.toF α₁) := by
          obtain ⟨q, hdiv⟩ := hmod_lhs_sp.2.1
          have hsub : M_dst.polyToF (polyMod K_dst (polyComp K_dst galsD[idx] α₁) sd.minpoly) =
              M_dst.polyToF (polyComp K_dst galsD[idx] α₁) - q * m_sd := by linear_combination -hdiv
          change AdjoinRoot.mk m_sd (M_dst.polyToF (polyMod K_dst (polyComp K_dst galsD[idx] α₁) sd.minpoly)) = _
          rw [hsub, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero,
            (M_dst.polyComp_spec hg_pv hα₁_pv).2, ← AdjoinRoot.aeval_eq, Polynomial.aeval_comp,
            Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, AdjoinRoot.aeval_eq]
          rfl
        rw [ML.eq_iff hmod_lhs_v hmod_rhs_v, hmod_lhs_toF, hmod_rhs_toF, ← hρ i]
        constructor
        · intro heqL
          have heqΩ := congr_arg ιL heqL
          simp only [← Polynomial.eval_map_apply, Polynomial.map_map, hιL_comp] at heqΩ
          have hfin := hroots_inj ⟨idx, hgalsD_len ▸ hidx⟩ (ρ i) heqΩ
          exact congr_arg Fin.val hfin
        · intro hEq; subst hEq; rfl
      -- Now evaluate `findSome?` on `galsD.zipIdx`:
      have hfind : ∀ (l : List (Poly (s_dst.Elem α₀) × ℕ)),
          (∀ p ∈ l, ∃ hlt : p.2 < galsD.length, p.1 = galsD[p.2]) →
          (∃ p ∈ l, p.2 = (ρ i).val) →
          (l.findSome? fun (g, idx) =>
            if L_c.eq (polyMod K_dst (polyComp K_dst g α₁) sd.minpoly)
                (polyMod K_dst (polyComp K_dst α₁ sd.galElems[i]) sd.minpoly)
            then some idx else none) = some (ρ i).val := by
        intro l
        induction l with
        | nil => intro _ ⟨_, h, _⟩; exact nomatch h
        | cons hd tl ih =>
            intro hall hex
            obtain ⟨hlt, hhd⟩ := hall hd (List.mem_cons_self ..)
            simp only [List.findSome?_cons]
            by_cases hcond : L_c.eq (polyMod K_dst (polyComp K_dst hd.1 α₁) sd.minpoly)
                (polyMod K_dst (polyComp K_dst α₁ sd.galElems[i]) sd.minpoly) = true
            · simp only [hcond, ↓reduceIte, Option.some.injEq]
              rw [hhd] at hcond
              exact (htest_iff hd.2 hlt).mp hcond
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              apply ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
              obtain ⟨p, hp, hp_eq⟩ := hex
              rcases List.mem_cons.mp hp with rfl | hp'
              · exfalso; apply hcond; rw [hhd]; exact (htest_iff p.2 hlt).mpr hp_eq
              · exact ⟨p, hp', hp_eq⟩
      apply hfind
      · intro p hp
        obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hk' : k < galsD.length := by simpa using hk
        have hp_eq : p = (galsD[k], k) := by rw [← hpk]; simp [List.getElem_zipIdx]
        rw [hp_eq]; exact ⟨hk', rfl⟩
      · refine ⟨(galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt), (ρ i).val), ?_, rfl⟩
        have hlt : (ρ i).val < (galsD.zipIdx).length := by simp [hgalsD_len]
        have heq : (galsD.zipIdx)[(ρ i).val]'hlt =
            (galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt), (ρ i).val) := by
          simp [List.getElem_zipIdx]
        rw [← heq]; exact List.getElem_mem hlt
    · -- Property 3: `con_closed` pullback!
      intro i j k hconj
      -- First show `(σ i).comp (σ j) = (σ j).comp (σ k)` on `AdjoinRoot m_sd`:
      have hσ_eq : (σ i).comp (σ j) = (σ j).comp (σ k) := by
        apply AdjoinRoot.ringHom_ext
        · ext x; simp [hσ_of]
        · simp only [RingHom.comp_apply, σ, AdjoinRoot.lift_root]
          change σ i (AdjoinRoot.mk m_sd (M_dst.polyToF sd.galElems[j])) =
            σ j (AdjoinRoot.mk m_sd (M_dst.polyToF sd.galElems[k]))
          rw [hσ_mk i (M_dst.polyToF sd.galElems[j]), hσ_mk j (M_dst.polyToF sd.galElems[k])]
          have h1 : ((M_dst.polyToF sd.galElems[j]).map (AdjoinRoot.of m_sd)).eval
              (ML.toF sd.galElems[i]) =
              AdjoinRoot.mk m_sd ((M_dst.polyToF sd.galElems[j]).comp (M_dst.polyToF sd.galElems[i])) := by
            symm
            rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, Polynomial.aeval_def,
              Polynomial.eval₂_eq_eval_map, AdjoinRoot.aeval_eq]; rfl
          have h2 : ((M_dst.polyToF sd.galElems[k]).map (AdjoinRoot.of m_sd)).eval
              (ML.toF sd.galElems[j]) =
              AdjoinRoot.mk m_sd ((M_dst.polyToF sd.galElems[k]).comp (M_dst.polyToF sd.galElems[j])) := by
            symm
            rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, Polynomial.aeval_def,
              Polynomial.eval₂_eq_eval_map, AdjoinRoot.aeval_eq]; rfl
          rw [h1, h2, hconj]
      -- Apply both sides to `ML.toF α₁`:
      have hα_conj_L :
          ((M_dst.polyToF (galsD[(ρ j).val]'(hgalsD_len.symm ▸ (ρ j).isLt))).map (AdjoinRoot.of m_sd)).eval
            (((M_dst.polyToF (galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt))).map (AdjoinRoot.of m_sd)).eval
              (ML.toF α₁)) =
          ((M_dst.polyToF (galsD[(ρ k).val]'(hgalsD_len.symm ▸ (ρ k).isLt))).map (AdjoinRoot.of m_sd)).eval
            (((M_dst.polyToF (galsD[(ρ j).val]'(hgalsD_len.symm ▸ (ρ j).isLt))).map (AdjoinRoot.of m_sd)).eval
              (ML.toF α₁)) := by
        have hstep : ∀ (a b : Fin sd.galElems.length),
            σ a (σ b (ML.toF α₁)) =
            ((M_dst.polyToF (galsD[(ρ b).val]'(hgalsD_len.symm ▸ (ρ b).isLt))).map (AdjoinRoot.of m_sd)).eval
              (((M_dst.polyToF (galsD[(ρ a).val]'(hgalsD_len.symm ▸ (ρ a).isLt))).map (AdjoinRoot.of m_sd)).eval
                (ML.toF α₁)) := by
          intro a b
          have hb : σ b (ML.toF α₁) =
              ((M_dst.polyToF (galsD[(ρ b).val]'(hgalsD_len.symm ▸ (ρ b).isLt))).map (AdjoinRoot.of m_sd)).eval
                (ML.toF α₁) := by
            rw [hρ b]; exact hσ_mk b (M_dst.polyToF α₁)
          have ha : σ a (ML.toF α₁) =
              ((M_dst.polyToF (galsD[(ρ a).val]'(hgalsD_len.symm ▸ (ρ a).isLt))).map (AdjoinRoot.of m_sd)).eval
                (ML.toF α₁) := by
            rw [hρ a]; exact hσ_mk a (M_dst.polyToF α₁)
          rw [hb, ← Polynomial.eval_map_apply, Polynomial.map_map]
          have hcomp : (σ a).comp (AdjoinRoot.of m_sd) = AdjoinRoot.of m_sd := by
            ext x; exact hσ_of a x
          rw [hcomp, ha]
        have heq_app := congr_arg (fun f : AdjoinRoot m_sd →+* AdjoinRoot m_sd => f (ML.toF α₁)) hσ_eq
        simp only [RingHom.comp_apply] at heq_app
        rw [← hstep i j, ← hstep j k, heq_app]
      -- Push to `Ω` via `ιL`:
      have hα_conj_Ω :
          ((M_dst.polyToF (galsD[(ρ j).val]'(hgalsD_len.symm ▸ (ρ j).isLt))).map ι).eval
            (((M_dst.polyToF (galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt))).map ι).eval α) =
          ((M_dst.polyToF (galsD[(ρ k).val]'(hgalsD_len.symm ▸ (ρ k).isLt))).map ι).eval
            (((M_dst.polyToF (galsD[(ρ j).val]'(hgalsD_len.symm ▸ (ρ j).isLt))).map ι).eval α) := by
        have h1 := congr_arg ιL hα_conj_L
        simp only [← Polynomial.eval_map_apply, Polynomial.map_map, hιL_comp] at h1
        exact h1
      -- Pull back to `AdjoinRoot (M_src.polyToF st.coverPoly)` using `adjoinRootSpecHom φ_gen`:
      let m_src := M_src.polyToF st.coverPoly
      let ψ := adjoinRootSpecHom φ_gen hwf.cover_monic hcov_R hα_root_src
      -- For any `a b : Fin st.galElems.length`, `AdjoinRoot.mk m_src (g_b.comp g_a)` is one of `g_r`:
      have hcomp_in_gals : ∀ (a b : Fin st.galElems.length), ∃ r : Fin st.galElems.length,
          AdjoinRoot.mk m_src ((M_src.polyToF st.galElems[b]).comp (M_src.polyToF st.galElems[a])) =
            AdjoinRoot.mk m_src (M_src.polyToF st.galElems[r]) := by
        intro a b
        have hroot_a : (m_src.map (AdjoinRoot.of m_src)).eval
            (AdjoinRoot.mk m_src (M_src.polyToF st.galElems[a])) = 0 := by
          rw [hwf.gal_splits, Polynomial.eval_list_prod]
          apply List.prod_eq_zero
          refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨st.galElems[a], List.getElem_mem a.isLt, rfl⟩, ?_⟩
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_self _
        have hroot_b : (m_src.map (AdjoinRoot.of m_src)).eval
            (AdjoinRoot.mk m_src (M_src.polyToF st.galElems[b])) = 0 := by
          rw [hwf.gal_splits, Polynomial.eval_list_prod]
          apply List.prod_eq_zero
          refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨st.galElems[b], List.getElem_mem b.isLt, rfl⟩, ?_⟩
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_self _
        let τa : AdjoinRoot m_src →+* AdjoinRoot m_src :=
          AdjoinRoot.lift (AdjoinRoot.of m_src) (AdjoinRoot.mk m_src (M_src.polyToF st.galElems[a]))
            (by rw [← Polynomial.eval_map]; exact hroot_a)
        have hroot_ba : (m_src.map (AdjoinRoot.of m_src)).eval
            (τa (AdjoinRoot.mk m_src (M_src.polyToF st.galElems[b]))) = 0 := by
          have h1 := congr_arg τa hroot_b
          rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map] at h1
          have hc : τa.comp (AdjoinRoot.of m_src) = AdjoinRoot.of m_src := by
            ext x; simp [τa]
          rwa [hc] at h1
        have hτa_b : τa (AdjoinRoot.mk m_src (M_src.polyToF st.galElems[b])) =
            AdjoinRoot.mk m_src ((M_src.polyToF st.galElems[b]).comp (M_src.polyToF st.galElems[a])) := by
          rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂,
            Polynomial.eval₂_eq_eval_map]
          have hc : τa.comp (algebraMap F_src (AdjoinRoot m_src)) = AdjoinRoot.of m_src := by
            ext x; simp [τa]
          rw [hc, AdjoinRoot.lift_root]
          symm
          rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, Polynomial.aeval_def,
            Polynomial.eval₂_eq_eval_map, AdjoinRoot.aeval_eq]
          rfl
        rw [hτa_b, hwf.gal_splits, Polynomial.eval_list_prod] at hroot_ba
        obtain ⟨fl, hfl, hfl0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hroot_ba)
        obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hfl
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hg0
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hfl0
        exact ⟨⟨r, hr⟩, hfl0⟩
      obtain ⟨r₁, hr₁⟩ := hcomp_in_gals (ρ i) (ρ j)
      obtain ⟨r₂, hr₂⟩ := hcomp_in_gals (ρ j) (ρ k)
      -- Evaluate `ψ` on both compositions to show `r₁ = r₂`:
      have hψ_comp : ∀ (a b r : Fin st.galElems.length),
          AdjoinRoot.mk m_src ((M_src.polyToF st.galElems[b]).comp (M_src.polyToF st.galElems[a])) =
            AdjoinRoot.mk m_src (M_src.polyToF st.galElems[r]) →
          ((M_dst.polyToF (galsD[b.val]'(hgalsD_len.symm ▸ b.isLt))).map ι).eval
            (((M_dst.polyToF (galsD[a.val]'(hgalsD_len.symm ▸ a.isLt))).map ι).eval α) =
          ((M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).map ι).eval α := by
        intro a b r hEq
        have hcomp_R : ∀ t, ((M_src.polyToF st.galElems[b]).comp (M_src.polyToF st.galElems[a])).coeff t ∈ R_src :=
          poly_comp_mem_subring (hgals_R b) (hgals_R a)
        obtain ⟨h1_mem, h1_eq⟩ := adjoinRootSpecHom_mk φ_gen hwf.cover_monic hcov_R hα_root_src hcomp_R
        obtain ⟨h2_mem, h2_eq⟩ := adjoinRootSpecHom_mk φ_gen hwf.cover_monic hcov_R hα_root_src (hgals_R r)
        have hψ_eq : ψ ⟨_, h1_mem⟩ = ψ ⟨_, h2_mem⟩ := congr_arg ψ (Subtype.ext hEq)
        rw [h1_eq, h2_eq, polyMapSubring_comp φ_gen (hgals_R b) (hgals_R a) hcomp_R,
          Polynomial.eval_comp, hgals_map b, hgals_map a, hgals_map r] at hψ_eq
        exact hψ_eq
      have hr_eq : r₁ = r₂ := hroots_inj r₁ r₂ (by
        rw [← hψ_comp (ρ i) (ρ j) r₁ hr₁, ← hψ_comp (ρ j) (ρ k) r₂ hr₂, hα_conj_Ω])
      subst hr_eq
      exact hwf.con_closed (ρ i) (ρ j) (ρ k) (hr₁.trans hr₂.symm)

/-- Pointwise Frobenius compatibility of Galois cover pullback over a finite field `K`:
if `covD^{φ_dst} = (st.coverPoly^{φ_src})^{Frob^{M_pow}}` and similarly for `galsD`, then for any
root `β : AlgebraicClosure K` of `sd.minpoly^{φ_dst}` with `β ^ |K| = (sd.galElems[i]^{φ_dst})(β)`,
we have `st.Holds engM hK a ↔ st.con.getD (ρ i).val false = true`! -/
lemma galCover_pullback_holds {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n m : ℕ} {st : TowerStratum α₀ m} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (st.tower.field eng.K₀) F_src}
    (hwf : TowerStratumWFAt M₀ st F_src M_src)
    {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
    (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
    {a_dst : Fin n → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    {a_src : Fin m → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hwf.towerWF a_src R_src φ_src)
    (hnz_src : ∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a_src u ∧
      ∃ hu : M_src.toF u ∈ R_src, φ_src ⟨M_src.toF u, hu⟩ ≠ 0)
    (hcov_def_src : ∀ c ∈ st.coverPoly, ElemDefinedAt engM hK st.tower a_src c)
    (hgal_def_src : ∀ g ∈ st.galElems, ∀ c ∈ g, ElemDefinedAt engM hK st.tower a_src c)
    (hcharK : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP K eng.charP))
    (M_pow : ℕ)
    (covD : Poly (s_dst.Elem α₀)) (hcovD_v : M_dst.PolyValid covD)
    (hcovD_R : ∀ j, (M_dst.polyToF covD).coeff j ∈ R_dst)
    (hcov_R : ∀ j, (M_src.polyToF st.coverPoly).coeff j ∈ R_src)
    (hcov_frob : polyMapSubring φ_dst (M_dst.polyToF covD) hcovD_R =
      (polyMapSubring φ_src (M_src.polyToF st.coverPoly) hcov_R).map (frobPowKHom K hcharK M_pow))
    (hcovD_sepK : (polyMapSubring φ_dst (M_dst.polyToF covD) hcovD_R).Separable)
    (galsD : List (Poly (s_dst.Elem α₀)))
    (hgalsD_len : galsD.length = st.galElems.length)
    (hgalsD_R : ∀ r : Fin st.galElems.length, ∀ j,
      (M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).coeff j ∈ R_dst)
    (hgals_R : ∀ r : Fin st.galElems.length, ∀ j, (M_src.polyToF st.galElems[r]).coeff j ∈ R_src)
    (hgals_frob : ∀ r : Fin st.galElems.length,
      polyMapSubring φ_dst (M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))) (hgalsD_R r) =
      (polyMapSubring φ_src (M_src.polyToF st.galElems[r]) (hgals_R r)).map (frobPowKHom K hcharK M_pow))
    (sd_minpoly : Poly (s_dst.Elem α₀)) (hm_v : M_dst.PolyValid sd_minpoly)
    (hm_mon : (M_dst.polyToF sd_minpoly).Monic) (hm_irred : Irreducible (M_dst.polyToF sd_minpoly))
    (hm_R : ∀ j, (M_dst.polyToF sd_minpoly).coeff j ∈ R_dst)
    (sd_galElems : List (Poly (s_dst.Elem α₀)))
    (hsd_gal_R : ∀ i : Fin sd_galElems.length, ∀ j, (M_dst.polyToF sd_galElems[i]).coeff j ∈ R_dst)
    (α₁ : Poly (s_dst.Elem α₀)) (hα₁_R : ∀ j, (M_dst.polyToF α₁).coeff j ∈ R_dst)
    (hα₁_root :
      haveI : Fact (Irreducible (M_dst.polyToF sd_minpoly)) := ⟨hm_irred⟩
      ((M_dst.polyToF covD).map (AdjoinRoot.of (M_dst.polyToF sd_minpoly))).eval
        (AdjoinRoot.mk (M_dst.polyToF sd_minpoly) (M_dst.polyToF α₁)) = 0)
    (ρ : Fin sd_galElems.length → Fin st.galElems.length)
    (hρ : ∀ i : Fin sd_galElems.length,
      haveI : Fact (Irreducible (M_dst.polyToF sd_minpoly)) := ⟨hm_irred⟩
      ((M_dst.polyToF (galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt))).map
        (AdjoinRoot.of (M_dst.polyToF sd_minpoly))).eval
        (AdjoinRoot.mk (M_dst.polyToF sd_minpoly) (M_dst.polyToF α₁)) =
      ((M_dst.polyToF α₁).map
        (AdjoinRoot.of (M_dst.polyToF sd_minpoly))).eval
        (AdjoinRoot.mk (M_dst.polyToF sd_minpoly) (M_dst.polyToF sd_galElems[i])))
    (β : AlgebraicClosure K)
    (hβ_root : ((polyMapSubring φ_dst (M_dst.polyToF sd_minpoly) hm_R).map
      (algebraMap K (AlgebraicClosure K))).eval β = 0)
    (i : Fin sd_galElems.length)
    (hβ_frob : β ^ Fintype.card K =
      ((polyMapSubring φ_dst (M_dst.polyToF sd_galElems[i]) (hsd_gal_R i)).map
        (algebraMap K (AlgebraicClosure K))).eval β) :
    st.Holds engM hK a_src ↔ st.con.getD (ρ i).val false = true := by
  haveI : Fact (Irreducible (M_dst.polyToF sd_minpoly)) := ⟨hm_irred⟩
  let ΩK := AlgebraicClosure K
  let ιK : K →+* ΩK := algebraMap K ΩK
  let φΩ : R_dst →+* ΩK := ιK.comp φ_dst
  have hcharΩ : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP ΩK eng.charP) := by
    rcases hcharK with h0 | ⟨hp, hcp⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hp, RingHom.charP_iff_charP ιK eng.charP |>.mp hcp⟩
  -- Build `ψ_β : adjoinRootSpecSubring R_dst m_sd →+* ΩK` sending `root ↦ β`:
  have hm_evalΩ : (polyMapSubring φΩ (M_dst.polyToF sd_minpoly) hm_R).eval β = 0 := by
    have hmap : polyMapSubring φΩ (M_dst.polyToF sd_minpoly) hm_R =
        (polyMapSubring φ_dst (M_dst.polyToF sd_minpoly) hm_R).map ιK := by
      unfold polyMapSubring; rw [Polynomial.map_map]
    rw [hmap]; exact hβ_root
  let ψ := adjoinRootSpecHom φΩ hm_mon hm_R hm_evalΩ
  let α : ΩK := ((polyMapSubring φ_dst (M_dst.polyToF α₁) hα₁_R).map ιK).eval β
  -- Helper: evaluating `ψ` on `((M_dst.polyToF P).map (AdjoinRoot.of m_sd)).eval (AdjoinRoot.mk m_sd (M_dst.polyToF Q))`:
  have hψ_eval_comp : ∀ (P Q : Poly (s_dst.Elem α₀))
      (hP_R : ∀ j, (M_dst.polyToF P).coeff j ∈ R_dst)
      (hQ_R : ∀ j, (M_dst.polyToF Q).coeff j ∈ R_dst),
      ∃ hmem : ((M_dst.polyToF P).map (AdjoinRoot.of (M_dst.polyToF sd_minpoly))).eval
          (AdjoinRoot.mk (M_dst.polyToF sd_minpoly) (M_dst.polyToF Q)) ∈
          adjoinRootSpecSubring R_dst (M_dst.polyToF sd_minpoly),
        ψ ⟨_, hmem⟩ =
          ((polyMapSubring φ_dst (M_dst.polyToF P) hP_R).map ιK).eval
            (((polyMapSubring φ_dst (M_dst.polyToF Q) hQ_R).map ιK).eval β) := by
    intro P Q hP_R hQ_R
    have hcomp_R : ∀ j, ((M_dst.polyToF P).comp (M_dst.polyToF Q)).coeff j ∈ R_dst :=
      poly_comp_mem_subring hP_R hQ_R
    have heq_mk : ((M_dst.polyToF P).map (AdjoinRoot.of (M_dst.polyToF sd_minpoly))).eval
        (AdjoinRoot.mk (M_dst.polyToF sd_minpoly) (M_dst.polyToF Q)) =
        AdjoinRoot.mk (M_dst.polyToF sd_minpoly) ((M_dst.polyToF P).comp (M_dst.polyToF Q)) := by
      symm
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map, AdjoinRoot.aeval_eq]
      rfl
    obtain ⟨hmem, heq⟩ := adjoinRootSpecHom_mk φΩ hm_mon hm_R hm_evalΩ hcomp_R
    refine ⟨heq_mk.symm ▸ hmem, ?_⟩
    have hsub : (⟨_, heq_mk.symm ▸ hmem⟩ : adjoinRootSpecSubring R_dst (M_dst.polyToF sd_minpoly)) =
        ⟨_, hmem⟩ := Subtype.ext heq_mk
    rw [hsub, heq, polyMapSubring_comp φΩ hP_R hQ_R hcomp_R, Polynomial.eval_comp]
    have hP_map : polyMapSubring φΩ (M_dst.polyToF P) hP_R =
        (polyMapSubring φ_dst (M_dst.polyToF P) hP_R).map ιK := by
      unfold polyMapSubring; rw [Polynomial.map_map]
    have hQ_map : polyMapSubring φΩ (M_dst.polyToF Q) hQ_R =
        (polyMapSubring φ_dst (M_dst.polyToF Q) hQ_R).map ιK := by
      unfold polyMapSubring; rw [Polynomial.map_map]
    rw [hP_map, hQ_map]
  -- 1. `α` is a root of `covD^{φ_dst}`:
  have hα_root_covD : ((polyMapSubring φ_dst (M_dst.polyToF covD) hcovD_R).map ιK).eval α = 0 := by
    obtain ⟨hmem, heq⟩ := hψ_eval_comp covD α₁ hcovD_R hα₁_R
    rw [← heq]
    have h0 : (⟨_, hmem⟩ : adjoinRootSpecSubring R_dst (M_dst.polyToF sd_minpoly)) = 0 :=
      Subtype.ext hα₁_root
    rw [h0, map_zero]
  -- 2. `α ^ |K| = (galsD[ρ i]^{φ_dst})(α)`:
  have hα_frob_galsD : α ^ Fintype.card K =
      ((polyMapSubring φ_dst (M_dst.polyToF (galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt)))
        (hgalsD_R (ρ i))).map ιK).eval α := by
    -- Since `α₁^{φ_dst}` has coefficients in `K` (fixed by `x ↦ x ^ |K|`),
    -- `α ^ |K| = ((α₁^{φ_dst}).map ιK).eval (β ^ |K|) = ((α₁^{φ_dst}).map ιK).eval ((sd_galElems[i]^{φ_dst})(β))`:
    have hpow_eval : ∀ (P : Polynomial K) (x : ΩK),
        (P.map ιK).eval x ^ Fintype.card K = (P.map ιK).eval (x ^ Fintype.card K) := by
      intro P x
      -- In characteristic `p_K = ringChar K`, `|K|` is a power of `p_K`, so `y ↦ y ^ |K|` is a ring hom fixing `K`!
      have : CharP ΩK (ringChar K) := (RingHom.charP_iff_charP ιK (ringChar K)).mp (ringChar.charP K)
      obtain ⟨nK, hpK, hcard⟩ := FiniteField.card K (ringChar K)
      rw [hcard]
      let fK : ΩK →+* ΩK := frobPowKHom ΩK (Or.inr ⟨hpK, inferInstance⟩) (nK : ℕ)
      have hfK_apply : ∀ y : ΩK, fK y = y ^ (ringChar K ^ (nK : ℕ)) := fun y => by
        change frobPowK (ringChar K) (nK : ℕ) y = _
        simp [frobPowK, hpK.ne_zero]
      rw [← hfK_apply, ← hfK_apply, ← Polynomial.eval_map_apply, Polynomial.map_map]
      congr 1
      ext j; rw [Polynomial.coeff_map, Polynomial.coeff_map, RingHom.comp_apply, hfK_apply,
        ← map_pow, ← hcard, FiniteField.pow_card]
    rw [hpow_eval, hβ_frob]
    obtain ⟨hmem1, heq1⟩ := hψ_eval_comp (galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt)) α₁
      (hgalsD_R (ρ i)) hα₁_R
    obtain ⟨hmem2, heq2⟩ := hψ_eval_comp α₁ sd_galElems[i] hα₁_R (hsd_gal_R i)
    rw [← heq1, ← heq2]
    congr 1; exact Subtype.ext (hρ i).symm
  -- 3. Unshift `α` by `frobPowK eng.charP M_pow` to get a root `α₀ : ΩK` of `st.coverPoly^{φ_src}`:
  obtain ⟨α₀, hα₀_eq⟩ := exists_frobPowK_root hcharΩ M_pow α
  let fΩ : ΩK →+* ΩK := frobPowKHom ΩK hcharΩ M_pow
  let fK : K →+* K := frobPowKHom K hcharK M_pow
  have hf_comm : fΩ.comp ιK = ιK.comp fK := by
    ext x
    change frobPowK eng.charP M_pow (ιK x) = ιK (frobPowK eng.charP M_pow x)
    rcases hcharK with h0 | ⟨hp, _⟩
    · simp [frobPowK, h0]
    · simp [frobPowK, hp.ne_zero, map_pow]
  have hcov_src_sep : (polyMapSubring φ_src (M_src.polyToF st.coverPoly) hcov_R).Separable := by
    rw [hcov_frob, Polynomial.separable_map fK] at hcovD_sepK
    exact hcovD_sepK
  have hα₀_root : ((polyMapSubring φ_src (M_src.polyToF st.coverPoly) hcov_R).map ιK).eval α₀ = 0 := by
    apply fΩ.injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf_comm, ← Polynomial.map_map,
      ← hcov_frob]
    change ((polyMapSubring φ_dst (M_dst.polyToF covD) hcovD_R).map ιK).eval
      (frobPowK eng.charP M_pow α₀) = 0
    rw [hα₀_eq]; exact hα_root_covD
  have hα₀_frob : α₀ ^ Fintype.card K =
      ((polyMapSubring φ_src (M_src.polyToF st.galElems[ρ i]) (hgals_R (ρ i))).map ιK).eval α₀ := by
    apply fΩ.injective
    rw [map_pow, ← Polynomial.eval_map_apply, Polynomial.map_map, hf_comm, ← Polynomial.map_map,
      ← hgals_frob (ρ i)]
    change (frobPowK eng.charP M_pow α₀) ^ Fintype.card K =
      ((polyMapSubring φ_dst (M_dst.polyToF (galsD[(ρ i).val]'(hgalsD_len.symm ▸ (ρ i).isLt)))
        (hgalsD_R (ρ i))).map ιK).eval (frobPowK eng.charP M_pow α₀)
    rw [hα₀_eq]; exact hα_frob_galsD
  -- 4. Apply `TowerStratum.holds_iff_at_root` at `α₀`!
  obtain ⟨r, hr_R, hr_frob, hr_uniq, hholds_iff⟩ :=
    TowerStratum.holds_iff_at_root hwf hsp_src hnz_src hcov_def_src hgal_def_src
      hcov_R hcov_src_sep α₀ hα₀_root
  have hr_eq : ρ i = r := hr_uniq (ρ i) (hgals_R (ρ i)) hα₀_frob
  rw [hholds_iff, hr_eq]

end FODecide.FinFields
