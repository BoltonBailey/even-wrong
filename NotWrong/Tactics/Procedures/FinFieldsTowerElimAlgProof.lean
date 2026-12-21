/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerTotalProof
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Quantifier Elimination on Algebraic Steps (`.alg`): Open-Branch Correctness

Proves:
1. `elimExAlg_triv_main_spec`: open-branch correctness for `.alg` strata with trivial cover
   (`galElems.length ≤ 1`).
2. `elimExAlg_nontriv_main_spec`: open-branch correctness for `.alg` strata with nontrivial cover
   (`¬ galElems.length ≤ 1`), including Galois-invariance descent of `prodCovL1` to `prodCovK'`.
-/

@[expose] public section

namespace FODecide.FinFields

lemma foldl_max_le {α : Type} (f : α → ℕ) (xs : List α) (init : ℕ) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨le_refl _, fun _ h => by simp at h⟩
  | cons a rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx'

lemma frobPow_surj_finField {K : Type*} [Field K] [Fintype K] {p : ℕ}
    (hp : p = 0 ∨ (p.Prime ∧ CharP K p)) (e : ℕ) :
    Function.Surjective (fun x : K => if p = 0 then x else x ^ (p ^ e)) := by
  rcases hp with rfl | ⟨hp_pr, hchar⟩
  · exact fun x => ⟨x, rfl⟩
  · simp only [hp_pr.ne_zero, ↓reduceIte]
    haveI : Fact p.Prime := ⟨hp_pr⟩
    haveI : CharP K p := hchar
    have hinj : Function.Injective (fun x : K => x ^ (p ^ e)) := by
      intro x y hxy
      dsimp only at hxy
      have h0 : (x - y) ^ (p ^ e) = 0 := by
        rw [sub_pow_char_pow _ _ _, hxy, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
    exact Finite.injective_iff_surjective.mp hinj

/-- On a finite field `K`, an element `α : AlgebraicClosure K` lies in the range of `algebraMap K _`
iff `α ^ Fintype.card K = α`. -/
lemma mem_range_algebraMap_iff_frob {K : Type*} [Field K] [Fintype K]
    (α : AlgebraicClosure K) :
    (∃ y : K, algebraMap K (AlgebraicClosure K) y = α) ↔ α ^ Fintype.card K = α := by
  classical
  let q := Fintype.card K
  let Kbar := AlgebraicClosure K
  let iK : K →+* Kbar := algebraMap K Kbar
  constructor
  · rintro ⟨y, rfl⟩
    rw [← map_pow, FiniteField.pow_card y]
  · intro hfrob
    -- The polynomial `X^q - X` over `Kbar` has at most `q` roots, and `iK '' Set.univ` already has `q` roots!
    let P : Polynomial Kbar := Polynomial.X ^ q - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have h1 : P.coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
      have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        show (1 : ℕ) ≠ q by omega, ↓reduceIte, zero_sub, neg_eq_zero, one_ne_zero] at h1
    have hP_deg : P.natDegree ≤ q := by
      have hq_pos : 1 ≤ q := Fintype.card_pos
      calc P.natDegree ≤ max (Polynomial.X ^ q : Polynomial Kbar).natDegree (Polynomial.X : Polynomial Kbar).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ = max q 1 := by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
        _ = q := max_eq_left hq_pos
    let S : Finset Kbar := Finset.univ.image iK
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ iK.injective, Finset.card_univ]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← map_pow, FiniteField.pow_card y, sub_self]
    have hroots_card : P.roots.toFinset.card ≤ q :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hP_deg)
    have hS_eq : S = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (hS_card.symm ▸ hroots_card)
    have hα_mem : α ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      show P.eval α = 0
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, q, hfrob, sub_self]
    rw [← hS_eq] at hα_mem
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hα_mem
    exact ⟨y, hy⟩

/-- If `m` is monic, irreducible, separable over `F`, and splits in `AdjoinRoot m` into `galElems`,
then `AdjoinRoot m` is Galois over `F`, and any element fixed by all `F`-automorphisms lies in
`range (AdjoinRoot.of m)`. -/
lemma adjoinRoot_fixed_mem_range {α : Type} {K_c : CompField α} {F : Type} [Field F]
    {M : CompFieldModel K_c F} {m : Poly α} (hm_v : M.PolyValid m)
    (hm_mon : (M.polyToF m).Monic) [hm_irred : Fact (Irreducible (M.polyToF m))]
    (hm_sep : (M.polyToF m).Separable)
    {galElems : List (Poly α)}
    (hgal_splits : (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) =
      (galElems.map fun g =>
        (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
          Polynomial.C ((M.extFieldModel m hm_v).toF g)).prod)
    (x : AdjoinRoot (M.polyToF m))
    (hfix : ∀ σ : AdjoinRoot (M.polyToF m) ≃ₐ[F] AdjoinRoot (M.polyToF m), σ x = x) :
    ∃ c : F, AdjoinRoot.of (M.polyToF m) c = x := by
  let L := AdjoinRoot (M.polyToF m)
  haveI : FiniteDimensional F L := (AdjoinRoot.powerBasis hm_mon.ne_zero).finite
  have hsplits_m : Polynomial.Splits ((M.polyToF m).map (algebraMap F L)) := by
    rw [Polynomial.splits_iff_exists_multiset]
    refine ⟨(galElems.map (M.extFieldModel m hm_v).toF : Multiset L), ?_⟩
    have hlc : ((M.polyToF m).map (algebraMap F L)).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_map_of_injective (algebraMap F L).injective, hm_mon.leadingCoeff, map_one]
    rw [hlc, map_one, one_mul]
    change (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) = _
    rw [hgal_splits]
    simp [Multiset.map_coe, List.map_map, Function.comp_def]
  haveI : Polynomial.IsSplittingField F L (M.polyToF m) :=
    ⟨hsplits_m, by
      rw [eq_top_iff]
      intro y _
      have htop := PowerBasis.adjoin_gen_eq_top (AdjoinRoot.powerBasis hm_mon.ne_zero)
      rw [AdjoinRoot.powerBasis_gen hm_mon.ne_zero] at htop
      have hroot_mem : AdjoinRoot.root (M.polyToF m) ∈ (M.polyToF m).rootSet L := by
        rw [Polynomial.mem_rootSet_of_ne hm_mon.ne_zero, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      have hy_mem : y ∈ Algebra.adjoin F ({AdjoinRoot.root (M.polyToF m)} : Set L) := by
        rw [htop]; trivial
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hroot_mem) hy_mem⟩
  haveI : IsGalois F L := IsGalois.of_separable_splitting_field hm_sep
  have hx_mem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := fun ⟨σ, _⟩ => hfix σ
  rw [IsGalois.fixedField_top] at hx_mem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx_mem
  exact ⟨c, hc⟩

/-- If `c : Poly α` is valid in `M.extFieldModel m hm_v` (so `deg(c) < deg(m)`) and its image in
`AdjoinRoot (M.polyToF m)` equals `AdjoinRoot.of (M.polyToF m) x`, then `M.toF (polyCoeff K_c c 0) = x`. -/
lemma extFieldModel_const_coeff0 {α : Type} {K_c : CompField α} {F : Type} [Field F]
    {M : CompFieldModel K_c F} {m : Poly α} (hm_v : M.PolyValid m)
    [hm_irred : Fact (Irreducible (M.polyToF m))]
    (c : Poly α) (hc_v : (M.extFieldModel m hm_v).valid c)
    (x : F) (heq : (M.extFieldModel m hm_v).toF c = AdjoinRoot.of (M.polyToF m) x) :
    M.toF (polyCoeff K_c c 0) = x := by
  have hmk : AdjoinRoot.mk (M.polyToF m) (M.polyToF c - Polynomial.C x) = 0 := by
    rw [map_sub, AdjoinRoot.mk_C]; exact sub_eq_zero.mpr heq
  have hdvd : M.polyToF m ∣ M.polyToF c - Polynomial.C x :=
    (AdjoinRoot.mk_eq_zero).mp hmk
  have hsub_zero : M.polyToF c - Polynomial.C x = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg_lt : (M.polyToF c - Polynomial.C x).natDegree < (M.polyToF m).natDegree := by
      calc (M.polyToF c - Polynomial.C x).natDegree
          ≤ max (M.polyToF c).natDegree (Polynomial.C x).natDegree := Polynomial.natDegree_sub_le _ _
        _ = (M.polyToF c).natDegree := by rw [Polynomial.natDegree_C]; exact max_eq_left (Nat.zero_le _)
        _ < (M.polyToF m).natDegree := by
            rcases hc_v.2 with h0 | hlt
            · rw [h0, Polynomial.natDegree_zero]; exact hm_irred.out.natDegree_pos
            · exact hlt
    omega
  have hc_eq : M.polyToF c = Polynomial.C x := sub_eq_zero.mp hsub_zero
  have h0 : (M.polyToF c).coeff 0 = x := by rw [hc_eq, Polynomial.coeff_C_zero]
  rw [← h0, M.polyToF_coeff]
  cases c with
  | nil => simp [polyCoeff, M.toF_zero]
  | cons a rest => simp [polyCoeff]

/-- Helper: `polyCoeff K_c c 0` is valid in `M` whenever `c` is `PolyValid` in `M`. -/
lemma polyCoeff_zero_valid {α : Type} {K_c : CompField α} {F : Type} [Field F]
    {M : CompFieldModel K_c F} {c : Poly α} (hc : M.PolyValid c) :
    M.valid (polyCoeff K_c c 0) := by
  cases c with
  | nil => exact M.valid_zero
  | cons a _ => exact hc a (List.mem_cons_self ..)

/-- Evaluating a polynomial with coefficients in `K` at `β ^ |K|` in `AlgebraicClosure K`
equals `(p.eval β) ^ |K|`. -/
lemma eval_map_frob_pow {K : Type*} [Field K] [Fintype K]
    (p : Polynomial K) (β : AlgebraicClosure K) :
    (p.map (algebraMap K (AlgebraicClosure K))).eval (β ^ Fintype.card K) =
      ((p.map (algebraMap K (AlgebraicClosure K))).eval β) ^ Fintype.card K := by
  obtain ⟨k, hprime, hcard⟩ := FiniteField.card K (ringChar K)
  haveI : Fact (ringChar K).Prime := ⟨hprime⟩
  haveI : CharP (AlgebraicClosure K) (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective (ringChar K)
  have hpow_add : ∀ x y : AlgebraicClosure K,
      (x + y) ^ Fintype.card K = x ^ Fintype.card K + y ^ Fintype.card K := by
    intro x y; rw [hcard]; exact add_pow_char_pow x y (ringChar K) k
  refine Polynomial.induction_on' p (fun f g hf hg => ?_) (fun n a => ?_)
  · simp only [Polynomial.map_add, Polynomial.eval_add, hf, hg, hpow_add]
  · simp only [Polynomial.map_monomial, Polynomial.eval_monomial, mul_pow, ← pow_mul, mul_comm n]
    rw [← map_pow, FiniteField.pow_card a]

/-- `polyMapSubring` maps `(p.map (AdjoinRoot.of m))` to `(polyMapSubring φ' p).map iK`
under `adjoinRootSpecHom (iK.comp φ')`. -/
lemma polyMapSubring_comp_map {F K L : Type*} [CommRing F] [CommRing K] [CommRing L]
    {R : Subring F} (φ : R →+* K) (i : K →+* L) (p : Polynomial F)
    (hp : ∀ j, p.coeff j ∈ R) :
    polyMapSubring (i.comp φ) p hp = (polyMapSubring φ p hp).map i := by
  ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]; rfl

/-- If `f` splits in `AdjoinRoot m` as `∏ r ∈ roots, (X - C (AdjoinRoot.mk m r))`,
then under `adjoinRootSpecHom (iK.comp φ')` at a root `β` of `m_K`,
`f_K.map iK = ∏ r ∈ roots, (X - C ((r_K.map iK).eval β))`. -/
lemma splits_evalβ {α : Type} {K_c : CompField α} {F K : Type} [Field F] [Field K]
    {M : CompFieldModel K_c F} {m : Poly α} (hm_v : M.PolyValid m)
    (hm_mon : (M.polyToF m).Monic) (hm_irred : Irreducible (M.polyToF m))
    {R' : Subring F} (φ' : R' →+* K)
    {hm_R' : ∀ j, (M.polyToF m).coeff j ∈ R'}
    {β : AlgebraicClosure K}
    (hβ_root : ((polyMapSubring φ' (M.polyToF m) hm_R').map (algebraMap K (AlgebraicClosure K))).eval β = 0)
    {f : Poly α} (hf_R' : ∀ j, (M.polyToF f).coeff j ∈ R')
    {roots : List (Poly α)} (hroots_R' : ∀ r ∈ roots, ∀ j, (M.polyToF r).coeff j ∈ R')
    (hroots_splits : (M.polyToF f).map (AdjoinRoot.of (M.polyToF m)) =
      (roots.map fun r =>
        (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
          Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).prod) :
    (polyMapSubring φ' (M.polyToF f) hf_R').map (algebraMap K (AlgebraicClosure K)) =
      (roots.attach.map fun ⟨r, hr⟩ =>
        (Polynomial.X : Polynomial (AlgebraicClosure K)) -
          Polynomial.C (((polyMapSubring φ' (M.polyToF r) (hroots_R' r hr)).map
            (algebraMap K (AlgebraicClosure K))).eval β)).prod := by
  let Kbar := AlgebraicClosure K
  let iK : K →+* Kbar := algebraMap K Kbar
  have hβ_root' : (polyMapSubring (iK.comp φ') (M.polyToF m) hm_R').eval β = 0 := by
    rw [polyMapSubring_comp_map]; exact hβ_root
  let R_L := adjoinRootSpecSubring R' (M.polyToF m)
  let ψ : R_L →+* Kbar := adjoinRootSpecHom (iK.comp φ') hm_mon hm_R' hβ_root'
  -- Build the lift of each factor `X - C (mk m r)` in `Polynomial R_L`:
  have hlin_mem : ∀ (r : Poly α) (hr : r ∈ roots),
      ∃ hmem : AdjoinRoot.mk (M.polyToF m) (M.polyToF r) ∈ R_L,
        ψ ⟨AdjoinRoot.mk (M.polyToF m) (M.polyToF r), hmem⟩ =
          ((polyMapSubring φ' (M.polyToF r) (hroots_R' r hr)).map iK).eval β := by
    intro r hr
    obtain ⟨hmem, heq⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' r hr)
    refine ⟨hmem, heq.trans ?_⟩
    rw [polyMapSubring_comp_map]
  -- Prove by induction on `roots` that `∏ r, (X - C (mk m r))` has coeffs in `R_L` and maps under `ψ` to the RHS:
  have hprod : ∀ (rs : List (Poly α)) (hrs : ∀ r ∈ rs, ∀ j, (M.polyToF r).coeff j ∈ R'),
      ∃ hP_mem : ∀ j, ((rs.map fun r =>
          (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
            Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).prod).coeff j ∈ R_L,
        polyMapSubring ψ ((rs.map fun r =>
          (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
            Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).prod) hP_mem =
        (rs.attach.map fun ⟨r, hr⟩ =>
          (Polynomial.X : Polynomial Kbar) -
            Polynomial.C (((polyMapSubring φ' (M.polyToF r) (hrs r hr)).map iK).eval β)).prod := by
    intro rs
    induction rs with
    | nil =>
        intro _
        refine ⟨fun j => by rw [List.map_nil, List.prod_nil, Polynomial.coeff_one]; split_ifs; exact R_L.one_mem; exact R_L.zero_mem, ?_⟩
        simp only [List.map_nil, List.prod_nil, List.attach_nil, polyMapSubring_one]
    | cons r rest ih =>
        intro hrs
        obtain ⟨hrest_mem, hrest_eq⟩ := ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
        obtain ⟨hr_mem, hr_eq⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root'
          (hrs r (List.mem_cons_self ..))
        have hfac_mem : ∀ j, ((Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
            Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).coeff j ∈ R_L := by
          intro j; rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          refine R_L.sub_mem ?_ ?_
          · split_ifs; exact R_L.one_mem; exact R_L.zero_mem
          · split_ifs; exact hr_mem; exact R_L.zero_mem
        have hfac_eq : polyMapSubring ψ ((Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
            Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))) hfac_mem =
            Polynomial.X - Polynomial.C (((polyMapSubring φ' (M.polyToF r) (hrs r (List.mem_cons_self ..))).map iK).eval β) := by
          ext j
          rw [polyMapSubring_coeff]
          have hsub : (⟨((Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
              Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).coeff j, hfac_mem j⟩ : R_L) =
              ⟨(Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))).coeff j,
                by rw [Polynomial.coeff_X]; split_ifs; exact R_L.one_mem; exact R_L.zero_mem⟩ -
              ⟨(Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).coeff j,
                by rw [Polynomial.coeff_C]; split_ifs; exact hr_mem; exact R_L.zero_mem⟩ :=
            Subtype.ext (Polynomial.coeff_sub _ _ j)
          rw [hsub, map_sub, Polynomial.coeff_sub]
          congr 1
          · by_cases hj : 1 = j
            · rw [show (⟨(Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))).coeff j, _⟩ : R_L) = 1 from
                Subtype.ext (by show (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))).coeff j = 1; rw [Polynomial.coeff_X, if_pos hj]),
                map_one, Polynomial.coeff_X, if_pos hj]
            · rw [show (⟨(Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))).coeff j, _⟩ : R_L) = 0 from
                Subtype.ext (by show (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))).coeff j = 0; rw [Polynomial.coeff_X, if_neg hj]),
                map_zero, Polynomial.coeff_X, if_neg hj]
          · by_cases hj : j = 0
            · rw [show (⟨(Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).coeff j, _⟩ : R_L) =
                ⟨AdjoinRoot.mk (M.polyToF m) (M.polyToF r), hr_mem⟩ from
                Subtype.ext (by show (Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).coeff j = _; rw [Polynomial.coeff_C, if_pos hj]),
                Polynomial.coeff_C, if_pos hj]
              exact hr_eq.trans (by rw [polyMapSubring_comp_map])
            · rw [show (⟨(Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).coeff j, _⟩ : R_L) = 0 from
                Subtype.ext (by show (Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r))).coeff j = 0; rw [Polynomial.coeff_C, if_neg hj]),
                map_zero, Polynomial.coeff_C, if_neg hj]
        have hmul_mem : ∀ j, (((r :: rest).map fun r0 =>
            (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
              Polynomial.C (AdjoinRoot.mk (M.polyToF m) (M.polyToF r0))).prod).coeff j ∈ R_L := by
          intro j; simp only [List.map_cons, List.prod_cons, Polynomial.coeff_mul]
          exact R_L.sum_mem fun x _ => R_L.mul_mem (hfac_mem x.1) (hrest_mem x.2)
        refine ⟨hmul_mem, ?_⟩
        simp only [List.map_cons, List.prod_cons, List.attach_cons]
        rw [polyMapSubring_mul ψ hfac_mem hrest_mem, hfac_eq, hrest_eq]
        congr 1
        simp only [List.map_map, Function.comp_def]
  obtain ⟨hP_mem, hP_eq⟩ := hprod roots hroots_R'
  rw [← hP_eq]
  have hf_map_mem : ∀ j, ((M.polyToF f).map (AdjoinRoot.of (M.polyToF m))).coeff j ∈ R_L := by
    intro j; rw [Polynomial.coeff_map]
    exact (adjoinRootSpecHom_of (iK.comp φ') hm_mon hm_R' hβ_root' (hf_R' j)).1
  have hlhs_eq : polyMapSubring ψ ((M.polyToF f).map (AdjoinRoot.of (M.polyToF m))) hf_map_mem =
      (polyMapSubring φ' (M.polyToF f) hf_R').map iK := by
    ext j
    rw [polyMapSubring_coeff]
    obtain ⟨hof_mem, hof_eq⟩ := adjoinRootSpecHom_of (iK.comp φ') hm_mon hm_R' hβ_root' (hf_R' j)
    have hsub : (⟨((M.polyToF f).map (AdjoinRoot.of (M.polyToF m))).coeff j, hf_map_mem j⟩ : R_L) =
        ⟨AdjoinRoot.of (M.polyToF m) ((M.polyToF f).coeff j), hof_mem⟩ :=
      Subtype.ext (Polynomial.coeff_map _ _)
    rw [hsub, hof_eq, Polynomial.coeff_map, polyMapSubring_coeff]; rfl
  rw [← hlhs_eq]
  ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
  congr 1; apply Subtype.ext; dsimp only; rw [hroots_splits]

/-- Every `d ∈ towerDenoms eng.K₀ B` is `ElemDefinedAt` whenever `TowerDefinedAt engM hK B a` holds. -/
lemma towerDenoms_defined_of_towerDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) (hdef : TowerDefinedAt engM hK B a) :
    ∀ d ∈ towerDenoms eng.K₀ B, ElemDefinedAt engM hK B a d := by
  induction hsp with
  | base _ => intro d hd; simp [towerDenoms] at hd
  | @free n' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro d hd
      simp only [towerDenoms, List.mem_map] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      exact elemDefinedAt_liftFree B' a' (ih hdef d' hd')
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      intro d hd
      obtain ⟨hdef', hg_def⟩ := hdef
      simp only [towerDenoms] at hd
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      rcases List.mem_append.mp hd' with hd1 | hd2
      · obtain ⟨c, hc, hd''⟩ := List.mem_flatMap.mp hd1
        exact elemDefinedAt_liftAlg B' g fpow a'
          (elemDenoms_of_elemDefinedAt hsp' c (hg_v c hc) (hg_def c hc) d' hd'').1
      · exact elemDefinedAt_liftAlg B' g fpow a' (ih hdef' d' hd2)

/-- Helper: given `hsp` on `stMain.tower`, extracts a root `β : AlgebraicClosure K` of `stMain.coverPoly^{φ}`
and the Frobenius index `i_sd` with `holds_iff_at_root`. -/
lemma exists_frob_root_alg {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {stMain : TowerStratum α₀ n} {F : Type} [Field F]
    {M : CompFieldModel (stMain.tower.field eng.K₀) F}
    (hwf : TowerStratumWFAt M₀ stMain F M)
    {a : Fin n → K} {R : Subring F} {φ : R →+* K} (hsp : TowerSpec engM hK hwf.towerWF a R φ)
    (hnz : ∀ u ∈ stMain.nonzeros, ElemDefinedAt engM hK stMain.tower a u ∧
      ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0)
    (hcov : ∀ c ∈ stMain.coverPoly, ElemDefinedAt engM hK stMain.tower a c)
    (hgal : ∀ g ∈ stMain.galElems, ∀ c ∈ g, ElemDefinedAt engM hK stMain.tower a c)
    (hm_R : ∀ j, (M.polyToF stMain.coverPoly).coeff j ∈ R)
    (hm_sep : (polyMapSubring φ (M.polyToF stMain.coverPoly) hm_R).Separable) :
    ∃ (β : AlgebraicClosure K)
      (hβ_root : ((polyMapSubring φ (M.polyToF stMain.coverPoly) hm_R).map
        (algebraMap K (AlgebraicClosure K))).eval β = 0)
      (i_sd : Fin stMain.galElems.length)
      (hsd_gal_R : ∀ idx : Fin stMain.galElems.length, ∀ j, (M.polyToF stMain.galElems[idx]).coeff j ∈ R),
      β ^ Fintype.card K =
        ((polyMapSubring φ (M.polyToF stMain.galElems[i_sd]) (hsd_gal_R i_sd)).map
          (algebraMap K (AlgebraicClosure K))).eval β ∧
      (stMain.Holds engM hK a ↔ stMain.con.getD i_sd.val false = true) := by
  have hm_deg_Ω : ((polyMapSubring φ (M.polyToF stMain.coverPoly) hm_R).map
      (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective]
    intro h0
    have h0_nat := Polynomial.natDegree_eq_of_degree_eq_some h0
    obtain ⟨_, hnd_eq⟩ := polyMapSubring_monic φ hm_R hwf.cover_monic
    rw [hnd_eq] at h0_nat; exact hwf.cover_irred.natDegree_pos.ne' h0_nat
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root _ hm_deg_Ω
  obtain ⟨i_sd, hi_R, hβ_frob, _, hmain_iff⟩ :=
    TowerStratum.holds_iff_at_root hwf hsp hnz hcov hgal hm_R hm_sep β hβ_root
  let hsd_gal_R : ∀ idx : Fin stMain.galElems.length, ∀ j, (M.polyToF stMain.galElems[idx]).coeff j ∈ R :=
    fun idx => poly_mem_subring_of_defined hsp (hgal _ (List.getElem_mem idx.isLt))
  have hβ_frob' : β ^ Fintype.card K =
      ((polyMapSubring φ (M.polyToF stMain.galElems[i_sd]) (hsd_gal_R i_sd)).map
        (algebraMap K (AlgebraicClosure K))).eval β := by
    rwa [polyMapSubring_proof_irrel φ _ (hsd_gal_R i_sd) hi_R]
  exact ⟨β, hβ_root, i_sd, hsd_gal_R, hβ_frob', hmain_iff⟩

set_option maxHeartbeats 1200000 in
/-- Open-branch correctness for `.alg` strata with trivial cover (`galElems.length ≤ 1`). -/
lemma elimExAlg_triv_main_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'} {F' : Type} [Field F']
    {M' : CompFieldModel (B'.field eng.K₀) F'} (hB' : TowerWF M₀ B' F' M')
    {g : Poly (s'.Elem α₀)} (hg_v : M'.PolyValid g) (hg_mon : (M'.polyToF g).Monic)
    [hFactG : Fact (Irreducible (M'.polyToF g))] (hg_sep : (M'.polyToF g).Separable) (e_old : ℕ)
    (nonzeros : List (Poly (s'.Elem α₀)))
    (coverPoly : Poly (Poly (s'.Elem α₀))) (galElems : List (Poly (Poly (s'.Elem α₀))))
    (con : List Bool)
    (hwf : TowerStratumWFAt M₀
      (TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con)
      (AdjoinRoot (M'.polyToF g)) (M'.extFieldModel g hg_v))
    (hcov : CoverDefinedOfNZ engM
      (TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con))
    (hcon_any : con.any id = true) (htriv : galElems.length ≤ 1) :
    let st : TowerStratum α₀ (n + 1) :=
      TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con
    let K' := B'.field eng.K₀
    let discG := polyResultant K' g (polyDeriv K' g)
    let resNZ := nonzeros.map fun u => polyResultant K' g u
    let badList0 := (discG :: elemDenoms eng.K₀ B' discG ++ resNZ ++
      resNZ.flatMap (elemDenoms eng.K₀ B') ++ polyDenoms eng.K₀ B' g ++
      nonzeros.flatMap (polyDenoms eng.K₀ B') ++ towerDenoms eng.K₀ B').filter fun b => !K'.isZero b
    let hBad0 := max (towerStratumHeight eng.elemHeight st)
      (max (elemHeightTower eng.elemHeight discG) (listHeightTower eng.elemHeight resNZ))
    let sd := eng.splitTower B' g
    let L := extField K' sd.minpoly
    let con' := sd.galElems.map fun σ =>
      sd.roots.any fun r => L.eq (polyMod K' (polyComp K' r σ) sd.minpoly) r
    let discSD := polyResultant K' sd.minpoly (polyDeriv K' sd.minpoly)
    let sdDens := polyDenoms eng.K₀ B' sd.minpoly ++
      sd.galElems.flatMap (polyDenoms eng.K₀ B') ++
      sd.roots.flatMap (polyDenoms eng.K₀ B')
    let badExtra := (discSD :: elemDenoms eng.K₀ B' discSD ++ sdDens).filter fun b => !K'.isZero b
    let stMain : TowerStratum α₀ n := {
      shape := s', tower := B', nonzeros := badExtra ++ badList0,
      coverPoly := sd.minpoly, galElems := sd.galElems, con := con'
    }
    let hM := max (max hBad0 (elemHeightTower eng.elemHeight discSD))
      (max (polyListHeightTower eng.elemHeight sd.roots)
           (towerStratumHeight eng.elemHeight stMain))
    TowerStratumWFAt M₀ stMain F' M' ∧
    CoverDefinedOfNZ engM stMain ∧
    (∀ d ∈ towerDenoms eng.K₀ B', d ∈ stMain.nonzeros) ∧
    (∀ b ∈ badExtra ++ badList0, M'.valid b ∧ M'.toF b ≠ 0) ∧
    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      hM ≤ bound → ∀ (a : Fin n → K),
        (stMain.PointOn engM hK a →
          (stMain.Holds engM hK a ↔
            ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧ st.Holds engM hK (Fin.cons x₀ a))) ∧
        (∀ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) →
          TowerDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) →
          ∀ {R' : Subring F'} {φ' : R' →+* K}, TowerSpec engM hK hB' a R' φ' →
            (∀ b ∈ badExtra ++ badList0, ElemDefinedAt engM hK B' a b →
              ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0) →
            stMain.PointOn engM hK a)) := by
  have hg_irred : Irreducible (M'.polyToF g) := hFactG.out
  let st : TowerStratum α₀ (n + 1) :=
    TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con
  let K' := B'.field eng.K₀
  let discG := polyResultant K' g (polyDeriv K' g)
  let resNZ := nonzeros.map fun u => polyResultant K' g u
  let badList0 := (discG :: elemDenoms eng.K₀ B' discG ++ resNZ ++
    resNZ.flatMap (elemDenoms eng.K₀ B') ++ polyDenoms eng.K₀ B' g ++
    nonzeros.flatMap (polyDenoms eng.K₀ B') ++ towerDenoms eng.K₀ B').filter fun b => !K'.isZero b
  let hBad0 := max (towerStratumHeight eng.elemHeight st)
    (max (elemHeightTower eng.elemHeight discG) (listHeightTower eng.elemHeight resNZ))
  let sd := eng.splitTower B' g
  let L := extField K' sd.minpoly
  let con' := sd.galElems.map fun σ =>
    sd.roots.any fun r => L.eq (polyMod K' (polyComp K' r σ) sd.minpoly) r
  let discSD := polyResultant K' sd.minpoly (polyDeriv K' sd.minpoly)
  let sdDens := polyDenoms eng.K₀ B' sd.minpoly ++
    sd.galElems.flatMap (polyDenoms eng.K₀ B') ++
    sd.roots.flatMap (polyDenoms eng.K₀ B')
  let badExtra := (discSD :: elemDenoms eng.K₀ B' discSD ++ sdDens).filter fun b => !K'.isZero b
  let stMain : TowerStratum α₀ n := {
    shape := s', tower := B', nonzeros := badExtra ++ badList0,
    coverPoly := sd.minpoly, galElems := sd.galElems, con := con'
  }
  let hM := max (max hBad0 (elemHeightTower eng.elemHeight discSD))
    (max (polyListHeightTower eng.elemHeight sd.roots)
         (towerStratumHeight eng.elemHeight stMain))
  -- 1. Splitting field data for `g` over `F'`:
  obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_splits, hroots_nodup,
    hsd_gal_v, hsd_splits, hsd_nodup, hsd_len⟩ :=
    engM.splitTower_spec hB' g hg_v hg_mon.ne_zero hg_sep
  haveI : Fact (Irreducible (M'.polyToF sd.minpoly)) := ⟨hm_irred⟩
  let ML := M'.extFieldModel sd.minpoly hm_v
  have hroots_splits' : (M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) =
      (sd.roots.map fun r =>
        (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
          Polynomial.C (ML.toF r)).prod := by
    simpa [hg_mon.leadingCoeff, ML] using hroots_splits
  have hm_sep : (M'.polyToF sd.minpoly).Separable :=
    separable_of_splits_nodup hm_mon hm_irred hsd_nodup (by simpa only [List.map_map, Function.comp_def] using hsd_splits)
  -- 2. Validity & nonvanishing of `discG`, `resNZ`, `discSD`, `badList0`, `badExtra`:
  have hdiscG_v : M'.valid discG ∧ M'.toF discG ≠ 0 := by
    obtain ⟨hv, _, hiff⟩ := polyResultant_deriv_sep_iff
      ((RingHom.id F').comp (⊤ : Subring F').subtype) hg_v hg_mon hg_irred.natDegree_pos (fun _ => Subring.mem_top _)
    refine ⟨hv, hiff.mpr ?_⟩
    have heq : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF g) (fun _ => Subring.mem_top _) = M'.polyToF g := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rwa [heq]
  have hdiscSD_v : M'.valid discSD ∧ M'.toF discSD ≠ 0 := by
    obtain ⟨hv, _, hiff⟩ := polyResultant_deriv_sep_iff
      ((RingHom.id F').comp (⊤ : Subring F').subtype) hm_v hm_mon hm_irred.natDegree_pos (fun _ => Subring.mem_top _)
    refine ⟨hv, hiff.mpr ?_⟩
    have heq : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF sd.minpoly) (fun _ => Subring.mem_top _) = M'.polyToF sd.minpoly := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rwa [heq]
  have hresNZ_v : ∀ r ∈ resNZ, M'.valid r ∧ M'.toF r ≠ 0 := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have hu_v : M'.PolyValid u := (hwf.nonzeros_valid u hu).1
    obtain ⟨hv, _, hiff⟩ := polyResultant_spec_subring
      ((RingHom.id F').comp (⊤ : Subring F').subtype) hg_v hu_v hg_mon hg_irred.natDegree_pos
      (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    refine ⟨hv, hiff.mpr ?_⟩
    intro β hβ_g hβ_u
    have heq_g : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF g) (fun _ => Subring.mem_top _) = M'.polyToF g := by
      ext j; rw [polyMapSubring_coeff]; rfl
    have heq_u : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF u) (fun _ => Subring.mem_top _) = M'.polyToF u := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rw [heq_g] at hβ_g; rw [heq_u] at hβ_u
    -- Since `g` is irreducible and `g(β) = 0`, `g ∣ u` in `F'[X]`, contradicting `M.toF u ≠ 0` in `AdjoinRoot g`!
    have hβ_g' : Polynomial.aeval β (M'.polyToF g) = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hβ_u' : Polynomial.aeval β (M'.polyToF u) = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hmin : minpoly F' β = M'.polyToF g :=
      (minpoly.eq_of_irreducible_of_monic hg_irred hβ_g' hg_mon).symm
    have hdvd : M'.polyToF g ∣ M'.polyToF u := hmin ▸ minpoly.dvd F' β hβ_u'
    exact hwf.nonzeros_ne_zero u hu ((AdjoinRoot.mk_eq_zero).mpr hdvd)
  have hbad0_v : ∀ b ∈ badList0, M'.valid b ∧ M'.toF b ≠ 0 := by
    intro b hb
    have hb1 := (List.mem_filter.mp hb).1
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, polyDenoms] at hb1
    rcases hb1 with (((((rfl | h1) | h2) | ⟨r, hr, h3⟩) | ⟨c, hc, h4⟩) | ⟨u, hu, c, hc, h5⟩) | h6
    · exact hdiscG_v
    · exact elemDenoms_valid hB' discG hdiscG_v.1 b h1
    · exact hresNZ_v b h2
    · exact elemDenoms_valid hB' r (hresNZ_v r hr).1 b h3
    · exact elemDenoms_valid hB' c (hg_v c hc) b h4
    · exact elemDenoms_valid hB' c ((hwf.nonzeros_valid u hu).1 c hc) b h5
    · exact towerDenoms_valid hB' b h6
  have hbadE_v : ∀ b ∈ badExtra, M'.valid b ∧ M'.toF b ≠ 0 := by
    intro b hb
    have hb1 := (List.mem_filter.mp hb).1
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, sdDens, polyDenoms] at hb1
    rcases hb1 with (rfl | h1) | ((⟨c, hc, h2⟩ | ⟨g0, hg0, c, hc, h3⟩) | ⟨r, hr, c, hc, h4⟩)
    · exact hdiscSD_v
    · exact elemDenoms_valid hB' discSD hdiscSD_v.1 b h1
    · exact elemDenoms_valid hB' c (hm_v c hc) b h2
    · exact elemDenoms_valid hB' c ((hsd_gal_v g0 hg0).1 c hc) b h3
    · exact elemDenoms_valid hB' c ((hroots_v r hr).1 c hc) b h4
  have hnz_all_v : ∀ b ∈ badExtra ++ badList0, M'.valid b ∧ M'.toF b ≠ 0 := fun b hb =>
    (List.mem_append.mp hb).elim (hbadE_v b) (hbad0_v b)
  -- 3. `stMain` is WF, `CoverDefinedOfNZ`, and contains `towerDenoms`:
  have hstMain_wf : TowerStratumWFAt M₀ stMain F' M' := by
    refine ⟨hB', fun u hu => (hnz_all_v u hu).1, fun u hu => (hnz_all_v u hu).2,
      hm_v, hm_mon, hm_irred, hm_sep, hsd_gal_v, hsd_splits, hsd_nodup, hsd_len,
      by simp only [stMain, con', List.length_map], ?_⟩
    -- `con_closed`: if `σ_j ∘ σ_i = σ_k ∘ σ_j` in `L`, then `con'[i] = con'[k]`:
    intro i j k; dsimp only; intro hconj
    have hlt_i : i.val < stMain.con.length := by simp only [stMain, con', List.length_map]; exact i.isLt
    have hlt_k : k.val < stMain.con.length := by simp only [stMain, con', List.length_map]; exact k.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_i,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_k]
    simp only [Option.getD_some, stMain, con', List.getElem_map]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    -- Build `F'`-automorphisms `φ_i, φ_j, φ_k : L →ₐ[F'] L`:
    have mkEnd : ∀ idx : Fin sd.galElems.length,
        ∃ φ : AdjoinRoot (M'.polyToF sd.minpoly) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly),
          (∀ p : Poly (s'.Elem α₀), ML.valid p →
            ML.valid (polyMod K' (polyComp K' p sd.galElems[idx]) sd.minpoly) ∧
            ML.toF (polyMod K' (polyComp K' p sd.galElems[idx]) sd.minpoly) = φ (ML.toF p)) ∧
          φ (AdjoinRoot.root (M'.polyToF sd.minpoly)) = ML.toF sd.galElems[idx] := by
      intro idx
      have hσ_mem : sd.galElems[idx] ∈ sd.galElems := List.getElem_mem idx.isLt
      have hσ_v := hsd_gal_v _ hσ_mem
      have hσ_root : Polynomial.eval₂ (AdjoinRoot.of (M'.polyToF sd.minpoly)) (ML.toF sd.galElems[idx])
          (M'.polyToF sd.minpoly) = 0 := by
        rw [Polynomial.eval₂_eq_eval_map, hsd_splits, Polynomial.eval_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨sd.galElems[idx], hσ_mem, rfl⟩, ?_⟩)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _
      refine ⟨adjoinRootEnd (M'.polyToF sd.minpoly) (ML.toF sd.galElems[idx]) hσ_root, fun p hp => ?_, ?_⟩
      · have hcomp_v := M'.polyValid_comp hp.1 hσ_v.1
        obtain ⟨hmod_v, hmod_eq, hmod_deg⟩ := M'.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
        refine ⟨⟨hmod_v, hmod_deg⟩, ?_⟩
        have hmk_mod : ML.toF (polyMod K' (polyComp K' p sd.galElems[idx]) sd.minpoly) =
            AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' p sd.galElems[idx])) := by
          change AdjoinRoot.mk _ _ = _
          rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
          obtain ⟨q, hq⟩ := hmod_eq; exact ⟨-q, by linear_combination -hq⟩
        rw [hmk_mod, M'.polyToF_comp hp.1 hσ_v.1]
        change AdjoinRoot.mk _ _ = (adjoinRootEnd (M'.polyToF sd.minpoly) (ML.toF sd.galElems[idx]) hσ_root)
          (AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF p))
        rw [adjoinRootEnd_mk]
        refine Polynomial.induction_on' (M'.polyToF p) (fun p1 p2 h1 h2 => ?_) (fun d c => ?_)
        · simp only [Polynomial.add_comp, map_add, h1, h2]
        · simp only [Polynomial.monomial_comp, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
            Polynomial.aeval_monomial, AdjoinRoot.algebraMap_eq]; rfl
      · change (adjoinRootEnd (M'.polyToF sd.minpoly) (ML.toF sd.galElems[idx]) hσ_root)
          (AdjoinRoot.mk (M'.polyToF sd.minpoly) Polynomial.X) = _
        rw [adjoinRootEnd_mk, Polynomial.aeval_X]
    obtain ⟨φi, hφi_act, hφi_root⟩ := mkEnd i
    obtain ⟨φj, hφj_act, hφj_root⟩ := mkEnd j
    obtain ⟨φk, hφk_act, hφk_root⟩ := mkEnd k
    have hcomp_eq : φi.comp φj = φj.comp φk := by
      haveI : FiniteDimensional F' (AdjoinRoot (M'.polyToF sd.minpoly)) := (AdjoinRoot.powerBasis hm_mon.ne_zero).finite
      have hgen : (φi.comp φj) (AdjoinRoot.root (M'.polyToF sd.minpoly)) =
          (φj.comp φk) (AdjoinRoot.root (M'.polyToF sd.minpoly)) := by
        simp only [AlgHom.comp_apply, hφj_root, hφk_root]
        have h1 : φi (ML.toF sd.galElems[j]) =
            AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF sd.galElems[j]).comp (M'.polyToF sd.galElems[i])) := by
          have hj_act := (hφi_act sd.galElems[j] (hsd_gal_v _ (List.getElem_mem j.isLt))).2
          rw [← hj_act]
          have hcomp_v := M'.polyValid_comp (hsd_gal_v _ (List.getElem_mem j.isLt)).1 (hsd_gal_v _ (List.getElem_mem i.isLt)).1
          obtain ⟨_, hmod_eq, _⟩ := M'.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
          have hmk_c : ML.toF (polyMod K' (polyComp K' sd.galElems[j] sd.galElems[i]) sd.minpoly) =
              AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' sd.galElems[j] sd.galElems[i])) := by
            change AdjoinRoot.mk _ _ = _
            rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
            obtain ⟨q, hq⟩ := hmod_eq; exact ⟨-q, by linear_combination -hq⟩
          rw [hmk_c]; congr 1
          exact M'.polyToF_comp (hsd_gal_v _ (List.getElem_mem j.isLt)).1 (hsd_gal_v _ (List.getElem_mem i.isLt)).1
        have h2 : φj (ML.toF sd.galElems[k]) =
            AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF sd.galElems[k]).comp (M'.polyToF sd.galElems[j])) := by
          have hk_act := (hφj_act sd.galElems[k] (hsd_gal_v _ (List.getElem_mem k.isLt))).2
          rw [← hk_act]
          have hcomp_v := M'.polyValid_comp (hsd_gal_v _ (List.getElem_mem k.isLt)).1 (hsd_gal_v _ (List.getElem_mem j.isLt)).1
          obtain ⟨_, hmod_eq, _⟩ := M'.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
          have hmk_c : ML.toF (polyMod K' (polyComp K' sd.galElems[k] sd.galElems[j]) sd.minpoly) =
              AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' sd.galElems[k] sd.galElems[j])) := by
            change AdjoinRoot.mk _ _ = _
            rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
            obtain ⟨q, hq⟩ := hmod_eq; exact ⟨-q, by linear_combination -hq⟩
          rw [hmk_c]; congr 1
          exact M'.polyToF_comp (hsd_gal_v _ (List.getElem_mem k.isLt)).1 (hsd_gal_v _ (List.getElem_mem j.isLt)).1
        rw [h1, h2]; exact hconj
      exact (AdjoinRoot.powerBasis hm_mon.ne_zero).algHom_ext (by rwa [AdjoinRoot.powerBasis_gen hm_mon.ne_zero])
    have hφj_bij : Function.Bijective φj := by
      haveI : FiniteDimensional F' (AdjoinRoot (M'.polyToF sd.minpoly)) := (AdjoinRoot.powerBasis hm_mon.ne_zero).finite
      exact ⟨φj.injective, LinearMap.surjective_of_injective (f := φj.toLinearMap) φj.injective⟩
    -- Every `φ` permutes `{ ML.toF r | r ∈ sd.roots }`:
    have hroot_img : ∀ (φ : AdjoinRoot (M'.polyToF sd.minpoly) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly))
        (r : Poly (s'.Elem α₀)), r ∈ sd.roots → ∃ r' ∈ sd.roots, ML.toF r' = φ (ML.toF r) := by
      intro φ r hr
      have hr0 : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r) = 0 := by
        rw [hroots_splits', Polynomial.eval_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      have hφ0 : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (φ (ML.toF r)) = 0 := by
        have hhom : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (φ (ML.toF r)) =
            φ (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r)) := by
          rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
          change Polynomial.aeval (φ (ML.toF r)) (M'.polyToF g) = φ (Polynomial.aeval (ML.toF r) (M'.polyToF g))
          exact Polynomial.aeval_algHom_apply φ (ML.toF r) (M'.polyToF g)
        rw [hhom, hr0, map_zero]
      rw [hroots_splits', Polynomial.eval_list_prod] at hφ0
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hφ0)
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hf0_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      exact ⟨r', hr', hv0.symm⟩
    constructor
    · rintro ⟨r, hr, hfix⟩
      obtain ⟨hmod_v, hmod_eq⟩ := hφi_act r (hroots_v r hr)
      have hfix_L : φi (ML.toF r) = ML.toF r := hmod_eq.symm.trans ((ML.eq_iff hmod_v (hroots_v r hr)).mp hfix)
      obtain ⟨x, hx⟩ := hφj_bij.2 (ML.toF r)
      have hx0 : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval x = 0 := by
        apply φj.injective; rw [map_zero]
        have hhom : φj (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval x) =
            ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (φj x) := by
          rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
          change φj (Polynomial.aeval x (M'.polyToF g)) = Polynomial.aeval (φj x) (M'.polyToF g)
          exact (Polynomial.aeval_algHom_apply φj x (M'.polyToF g)).symm
        change φj _ = 0
        rw [hhom, hx, hroots_splits', Polynomial.eval_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      rw [hroots_splits', Polynomial.eval_list_prod] at hx0
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hx0)
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hf0_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      rw [hv0] at hx
      refine ⟨r', hr', ?_⟩
      obtain ⟨hmod_vk, hmod_eqk⟩ := hφk_act r' (hroots_v r' hr')
      refine (ML.eq_iff hmod_vk (hroots_v r' hr')).mpr ?_
      rw [hmod_eqk]
      apply φj.injective
      have h1 := AlgHom.congr_fun hcomp_eq (ML.toF r')
      simp only [AlgHom.comp_apply] at h1
      change φj (φk (ML.toF r')) = φj (ML.toF r')
      rw [← h1, hx, hfix_L]
    · rintro ⟨r', hr', hfix⟩
      obtain ⟨hmod_vk, hmod_eqk⟩ := hφk_act r' (hroots_v r' hr')
      have hfix_L : φk (ML.toF r') = ML.toF r' := hmod_eqk.symm.trans ((ML.eq_iff hmod_vk (hroots_v r' hr')).mp hfix)
      obtain ⟨r, hr, hr_eq⟩ := hroot_img φj r' hr'
      refine ⟨r, hr, ?_⟩
      obtain ⟨hmod_vi, hmod_eqi⟩ := hφi_act r (hroots_v r hr)
      refine (ML.eq_iff hmod_vi (hroots_v r hr)).mpr ?_
      rw [hmod_eqi, hr_eq]
      have h1 := AlgHom.congr_fun hcomp_eq (ML.toF r')
      simp only [AlgHom.comp_apply] at h1
      rw [h1, hfix_L]
  have hstMain_cov : CoverDefinedOfNZ engM stMain :=
    coverDefinedOfNZ_of_denoms hstMain_wf
      (fun c hc d hd => List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))), by
        have hdv := elemDenoms_valid hB' c (hm_v c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩))
      (fun g0 hg0 c hc d hd => List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨g0, hg0, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩)))), by
        have hdv := elemDenoms_valid hB' c ((hsd_gal_v g0 hg0).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩))
  have htd_sub : ∀ d ∈ towerDenoms eng.K₀ B', d ∈ stMain.nonzeros := fun d hd => by
    have hdv := towerDenoms_valid hB' d hd
    have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hd),
      by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩)
  refine ⟨hstMain_wf, hstMain_cov, htd_sub, hnz_all_v, ?_⟩
  -- 4. Pointwise equivalence & covering on `stMain`:
  intro K _ _ bound hK hb a
  have hBad0_le : hBad0 ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
  have hst_h : towerStratumHeight eng.elemHeight st ≤ bound :=
    le_trans (le_max_left _ _) hBad0_le
  have hdiscG_h : elemHeightTower eng.elemHeight discG ≤ bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBad0_le)
  have hresNZ_h : listHeightTower eng.elemHeight resNZ ≤ bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hBad0_le)
  have hdiscSD_h : elemHeightTower eng.elemHeight discSD ≤ bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
  have hroots_h : polyListHeightTower eng.elemHeight sd.roots ≤ bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
  have hstM_h : towerStratumHeight eng.elemHeight stMain ≤ bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
  have hg_h : ∀ c ∈ g, elemHeightTower eng.elemHeight c ≤ bound := fun c hc => by
    have hst_h' : towerStratumHeight eng.elemHeight
        (TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con) ≤ bound := hst_h
    dsimp only [towerStratumHeight, towerHeight] at hst_h'
    have h1 : elemHeightTower eng.elemHeight c ≤ polyHeightTower eng.elemHeight g :=
      (foldl_max_le _ g 1).2 c hc
    have h2 : polyHeightTower eng.elemHeight g ≤ max (towerHeight eng.elemHeight B') (polyHeightTower eng.elemHeight g) :=
      le_max_right _ _
    exact le_trans h1 (le_trans h2 (le_trans (foldl_max_le _ nonzeros _).1
      (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ galElems _).1 hst_h'))))
  have hnz_c_h : ∀ u ∈ nonzeros, ∀ c ∈ u, elemHeightTower eng.elemHeight c ≤ bound := fun u hu c hc => by
    dsimp only [towerStratumHeight] at hst_h
    exact le_trans ((foldl_max_le _ u 1).2 c hc)
      (le_trans ((foldl_max_le _ nonzeros _).2 u hu)
        (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ galElems _).1 hst_h)))
  have hcon_head : con.headD false = true := by
    cases con with
    | nil => simp at hcon_any
    | cons b rest =>
        have hlen_con : (b :: rest).length = galElems.length := hwf.con_length
        cases rest with
        | nil => simpa using hcon_any
        | cons _ _ => simp at hlen_con; omega
  constructor
  · -- Soundness on `stMain`:
    intro hptM
    obtain ⟨F2, _, M2, hB2, R', φ', hsp', hnz', hcov', hgal', hm_R', hm_sep'⟩ := hptM
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB2; cases hinst; cases hM
    -- `g` is defined and separable over `K`:
    have hg_def : ∀ c ∈ g, ElemDefinedAt engM hK B' a c := fun c hc => by
      apply elemDefinedAt_of_elemDenoms hsp' c (hg_v c hc) (hg_h c hc)
      intro d hd
      have hdv := elemDenoms_valid hB' c (hg_v c hc) d hd
      have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
      exact (hnz' d (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))),
        by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩))).2
    have hg_R' := poly_mem_subring_of_defined hsp' hg_def
    have hg_K_sep : (polyMapSubring φ' (M'.polyToF g) hg_R').Separable := by
      obtain ⟨_, hdisc_R, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ' hg_v hg_mon hg_irred.natDegree_pos hg_R'
      apply hdisc_iff.mp
      have hz : (B'.field eng.K₀).isZero discG = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdiscG_v.1).not.mpr hdiscG_v.2)
      exact (hnz' discG (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_self ..,
        by change (!((B'.field eng.K₀).isZero discG)) = true; rw [hz]; rfl⟩))).2.choose_spec
    -- Every `r ∈ sd.roots` is defined on `B'`:
    have hroots_def : ∀ r ∈ sd.roots, ∀ c ∈ r, ElemDefinedAt engM hK B' a c := fun r hr c hc => by
      have hc_h := le_trans ((foldl_max_le _ r 1).2 c hc) (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h)
      apply elemDefinedAt_of_elemDenoms hsp' c ((hroots_v r hr).1 c hc) hc_h
      intro d hd
      have hdv := elemDenoms_valid hB' c ((hroots_v r hr).1 c hc) d hd
      have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
      exact (hnz' d (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))),
        by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩))).2
    -- Get Frobenius root `β` of `sd.minpoly_K` in `AlgebraicClosure K`:
    obtain ⟨β, hβ_root, i_sd, hsd_gal_R, hβ_frob', hmain_iff⟩ :=
      exists_frob_root_alg hstMain_wf hsp' hnz' hcov' hgal' hm_R' hm_sep'
    -- Evaluate `g_K` at `r_K(β)` for `r ∈ sd.roots` — they are ALL the roots of `g_K` in `AlgebraicClosure K`!
    let Kbar := AlgebraicClosure K
    let iK : K →+* Kbar := algebraMap K Kbar
    let gKbar := (polyMapSubring φ' (M'.polyToF g) hg_R').map iK
    have hroots_R' : ∀ r ∈ sd.roots, ∀ j, (M'.polyToF r).coeff j ∈ R' := fun r hr =>
      poly_mem_subring_of_defined hsp' (hroots_def r hr)
    have hg_splits_Kbar : gKbar =
        (sd.roots.attach.map fun ⟨r, hr⟩ =>
          (Polynomial.X : Polynomial Kbar) -
            Polynomial.C (((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).map iK).eval β)).prod :=
      splits_evalβ hm_v hm_mon hm_irred φ' hβ_root hg_R' hroots_R' hroots_splits'
    -- Using `gKbar = ∏ r ∈ sd.roots, (X - r_K(β))`, relate `con'[i_sd] = true` ↔ `∃ y : K, g_K.eval y = 0`!
    have hholds_iff_rootK : stMain.Holds engM hK a ↔ ∃ y : K, (polyMapSubring φ' (M'.polyToF g) hg_R').eval y = 0 := by
      rw [hmain_iff]
      have hlt : i_sd.val < stMain.con.length := by simp only [stMain, con', List.length_map]; exact i_sd.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simp only [Option.getD_some, stMain, con', List.getElem_map, List.any_eq_true]
      let σ := sd.galElems[i_sd.val]
      have hσ_mem : σ ∈ sd.galElems := List.getElem_mem _
      have hσ_v : ML.valid σ := hsd_gal_v σ hσ_mem
      have hβ_root' : (polyMapSubring (iK.comp φ') (M'.polyToF sd.minpoly) hm_R').eval β = 0 := by
        rw [polyMapSubring_comp_map]; exact hβ_root
      let ψ := adjoinRootSpecHom (iK.comp φ') hm_mon hm_R' hβ_root'
      have hσ_R' : ∀ j, (M'.polyToF σ).coeff j ∈ R' := hsd_gal_R i_sd
      have hσ_eval : ((polyMapSubring φ' (M'.polyToF σ) hσ_R').map iK).eval β = β ^ Fintype.card K :=
        hβ_frob'.symm
      -- Key: for any `r ∈ sd.roots`, `ψ(polyMod (polyComp r σ) m) = (r_K(β)) ^ |K|`:
      have hcomp_eval : ∀ (r : Poly (s'.Elem α₀)) (hr : r ∈ sd.roots),
          ML.valid (polyMod K' (polyComp K' r σ) sd.minpoly) ∧
          ∃ hmem : ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly) ∈ adjoinRootSpecSubring R' (M'.polyToF sd.minpoly),
            ψ ⟨ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly), hmem⟩ =
              (((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).map iK).eval β) ^ Fintype.card K := by
        intro r hr
        have hr_v := hroots_v r hr
        have hcomp_v := M'.polyValid_comp hr_v.1 hσ_v.1
        obtain ⟨hmod_v, hmod_eq, hmod_deg⟩ := M'.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
        have hmk_eq : ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly) =
            AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' r σ)) := by
          change AdjoinRoot.mk (M'.polyToF sd.minpoly) _ = _
          rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
          obtain ⟨q, hq⟩ := hmod_eq
          exact ⟨-q, by linear_combination -hq⟩
        have hpow_R : ∀ m j, ((M'.polyToF σ) ^ m).coeff j ∈ R' := by
          intro m; induction m with
          | zero => intro j; rw [pow_zero, Polynomial.coeff_one]; split_ifs; exact R'.one_mem; exact R'.zero_mem
          | succ m ihm =>
              intro j; rw [pow_succ, Polynomial.coeff_mul]
              exact R'.sum_mem fun x _ => R'.mul_mem (ihm x.1) (hσ_R' x.2)
        have hcomp_R' : ∀ j, (M'.polyToF (polyComp K' r σ)).coeff j ∈ R' := by
          rw [M'.polyToF_comp hr_v.1 hσ_v.1]
          have hcomp_sum : (M'.polyToF r).comp (M'.polyToF σ) =
              (M'.polyToF r).sum fun k c => Polynomial.C c * (M'.polyToF σ) ^ k :=
            Polynomial.comp_eq_sum_left
          intro j
          rw [hcomp_sum, Polynomial.sum_def]
          have hc_sum : (∑ x ∈ (M'.polyToF r).support, Polynomial.C ((M'.polyToF r).coeff x) * (M'.polyToF σ) ^ x).coeff j =
              ∑ x ∈ (M'.polyToF r).support, (Polynomial.C ((M'.polyToF r).coeff x) * (M'.polyToF σ) ^ x).coeff j :=
            map_sum (Polynomial.lcoeff F' j) _ _
          rw [hc_sum]
          refine R'.sum_mem fun k _ => ?_
          rw [Polynomial.coeff_C_mul]
          exact R'.mul_mem (hroots_R' r hr k) (hpow_R k j)
        obtain ⟨hmem_c, heq_c⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' hcomp_R'
        refine ⟨⟨hmod_v, hmod_deg⟩, hmk_eq.symm ▸ hmem_c, ?_⟩
        have hsub : (⟨ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly), hmk_eq.symm ▸ hmem_c⟩ :
            adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
            ⟨AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' r σ)), hmem_c⟩ :=
          Subtype.ext hmk_eq
        rw [hsub, heq_c, polyMapSubring_comp_map]
        have hmap_comp : polyMapSubring φ' (M'.polyToF (polyComp K' r σ)) hcomp_R' =
            (polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).comp
              (polyMapSubring φ' (M'.polyToF σ) hσ_R') := by
          have hpow_map : ∀ m (hm : ∀ j, ((M'.polyToF σ) ^ m).coeff j ∈ R'),
              polyMapSubring φ' ((M'.polyToF σ) ^ m) hm =
                (polyMapSubring φ' (M'.polyToF σ) hσ_R') ^ m := by
            intro m; induction m with
            | zero =>
                intro hm
                rw [pow_zero (polyMapSubring φ' (M'.polyToF σ) hσ_R'), ← polyMapSubring_one φ']
                ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
            | succ m ihm =>
                intro hm
                have hmul := polyMapSubring_mul φ' (hpow_R m) hσ_R'
                rw [pow_succ (polyMapSubring φ' (M'.polyToF σ) hσ_R') m, ← ihm (hpow_R m), ← hmul]
                ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
          have hcomp_eq_F : M'.polyToF (polyComp K' r σ) = (M'.polyToF r).comp (M'.polyToF σ) :=
            M'.polyToF_comp hr_v.1 hσ_v.1
          ext j
          rw [polyMapSubring_coeff, Polynomial.comp_eq_sum_left, Polynomial.sum_def]
          have hc1 : (∑ x ∈ (polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).support,
              Polynomial.C ((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).coeff x) *
                (polyMapSubring φ' (M'.polyToF σ) hσ_R') ^ x).coeff j =
              ∑ x ∈ (polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).support,
                (Polynomial.C ((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).coeff x) *
                  (polyMapSubring φ' (M'.polyToF σ) hσ_R') ^ x).coeff j :=
            map_sum (Polynomial.lcoeff K j) _ _
          rw [hc1]
          have hsub_supp : (polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).support ⊆ (M'.polyToF r).support := by
            intro k hk
            rw [Polynomial.mem_support_iff] at hk ⊢
            intro h0; apply hk; rw [polyMapSubring_coeff]
            rw [show (⟨(M'.polyToF r).coeff k, hroots_R' r hr k⟩ : R') = 0 from Subtype.ext h0, map_zero]
          rw [Finset.sum_subset hsub_supp (fun k _ hk => by
            rw [Polynomial.notMem_support_iff] at hk; simp [hk])]
          have hsum_R : (⟨(M'.polyToF (polyComp K' r σ)).coeff j, hcomp_R' j⟩ : R') =
              ∑ k ∈ (M'.polyToF r).support,
                ⟨(M'.polyToF r).coeff k, hroots_R' r hr k⟩ *
                ⟨((M'.polyToF σ) ^ k).coeff j, hpow_R k j⟩ := by
            apply Subtype.ext; dsimp only
            rw [hcomp_eq_F, Polynomial.comp_eq_sum_left, Polynomial.sum_def]
            have hlc : (∑ x ∈ (M'.polyToF r).support, Polynomial.C ((M'.polyToF r).coeff x) * M'.polyToF σ ^ x).coeff j =
                ∑ x ∈ (M'.polyToF r).support, (Polynomial.C ((M'.polyToF r).coeff x) * M'.polyToF σ ^ x).coeff j :=
              map_sum (Polynomial.lcoeff F' j) _ _
            rw [hlc]; push_cast
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Polynomial.coeff_C_mul]
          rw [hsum_R, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, Polynomial.coeff_C_mul, polyMapSubring_coeff]
          congr 1
          rw [← hpow_map k (hpow_R k), polyMapSubring_coeff]
        rw [hmap_comp, Polynomial.map_comp, Polynomial.eval_comp, hσ_eval, eval_map_frob_pow]
      constructor
      · rintro ⟨r, hr, heq_b⟩
        obtain ⟨hmod_v, hmem_mod, hψ_mod⟩ := hcomp_eval r hr
        have heq_L : ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly) = ML.toF r :=
          (ML.eq_iff hmod_v (hroots_v r hr)).mp heq_b
        obtain ⟨hmem_r, hψ_r⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' r hr)
        have hfrob_r : (((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).map iK).eval β) ^ Fintype.card K =
            ((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).map iK).eval β := by
          rw [← hψ_mod]
          have hsub : (⟨ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly), hmem_mod⟩ :
              adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) = ⟨ML.toF r, hmem_r⟩ := Subtype.ext heq_L
          rw [hsub]
          exact hψ_r.trans (by rw [polyMapSubring_comp_map])
        obtain ⟨y, hy⟩ := (mem_range_algebraMap_iff_frob _).mpr hfrob_r
        refine ⟨y, ?_⟩
        apply iK.injective
        rw [map_zero, ← Polynomial.eval_map_apply, show (polyMapSubring φ' (M'.polyToF g) hg_R').map iK = gKbar from rfl,
          hg_splits_Kbar, hy, Polynomial.eval_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, ?_⟩)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      · rintro ⟨y, hy⟩
        have hroot_iK : gKbar.eval (iK y) = 0 := by
          rw [Polynomial.eval_map_apply, hy, map_zero]
        rw [hg_splits_Kbar, Polynomial.eval_list_prod] at hroot_iK
        obtain ⟨fac, hfac_mem, hval0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hroot_iK)
        obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp hfac_mem
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hval0
        refine ⟨r, hr, ?_⟩
        obtain ⟨hmod_v, hmem_mod, hψ_mod⟩ := hcomp_eval r hr
        rw [ML.eq_iff hmod_v (hroots_v r hr)]
        have hσ_root : Polynomial.eval₂ (AdjoinRoot.of (M'.polyToF sd.minpoly)) (ML.toF σ)
            (M'.polyToF sd.minpoly) = 0 := by
          rw [Polynomial.eval₂_eq_eval_map, hsd_splits, Polynomial.eval_list_prod]
          refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨σ, hσ_mem, rfl⟩, ?_⟩)
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _
        let φσ := adjoinRootEnd (M'.polyToF sd.minpoly) (ML.toF σ) hσ_root
        have hmod_eq_φσ : ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly) = φσ (ML.toF r) := by
          have hcomp_v := M'.polyValid_comp (hroots_v r hr).1 hσ_v.1
          obtain ⟨_, hmod_eq, _⟩ := M'.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
          have hmk_mod : ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly) =
              AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' r σ)) := by
            change AdjoinRoot.mk _ _ = _
            rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
            obtain ⟨q, hq⟩ := hmod_eq
            exact ⟨-q, by linear_combination -hq⟩
          rw [hmk_mod, M'.polyToF_comp (hroots_v r hr).1 hσ_v.1]
          change AdjoinRoot.mk (M'.polyToF sd.minpoly) _ =
            (adjoinRootEnd (M'.polyToF sd.minpoly) (ML.toF σ) hσ_root)
              (AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF r))
          rw [adjoinRootEnd_mk]
          refine Polynomial.induction_on' (M'.polyToF r) (fun p q hp hq => ?_) (fun k a => ?_)
          · simp only [Polynomial.add_comp, map_add, hp, hq]
          · simp only [Polynomial.monomial_comp, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
              Polynomial.aeval_monomial, AdjoinRoot.algebraMap_eq]; rfl
        have hr_root_g : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r) = 0 := by
          rw [hroots_splits', Polynomial.eval_list_prod]
          refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩)
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        have hφr_root_g : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (φσ (ML.toF r)) = 0 := by
          have hhom : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (φσ (ML.toF r)) =
              φσ (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r)) := by
            rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
            change Polynomial.aeval (φσ (ML.toF r)) (M'.polyToF g) = φσ (Polynomial.aeval (ML.toF r) (M'.polyToF g))
            exact Polynomial.aeval_algHom_apply φσ (ML.toF r) (M'.polyToF g)
          rw [hhom, hr_root_g, map_zero]
        rw [hroots_splits', Polynomial.eval_list_prod] at hφr_root_g
        obtain ⟨f2, hf2_mem, hv2_0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hφr_root_g)
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hf2_mem
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv2_0
        -- Now `ML.toF (polyMod ...) = ML.toF r'`, and under `ψ`, `r'_K(β) = (r_K(β))^|K| = (iK y)^|K| = iK y = r_K(β)`!
        rw [hmod_eq_φσ, hv2_0]
        -- Since `gKbar` is separable, the list `sd.roots.attach.map (r ↦ r_K(β))` has `Nodup`!
        have hgKbar_sep : gKbar.Separable := hg_K_sep.map
        have hroots_Kbar_nodup : (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
            ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β).Nodup := by
          have hnodup_roots := Polynomial.nodup_roots hgKbar_sep
          have hroots_eq : gKbar.roots = ↑(sd.roots.attach.map fun ⟨r0, hr0⟩ =>
              ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β) := by
            rw [hg_splits_Kbar]
            have hne : ∀ x ∈ sd.roots.attach.map (fun ⟨r0, hr0⟩ =>
                (Polynomial.X : Polynomial Kbar) -
                  Polynomial.C (((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β)),
                x ≠ 0 := by
              intro x hx; obtain ⟨⟨r0, hr0⟩, _, rfl⟩ := List.mem_map.mp hx
              exact Polynomial.X_sub_C_ne_zero _
            rw [Polynomial.roots_list_prod _ (fun h0 => hne 0 h0 rfl)]
            simp only [← Multiset.map_coe, Multiset.bind_map, Polynomial.roots_X_sub_C, Multiset.bind_singleton]
          rw [hroots_eq] at hnodup_roots
          exact Multiset.coe_nodup.mp hnodup_roots
        -- Compare `ψ (ML.toF r')` and `ψ (ML.toF r)`:
        obtain ⟨hmem_r', hψ_r'⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' r' hr')
        have heq_eval : ((polyMapSubring φ' (M'.polyToF r') (hroots_R' r' hr')).map iK).eval β =
            ((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).map iK).eval β := by
          rw [← polyMapSubring_comp_map, ← hψ_r']
          have hsub : (⟨ML.toF r', hmem_r'⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
              ⟨ML.toF (polyMod K' (polyComp K' r σ) sd.minpoly), hmem_mod⟩ :=
            Subtype.ext (hv2_0.symm.trans hmod_eq_φσ.symm)
          change ψ ⟨ML.toF r', hmem_r'⟩ = _
          rw [hsub, hψ_mod, ← hval0, ← map_pow, FiniteField.pow_card y]
        -- Since `r ↦ r_K(β)` is `Nodup` on `sd.roots.attach`, `r' = r`!
        obtain ⟨i1, hi1, hr'eq⟩ := List.getElem_of_mem hr'
        obtain ⟨i2, hi2, hreq⟩ := List.getElem_of_mem hr
        have hi_eq : i1 = i2 := by
          by_contra hne
          have hnd := List.nodup_iff_injective_getElem.mp hroots_Kbar_nodup
          have hi1' : i1 < (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
              ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β).length := by simp [hi1]
          have hi2' : i2 < (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
              ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β).length := by simp [hi2]
          have hval_eq : (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
              ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β)[i1]'hi1' =
              (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
              ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β)[i2]'hi2' := by
            simp only [List.getElem_map, List.getElem_attach]
            have h1 : polyMapSubring φ' (M'.polyToF sd.roots[i1]) (hroots_R' sd.roots[i1] (List.getElem_mem hi1)) =
                polyMapSubring φ' (M'.polyToF r') (hroots_R' r' hr') := by
              congr 1; exact congrArg M'.polyToF hr'eq
            have h2 : polyMapSubring φ' (M'.polyToF sd.roots[i2]) (hroots_R' sd.roots[i2] (List.getElem_mem hi2)) =
                polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr) := by
              congr 1; exact congrArg M'.polyToF hreq
            rw [h1, h2]; exact heq_eval
          exact hne (congrArg Fin.val (hnd (a₁ := ⟨i1, hi1'⟩) (a₂ := ⟨i2, hi2'⟩) hval_eq))
        subst hi_eq; rw [← hr'eq, hreq]
    rw [hholds_iff_rootK]
    -- Now relate `∃ y : K, g_K.eval y = 0` ↔ `∃ x₀ : K, st.PointOn (Fin.cons x₀ a) ∧ st.Holds (Fin.cons x₀ a)`:
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x₀, hx₀⟩ := frobPow_surj_finField (engM.charP_K hK) e_old y
      have hroot_x₀ : (polyMapSubring φ' (M'.polyToF g) hg_R').eval
          (if eng.charP = 0 then x₀ else x₀ ^ (eng.charP ^ e_old)) = 0 := by
        dsimp only at hx₀; rw [hx₀]; exact hy
      let ψ_alg := adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀
      have hsp_alg : TowerSpec engM hK (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e_old)
          (Fin.cons x₀ a) (specLocSubring ψ_alg) (specLocHom ψ_alg) := by
        have h1 : (Fin.cons x₀ a : Fin (n + 1) → K) ∘ Fin.succ = a := by funext i; rfl
        have h2 : (Fin.cons x₀ a : Fin (n + 1) → K) 0 = x₀ := rfl
        have hsp_a : TowerSpec engM hK hB' ((Fin.cons x₀ a : Fin (n + 1) → K) ∘ Fin.succ) R' φ' := by
          rw [h1]; exact hsp'
        have hroot_a : (polyMapSubring φ' (M'.polyToF g) hg_R').eval
            (frobPowK eng.charP e_old ((Fin.cons x₀ a : Fin (n + 1) → K) 0)) = 0 := by
          rw [h2]; exact hroot_x₀
        exact TowerSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp_a hg_R' hroot_a
      have hnz_alg : ∀ u ∈ nonzeros, ElemDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) u ∧
          ∃ hu : (M'.extFieldModel g hg_v).toF u ∈ specLocSubring ψ_alg,
            specLocHom ψ_alg ⟨(M'.extFieldModel g hg_v).toF u, hu⟩ ≠ 0 := by
        intro u hu
        have hu_def : ∀ c ∈ u, ElemDefinedAt engM hK B' a c := fun c hc => by
          apply elemDefinedAt_of_elemDenoms hsp' c ((hwf.nonzeros_valid u hu).1 c hc) (hnz_c_h u hu c hc)
          intro d hd
          have hdv := elemDenoms_valid hB' c ((hwf.nonzeros_valid u hu).1 c hc) d hd
          have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
          exact (hnz' d (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))),
            by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩))).2
        have hu_R' := poly_mem_subring_of_defined hsp' hu_def
        have hres_ne : ∀ β : AlgebraicClosure K,
            ((polyMapSubring φ' (M'.polyToF g) hg_R').map (algebraMap K (AlgebraicClosure K))).eval β = 0 →
            ((polyMapSubring φ' (M'.polyToF u) hu_R').map (algebraMap K (AlgebraicClosure K))).eval β ≠ 0 := by
          obtain ⟨_, hres_R, hres_iff⟩ := polyResultant_spec_subring φ' hg_v (hwf.nonzeros_valid u hu).1
            hg_mon hg_irred.natDegree_pos hg_R' hu_R'
          apply hres_iff.mp
          have hr_mem : polyResultant K' g u ∈ resNZ := List.mem_map.mpr ⟨u, hu, rfl⟩
          have hrv := hresNZ_v _ hr_mem
          have hz : (B'.field eng.K₀).isZero (polyResultant K' g u) = false :=
            Bool.eq_false_iff.mpr ((M'.isZero_iff hrv.1).not.mpr hrv.2)
          exact (hnz' _ (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr_mem))))),
            by change (!((B'.field eng.K₀).isZero _)) = true; rw [hz]; rfl⟩))).2.choose_spec
        have hu_eval_ne : (polyMapSubring φ' (M'.polyToF u) hu_R').eval y ≠ 0 := by
          intro h0
          have h1 : ((polyMapSubring φ' (M'.polyToF g) hg_R').map (algebraMap K (AlgebraicClosure K))).eval
              (algebraMap K (AlgebraicClosure K) y) = 0 := by
            rw [Polynomial.eval_map_apply, hy, map_zero]
          have h2 := hres_ne (algebraMap K (AlgebraicClosure K) y) h1
          rw [Polynomial.eval_map_apply, h0, map_zero] at h2
          exact h2 rfl
        obtain ⟨hmk_mem, hmk_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R' hroot_x₀ hu_R'
        obtain ⟨hloc_mem, hloc_eq⟩ := specLocHom_mem ψ_alg hmk_mem
        refine ⟨hu_def, hloc_mem, ?_⟩
        change (specLocHom ψ_alg) ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF u), hloc_mem⟩ ≠ 0
        rw [hloc_eq]
        change (adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀) ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF u), hmk_mem⟩ ≠ 0
        rw [hmk_eq]
        dsimp only at hx₀; rw [hx₀]; exact hu_eval_ne
      obtain ⟨hpt_st, hholds_st⟩ := isTrivialTowerCover_holds_iff hwf hcov hst_h
        (by simp [isTrivialTowerCover]; exact htriv) hsp_alg hnz_alg
      exact ⟨x₀, hpt_st, hholds_st.mpr hcon_head⟩
    · rintro ⟨x₀, hpt_st, _⟩
      obtain ⟨F3, _, M3, hB3, R3, φ3, hsp3, _⟩ := hpt_st
      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e_old) hB3
      cases hinst; cases hM
      obtain ⟨R3', φ3', hsp3', hg_R3', hg_root3'⟩ :=
        towerSpec_alg_inv (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp3
      have h1 : (Fin.cons x₀ a : Fin (n + 1) → K) ∘ Fin.succ = a := by funext i; rfl
      rw [h1] at hsp3'
      have hpoly_eq : ∀ {R1 R2 : Subring F'} (φ1 : R1 →+* K) (φ2 : R2 →+* K)
          (hR : R1 = R2) (hφ : HEq φ1 φ2) (p : Polynomial F')
          (hp1 : ∀ j, p.coeff j ∈ R1) (hp2 : ∀ j, p.coeff j ∈ R2),
          polyMapSubring φ1 p hp1 = polyMapSubring φ2 p hp2 := by
        rintro R1 _ φ1 _ rfl rfl p hp1 hp2
        exact polyMapSubring_proof_irrel φ1 p hp1 hp2
      obtain ⟨hR_eq, hφ_eq⟩ := TowerSpec.det hsp' hsp3'
      refine ⟨if eng.charP = 0 then x₀ else x₀ ^ (eng.charP ^ e_old), ?_⟩
      rw [hpoly_eq φ' φ3' hR_eq hφ_eq (M'.polyToF g) hg_R' hg_R3']
      simpa [frobPowK] using hg_root3'
  · -- Covering on `stMain` when all `b ∈ badExtra ++ badList0` are nonzero:
    intro x₀ _ hdef_alg R' φ' hsp' hbad_nz
    -- Helper: if `e` is valid, height ≤ bound, and all its `elemDenoms` are in `badExtra ++ badList0`,
    -- then `ElemDefinedAt B' a e` AND every `d ∈ elemDenoms B' e` is `ElemDefinedAt B' a d`!
    have hdef_of_denoms : ∀ (e : s'.Elem α₀), M'.valid e → elemHeightTower eng.elemHeight e ≤ bound →
        (∀ d ∈ elemDenoms eng.K₀ B' e, d ∈ badExtra ++ badList0) →
        ElemDefinedAt engM hK B' a e := by
      intro e he_v he_h hden_in
      rcases elemDefinedAt_or_exists_denom_zero hsp' e he_v he_h with hdef | ⟨d, hd, hd_def, hd_R, hd_0⟩
      · exact hdef
      · obtain ⟨hd_R', hd_ne⟩ := hbad_nz d (hden_in d hd) hd_def
        exact absurd hd_0 hd_ne
    have hdef_B' : TowerDefinedAt engM hK B' a := hdef_alg.1
    have hg_def_B' : ∀ c ∈ g, ElemDefinedAt engM hK B' a c := hdef_alg.2
    have hdiscSD_def : ElemDefinedAt engM hK B' a discSD :=
      hdef_of_denoms discSD hdiscSD_v.1 hdiscSD_h fun d hd => by
        have hdv := elemDenoms_valid hB' discSD hdiscSD_v.1 d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hd),
          by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩)
    have hdiscG_def : ElemDefinedAt engM hK B' a discG :=
      hdef_of_denoms discG hdiscG_v.1 hdiscG_h fun d hd => by
        have hdv := elemDenoms_valid hB' discG hdiscG_v.1 d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd))))),
          by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩)
    have hresNZ_def : ∀ r ∈ resNZ, ElemDefinedAt engM hK B' a r := fun r hr => by
      have hr_h : elemHeightTower eng.elemHeight r ≤ bound :=
        le_trans ((foldl_max_le _ resNZ 1).2 r hr) hresNZ_h
      exact hdef_of_denoms r (hresNZ_v r hr).1 hr_h fun d hd => by
        have hdv := elemDenoms_valid hB' r (hresNZ_v r hr).1 d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hd⟩))))),
          by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩)
    have hm_def : ∀ c ∈ sd.minpoly, ElemDefinedAt engM hK B' a c := fun c hc => by
      have hc_h : elemHeightTower eng.elemHeight c ≤ bound := by
        dsimp only [towerStratumHeight, stMain] at hstM_h
        exact le_trans ((foldl_max_le _ sd.minpoly 1).2 c hc)
          (le_trans (le_max_right _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h))
      exact hdef_of_denoms c (hm_v c hc) hc_h fun d hd => by
        have hdv := elemDenoms_valid hB' c (hm_v c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))),
          by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩)
    have hgal_def : ∀ g0 ∈ sd.galElems, ∀ c ∈ g0, ElemDefinedAt engM hK B' a c := fun g0 hg0 c hc => by
      have hc_h : elemHeightTower eng.elemHeight c ≤ bound := by
        dsimp only [towerStratumHeight, stMain] at hstM_h
        exact le_trans ((foldl_max_le _ g0 1).2 c hc) (le_trans ((foldl_max_le _ sd.galElems _).2 g0 hg0) hstM_h)
      exact hdef_of_denoms c ((hsd_gal_v g0 hg0).1 c hc) hc_h fun d hd => by
        have hdv := elemDenoms_valid hB' c ((hsd_gal_v g0 hg0).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g0, hg0, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩)))),
          by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩)
    have hroots_def' : ∀ r ∈ sd.roots, ∀ c ∈ r, ElemDefinedAt engM hK B' a c := fun r hr c hc => by
      have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
        le_trans ((foldl_max_le _ r 1).2 c hc) (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h)
      exact hdef_of_denoms c ((hroots_v r hr).1 c hc) hc_h fun d hd => by
        have hdv := elemDenoms_valid hB' c ((hroots_v r hr).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))),
          by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩)
    have hnz_u_def : ∀ u ∈ nonzeros, ∀ c ∈ u, ElemDefinedAt engM hK B' a c := fun u hu c hc =>
      hdef_of_denoms c ((hwf.nonzeros_valid u hu).1 c hc) (hnz_c_h u hu c hc) fun d hd => by
        have hdv := elemDenoms_valid hB' c ((hwf.nonzeros_valid u hu).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))),
          by change (!((B'.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩)
    have hnz_pt : ∀ b ∈ badExtra ++ badList0,
        ElemDefinedAt engM hK B' a b ∧ ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0 := by
      intro b hb
      have hb_def : ElemDefinedAt engM hK B' a b := by
        rcases List.mem_append.mp hb with hbE | hb0
        · have hb1 := (List.mem_filter.mp hbE).1
          simp only [List.mem_cons, List.mem_append, List.mem_flatMap, sdDens, polyDenoms] at hb1
          rcases hb1 with (rfl | h1) | ((⟨c, hc, h2⟩ | ⟨g0, hg0, c, hc, h3⟩) | ⟨r, hr, c, hc, h4⟩)
          · exact hdiscSD_def
          · exact (elemDenoms_of_elemDefinedAt hsp' discSD hdiscSD_v.1 hdiscSD_def b h1).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c (hm_v c hc) (hm_def c hc) b h2).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c ((hsd_gal_v g0 hg0).1 c hc) (hgal_def g0 hg0 c hc) b h3).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c ((hroots_v r hr).1 c hc) (hroots_def' r hr c hc) b h4).1
        · have hb1 := (List.mem_filter.mp hb0).1
          simp only [List.mem_cons, List.mem_append, List.mem_flatMap, polyDenoms] at hb1
          rcases hb1 with (((((rfl | h1) | h2) | ⟨r, hr, h3⟩) | ⟨c, hc, h4⟩) | ⟨u, hu, c, hc, h5⟩) | h6
          · exact hdiscG_def
          · exact (elemDenoms_of_elemDefinedAt hsp' discG hdiscG_v.1 hdiscG_def b h1).1
          · exact hresNZ_def b h2
          · exact (elemDenoms_of_elemDefinedAt hsp' r (hresNZ_v r hr).1 (hresNZ_def r hr) b h3).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c (hg_v c hc) (hg_def_B' c hc) b h4).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c ((hwf.nonzeros_valid u hu).1 c hc) (hnz_u_def u hu c hc) b h5).1
          · exact towerDenoms_defined_of_towerDefinedAt hsp' hdef_B' b h6
      exact ⟨hb_def, hbad_nz b hb hb_def⟩
    obtain ⟨hcov_pt, hgal_pt⟩ := hstMain_cov K bound hK hstM_h a hsp' hnz_pt
    have hm_R' := poly_mem_subring_of_defined hsp' hcov_pt
    have hm_sep' : (polyMapSubring φ' (M'.polyToF sd.minpoly) hm_R').Separable := by
      obtain ⟨_, hdisc_R, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ' hm_v hm_mon hm_irred.natDegree_pos hm_R'
      apply hdisc_iff.mp
      have hz : (B'.field eng.K₀).isZero discSD = false :=
        Bool.eq_false_iff.mpr ((M'.isZero_iff hdiscSD_v.1).not.mpr hdiscSD_v.2)
      exact (hnz_pt discSD (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_self ..,
        by change (!((B'.field eng.K₀).isZero discSD)) = true; rw [hz]; rfl⟩))).2.choose_spec
    exact ⟨F', inferInstance, M', hB', R', φ', hsp', hnz_pt, hcov_pt, hgal_pt, hm_R', hm_sep'⟩

end FODecide.FinFields
