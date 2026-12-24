module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeNontrivBwd
public import NotWrong.Tactics.Procedures.FinFieldsChebotarev

@[expose] public section

set_option maxHeartbeats 6400000

namespace FODecide.FinFields

/-! ## Section 1: Helper Lemmas for Bivariate Reduction, Norms & Chebotarev Setup -/

/-- `bivMapSubring` agrees with `(M.bivToR R P hP_R).map (Polynomial.mapRingHom φ)`. -/
lemma bivMapSubring_eq_bivToR {α : Type} {E : CompField α} {F Ω : Type*}
    [Field F] [Field Ω] {M : CompFieldModel E F} {R : Subring F} (φ : R →+* Ω)
    (P : Poly (Poly α)) (hP_R : M.BivInSubring R P)
    (hP_coeff : ∀ j k, ((M.bivToF P).coeff j).coeff k ∈ R) :
    bivMapSubring φ (M.bivToF P) hP_coeff =
      (M.bivToR R P hP_R).map (Polynomial.mapRingHom φ) := by
  ext j k
  rw [bivMapSubring_coeff, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  have h1 : ((M.bivToR R P hP_R).coeff j).coeff k =
      ⟨((M.bivToF P).coeff j).coeff k, hP_coeff j k⟩ := by
    apply Subtype.ext
    have hmap := M.bivToR_map_subtype P hP_R
    have hc := congrArg (fun Q : Polynomial (Polynomial F) => (Q.coeff j).coeff k) hmap
    change R.subtype (((M.bivToR R P hP_R).coeff j).coeff k) = ((M.bivToF P).coeff j).coeff k
    simpa only [Polynomial.coeff_map, Polynomial.coe_mapRingHom] using hc
  rw [h1]

/-- If `polyResultant K' m w` is nonzero under `φ' : R' →+* K`, then `ψ (AdjoinRoot.mk m w) ≠ 0`
for `ψ = adjoinRootLocHom (iK.comp φ') ...`. -/
lemma adjoinRootLocHom_ne_zero_of_resultant {α : Type} {K' : CompField α} {F' K : Type}
    [Field F'] [Field K] {M' : CompFieldModel K' F'} {R' : Subring F'} (φ' : R' →+* K)
    {m_c w_c : Poly α} (hm_v : M'.PolyValid m_c) (hw_v : M'.PolyValid w_c)
    (hm_irred : Irreducible (M'.polyToF m_c)) (hm_mon : (M'.polyToF m_c).Monic)
    (hm_R' : ∀ j, (M'.polyToF m_c).coeff j ∈ R')
    (hw_R' : ∀ j, (M'.polyToF w_c).coeff j ∈ R')
    {α₀_K : AlgebraicClosure K}
    (hα₀ : (polyMapSubring ((algebraMap K (AlgebraicClosure K)).comp φ') (M'.polyToF m_c) hm_R').eval α₀_K = 0)
    (hres_ne : ∀ hres_R : M'.toF (polyResultant K' m_c w_c) ∈ R',
      φ' ⟨M'.toF (polyResultant K' m_c w_c), hres_R⟩ ≠ 0) :
    haveI : Fact (Irreducible (M'.polyToF m_c)) := ⟨hm_irred⟩
    let iK := algebraMap K (AlgebraicClosure K)
    let R_L := adjoinRootLocSubring (iK.comp φ') hm_mon hm_R' hα₀
    let ψ := adjoinRootLocHom (iK.comp φ') hm_mon hm_R' hα₀
    ∃ hmem : AdjoinRoot.mk (M'.polyToF m_c) (M'.polyToF w_c) ∈ R_L,
      ψ ⟨AdjoinRoot.mk (M'.polyToF m_c) (M'.polyToF w_c), hmem⟩ ≠ 0 := by
  haveI : Fact (Irreducible (M'.polyToF m_c)) := ⟨hm_irred⟩
  let iK := algebraMap K (AlgebraicClosure K)
  obtain ⟨hmem, hψ_eq⟩ := adjoinRootLocHom_mk_poly (iK.comp φ') hm_mon hm_R' hα₀ (M'.polyToF w_c) hw_R'
  refine ⟨hmem, ?_⟩
  rw [hψ_eq, polyMapSubring_comp_left]
  have hm_deg_pos : 1 ≤ (M'.polyToF m_c).natDegree := hm_irred.natDegree_pos
  obtain ⟨_, hres_R', hiff⟩ := polyResultant_spec_subring φ' hm_v hw_v hm_mon hm_deg_pos hm_R' hw_R'
  have hall := hiff.mp (hres_ne hres_R')
  have hm_eval : ((polyMapSubring φ' (M'.polyToF m_c) hm_R').map iK).eval α₀_K = 0 := by
    rw [← polyMapSubring_comp_left]; exact hα₀
  exact hall α₀_K hm_eval

/-- `evalXY` of a bivariate polynomial over `Ω` at `(x₀, w)` equals evaluating the outer polynomial
after applying `Polynomial.evalRingHom x₀` to each coefficient. -/
lemma evalXY_eq_eval_map {Ω : Type*} [Field Ω] (P : Polynomial (Polynomial Ω)) (x₀ w : Ω) :
    evalXY P x₀ w = (P.map (Polynomial.evalRingHom x₀)).eval w := by
  rw [evalXY, Polynomial.eval₂_eq_eval_map]
  rfl

/-- `evalXY` of `P : K[X][X]` at `(algebraMap K Ω x₀, w)` equals `evalXY (P.map (mapRingHom (algebraMap K Ω))) (algebraMap K Ω x₀) w`. -/
lemma evalXY_map_algebraMap {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (P : Polynomial (Polynomial K)) (x₀ : K) (w : Ω) :
    evalXY P (algebraMap K Ω x₀) w =
      ((P.map (Polynomial.mapRingHom (algebraMap K Ω))).map
        (Polynomial.evalRingHom (algebraMap K Ω x₀))).eval w := by
  rw [evalXY, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 1
  congr 1
  apply RingHom.ext
  intro p
  change Polynomial.eval₂ (algebraMap K Ω) (algebraMap K Ω x₀) p =
    (p.map (algebraMap K Ω)).eval (algebraMap K Ω x₀)
  exact Polynomial.eval₂_eq_eval_map (algebraMap K Ω)

/-- `hasXDegLe` for `bivMapSubring`: X-degree cannot increase under a ring homomorphism. -/
lemma hasXDegLe_bivMapSubring {F Ω : Type*} [Field F] [Field Ω] {R : Subring F} (φ : R →+* Ω)
    (P : Polynomial (Polynomial F)) (hP : ∀ j k, (P.coeff j).coeff k ∈ R) {d : ℕ}
    (hd : ∀ j, (P.coeff j).natDegree ≤ d) :
    hasXDegLe (bivMapSubring φ P hP) d := by
  intro j
  refine le_trans ?_ (hd j)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [bivMapSubring_coeff]
  have h0 : (P.coeff j).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
  have hsub : (⟨(P.coeff j).coeff k, hP j k⟩ : R) = 0 := Subtype.ext h0
  rw [hsub, map_zero]

/-- Monotonicity of `hasXDegLe` in the degree bound. -/
lemma hasXDegLe_mono {Ω : Type*} [Field Ω] {P : Polynomial (Polynomial Ω)} {d₁ d₂ : ℕ}
    (h : hasXDegLe P d₁) (hle : d₁ ≤ d₂) : hasXDegLe P d₂ :=
  fun j => le_trans (h j) hle

/-- Monotonicity of `hasWtLe` in `W`. -/
lemma hasWtLe_mono_W {Ω : Type*} [Field Ω] {P : Polynomial (Polynomial Ω)} {d W₁ W₂ : ℕ}
    (h : hasWtLe d P W₁) (hle : W₁ ≤ W₂) : hasWtLe d P W₂ :=
  fun j hj => le_trans (h j hj) hle

/-- `natDegree` of `polyMapSubring` is bounded by `natDegree` of the original polynomial. -/
lemma polyMapSubring_natDegree_le {F K : Type*} [Field F] [Field K] {R : Subring F} (φ : R →+* K)
    (p : Polynomial F) (hp : ∀ k, p.coeff k ∈ R) :
    (polyMapSubring φ p hp).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyMapSubring_coeff]
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
  have hsub : (⟨p.coeff k, hp k⟩ : R) = 0 := Subtype.ext h0
  rw [hsub, map_zero]

/-- If `polyLC K' p` is nonzero under `φ'`, then `polyMapSubring φ' (M'.polyToF p) hp ≠ 0`. -/
lemma polyMapSubring_ne_zero_of_lc {α : Type} {K' : CompField α} {F' K : Type*}
    [Field F'] [Field K] {M' : CompFieldModel K' F'} {R' : Subring F'} (φ' : R' →+* K)
    {p : Poly α} (hp_v : M'.PolyValid p) (hp_ne : M'.polyToF p ≠ 0)
    (hp_R' : ∀ k, (M'.polyToF p).coeff k ∈ R')
    (hlc_ne : ∀ hlc_R' : M'.toF (polyLC K' p) ∈ R', φ' ⟨M'.toF (polyLC K' p), hlc_R'⟩ ≠ 0) :
    polyMapSubring φ' (M'.polyToF p) hp_R' ≠ 0 := by
  have htrim_idem : ∀ q : Poly α, polyTrim K' (polyTrim K' q) = polyTrim K' q := by
    intro q
    induction q with
    | nil => rfl
    | cons a tl ih =>
        have h1 : polyTrim K' (a :: tl) =
            if (polyTrim K' tl).isEmpty && K'.isZero a then [] else a :: polyTrim K' tl := rfl
        rw [h1]; split_ifs with hc
        · rfl
        · have h2 : polyTrim K' (a :: polyTrim K' tl) =
              if (polyTrim K' (polyTrim K' tl)).isEmpty && K'.isZero a then [] else a :: polyTrim K' (polyTrim K' tl) := rfl
          rw [h2, ih]
          simp [hc]
  have hlc_eq : M'.toF (polyLC K' p) = (M'.polyToF p).leadingCoeff := by
    have h1 := (polyLC_toF M' hp_v hp_ne).2
    have h2 : polyLC K' (polyTrim K' p) = polyLC K' p := by dsimp only [polyLC]; rw [htrim_idem p]
    rwa [h2] at h1
  have hlc_R' : M'.toF (polyLC K' p) ∈ R' := by
    rw [hlc_eq]; exact hp_R' (M'.polyToF p).natDegree
  intro h0
  have hc := congrArg (fun q : Polynomial K => q.coeff (M'.polyToF p).natDegree) h0
  rw [polyMapSubring_coeff, Polynomial.coeff_zero] at hc
  have hsub : (⟨M'.toF (polyLC K' p), hlc_R'⟩ : R') =
      ⟨(M'.polyToF p).coeff (M'.polyToF p).natDegree, hp_R' _⟩ := Subtype.ext hlc_eq
  exact hlc_ne hlc_R' (by rw [hsub]; exact hc)

/-- `natDegree` of `M.polyToF p` is bounded by `polyDeg K_c p`. -/
lemma natDegree_le_polyDeg {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : Poly α} (hp : M.PolyValid p) :
    (M.polyToF p).natDegree ≤ polyDeg K_c p := by
  rw [← M.polyToF_trim hp]
  have hle : (M.polyToF (polyTrim K_c p)).natDegree ≤ (polyTrim K_c p).length - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [M.polyToF_coeff]
    have hge : (polyTrim K_c p).length ≤ k := by omega
    simp [List.getElem?_eq_none hge]
  unfold polyDeg
  dsimp only
  split_ifs with h
  · rw [List.isEmpty_iff.mp h] at hle ⊢; exact hle
  · exact hle

/-- Product of polynomials in a list has `natDegree` bounded by sum of `natDegree`s. -/
lemma natDegree_list_prod_le {K : Type*} [Field K] (l : List (Polynomial K)) :
    l.prod.natDegree ≤ (l.map Polynomial.natDegree).sum := by
  induction l with
  | nil => simp
  | cons p tl ih =>
      rw [List.prod_cons, List.map_cons, List.sum_cons]
      exact le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add_left ih _)

/-- Applying `frobCardHom K` to `bivMapSubring ψ P` when `ψ (τ y) = frobCardHom K (ψ y)`. -/
lemma bivMapSubring_frob_eq {F' K : Type} [Field F'] [Field K] [Fintype K]
    {R' : Subring F'} (φ' : R' →+* K)
    {m g_τ : Polynomial F'} [Fact (Irreducible m)]
    (hm_mon : m.Monic) (hm_R' : ∀ j, m.coeff j ∈ R') (hg_R' : ∀ j, g_τ.coeff j ∈ R')
    {α₀ : AlgebraicClosure K}
    (hα₀ : (polyMapSubring ((algebraMap K (AlgebraicClosure K)).comp φ') m hm_R').eval α₀ = 0)
    (τ : AdjoinRoot m ≃ₐ[F'] AdjoinRoot m)
    (hτ_root : τ (AdjoinRoot.root m) = AdjoinRoot.mk m g_τ)
    (hτ_frob : α₀ ^ Fintype.card K =
      ((polyMapSubring φ' g_τ hg_R').map (algebraMap K (AlgebraicClosure K))).eval α₀)
    (P : Polynomial (Polynomial (AdjoinRoot m)))
    (hP_RL : ∀ j k, (P.coeff j).coeff k ∈ adjoinRootLocSubring ((algebraMap K (AlgebraicClosure K)).comp φ') hm_mon hm_R' hα₀)
    (hτP_RL : ∀ j k, ((P.map (Polynomial.mapRingHom τ.toRingHom)).coeff j).coeff k ∈
      adjoinRootLocSubring ((algebraMap K (AlgebraicClosure K)).comp φ') hm_mon hm_R' hα₀) :
    let iK := algebraMap K (AlgebraicClosure K)
    let ψ := adjoinRootLocHom (iK.comp φ') hm_mon hm_R' hα₀
    bivMapSubring ψ (P.map (Polynomial.mapRingHom τ.toRingHom)) hτP_RL =
      (bivMapSubring ψ P hP_RL).map (Polynomial.mapRingHom (frobCardHom K)) := by
  intro iK ψ
  have hψ_frob := adjoinRootLocHom_gal_eq_frob φ' hm_mon hm_R' hg_R' hα₀ τ hτ_root hτ_frob
  ext j k
  simp only [bivMapSubring_coeff, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
  obtain ⟨hmem, hEq⟩ := hψ_frob ((P.coeff j).coeff k) (hP_RL j k)
  exact hEq

/-- If `P ∈ Ω[X][Z]` and `a : K`, then evaluating `(P.map (mapRingHom (frobCardHom K)))` at
`(iK a, b ^ |K|)` equals `(evalXY P (iK a) b) ^ |K|`. -/
lemma evalXY_frobCardHom {K : Type} [Field K] [Fintype K]
    (P : Polynomial (Polynomial (AlgebraicClosure K))) (a : K) (b : AlgebraicClosure K) :
    let iK := algebraMap K (AlgebraicClosure K)
    evalXY (P.map (Polynomial.mapRingHom (frobCardHom K))) (iK a) (b ^ Fintype.card K) =
      (evalXY P (iK a) b) ^ Fintype.card K := by
  intro iK
  rw [← frobCardHom_apply K (evalXY P (iK a) b), ← frobCardHom_apply K b,
      evalXY_eq_eval_map, evalXY_eq_eval_map]
  have h1 : (P.map (Polynomial.mapRingHom (frobCardHom K))).map (Polynomial.evalRingHom (iK a)) =
      (P.map (Polynomial.evalRingHom (iK a))).map (frobCardHom K) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun p => by
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
      rw [← frobCardHom_algebraMap K a, Polynomial.eval_map_apply, frobCardHom_algebraMap]
  rw [h1, Polynomial.eval_map_apply]

private lemma not_isRoot_deriv_of_sep {F : Type*} [Field F] {p : Polynomial F} {r : F}
    (hsep : p.Separable) (hr : p.IsRoot r) (hdr : (Polynomial.derivative p).IsRoot r) : False := by
  obtain ⟨a, b, hab⟩ := hsep
  have h1 := congrArg (Polynomial.eval r) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.IsRoot.eq_zero hr, Polynomial.IsRoot.eq_zero hdr, mul_zero, add_zero] at h1
  exact zero_ne_one h1

private lemma coeff_finset_sum' {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

/-- Product of linear factors `(X - C r)` over a field is separable iff the list is `Nodup`. -/
lemma separable_list_prod_X_sub_C_iff {F : Type*} [Field F] (l : List F) :
    (l.map fun r => Polynomial.X - Polynomial.C r).prod.Separable ↔ l.Nodup := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.nodup_nil, iff_true]
      exact Polynomial.separable_one
  | cons r tl ih =>
      rw [List.map_cons, List.prod_cons, List.nodup_cons]
      constructor
      · intro hsep
        have htl_sep : (tl.map fun x => Polynomial.X - Polynomial.C x).prod.Separable :=
          Polynomial.Separable.of_mul_right hsep
        refine ⟨?_, ih.mp htl_sep⟩
        intro hr
        have hdvd : Polynomial.X - Polynomial.C r ∣ (tl.map fun x => Polynomial.X - Polynomial.C x).prod :=
          List.dvd_prod (List.mem_map.mpr ⟨r, hr, rfl⟩)
        obtain ⟨q, hq⟩ := hdvd
        have hsq : (Polynomial.X - Polynomial.C r) ^ 2 ∣
            (Polynomial.X - Polynomial.C r) * (tl.map fun x => Polynomial.X - Polynomial.C x).prod :=
          ⟨q, by rw [hq]; ring⟩
        have hroot : ((Polynomial.X - Polynomial.C r) * (tl.map fun x => Polynomial.X - Polynomial.C x).prod).IsRoot r := by
          simp [Polynomial.IsRoot]
        have hdroot : (Polynomial.derivative ((Polynomial.X - Polynomial.C r) *
            (tl.map fun x => Polynomial.X - Polynomial.C x).prod)).IsRoot r := by
          obtain ⟨u, hu⟩ := hsq
          rw [hu, Polynomial.derivative_mul, Polynomial.derivative_pow, sq]
          simp [Polynomial.IsRoot]
        exact not_isRoot_deriv_of_sep hsep hroot hdroot
      · rintro ⟨hr, htl⟩
        refine (Polynomial.separable_X_sub_C (x := r)).mul (ih.mpr htl) ?_
        rw [(Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd]
        intro hdvd
        have h0 : ((tl.map fun x => Polynomial.X - Polynomial.C x).prod).eval r = 0 :=
          Polynomial.dvd_iff_isRoot.mp hdvd
        rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
        obtain ⟨q, hq, hq0⟩ := h0
        rw [List.mem_map] at hq
        obtain ⟨x, hx, rfl⟩ := hq
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
        exact hr (hq0 ▸ hx)

private noncomputable def mulModMat' {S : Type*} [CommRing S] (p q : Polynomial S)
    (d : ℕ) : Matrix (Fin d) (Fin d) S :=
  fun i j => ((q * Polynomial.X ^ j.val) %ₘ p).coeff i.val

private lemma mulModMat'_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    {p q : Polynomial S} (hp_mon : p.Monic) (d : ℕ) :
    (mulModMat' p q d).map f = mulModMat' (p.map f) (q.map f) d := by
  ext i j
  simp only [Matrix.map_apply, mulModMat']
  have hmod : ((q * Polynomial.X ^ j.val) %ₘ p).map f =
      ((q.map f * Polynomial.X ^ j.val) %ₘ (p.map f)) := by
    have h1 := Polynomial.map_modByMonic f hp_mon (p := q * Polynomial.X ^ j.val)
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] using h1
  rw [← Polynomial.coeff_map, hmod]

private lemma mulModMat'_det_eq_prod_roots {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (p q : Polynomial Ω) (hp_mon : p.Monic) :
    (mulModMat' p q p.natDegree).det = (p.roots.map fun r => q.eval r).prod := by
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
      let B : Matrix (Fin (d' + 1)) (Fin (d' + 1)) Ω := fun i j =>
        if j.val = 0 then (if i.val = 0 then 1 else 0)
        else ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1)).coeff i.val
      have hB_ut : B.BlockTriangular id := by
        intro i j hij
        dsimp only [B]
        split_ifs with hj0 hi0
        · have hj_lt : j.val < i.val := hij; omega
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
          if hi0 : i.val = 0 then 0 else mulModMat' p₁ q d' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
      have hmul_vec : ∀ (f : Polynomial Ω), (∀ k ≥ d' + 1, f.coeff k = 0) →
          ∀ i : Fin (d' + 1),
            (∑ k : Fin (d' + 1), mulModMat' p q (d' + 1) i k * f.coeff k.val) =
              ((q * f) %ₘ p).coeff i.val := by
        intro f hf_deg i
        have hf_sum : f = ∑ k : Fin (d' + 1), Polynomial.C (f.coeff k.val) * Polynomial.X ^ k.val := by
          ext n
          rw [coeff_finset_sum']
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
            intro s g; classical
            induction s using Finset.induction_on with
            | empty => simp [Polynomial.zero_modByMonic]
            | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ihs]
          rw [hmod_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : q * (Polynomial.C (f.coeff k.val) * Polynomial.X ^ k.val) =
              Polynomial.C (f.coeff k.val) * (q * Polynomial.X ^ k.val) := by ring
          rw [h1]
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
        rw [hqf, coeff_finset_sum']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_C_mul, mul_comm]; rfl
      have hconj : mulModMat' p q (d' + 1) * B = B * T := by
        ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        by_cases hj0 : j.val = 0
        · have hB_col0 : ∀ k : Fin (d' + 1), B k j = (1 : Polynomial Ω).coeff k.val := by
            intro k; simp only [B, hj0, ↓reduceIte, Polynomial.coeff_one]
          have hLHS : ∑ k : Fin (d' + 1), mulModMat' p q (d' + 1) i k * B k j = (q %ₘ p).coeff i.val := by
            simp_rw [hB_col0]
            have := hmul_vec 1 (fun k hk => by rw [Polynomial.coeff_one, if_neg (by omega)]) i
            simpa using this
          rw [hLHS, hu₀_eq, Polynomial.coeff_add, Polynomial.coeff_C]
          have hRHS : ∑ k : Fin (d' + 1), B i k * T k j =
              (if i.val = 0 then q.eval r else 0) + ((Polynomial.X - Polynomial.C r) * u₀).coeff i.val := by
            rw [Fin.sum_univ_succ]
            simp only [T, hj0, ↓reduceIte, ↓reduceDIte, Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, Nat.add_sub_cancel]
            congr 1
            · simp only [B, Fin.val_zero, ↓reduceIte]; split_ifs <;> simp
            · have hu₀_sum : u₀ = ∑ k : Fin d', Polynomial.C (u₀.coeff k.val) * Polynomial.X ^ k.val := by
                ext n
                rw [coeff_finset_sum']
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
              conv_rhs => rw [hu₀_sum, Finset.mul_sum, coeff_finset_sum']
              refine Finset.sum_congr rfl fun k _ => ?_
              have hB_succ : B i k.succ = ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ k.val).coeff i.val := by
                simp only [B, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel]
              rw [hB_succ, show (Polynomial.X - Polynomial.C r) * (Polynomial.C (u₀.coeff k.val) * Polynomial.X ^ k.val) =
                Polynomial.C (u₀.coeff k.val) * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ k.val) by ring,
                Polynomial.coeff_C_mul, mul_comm]
          rw [hRHS]
        · have hB_colj : ∀ k : Fin (d' + 1),
              B k j = ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1)).coeff k.val := by
            intro k; simp only [B, hj0, ↓reduceIte]
          have hdeg_bj : ∀ k ≥ d' + 1,
              ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1)).coeff k = 0 := by
            intro k hk
            refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (by omega : j.val < k))
            refine Polynomial.natDegree_mul_le.trans ?_
            rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]; omega
          have hLHS : ∑ k : Fin (d' + 1), mulModMat' p q (d' + 1) i k * B k j =
              ((q * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ (j.val - 1))) %ₘ p).coeff i.val := by
            simp_rw [hB_colj]
            exact hmul_vec _ hdeg_bj i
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
          rw [Fin.sum_univ_succ]
          simp only [T, hj0, ↓reduceDIte, Fin.val_zero, mul_zero, zero_add, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          have hrem_sum : rem = ∑ k : Fin d', Polynomial.C (rem.coeff k.val) * Polynomial.X ^ k.val := by
            ext n
            rw [coeff_finset_sum']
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
          conv_lhs => rw [hrem_sum, Finset.mul_sum, coeff_finset_sum']
          refine Finset.sum_congr rfl fun k _ => ?_
          have hB_succ : B i k.succ = ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ k.val).coeff i.val := by
            simp only [B, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
          rw [hB_succ, show (Polynomial.X - Polynomial.C r) * (Polynomial.C (rem.coeff k.val) * Polynomial.X ^ k.val) =
            Polynomial.C (rem.coeff k.val) * ((Polynomial.X - Polynomial.C r) * Polynomial.X ^ k.val) by ring,
            Polynomial.coeff_C_mul, mul_comm]
          rfl
      have hdet_eq : (mulModMat' p q (d' + 1)).det = T.det := by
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
      have hsub : T.submatrix Fin.succ (Fin.succAbove 0) = mulModMat' p₁ q d' := by
        ext i j
        change T i.succ j.succ = mulModMat' p₁ q d' i j
        simp only [T, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
      rw [hT00, hsub, Fin.val_zero, pow_zero, one_mul]

/-- If `Fmon_a0` is a monic polynomial over `AdjoinRoot m` whose coefficients lie in
`adjoinRootRawSubring R' m`, and `φ' (polyResultant K' m_c discFa0) ≠ 0`, then `Fmon_a0^ψ` is
separable over `Ω`. -/
lemma separable_of_resultant_norm_ne {α : Type} {K' : CompField α} {F' K : Type*}
    [Field F'] [Field K] {M' : CompFieldModel K' F'} {R' : Subring F'} (φ' : R' →+* K)
    {m_c : Poly α} (hm_v : M'.PolyValid m_c) [Fact (Irreducible (M'.polyToF m_c))]
    (hm_mon : (M'.polyToF m_c).Monic) (hm_R' : ∀ k, (M'.polyToF m_c).coeff k ∈ R')
    {α₀_K : AlgebraicClosure K}
    (hα₀ : (polyMapSubring ((algebraMap K (AlgebraicClosure K)).comp φ') (M'.polyToF m_c) hm_R').eval α₀_K = 0)
    {P : Poly (Poly α)}
    (hP_v : (M'.extFieldModel m_c hm_v).PolyValid P)
    (hP_mon : ((M'.extFieldModel m_c hm_v).polyToF P).Monic)
    (hP_deg : 1 ≤ ((M'.extFieldModel m_c hm_v).polyToF P).natDegree)
    (hP_raw : ∀ j, ((M'.extFieldModel m_c hm_v).polyToF P).coeff j ∈
      adjoinRootRawSubring R' (M'.polyToF m_c))
    (hP_RL : ∀ j, ((M'.extFieldModel m_c hm_v).polyToF P).coeff j ∈
      adjoinRootLocSubring ((algebraMap K (AlgebraicClosure K)).comp φ') hm_mon hm_R' hα₀)
    (hnorm_ne : ∀ hR : M'.toF (polyResultant K' m_c
      (polyResultant (extField K' m_c) P (polyDeriv (extField K' m_c) P))) ∈ R',
      φ' ⟨M'.toF (polyResultant K' m_c
        (polyResultant (extField K' m_c) P (polyDeriv (extField K' m_c) P))), hR⟩ ≠ 0) :
    (polyMapSubring (adjoinRootLocHom ((algebraMap K (AlgebraicClosure K)).comp φ') hm_mon hm_R' hα₀)
      ((M'.extFieldModel m_c hm_v).polyToF P) hP_RL).Separable := by
  have hm_irred : Irreducible (M'.polyToF m_c) := Fact.out
  let Ω := AlgebraicClosure K
  let iK := algebraMap K Ω
  let m := M'.polyToF m_c
  let ML0 := M'.extFieldModel m_c hm_v
  let rawR := adjoinRootRawSubring R' m
  let rawHom := adjoinRootRawHom (iK.comp φ') hm_mon hm_R' hα₀
  let ψ := adjoinRootLocHom (iK.comp φ') hm_mon hm_R' hα₀
  let disc := polyResultant (extField K' m_c) P (polyDeriv (extField K' m_c) P)
  obtain ⟨hdisc_v, hdisc_raw, hiff_raw⟩ :=
    polyResultant_deriv_sep_iff rawHom hP_v hP_mon hP_deg hP_raw
  have hmap_eq : polyMapSubring ψ (ML0.polyToF P) hP_RL =
      polyMapSubring rawHom (ML0.polyToF P) hP_raw := by
    ext j
    rw [polyMapSubring_coeff, polyMapSubring_coeff]
    exact (adjoinRootLocHom_of_raw (iK.comp φ') hm_mon hm_R' hα₀ ⟨_, hP_raw j⟩).2
  rw [hmap_eq, ← hiff_raw]
  have hdisc_raw' := hdisc_raw
  obtain ⟨q, hq⟩ := hdisc_raw'
  have hmk_eq : AdjoinRoot.mk m (q.map R'.subtype) = AdjoinRoot.mk m (M'.polyToF disc) := hq
  have hdvd : m ∣ (M'.polyToF disc - q.map R'.subtype) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, hmk_eq, sub_self]
  let ΩF := AlgebraicClosure F'
  let ιF : F' →+* ΩF := algebraMap F' ΩF
  let mR := polyLiftSubring m hm_R'
  have hmR_mon : mR.Monic := by
    have h1 : mR.map R'.subtype = m := polyLiftSubring_map_subtype m hm_R'
    have hdeg : mR.natDegree = m.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (f := R'.subtype) Subtype.val_injective, h1]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    change R'.subtype (mR.coeff m.natDegree) = 1
    rw [← Polynomial.coeff_map, h1]; exact hm_mon.leadingCoeff
  let detR : R' := (mulModMat' mR q m.natDegree).det
  have hdet_eq : detR.1 = M'.toF (polyResultant K' m_c disc) := by
    apply ιF.injective
    obtain ⟨_, hres_alg⟩ := M'.polyResultant_spec ιF hm_v hdisc_v.1
    rw [hres_alg]
    have hmap_det : ιF detR.1 = ((mulModMat' mR q m.natDegree).map (ιF.comp R'.subtype)).det := by
      change (ιF.comp R'.subtype) (mulModMat' mR q m.natDegree).det = _
      exact RingHom.map_det (ιF.comp R'.subtype) (mulModMat' mR q m.natDegree)
    rw [hmap_det, mulModMat'_map (ιF.comp R'.subtype) hmR_mon m.natDegree]
    have hm_map : mR.map (ιF.comp R'.subtype) = m.map ιF := by
      rw [← Polynomial.map_map, polyLiftSubring_map_subtype]
    have hq_map : q.map (ιF.comp R'.subtype) = (q.map R'.subtype).map ιF := by
      rw [Polynomial.map_map]
    have hd_map : (m.map ιF).natDegree = m.natDegree :=
      Polynomial.natDegree_map_eq_of_injective ιF.injective m
    rw [hm_map, hq_map, ← hd_map, mulModMat'_det_eq_prod_roots _ _ (hm_mon.map ιF)]
    have hroot_eq : ∀ β ∈ (m.map ιF).roots,
        ((q.map R'.subtype).map ιF).eval β = ((M'.polyToF disc).map ιF).eval β := by
      intro β hβ
      have hβ0 : (m.map ιF).eval β = 0 := (Polynomial.mem_roots (hm_mon.map ιF).ne_zero).mp hβ
      obtain ⟨u, hu⟩ := hdvd
      have hu' := congrArg (fun p => (p.map ιF).eval β) hu
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
        Polynomial.eval_mul, hβ0, zero_mul] at hu'
      exact (sub_eq_zero.mp hu').symm
    have hprod_eq : ((m.map ιF).roots.map fun β => ((q.map R'.subtype).map ιF).eval β).prod =
        ((m.map ιF).roots.map fun β => ((M'.polyToF disc).map ιF).eval β).prod := by
      congr 1; exact Multiset.map_congr rfl hroot_eq
    rw [hprod_eq]
    unfold CompFieldModel.algResultant
    by_cases hd0 : M'.polyToF disc = 0
    · rw [if_pos (Or.inr hd0), hd0, Polynomial.map_zero]
      have hpos : 0 < (m.map ιF).degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hd_map]; exact hm_irred.natDegree_pos)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ (ne_of_gt hpos)
      have hr_mem : r ∈ (m.map ιF).roots := (Polynomial.mem_roots (hm_mon.map ιF).ne_zero).mpr hr
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr_mem, Polynomial.eval_zero⟩)
    · rw [if_neg (not_or.mpr ⟨hm_mon.ne_zero, hd0⟩), hm_mon.leadingCoeff, map_one, one_pow, one_mul]
  have hnorm_R : M'.toF (polyResultant K' m_c disc) ∈ R' := hdet_eq ▸ detR.2
  have hdet_ne : iK (φ' detR) ≠ 0 := by
    have hsub : detR = ⟨M'.toF (polyResultant K' m_c disc), hnorm_R⟩ := Subtype.ext hdet_eq
    rw [hsub]
    exact mt (fun h => iK.injective (h.trans (map_zero _).symm)) (hnorm_ne hnorm_R)
  have hφ_det : iK (φ' detR) =
      ((polyMapSubring (iK.comp φ') m hm_R').roots.map fun β =>
        (q.map (iK.comp φ')).eval β).prod := by
    have h1 : iK (φ' detR) = ((mulModMat' mR q m.natDegree).map (iK.comp φ')).det := by
      change (iK.comp φ') (mulModMat' mR q m.natDegree).det = _
      exact RingHom.map_det (iK.comp φ') (mulModMat' mR q m.natDegree)
    rw [h1, mulModMat'_map (iK.comp φ') hmR_mon m.natDegree]
    have hmK : mR.map (iK.comp φ') = polyMapSubring (iK.comp φ') m hm_R' := rfl
    have hmK_mon : (polyMapSubring (iK.comp φ') m hm_R').Monic :=
      (polyMapSubring_monic (iK.comp φ') hm_R' hm_mon).1
    have hdK : (polyMapSubring (iK.comp φ') m hm_R').natDegree = m.natDegree :=
      (polyMapSubring_monic (iK.comp φ') hm_R' hm_mon).2
    rw [hmK, ← hdK, mulModMat'_det_eq_prod_roots _ _ hmK_mon]
  have hα_mem : α₀_K ∈ (polyMapSubring (iK.comp φ') m hm_R').roots :=
    (Polynomial.mem_roots (polyMapSubring_monic (iK.comp φ') hm_R' hm_mon).1.ne_zero).mpr hα₀
  have hq_ne : (q.map (iK.comp φ')).eval α₀_K ≠ 0 := by
    intro h0
    apply hdet_ne
    rw [hφ_det]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨α₀_K, hα_mem, h0⟩)
  have hraw_eq : rawHom ⟨ML0.toF disc, hdisc_raw⟩ = (q.map (iK.comp φ')).eval α₀_K := by
    have hsub : (⟨ML0.toF disc, hdisc_raw⟩ : rawR) = ⟨AdjoinRoot.mk m (q.map R'.subtype), ⟨q, rfl⟩⟩ :=
      Subtype.ext hq.symm
    rw [hsub, adjoinRootRawHom_mk, Polynomial.eval₂_eq_eval_map]
  rw [hraw_eq]
  exact hq_ne

/-! ## Section 2: Forward Direction (`elimExFree_nontriv_fwd`) -/

/-- Forward direction of nontrivial free-variable elimination:
if `stMain.Holds engM hK a` and `max chebBound hGS ≤ bound`, then there exists `x₀ : K`
such that `st.Holds engM hK (Fin.cons x₀ a)`. -/
theorem elimExFree_nontriv_fwd {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'}
    {nonzeros : List (RatFuncPoly (s'.Elem α₀))}
    {coverPoly : Poly (RatFuncPoly (s'.Elem α₀))}
    {galElems : List (Poly (RatFuncPoly (s'.Elem α₀)))}
    {con : List Bool}
    {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
    (hB' : TowerWF M₀ B' F' M')
    (hwf : TowerStratumWFAt M₀
      (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con)
      (RatFunc F') (ratFuncModel M'))
    (hcov : CoverDefinedOfNZ engM
      (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con))
    (hnontriv : ¬ galElems.length ≤ 1)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound)
    (a : Fin n → K) :
    let st : TowerStratum α₀ (n + 1) :=
      TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con
    let K' := B'.field eng.K₀
    let covTrim := polyTrim (ratFuncField K') coverPoly
    let gs := eng.geomSplit B' covTrim
    let L0 := extField K' gs.minpoly
    let df := polyDeg (ratFuncField K') covTrim
    let Fbiv := rfClearDenom K' covTrim
    let D := Fbiv.getLastD (polyOne K')
    let FmonK : Poly (Poly (s'.Elem α₀)) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K' else polyMul K' c (polyPow K' D (df - 1 - j))
    let dFmon := FmonK.foldl (fun acc c => max acc (polyDeg K' c)) 1
    let dG := max dFmon (gs.geomFactors.foldl
      (fun acc G => max acc (G.foldl (fun a2 c => max a2 (polyDeg L0 c)) 0)) 1)
    let cGal : Poly (s'.Elem α₀) :=
      galElems.foldl (fun acc γ =>
        γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) (polyPow K' D df)
    let maxGalNum := galElems.foldl (fun acc γ =>
      max acc (γ.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) 0)) 0
    let W_G := polyDeg K' cGal + maxGalNum + df * dG + 1
    let discCov := polyResultant (ratFuncField K') covTrim (polyDeriv (ratFuncField K') covTrim)
    let dBad := nonzeros.foldl (fun acc u => acc + polyDeg K' u.num + polyDeg K' u.den) 0 +
      polyDeg K' D + polyDeg K' discCov.num + polyDeg K' discCov.den + polyDeg K' cGal + 1
    let chebBound := towerChebotarevBound df dG W_G dBad
    let D_a0 := polyEval L0 (D.map (polyC K')) gs.basePt
    let con' : List Bool :=
      match gs.geomFactors.head? with
      | none => gs.galElems.map fun _ => false
      | some G1 =>
          let G1_a0 := rfEvalBase L0 G1 gs.basePt
          let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
          let D_a0_inv := L0.inv D_a0
          let activeGals := (galElems.zip con).filterMap fun (γ, b) =>
            if b then some γ else none
          let evalGalAtA0 (γ : Poly (RatFuncPoly (s'.Elem α₀))) : Poly (Poly (s'.Elem α₀)) :=
            γ.map fun rf =>
              let g := polyGcd K' rf.num rf.den
              let num' := if polyDeg K' g == 0 then rf.num else polyDiv K' rf.num g
              let den' := if polyDeg K' g == 0 then rf.den else polyDiv K' rf.den g
              let nv := polyEval L0 (num'.map (polyC K')) gs.basePt
              let dv := polyEval L0 (den'.map (polyC K')) gs.basePt
              L0.mul nv (L0.inv dv)
          gs.galElems.map fun τ =>
            match R1.head? with
            | none => false
            | some r1 =>
                activeGals.any fun γ =>
                  let γ_a0 := evalGalAtA0 γ
                  let z1 := L0.mul D_a0_inv r1
                  let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
                  let τG1 := bivGalApply K' gs.minpoly τ G1
                  let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
                  L0.isZero (polyEval L0 τG1_a0 γr1)
    let witNorms := gs.witnesses.map fun w => polyResultant K' gs.minpoly w
    let da0Norm := polyResultant K' gs.minpoly D_a0
    let FmonL := FmonK.map fun cX => cX.map (polyC K')
    let Fmon_a0 := rfEvalBase L0 FmonL gs.basePt
    let discFa0 := polyResultant L0 Fmon_a0 (polyDeriv L0 Fmon_a0)
    let discFa0Norm := polyResultant K' gs.minpoly discFa0
    let nzLCs := nonzeros.flatMap fun u => [polyLC K' u.num, polyLC K' u.den]
    let discGS := polyResultant K' gs.minpoly (polyDeriv K' gs.minpoly)
    let gsDens := polyDenoms eng.K₀ B' gs.minpoly ++
      gs.galElems.flatMap (polyDenoms eng.K₀ B') ++
      polyDenoms eng.K₀ B' gs.basePt ++
      gs.rootsW.flatMap (polyDenoms eng.K₀ B') ++
      gs.witnesses.flatMap (polyDenoms eng.K₀ B') ++
      gs.geomFactors.flatMap (fun G => G.flatMap (fun p => p.flatMap (polyDenoms eng.K₀ B'))) ++
      nonzeros.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
      coverPoly.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
      galElems.flatMap (fun γ => γ.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den)) ++
      polyDenoms eng.K₀ B' D ++
      polyDenoms eng.K₀ B' discCov.num ++ polyDenoms eng.K₀ B' discCov.den ++
      polyDenoms eng.K₀ B' cGal
    let badList := (discGS :: da0Norm :: discFa0Norm ::
      polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
      elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
      elemDenoms eng.K₀ B' discFa0Norm ++
      witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++ gsDens ++
      towerDenoms eng.K₀ B').filter
      fun c => !K'.isZero c
    let stMain : TowerStratum α₀ n := {
      shape := s', tower := B', nonzeros := badList,
      coverPoly := gs.minpoly, galElems := gs.galElems, con := con'
    }
    let hGS1 := max (max (towerStratumHeight eng.elemHeight st) (elemHeightTower eng.elemHeight discGS))
      (max (max (polyHeightTower eng.elemHeight gs.basePt) (polyListHeightTower eng.elemHeight gs.rootsW))
           (max (polyListHeightTower eng.elemHeight gs.witnesses) (listHeightTower eng.elemHeight witNorms)))
    let hGS2 := max (max (max (elemHeightTower eng.elemHeight da0Norm) (elemHeightTower eng.elemHeight discFa0Norm))
                         (max (polyHeightTower eng.elemHeight cGal) (polyHeightTower eng.elemHeight D)))
      (max (max (polyHeightTower eng.elemHeight discCov.num) (polyHeightTower eng.elemHeight discCov.den))
           (max (polyHeightTower eng.elemHeight gs.minpoly) (polyListHeightTower eng.elemHeight gs.galElems)))
    let hGF := gs.geomFactors.foldl
      (fun acc G => max acc (G.foldl (fun a2 p => max a2 (polyListHeightTower eng.elemHeight p)) 1)) 1
    let hGS := max (max hGS1 hGS2) hGF
    max chebBound hGS ≤ bound →
    stMain.Holds engM hK a →
    ∃ x₀ : K, st.Holds engM hK (Fin.cons x₀ a) := by
  classical
  intro st K' covTrim gs L0 df Fbiv D FmonK dFmon dG cGal maxGalNum W_G discCov dBad chebBound
    D_a0 con' witNorms da0Norm FmonL Fmon_a0 discFa0 discFa0Norm nzLCs discGS gsDens badList
    stMain hGS1 hGS2 hGF hGS hbound_le hholdsMain
  have hcheb_le : chebBound ≤ bound := le_trans (le_max_left _ _) hbound_le
  have hhGS_le : hGS ≤ bound := le_trans (le_max_right _ _) hbound_le
  have hst_h : towerStratumHeight eng.elemHeight st ≤ bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) hhGS_le)))
  -- 1. Unpack `hholdsMain` and align with `(F', M', hB')` BEFORE unpacking `elimExFree_nontriv_con_and_wf`:
  obtain ⟨F1, instF1, M1, hB1, R', φ', hsp', hnzMain, hm_def, hgal_def, hm_R', hm_sep,
    α₀_K, idx, hidx_R', hα₀_ev, hidx_frob, hcon'_idx⟩ := hholdsMain
  obtain ⟨rfl, hinst1, hM1⟩ := TowerWF.det hB' hB1
  cases hinst1; cases hM1
  -- 2. Unpack `elimExFree_nontriv_con_and_wf`:
  obtain ⟨hm_v, hm_irred, G1, e_G, e_L, actG, H, hH_norm, hG1_head, hG1_mem, heG_root, heL_root,
    hact_one, hact_mul, hact_mem, hact_trans, hact_comm, hH_mem, hH_card, hact_root, hcon'_iff,
    hstMain_wf, hcov_def_nz, htd_mem, hbad_wf⟩ :=
    elimExFree_nontriv_con_and_wf engM hB' hwf hnontriv
  haveI : Fact (Irreducible (M'.polyToF gs.minpoly)) := ⟨hm_irred⟩
  haveI : Fact (Irreducible ((ratFuncModel M').polyToF coverPoly)) := ⟨hwf.cover_irred⟩
  let ML0 := M'.extFieldModel gs.minpoly hm_v
  let m := M'.polyToF gs.minpoly
  let f := (ratFuncModel M').polyToF coverPoly
  let G_grp := AdjoinRoot f ≃ₐ[RatFunc F'] AdjoinRoot f
  haveI : Fintype G_grp := Fintype.ofEquiv (Fin galElems.length) e_G
  haveI : Fintype H := Fintype.ofFinite H
  -- 3. Obtain `τ₀ ∈ G_grp` with `con.getD (e_G.symm τ₀) = true` and `(e_L idx)(G1) = act τ₀ G1`!
  obtain ⟨τ₀, hcon_τ₀, hτ₀_act⟩ := (hcon'_iff idx).mp hcon'_idx
  -- 4. Build `R_L` and `ψ`:
  let Ω := AlgebraicClosure K
  let iK := algebraMap K Ω
  have hm_mon : m.Monic := hstMain_wf.cover_monic
  have hα₀_comp : (polyMapSubring (iK.comp φ') m hm_R').eval α₀_K = 0 := by
    rw [polyMapSubring_comp_left]; exact hα₀_ev
  let R_L := adjoinRootLocSubring (iK.comp φ') hm_mon hm_R' hα₀_comp
  let ψ := adjoinRootLocHom (iK.comp φ') hm_mon hm_R' hα₀_comp
  have hψ_frob := adjoinRootLocHom_gal_eq_frob φ' hm_mon hm_R' hidx_R'
    hα₀_comp (e_L idx) (heL_root idx) hidx_frob
  -- 5. Unpack `fmonK_scale_and_degD` and `geomSplit_spec`:
  have hcov_deg2 : 2 ≤ f.natDegree := by
    have hlen : galElems.length = f.natDegree := hwf.gal_length
    omega
  obtain ⟨hdf_eq, hFbiv_v, hD_v, hD_ne, hFmonK_v, hFmonK_mon, hFmonK_deg, hFmonK_scale, hD_deg, _⟩ :=
    fmonK_scale_and_degD M' hwf.cover_valid hwf.cover_monic hwf.cover_irred hcov_deg2
  have hgs_spec := engM.geomSplit_spec hB' covTrim ((ratFuncModel M').polyValid_trim hwf.cover_valid)
    (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_monic)
    (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_irred)
    (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hwf.cover_sep)
    (((ratFuncModel M').polyToF_trim hwf.cover_valid).symm ▸ hcov_deg2)
  obtain ⟨hm_v', hm_irred', hm_mon', _, _, _, _, _, ha0_v', hroots_v', hroots_nd', hroots_len',
    hDa0_ne', hFmonL_a0', hgf_eq', hwit_eq'⟩ := hgs_spec
  obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M' hm_v hstMain_wf.cover_monic FmonK hFmonK_v
  have hFmonL_mon : (ML0.bivToF FmonL).Monic := by rw [hFmonL_eq]; exact hFmonK_mon.map _
  have hFmonL_deg : (ML0.bivToF FmonL).natDegree = df := by
    rw [hFmonL_eq, hFmonK_mon.natDegree_map, hFmonK_deg]
  -- Helper: `foldl max` monotonicity:
  have hfold_mono : ∀ {β : Type} (g : β → ℕ) (l : List β) {a₁ a₂ : ℕ}, a₁ ≤ a₂ →
      l.foldl (fun acc x => max acc (g x)) a₁ ≤ l.foldl (fun acc x => max acc (g x)) a₂ := by
    intro β g l; induction l with
    | nil => intro _ _ h; exact h
    | cons x tl ih => intro a₁ a₂ h; exact ih (max_le_max_right _ h)
  have hfold_max : ∀ {β : Type} (g : β → ℕ) (l : List β) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc (g x)) init ∧
      ∀ x ∈ l, g x ≤ l.foldl (fun acc x => max acc (g x)) init := by
    intro β g l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => nomatch h⟩
    | cons x tl ih =>
        intro init
        have h1 := ih (max init (g x))
        refine ⟨le_trans (le_max_left _ _) h1.1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_trans (le_max_right _ _) h1.1
        · exact h1.2 y hy'
  -- Helper: every element of `badList` is nonzero under `φ'`:
  have hbad_nz : ∀ c, c ∈ (discGS :: da0Norm :: discFa0Norm ::
      polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
      elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
      elemDenoms eng.K₀ B' discFa0Norm ++
      witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++ gsDens ++
      towerDenoms eng.K₀ B') → M'.valid c → M'.toF c ≠ 0 →
      ∃ hc_R : M'.toF c ∈ R', φ' ⟨M'.toF c, hc_R⟩ ≠ 0 := by
    intro c hc hc_v hc_ne
    have hc_in : c ∈ badList := List.mem_filter.mpr ⟨hc, by
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun h => hc_ne ((M'.isZero_iff hc_v).mp h)⟩
    obtain ⟨_, hc_R, hc_φ⟩ := hnzMain c hc_in
    exact ⟨hc_R, hc_φ⟩
  -- Helper: any valid polynomial whose `polyDenoms` lie in `gsDens` and height ≤ `bound` has coeffs in `R'`:
  have hdef_of_gsDens : ∀ (p : Poly (s'.Elem α₀)), M'.PolyValid p →
      polyHeightTower eng.elemHeight p ≤ bound →
      (∀ d ∈ polyDenoms eng.K₀ B' p, d ∈ gsDens) →
      ∀ k, (M'.polyToF p).coeff k ∈ R' := by
    intro p hp_v hp_h hp_d
    refine poly_mem_subring_of_defined hsp' fun c hc => ?_
    have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
      le_trans ((hfold_max (elemHeightTower eng.elemHeight) p 1).2 c hc) hp_h
    refine elemDefinedAt_of_elemDenoms hsp' c (hp_v c hc) hc_h fun d hd => ?_
    have hdv := elemDenoms_valid hB' c (hp_v c hc) d hd
    have hd_in_p : d ∈ polyDenoms eng.K₀ B' p := List.mem_flatMap.mpr ⟨c, hc, hd⟩
    have hdbad : d ∈ badList := List.mem_filter.mpr ⟨by
      exact List.mem_append_left _ (List.mem_append_right _ (hp_d d hd_in_p)), by
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun h => hdv.2 ((M'.isZero_iff hdv.1).mp h)⟩
    exact (hnzMain d hdbad).2
  -- 6. Show `D`, `cGal`, `discCov.num`, `discCov.den`, `nonzeros`, `coverPoly`, `galElems`,
  --    `gs.basePt`, `gs.rootsW`, `gs.witnesses`, `gs.geomFactors` all lie in `R'` / `R_L`!
  have hD_R' : ∀ k, (M'.polyToF D).coeff k ∈ R' :=
    hdef_of_gsDens D hD_v
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hhGS_le)))))
      (fun d hd => by simp only [gsDens, List.mem_append]; left; left; left; right; exact hd)
  have hcGal_spec := cGal_divisibility M' D df hD_v hD_ne galElems (fun γ hγ => (hwf.gal_valid γ hγ).1)
  have hcGal_v : M'.PolyValid cGal := hcGal_spec.1
  have hcGal_ne : M'.polyToF cGal ≠ 0 := hcGal_spec.2.1
  have hcGal_R' : ∀ k, (M'.polyToF cGal).coeff k ∈ R' :=
    hdef_of_gsDens cGal hcGal_v
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hhGS_le)))))
      (fun d hd => by simp only [gsDens, List.mem_append]; right; exact hd)
  have hdiscCov_v : (ratFuncModel M').valid discCov :=
    ((ratFuncModel M').polyResultant_spec (algebraMap (RatFunc F') (AlgebraicClosure (RatFunc F')))
      ((ratFuncModel M').polyValid_trim hwf.cover_valid)
      ((ratFuncModel M').polyValid_deriv ((ratFuncModel M').polyValid_trim hwf.cover_valid))).1
  have hdiscNum_R' : ∀ k, (M'.polyToF discCov.num).coeff k ∈ R' :=
    hdef_of_gsDens discCov.num hdiscCov_v.1
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hhGS_le)))))
      (fun d hd => by simp only [gsDens, List.mem_append]; left; left; right; exact hd)
  have hdiscDen_R' : ∀ k, (M'.polyToF discCov.den).coeff k ∈ R' :=
    hdef_of_gsDens discCov.den hdiscCov_v.2.1
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hhGS_le)))))
      (fun d hd => by simp only [gsDens, List.mem_append]; left; right; exact hd)
  have hnz_num_den_R' : ∀ u ∈ nonzeros,
      (∀ k, (M'.polyToF u.num).coeff k ∈ R') ∧ (∀ k, (M'.polyToF u.den).coeff k ∈ R') := by
    intro u hu
    have hu_v := hwf.nonzeros_valid u hu
    have hu_h : elemHeightTower (s := .free s') eng.elemHeight u ≤ bound := by
      have h1 : elemHeightTower (s := .free s') eng.elemHeight u ≤
          nonzeros.foldl (fun acc v => max acc (elemHeightTower (s := .free s') eng.elemHeight v)) (towerHeight eng.elemHeight st.tower) :=
        (hfold_max _ nonzeros _).2 u hu
      have h2 : nonzeros.foldl (fun acc v => max acc (elemHeightTower (s := .free s') eng.elemHeight v)) (towerHeight eng.elemHeight st.tower) ≤
          towerStratumHeight eng.elemHeight st :=
        le_trans (le_max_left _ _) (hfold_max _ galElems _).1
      exact le_trans h1 (le_trans h2 hst_h)
    have hnum_h : polyHeightTower eng.elemHeight u.num ≤ bound :=
      le_trans (hfold_max _ u.den _).1 hu_h
    have hden_h : polyHeightTower eng.elemHeight u.den ≤ bound :=
      le_trans (hfold_mono _ u.den (hfold_max _ u.num 1).1) hu_h
    refine ⟨hdef_of_gsDens u.num hu_v.1 hnum_h fun d hd => ?_,
            hdef_of_gsDens u.den hu_v.2.1 hden_h fun d hd => ?_⟩
    · simp only [gsDens, List.mem_append]; left; left; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hd⟩
    · simp only [gsDens, List.mem_append]; left; left; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hd⟩
  have hcov_num_den_R' : ∀ u ∈ coverPoly,
      (∀ k, (M'.polyToF u.num).coeff k ∈ R') ∧ (∀ k, (M'.polyToF u.den).coeff k ∈ R') := by
    intro u hu
    have hu_h : elemHeightTower (s := .free s') eng.elemHeight u ≤ bound := by
      have h1 : elemHeightTower (s := .free s') eng.elemHeight u ≤
          polyHeightTower (s := .free s') eng.elemHeight coverPoly :=
        (hfold_max _ coverPoly 1).2 u hu
      have h2 : polyHeightTower (s := .free s') eng.elemHeight coverPoly ≤
          towerStratumHeight eng.elemHeight st :=
        le_trans (le_max_right _ _) (hfold_max _ galElems _).1
      exact le_trans h1 (le_trans h2 hst_h)
    have hnum_h : polyHeightTower eng.elemHeight u.num ≤ bound :=
      le_trans (hfold_max _ u.den _).1 hu_h
    have hden_h : polyHeightTower eng.elemHeight u.den ≤ bound :=
      le_trans (hfold_mono _ u.den (hfold_max _ u.num 1).1) hu_h
    refine ⟨hdef_of_gsDens u.num (hwf.cover_valid u hu).1 hnum_h fun d hd => ?_,
            hdef_of_gsDens u.den (hwf.cover_valid u hu).2.1 hden_h fun d hd => ?_⟩
    · simp only [gsDens, List.mem_append]; left; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hd⟩
    · simp only [gsDens, List.mem_append]; left; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hd⟩
  have hgal_num_den_R' : ∀ γ ∈ galElems, ∀ u ∈ γ,
      (∀ k, (M'.polyToF u.num).coeff k ∈ R') ∧ (∀ k, (M'.polyToF u.den).coeff k ∈ R') := by
    intro γ hγ u hu
    have hu_h : elemHeightTower (s := .free s') eng.elemHeight u ≤ bound := by
      have h1 : elemHeightTower (s := .free s') eng.elemHeight u ≤
          polyHeightTower (s := .free s') eng.elemHeight γ :=
        (hfold_max _ γ 1).2 u hu
      have h2 : polyHeightTower (s := .free s') eng.elemHeight γ ≤
          towerStratumHeight eng.elemHeight st :=
        (hfold_max _ galElems _).2 γ hγ
      exact le_trans h1 (le_trans h2 hst_h)
    have hnum_h : polyHeightTower eng.elemHeight u.num ≤ bound :=
      le_trans (hfold_max _ u.den _).1 hu_h
    have hden_h : polyHeightTower eng.elemHeight u.den ≤ bound :=
      le_trans (hfold_mono _ u.den (hfold_max _ u.num 1).1) hu_h
    refine ⟨hdef_of_gsDens u.num ((hwf.gal_valid γ hγ).1 u hu).1 hnum_h fun d hd => ?_,
            hdef_of_gsDens u.den ((hwf.gal_valid γ hγ).1 u hu).2.1 hden_h fun d hd => ?_⟩
    · simp only [gsDens, List.mem_append]; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨γ, hγ, List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hd⟩⟩
    · simp only [gsDens, List.mem_append]; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨γ, hγ, List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hd⟩⟩
  -- Nonvanishing of `D_K`, `cGal_K`, `discNum_K`, `discDen_K`, and `nz_num_K`/`nz_den_K`:
  let D_K : Polynomial K := polyMapSubring φ' (M'.polyToF D) hD_R'
  let cGal_K : Polynomial K := polyMapSubring φ' (M'.polyToF cGal) hcGal_R'
  let discNum_K : Polynomial K := polyMapSubring φ' (M'.polyToF discCov.num) hdiscNum_R'
  let discDen_K : Polynomial K := polyMapSubring φ' (M'.polyToF discCov.den) hdiscDen_R'
  have htrim_idem_K' : ∀ p : Poly (s'.Elem α₀), polyTrim K' (polyTrim K' p) = polyTrim K' p := by
    intro p; induction p with
    | nil => rfl
    | cons a tl ih =>
        have h1 : polyTrim K' (a :: tl) =
            if (polyTrim K' tl).isEmpty && K'.isZero a then [] else a :: polyTrim K' tl := rfl
        rw [h1]; split_ifs with hc
        · rfl
        · have h2 : polyTrim K' (a :: polyTrim K' tl) =
              if (polyTrim K' (polyTrim K' tl)).isEmpty && K'.isZero a then [] else a :: polyTrim K' (polyTrim K' tl) := rfl
          rw [h2, ih]
          simp [hc]
  have hlc_pair_K' : ∀ {p : Poly (s'.Elem α₀)}, M'.PolyValid p → M'.polyToF p ≠ 0 →
      M'.valid (polyLC K' p) ∧ M'.toF (polyLC K' p) = (M'.polyToF p).leadingCoeff := by
    intro p hp_v hp_ne
    have h1 := polyLC_toF M' hp_v hp_ne
    have h2 : polyLC K' (polyTrim K' p) = polyLC K' p := by dsimp only [polyLC]; rw [htrim_idem_K']
    rwa [h2] at h1
  have hD_K_ne : D_K ≠ 0 := polyMapSubring_ne_zero_of_lc φ' hD_v hD_ne hD_R' fun _ => by
    obtain ⟨hlc_v, hlc_eq⟩ := hlc_pair_K' hD_v hD_ne
    have hne : M'.toF (polyLC K' D) ≠ 0 := by rw [hlc_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    obtain ⟨_, hnz⟩ := hbad_nz (polyLC K' D) (by simp) hlc_v hne
    exact hnz
  have hcGal_K_ne : cGal_K ≠ 0 := polyMapSubring_ne_zero_of_lc φ' hcGal_v hcGal_ne hcGal_R' fun _ => by
    obtain ⟨hlc_v, hlc_eq⟩ := hlc_pair_K' hcGal_v hcGal_ne
    have hne : M'.toF (polyLC K' cGal) ≠ 0 := by rw [hlc_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hcGal_ne
    obtain ⟨_, hnz⟩ := hbad_nz (polyLC K' cGal) (by simp) hlc_v hne
    exact hnz
  have hdiscCov_ne : (ratFuncModel M').toF discCov ≠ 0 := by
    have hsep_rf : ((ratFuncModel M').polyToF covTrim).Separable := by
      rw [(ratFuncModel M').polyToF_trim hwf.cover_valid]; exact hwf.cover_sep
    have hmon_rf : ((ratFuncModel M').polyToF covTrim).Monic := by
      rw [(ratFuncModel M').polyToF_trim hwf.cover_valid]; exact hwf.cover_monic
    have hdeg_rf : 1 ≤ ((ratFuncModel M').polyToF covTrim).natDegree := by
      rw [(ratFuncModel M').polyToF_trim hwf.cover_valid]; change 1 ≤ f.natDegree; omega
    obtain ⟨_, hR_top, hiff⟩ := polyResultant_deriv_sep_iff (⊤ : Subring (RatFunc F')).subtype
      ((ratFuncModel M').polyValid_trim hwf.cover_valid) hmon_rf hdeg_rf (fun _ => Subring.mem_top _)
    have hmap_top : polyMapSubring (⊤ : Subring (RatFunc F')).subtype
        ((ratFuncModel M').polyToF covTrim) (fun _ => Subring.mem_top _) =
        (ratFuncModel M').polyToF covTrim := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rw [hmap_top] at hiff
    exact hiff.mpr hsep_rf
  have hdiscNum_ne : M'.polyToF discCov.num ≠ 0 := by
    intro h0; apply hdiscCov_ne
    change polyToRF F' (M'.polyToF discCov.num) / polyToRF F' (M'.polyToF discCov.den) = 0
    rw [h0, map_zero, zero_div]
  have hdiscNum_K_ne : discNum_K ≠ 0 := polyMapSubring_ne_zero_of_lc φ' hdiscCov_v.1 hdiscNum_ne hdiscNum_R' fun _ => by
    obtain ⟨hlc_v, hlc_eq⟩ := hlc_pair_K' hdiscCov_v.1 hdiscNum_ne
    have hne : M'.toF (polyLC K' discCov.num) ≠ 0 := by rw [hlc_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hdiscNum_ne
    obtain ⟨_, hnz⟩ := hbad_nz (polyLC K' discCov.num) (by simp) hlc_v hne
    exact hnz
  have hdiscDen_K_ne : discDen_K ≠ 0 := polyMapSubring_ne_zero_of_lc φ' hdiscCov_v.2.1 hdiscCov_v.2.2 hdiscDen_R' fun _ => by
    obtain ⟨hlc_v, hlc_eq⟩ := hlc_pair_K' hdiscCov_v.2.1 hdiscCov_v.2.2
    have hne : M'.toF (polyLC K' discCov.den) ≠ 0 := by rw [hlc_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hdiscCov_v.2.2
    obtain ⟨_, hnz⟩ := hbad_nz (polyLC K' discCov.den) (by simp) hlc_v hne
    exact hnz
  -- 7. Build `D_bad : Polynomial K`:
  let nzPolys_K : List (Polynomial K) := nonzeros.attach.flatMap fun ⟨u, hu⟩ =>
    [polyMapSubring φ' (M'.polyToF u.num) (hnz_num_den_R' u hu).1,
     polyMapSubring φ' (M'.polyToF u.den) (hnz_num_den_R' u hu).2]
  have hnzPolys_K_ne : ∀ p ∈ nzPolys_K, p ≠ 0 := by
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨⟨u, hu⟩, _, hp_mem⟩ := hp
    have hu_v := hwf.nonzeros_valid u hu
    have hu_nz := hwf.nonzeros_ne_zero u hu
    have hu_num_ne : M'.polyToF u.num ≠ 0 := by
      intro h0; apply hu_nz
      change polyToRF F' (M'.polyToF u.num) / polyToRF F' (M'.polyToF u.den) = 0
      rw [h0, map_zero, zero_div]
    rcases List.mem_cons.mp hp_mem with rfl | hp2
    · exact polyMapSubring_ne_zero_of_lc φ' hu_v.1 hu_num_ne (hnz_num_den_R' u hu).1 fun _ => by
        obtain ⟨hlc_v, hlc_eq⟩ := hlc_pair_K' hu_v.1 hu_num_ne
        have hne : M'.toF (polyLC K' u.num) ≠ 0 := by rw [hlc_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hu_num_ne
        obtain ⟨_, hnz⟩ := hbad_nz (polyLC K' u.num)
          (by exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_self ..⟩))))
          hlc_v hne
        exact hnz
    · rcases List.mem_cons.mp hp2 with rfl | hp3
      · exact polyMapSubring_ne_zero_of_lc φ' hu_v.2.1 hu_v.2.2 (hnz_num_den_R' u hu).2 fun _ => by
          obtain ⟨hlc_v, hlc_eq⟩ := hlc_pair_K' hu_v.2.1 hu_v.2.2
          have hne : M'.toF (polyLC K' u.den) ≠ 0 := by rw [hlc_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hu_v.2.2
          obtain ⟨_, hnz⟩ := hbad_nz (polyLC K' u.den)
            (by exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))))
            hlc_v hne
          exact hnz
      · cases hp3
  let D_bad : Polynomial K := D_K * discNum_K * discDen_K * nzPolys_K.prod
  have hD_bad_ne : D_bad ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hD_K_ne hdiscNum_K_ne) hdiscDen_K_ne) ?_
    exact List.prod_ne_zero (fun h0 => hnzPolys_K_ne 0 h0 rfl)
  -- Bound `D_bad.natDegree + cGal_K.natDegree ≤ dBad`:
  have hD_bad_deg : D_bad.natDegree + cGal_K.natDegree ≤ dBad := by
    have hnz_deg : nzPolys_K.prod.natDegree ≤
        nonzeros.foldl (fun acc u => acc + polyDeg K' u.num + polyDeg K' u.den) 0 := by
      have hsum : ∀ (l : List (RatFuncPoly (s'.Elem α₀))) (hl : ∀ u ∈ l, u ∈ nonzeros) (init : ℕ),
          (l.attach.flatMap fun (x : {u // u ∈ l}) =>
            [polyMapSubring φ' (M'.polyToF x.1.num) (hnz_num_den_R' x.1 (hl x.1 x.2)).1,
             polyMapSubring φ' (M'.polyToF x.1.den) (hnz_num_den_R' x.1 (hl x.1 x.2)).2]).prod.natDegree + init ≤
          l.foldl (fun acc u => acc + polyDeg K' u.num + polyDeg K' u.den) init := by
        intro l; induction l with
        | nil => intro _ init; simp
        | cons u tl ih =>
            intro hl init
            have hu_v := hwf.nonzeros_valid u (hl u (List.mem_cons_self ..))
            have h1 : (polyMapSubring φ' (M'.polyToF u.num) (hnz_num_den_R' u (hl u (List.mem_cons_self ..))).1).natDegree ≤
                polyDeg K' u.num :=
              le_trans (polyMapSubring_natDegree_le φ' _ _) (natDegree_le_polyDeg M' hu_v.1)
            have h2 : (polyMapSubring φ' (M'.polyToF u.den) (hnz_num_den_R' u (hl u (List.mem_cons_self ..))).2).natDegree ≤
                polyDeg K' u.den :=
              le_trans (polyMapSubring_natDegree_le φ' _ _) (natDegree_le_polyDeg M' hu_v.2.1)
            have hcons : ((u :: tl).attach.flatMap fun (x : {v // v ∈ u :: tl}) =>
                [polyMapSubring φ' (M'.polyToF x.1.num) (hnz_num_den_R' x.1 (hl x.1 x.2)).1,
                 polyMapSubring φ' (M'.polyToF x.1.den) (hnz_num_den_R' x.1 (hl x.1 x.2)).2]) =
              polyMapSubring φ' (M'.polyToF u.num) (hnz_num_den_R' u (hl u (List.mem_cons_self ..))).1 ::
              polyMapSubring φ' (M'.polyToF u.den) (hnz_num_den_R' u (hl u (List.mem_cons_self ..))).2 ::
              (tl.attach.flatMap fun (x : {v // v ∈ tl}) =>
                [polyMapSubring φ' (M'.polyToF x.1.num) (hnz_num_den_R' x.1 (hl x.1 (List.mem_cons_of_mem _ x.2))).1,
                 polyMapSubring φ' (M'.polyToF x.1.den) (hnz_num_den_R' x.1 (hl x.1 (List.mem_cons_of_mem _ x.2))).2]) := by
              simp [List.attach_cons, List.flatMap_map]
            rw [hcons, List.prod_cons, List.prod_cons, List.foldl_cons]
            have hih := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
              (init + polyDeg K' u.num + polyDeg K' u.den)
            have hmul1 : (polyMapSubring φ' (M'.polyToF u.num) (hnz_num_den_R' u (hl u (List.mem_cons_self ..))).1 *
                (polyMapSubring φ' (M'.polyToF u.den) (hnz_num_den_R' u (hl u (List.mem_cons_self ..))).2 *
                (tl.attach.flatMap fun (x : {v // v ∈ tl}) =>
                  [polyMapSubring φ' (M'.polyToF x.1.num) (hnz_num_den_R' x.1 (hl x.1 (List.mem_cons_of_mem _ x.2))).1,
                   polyMapSubring φ' (M'.polyToF x.1.den) (hnz_num_den_R' x.1 (hl x.1 (List.mem_cons_of_mem _ x.2))).2]).prod)).natDegree ≤
                (polyMapSubring φ' (M'.polyToF u.num) (hnz_num_den_R' u (hl u (List.mem_cons_self ..))).1).natDegree +
                ((polyMapSubring φ' (M'.polyToF u.den) (hnz_num_den_R' u (hl u (List.mem_cons_self ..))).2).natDegree +
                (tl.attach.flatMap fun (x : {v // v ∈ tl}) =>
                  [polyMapSubring φ' (M'.polyToF x.1.num) (hnz_num_den_R' x.1 (hl x.1 (List.mem_cons_of_mem _ x.2))).1,
                   polyMapSubring φ' (M'.polyToF x.1.den) (hnz_num_den_R' x.1 (hl x.1 (List.mem_cons_of_mem _ x.2))).2]).prod.natDegree) :=
              le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left Polynomial.natDegree_mul_le _)
            omega
      simpa using hsum nonzeros (fun _ h => h) 0
    have hD_le : D_K.natDegree ≤ polyDeg K' D :=
      le_trans (polyMapSubring_natDegree_le φ' _ _) (natDegree_le_polyDeg M' hD_v)
    have hdn_le : discNum_K.natDegree ≤ polyDeg K' discCov.num :=
      le_trans (polyMapSubring_natDegree_le φ' _ _) (natDegree_le_polyDeg M' hdiscCov_v.1)
    have hdd_le : discDen_K.natDegree ≤ polyDeg K' discCov.den :=
      le_trans (polyMapSubring_natDegree_le φ' _ _) (natDegree_le_polyDeg M' hdiscCov_v.2.1)
    have hc_le : cGal_K.natDegree ≤ polyDeg K' cGal :=
      le_trans (polyMapSubring_natDegree_le φ' _ _) (natDegree_le_polyDeg M' hcGal_v)
    have hmul : D_bad.natDegree ≤ D_K.natDegree + discNum_K.natDegree + discDen_K.natDegree + nzPolys_K.prod.natDegree := by
      dsimp only [D_bad]
      calc (D_K * discNum_K * discDen_K * nzPolys_K.prod).natDegree
          ≤ (D_K * discNum_K * discDen_K).natDegree + nzPolys_K.prod.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (D_K * discNum_K).natDegree + discDen_K.natDegree + nzPolys_K.prod.natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ D_K.natDegree + discNum_K.natDegree + discDen_K.natDegree + nzPolys_K.prod.natDegree :=
            Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
    dsimp only [dBad]; omega
  -- 8. Build `Fmon_K : Polynomial (Polynomial K)` and show `Fmon_K.Monic`, `natDegree = df`:
  have hFmonK_R' : ∀ j k, ((M'.bivToF FmonK).coeff j).coeff k ∈ R' := by
    have hpoly_mul_R' : ∀ (p q : Polynomial F'),
        (∀ k, p.coeff k ∈ R') → (∀ k, q.coeff k ∈ R') → ∀ k, (p * q).coeff k ∈ R' := by
      intro p q hp hq k; rw [Polynomial.coeff_mul]
      exact R'.sum_mem fun y _ => R'.mul_mem (hp y.1) (hq y.2)
    have hpoly_one_R' : ∀ k, (1 : Polynomial F').coeff k ∈ R' := fun k => by
      rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
    have hpoly_pow_R' : ∀ (p : Polynomial F') (e : ℕ),
        (∀ k, p.coeff k ∈ R') → ∀ k, (p ^ e).coeff k ∈ R' := by
      intro p e hp; induction e with
      | zero => rw [pow_zero]; exact hpoly_one_R'
      | succ e ih => rw [pow_succ]; exact hpoly_mul_R' _ _ ih hp
    have hFbiv_R' : ∀ c ∈ Fbiv, ∀ k, (M'.polyToF c).coeff k ∈ R' := by
      have hcov_trim_sub : ∀ u ∈ covTrim, u ∈ coverPoly := fun u hu => by
        dsimp only [covTrim] at hu
        have hsub : ∀ {β : Type} (Kc : CompField β) (l : List β) (x : β), x ∈ polyTrim Kc l → x ∈ l := by
          intro β Kc l; induction l with
          | nil => intro _ h; cases h
          | cons a tl ih =>
              intro x hx; simp only [polyTrim] at hx
              split_ifs at hx
              · cases hx
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (ih x hx')
        exact hsub _ coverPoly u hu
      have hsuff_R' : ∀ (l : List (RatFuncPoly (s'.Elem α₀))) (acc : Poly (s'.Elem α₀)),
          (ratFuncModel M').PolyValid l →
          (∀ u ∈ l, ∀ k, (M'.polyToF u.den).coeff k ∈ R') →
          M'.PolyValid acc → (∀ k, (M'.polyToF acc).coeff k ∈ R') →
          M'.PolyValid (l.foldl (fun a g => polyMul K' a g.den) acc) ∧
          ∀ k, (M'.polyToF (l.foldl (fun a g => polyMul K' a g.den) acc)).coeff k ∈ R' := by
        intro l; induction l with
        | nil => intro acc _ _ hv hR; exact ⟨hv, hR⟩
        | cons u tl ih =>
            intro acc hl_v hl_R hacc_v hacc_R
            have hu_v := hl_v u (List.mem_cons_self ..)
            have hu_R := hl_R u (List.mem_cons_self ..)
            have hm_v := M'.polyValid_mul hacc_v hu_v.2.1
            have hm_eq := M'.polyToF_mul hacc_v hu_v.2.1
            exact ih _ (fun x hx => hl_v x (List.mem_cons_of_mem _ hx))
              (fun x hx => hl_R x (List.mem_cons_of_mem _ hx)) hm_v (hm_eq ▸ hpoly_mul_R' _ _ hacc_R hu_R)
      have hgo_R' : ∀ (l : List (RatFuncPoly (s'.Elem α₀))) (pref : Poly (s'.Elem α₀)),
          (ratFuncModel M').PolyValid l →
          (∀ u ∈ l, (∀ k, (M'.polyToF u.num).coeff k ∈ R') ∧ (∀ k, (M'.polyToF u.den).coeff k ∈ R')) →
          M'.PolyValid pref → (∀ k, (M'.polyToF pref).coeff k ∈ R') →
          ∀ p ∈ rfClearDenom.go K' pref l, ∀ k, (M'.polyToF p).coeff k ∈ R' := by
        intro l; induction l with
        | nil => intro _ _ _ _ _ _ h; simp [rfClearDenom.go] at h
        | cons u tl ih =>
            intro pref hl_v hl_R hpref_v hpref_R p hp
            simp only [rfClearDenom.go, List.mem_cons] at hp
            have hu_v := hl_v u (List.mem_cons_self ..)
            have hu_R := hl_R u (List.mem_cons_self ..)
            rcases hp with rfl | hp'
            · obtain ⟨hs_v, hs_R⟩ := hsuff_R' tl (polyOne K')
                (fun x hx => hl_v x (List.mem_cons_of_mem _ hx))
                (fun x hx => (hl_R x (List.mem_cons_of_mem _ hx)).2)
                M'.polyValid_one (by rw [M'.polyToF_one]; exact hpoly_one_R')
              have h1_v := M'.polyValid_mul hpref_v hs_v
              have h1_eq := M'.polyToF_mul hpref_v hs_v
              have h2_eq := M'.polyToF_mul hu_v.1 h1_v
              rw [h2_eq, h1_eq]
              exact hpoly_mul_R' _ _ hu_R.1 (hpoly_mul_R' _ _ hpref_R hs_R)
            · have hp2_v := M'.polyValid_mul hpref_v hu_v.2.1
              have hp2_eq := M'.polyToF_mul hpref_v hu_v.2.1
              exact ih _ (fun x hx => hl_v x (List.mem_cons_of_mem _ hx))
                (fun x hx => hl_R x (List.mem_cons_of_mem _ hx))
                hp2_v (hp2_eq ▸ hpoly_mul_R' _ _ hpref_R hu_R.2) p hp'
      exact hgo_R' covTrim (polyOne K') ((ratFuncModel M').polyValid_trim hwf.cover_valid)
        (fun u hu => hcov_num_den_R' u (hcov_trim_sub u hu)) M'.polyValid_one
        (by rw [M'.polyToF_one]; exact hpoly_one_R')
    intro j k
    rw [M'.bivToF_coeff]
    by_cases hj : j < FmonK.length
    · rw [List.getElem?_eq_getElem hj]; dsimp only [Option.getD]
      have hj_fb : j < Fbiv.length := by simpa [FmonK] using hj
      have hcj : FmonK[j] = if j == df then polyOne K' else polyMul K' Fbiv[j] (polyPow K' D (df - 1 - j)) := by
        dsimp only [FmonK]; simp
      rw [hcj]
      have hc_mem : Fbiv[j] ∈ Fbiv := List.getElem_mem hj_fb
      split_ifs
      · rw [M'.polyToF_one]; exact hpoly_one_R' k
      · obtain ⟨hpow_v, hpow_eq⟩ := polyPow_spec M' hD_v (df - 1 - j)
        rw [M'.polyToF_mul (hFbiv_v _ hc_mem) hpow_v, hpow_eq]
        exact hpoly_mul_R' _ _ (hFbiv_R' _ hc_mem) (hpoly_pow_R' _ _ hD_R') k
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]; dsimp only [Option.getD]
      simp [CompFieldModel.polyToF, R'.zero_mem]
  let Fmon_K : Polynomial (Polynomial K) := bivMapSubring φ' (M'.bivToF FmonK) hFmonK_R'
  have hFmon_K_mon : Fmon_K.Monic := (bivMapSubring_monic φ' hFmonK_R' hFmonK_mon).1
  have hFmon_K_deg : Fmon_K.natDegree = df := by
    rw [(bivMapSubring_monic φ' hFmonK_R' hFmonK_mon).2, hFmonK_deg]
  -- 9. Show `G1`, `gs.basePt`, `gs.rootsW`, `gs.witnesses`, `Glist` all lie in `R_L`!
  have hgs_a0_R' : ∀ k, (M'.polyToF gs.basePt).coeff k ∈ R' :=
    hdef_of_gsDens gs.basePt ha0_v'.1
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hhGS_le)))))
      (fun d hd => by simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; left; left; left; right; exact hd)
  have hgs_roots_R' : ∀ r ∈ gs.rootsW, ∀ k, (M'.polyToF r).coeff k ∈ R' := fun r hr =>
    hdef_of_gsDens r (hroots_v' r hr).1
      (le_trans ((hfold_max (polyHeightTower eng.elemHeight) gs.rootsW 1).2 r hr)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hhGS_le))))))
      (fun d hd => by
        simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨r, hr, hd⟩)
  have hcovTrim_idem : polyTrim (ratFuncField K') covTrim = covTrim := by
    have hgen : ∀ l : Poly (RatFuncPoly (s'.Elem α₀)), polyTrim (ratFuncField K') (polyTrim (ratFuncField K') l) = polyTrim (ratFuncField K') l := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
          have h1 : polyTrim (ratFuncField K') (a :: tl) =
              if (polyTrim (ratFuncField K') tl).isEmpty && (ratFuncField K').isZero a then [] else a :: polyTrim (ratFuncField K') tl := rfl
          rw [h1]; split_ifs with hc
          · rfl
          · have h2 : polyTrim (ratFuncField K') (a :: polyTrim (ratFuncField K') tl) =
                if (polyTrim (ratFuncField K') (polyTrim (ratFuncField K') tl)).isEmpty && (ratFuncField K').isZero a then [] else a :: polyTrim (ratFuncField K') (polyTrim (ratFuncField K') tl) := rfl
            rw [h2, ih]; simp [hc]
    exact hgen coverPoly
  rw [hcovTrim_idem] at hFmonL_a0' hgf_eq'
  have hgf_spec := ML0.geomFactor_spec.{0, 0} hFmonL_v hFmonL_mon
    (by rw [hFmonL_deg]; have : df = f.natDegree := hdf_eq; omega)
    ha0_v' hroots_v' hroots_nd' hFmonL_a0'
  rw [← hgf_eq'] at hgf_spec
  have hgs_wit_R' : ∀ w ∈ gs.witnesses, ∀ k, (M'.polyToF w).coeff k ∈ R' := fun w hw => by
    have hw_v : M'.PolyValid w := by
      rw [hwit_eq', hG1_head] at hw
      exact (ostrowskiWitnesses_valid_nonzero ML0 (hgf_spec.1 G1 hG1_mem).1 ha0_v' hroots_v' w hw).1.1
    exact hdef_of_gsDens w hw_v
      (le_trans ((hfold_max (polyHeightTower eng.elemHeight) gs.witnesses 1).2 w hw)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hhGS_le))))))
      (fun d hd => by
        simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨w, hw, hd⟩)
  have hgf_RL : ∀ G ∈ gs.geomFactors, ∀ j k, ((ML0.bivToF G).coeff j).coeff k ∈ R_L := by
    intro G hG j k
    have hG_v := (hgf_spec.1 G hG).1
    have hG_h : G.foldl (fun a2 p => max a2 (polyListHeightTower eng.elemHeight p)) 1 ≤ bound :=
      le_trans ((hfold_max _ gs.geomFactors 1).2 G hG) (le_trans (le_max_right _ _) hhGS_le)
    rw [ML0.bivToF_coeff]
    by_cases hj : j < G.length
    · rw [List.getElem?_eq_getElem hj]; dsimp only [Option.getD]
      have hp_mem : G[j] ∈ G := List.getElem_mem hj
      have hp_v := hG_v G[j] hp_mem
      have hp_h : polyListHeightTower eng.elemHeight G[j] ≤ bound :=
        le_trans ((hfold_max _ G 1).2 G[j] hp_mem) hG_h
      rw [ML0.polyToF_coeff]
      by_cases hk : k < G[j].length
      · rw [List.getElem?_eq_getElem hk]; dsimp only [Option.getD]
        have hc_mem : G[j][k] ∈ G[j] := List.getElem_mem hk
        have hc_v := hp_v G[j][k] hc_mem
        have hc_h : polyHeightTower eng.elemHeight G[j][k] ≤ bound :=
          le_trans ((hfold_max _ G[j] 1).2 G[j][k] hc_mem) hp_h
        have hc_R' : ∀ l, (M'.polyToF G[j][k]).coeff l ∈ R' :=
          hdef_of_gsDens G[j][k] hc_v.1 hc_h fun d hd => by
            simp only [gsDens, List.mem_append]; left; left; left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨G, hG, List.mem_flatMap.mpr ⟨G[j], hp_mem,
              List.mem_flatMap.mpr ⟨G[j][k], hc_mem, hd⟩⟩⟩
        exact (adjoinRootLocHom_mk_poly (iK.comp φ') hm_mon hm_R' hα₀_comp (M'.polyToF G[j][k]) hc_R').1
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)]; dsimp only [Option.getD]
        change ML0.toF L0.zero ∈ R_L
        rw [ML0.toF_zero]; exact R_L.zero_mem
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]; dsimp only [Option.getD]
      simp [CompFieldModel.polyToF, R_L.zero_mem]
  have hG1_v : ML0.BivValid G1 := (hgf_spec.1 G1 hG1_mem).1
  have hG1_mon : (ML0.bivToF G1).Monic := (hgf_spec.1 G1 hG1_mem).2.1
  have hG1_irred : Irreducible (ML0.bivToF G1) := by
    have hi := (hgf_spec.1 G1 hG1_mem).2.2.2 (AdjoinRoot m) (RingHom.id _)
    simpa using hi
  have hG1_RL : ∀ j k, ((ML0.bivToF G1).coeff j).coeff k ∈ R_L := hgf_RL G1 hG1_mem
  have hFmonL_RL : ∀ j k, ((ML0.bivToF FmonL).coeff j).coeff k ∈ R_L := by
    intro j k
    rw [hFmonL_eq, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp
      (((M'.bivToF FmonK).coeff j).coeff k) (hFmonK_R' j k)).1
  let f₁ : Polynomial (Polynomial Ω) := bivMapSubring ψ (ML0.bivToF G1) hG1_RL
  have hf1_mon : f₁.Monic := (bivMapSubring_monic ψ hG1_RL hG1_mon).1
  have hf1_deg : f₁.natDegree = (ML0.bivToF G1).natDegree := (bivMapSubring_monic ψ hG1_RL hG1_mon).2
  -- Show `(ML0.bivToF G1).natDegree = Fintype.card H` and `1 ≤ Fintype.card H`:
  have hG1_deg_eq_H : (ML0.bivToF G1).natDegree = Fintype.card H := by
    obtain ⟨instH, h1⟩ := hH_card
    convert h1.symm
  have hmH_pos : 1 ≤ Fintype.card H := by
    have h1 := (hgf_spec.1 G1 hG1_mem).2.2.1
    omega
  -- 10. Prove `Irreducible f₁` using `ostrowskiWitnesses_spec` + `ostrowskiWitnesses_sublist_subset`!
  have hf1_irred : Irreducible f₁ := by
    -- Let `R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 (rfEvalBase L0 G1 gs.basePt) r)`:
    let G1_a0 := rfEvalBase L0 G1 gs.basePt
    let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
    have hR1_sub : R1.Sublist gs.rootsW := List.filter_sublist
    have hR1_v : ∀ r ∈ R1, ML0.valid r := fun r hr => hroots_v' r (hR1_sub.subset hr)
    have hR1_nd : (R1.map ML0.toF).Nodup := hroots_nd'.sublist (hR1_sub.map ML0.toF)
    have hG1_a0_v : ML0.PolyValid G1_a0 := (rfEvalBase_spec ML0 hG1_v ha0_v').1
    have hG1_a0_eq : ML0.polyToF G1_a0 = (ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt)) :=
      (rfEvalBase_spec ML0 hG1_v ha0_v').2
    -- `ML0.bivToF G1` at `gs.basePt` splits over `R1`:
    have hG1_a0_split : (ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt)) =
        (R1.map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod := by
      have hdvd : (ML0.bivToF G1) ∣ (ML0.bivToF FmonL) := by
        rw [← hgf_spec.2]
        exact List.dvd_prod (List.mem_map_of_mem hG1_mem)
      have hdvd_a0 : (ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt)) ∣
          (gs.rootsW.map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod := by
        rw [← hFmonL_a0']
        exact Polynomial.map_dvd (Polynomial.evalRingHom (ML0.toF gs.basePt)) hdvd
      have hG1_a0_mon : ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).Monic :=
        hG1_mon.map _
      have hprod_div : ∀ (rs : List (AdjoinRoot m)) (P : Polynomial (AdjoinRoot m)),
          rs.Nodup → P.Monic → P ∣ (rs.map fun r => Polynomial.X - Polynomial.C r).prod →
          P = ((rs.filter fun r => decide (P.eval r = 0)).map fun r => Polynomial.X - Polynomial.C r).prod := by
        intro rs; induction rs with
        | nil =>
            intro P _ hP_mon hd
            simp only [List.map_nil, List.prod_nil, List.filter_nil] at hd ⊢
            exact Polynomial.eq_one_of_monic_natDegree_zero hP_mon (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd))
        | cons r tl ih =>
            intro P hnd hP_mon hd
            obtain ⟨hr_not, htl_nd⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.prod_cons] at hd
            by_cases hr0 : P.eval r = 0
            · have hlin : Polynomial.X - Polynomial.C r ∣ P := Polynomial.dvd_iff_isRoot.mpr hr0
              obtain ⟨Q, hQ⟩ := hlin
              have hQ_mon : Q.Monic := by
                have h1 : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
                rw [hQ] at hP_mon
                exact Polynomial.Monic.of_mul_monic_left h1 hP_mon
              have hQ_dvd : Q ∣ (tl.map fun x => Polynomial.X - Polynomial.C x).prod := by
                rw [hQ] at hd
                exact (mul_dvd_mul_iff_left (Polynomial.monic_X_sub_C r).ne_zero).mp hd
              have hQ_eq := ih Q htl_nd hQ_mon hQ_dvd
              have hfilt : (r :: tl).filter (fun x => decide (P.eval x = 0)) =
                  r :: tl.filter (fun x => decide (Q.eval x = 0)) := by
                rw [List.filter_cons, if_pos (decide_eq_true hr0)]
                congr 1
                refine List.filter_congr fun x hx => ?_
                have hxr : x ≠ r := fun h => hr_not (h ▸ hx)
                rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                simp [sub_ne_zero.mpr hxr]
              rw [hfilt, List.map_cons, List.prod_cons, ← hQ_eq, hQ]
            · have hcop : IsCoprime (Polynomial.X - Polynomial.C r) P :=
                (Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr
                  (mt Polynomial.dvd_iff_isRoot.mp hr0)
              have hP_dvd : P ∣ (tl.map fun x => Polynomial.X - Polynomial.C x).prod :=
                hcop.symm.dvd_of_dvd_mul_left hd
              have hfilt : (r :: tl).filter (fun x => decide (P.eval x = 0)) =
                  tl.filter (fun x => decide (P.eval x = 0)) := by
                rw [List.filter_cons, if_neg (by simp [hr0])]
              rw [hfilt]
              exact ih P htl_nd hP_mon hP_dvd
      have hEq1 := hprod_div (gs.rootsW.map ML0.toF)
        ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt)))
        hroots_nd' hG1_a0_mon (by rw [List.map_map]; exact hdvd_a0)
      rw [hEq1]
      have hfilt_eq : (gs.rootsW.map ML0.toF).filter
          (fun r => decide (((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).eval r = 0)) =
          R1.map ML0.toF := by
        dsimp only [R1]
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun r hr => ?_
        have hrv := hroots_v' r hr
        have hev := ML0.polyToF_eval hG1_a0_v hrv
        simp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, ML0.isZero_iff hev.2, hev.1, hG1_a0_eq]
      rw [hfilt_eq, List.map_map]; rfl
    -- Show `a₀ ∈ R_L`, `roots ∈ R_L`, `G1 ∈ R_L`, and `roots` are distinct under `ψ` (from `discFa0Norm ∈ badList`)!
    have ha0_RL : ML0.toF gs.basePt ∈ R_L :=
      (adjoinRootLocHom_mk_poly (iK.comp φ') hm_mon hm_R' hα₀_comp (M'.polyToF gs.basePt) hgs_a0_R').1
    have hrootsW_RL : ∀ r ∈ gs.rootsW, ML0.toF r ∈ R_L := fun r hr =>
      (adjoinRootLocHom_mk_poly (iK.comp φ') hm_mon hm_R' hα₀_comp (M'.polyToF r) (hgs_roots_R' r hr)).1
    have hR1_RL : ∀ r ∈ R1, ML0.toF r ∈ R_L := fun r hr => hrootsW_RL r (hR1_sub.subset hr)
    -- Show `FmonL(a₀, ·)^ψ` is separable (using `discFa0Norm ∈ badList`), hence `rootsW` map to distinct elements in `Ω`!
    have hFmonL_raw : ∀ j k, ((ML0.bivToF FmonL).coeff j).coeff k ∈ adjoinRootRawSubring R' m := by
      intro j k
      rw [hFmonL_eq, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      exact ⟨Polynomial.C ⟨((M'.bivToF FmonK).coeff j).coeff k, hFmonK_R' j k⟩, by
        change AdjoinRoot.mk m (Polynomial.map R'.subtype (Polynomial.C _)) = _
        rw [Polynomial.map_C]; rfl⟩
    have hFmon_a0_v : ML0.PolyValid Fmon_a0 := (rfEvalBase_spec ML0 hFmonL_v ha0_v').1
    have hFmon_a0_eq : ML0.polyToF Fmon_a0 =
        (ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt)) :=
      (rfEvalBase_spec ML0 hFmonL_v ha0_v').2
    have hFmon_a0_raw : ∀ j, (ML0.polyToF Fmon_a0).coeff j ∈ adjoinRootRawSubring R' m := by
      intro j
      rw [hFmon_a0_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
      have ha0_raw : ML0.toF gs.basePt ∈ adjoinRootRawSubring R' m :=
        ⟨polyLiftSubring (M'.polyToF gs.basePt) hgs_a0_R', by
          change AdjoinRoot.mk m (Polynomial.map R'.subtype (polyLiftSubring (M'.polyToF gs.basePt) hgs_a0_R')) =
            AdjoinRoot.mk m (M'.polyToF gs.basePt)
          rw [polyLiftSubring_map_subtype]⟩
      exact (adjoinRootRawSubring R' m).sum_mem fun k _ =>
        (adjoinRootRawSubring R' m).mul_mem (hFmonL_raw j k)
          ((adjoinRootRawSubring R' m).pow_mem ha0_raw k)
    have hFmon_a0_RL : ∀ j, (ML0.polyToF Fmon_a0).coeff j ∈ R_L := by
      intro j
      rw [hFmon_a0_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      rw [Polynomial.eval_eq_sum_range]
      exact R_L.sum_mem fun k _ => R_L.mul_mem (hFmonL_RL j k) (R_L.pow_mem ha0_RL k)
    have hdiscFa0_v : ML0.valid discFa0 :=
      (ML0.polyResultant_spec (algebraMap (AdjoinRoot m) (AlgebraicClosure (AdjoinRoot m)))
        hFmon_a0_v (ML0.polyValid_deriv hFmon_a0_v)).1
    have hdiscFa0_ne_L0 : ML0.toF discFa0 ≠ 0 := by
      have hsep_F : (ML0.polyToF Fmon_a0).Separable := by
        rw [hFmon_a0_eq, hFmonL_a0']
        have h1 := (separable_list_prod_X_sub_C_iff (gs.rootsW.map ML0.toF)).mpr hroots_nd'
        rwa [List.map_map] at h1
      have hmon_F : (ML0.polyToF Fmon_a0).Monic := by rw [hFmon_a0_eq]; exact hFmonL_mon.map _
      have hdeg_F : 1 ≤ (ML0.polyToF Fmon_a0).natDegree := by
        rw [hFmon_a0_eq, hFmonL_mon.natDegree_map, hFmonL_deg]
        have hdf_f : df = f.natDegree := hdf_eq
        omega
      obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff (⊤ : Subring (AdjoinRoot m)).subtype
        hFmon_a0_v hmon_F hdeg_F (fun _ => Subring.mem_top _)
      have hmap_top : polyMapSubring (⊤ : Subring (AdjoinRoot m)).subtype (ML0.polyToF Fmon_a0)
          (fun _ => Subring.mem_top _) = ML0.polyToF Fmon_a0 := by
        ext j; rw [polyMapSubring_coeff]; rfl
      rw [hmap_top] at hiff; exact hiff.mpr hsep_F
    have hdiscFa0Norm_ne : M'.toF discFa0Norm ≠ 0 := by
      obtain ⟨_, _, hiff⟩ := polyResultant_spec_subring (⊤ : Subring F').subtype hm_v hdiscFa0_v.1
        hm_mon hm_irred.natDegree_pos (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
      refine hiff.mpr fun β hβ => ?_
      have hm_top : polyMapSubring (⊤ : Subring F').subtype m (fun _ => Subring.mem_top _) = m := by
        ext j; rw [polyMapSubring_coeff]; rfl
      have hd_top : polyMapSubring (⊤ : Subring F').subtype (M'.polyToF discFa0) (fun _ => Subring.mem_top _) =
          M'.polyToF discFa0 := by ext j; rw [polyMapSubring_coeff]; rfl
      rw [hm_top] at hβ; rw [hd_top]
      intro h0
      have hmin : minpoly F' β = m := by
        have h1 := minpoly.eq_of_irreducible_of_monic hm_irred
          (show Polynomial.aeval β m = 0 by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hβ) hm_mon
        exact h1.symm
      have hdvd : m ∣ M'.polyToF discFa0 := by
        rw [← hmin]; exact minpoly.dvd F' β (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact h0)
      exact hdiscFa0_ne_L0 (AdjoinRoot.mk_eq_zero.mpr hdvd)
    -- Hence `Fmon_a0^ψ` is separable, so `rootsW` map to distinct elements under `ψ`!
    have hFmon_a0_ψ_sep : (polyMapSubring ψ (ML0.polyToF Fmon_a0) hFmon_a0_RL).Separable := by
      have hmon_F : (ML0.polyToF Fmon_a0).Monic := by rw [hFmon_a0_eq]; exact hFmonL_mon.map _
      have hdeg_F : 1 ≤ (ML0.polyToF Fmon_a0).natDegree := by
        rw [hFmon_a0_eq, hFmonL_mon.natDegree_map, hFmonL_deg]
        have hdf_f : df = f.natDegree := hdf_eq
        omega
      exact separable_of_resultant_norm_ne φ' hm_v hm_mon hm_R' hα₀_comp
        hFmon_a0_v hmon_F hdeg_F hFmon_a0_raw hFmon_a0_RL fun hR => by
          obtain ⟨_, hnz⟩ := hbad_nz discFa0Norm (by simp)
            (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v hdiscFa0_v.1).1 hdiscFa0Norm_ne
          exact hnz
    have hFmon_a0_ψ_prod : polyMapSubring ψ (ML0.polyToF Fmon_a0) hFmon_a0_RL =
        (gs.rootsW.attach.map fun ⟨r, hr⟩ => Polynomial.X - Polynomial.C (ψ ⟨ML0.toF r, hrootsW_RL r hr⟩)).prod := by
      have h2 : ∀ (l : List (Poly (s'.Elem α₀))) (hl : ∀ r ∈ l, ML0.toF r ∈ R_L),
          ∃ hpR : ∀ k, ((l.map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod).coeff k ∈ R_L,
            polyMapSubring ψ ((l.map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod) hpR =
              (l.attach.map fun ⟨r, hr⟩ => Polynomial.X - Polynomial.C (ψ ⟨ML0.toF r, hl r hr⟩)).prod := by
        intro l; induction l with
        | nil =>
            intro _
            have h1_RL : ∀ k, ((([] : List (Poly (s'.Elem α₀))).map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod).coeff k ∈ R_L := fun k => by
              rw [List.map_nil, List.prod_nil, Polynomial.coeff_one]; split_ifs <;> simp [R_L.one_mem, R_L.zero_mem]
            refine ⟨h1_RL, ?_⟩
            ext k; rw [polyMapSubring_coeff]
            conv_rhs => rw [List.attach_nil, List.map_nil, List.prod_nil, Polynomial.coeff_one]
            split_ifs with hk
            · subst hk
              have hsub : (⟨((([] : List (Poly (s'.Elem α₀))).map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod).coeff 0, h1_RL 0⟩ : R_L) = 1 :=
                Subtype.ext (by simp)
              rw [hsub, map_one]
            · have hsub : (⟨((([] : List (Poly (s'.Elem α₀))).map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod).coeff k, h1_RL k⟩ : R_L) = 0 :=
                Subtype.ext (by simp [Polynomial.coeff_one, hk])
              rw [hsub, map_zero]
        | cons r tl ih =>
            intro hl
            obtain ⟨htlR, htlEq⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            have hlinR : ∀ k, (Polynomial.X - Polynomial.C (ML0.toF r)).coeff k ∈ R_L := fun k => by
              rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
              refine R_L.sub_mem ?_ ?_
              · split_ifs <;> simp [R_L.one_mem, R_L.zero_mem]
              · split_ifs; exact hl r (List.mem_cons_self ..); exact R_L.zero_mem
            have hmulR : ∀ k, ((Polynomial.X - Polynomial.C (ML0.toF r)) *
                (tl.map fun x => Polynomial.X - Polynomial.C (ML0.toF x)).prod).coeff k ∈ R_L := fun k => by
              rw [Polynomial.coeff_mul]; exact R_L.sum_mem fun p _ => R_L.mul_mem (hlinR p.1) (htlR p.2)
            refine ⟨by simpa only [List.map_cons, List.prod_cons] using hmulR, ?_⟩
            have hcons : ((r :: tl).attach.map fun ⟨x, hx⟩ => Polynomial.X - Polynomial.C (ψ ⟨ML0.toF x, hl x hx⟩)) =
                (Polynomial.X - Polynomial.C (ψ ⟨ML0.toF r, hl r (List.mem_cons_self ..)⟩)) ::
                (tl.attach.map fun ⟨x, hx⟩ => Polynomial.X - Polynomial.C (ψ ⟨ML0.toF x, hl x (List.mem_cons_of_mem _ hx)⟩)) := by
              simp [List.attach_cons]
            rw [hcons, List.prod_cons, ← htlEq]
            have hlin_eq : polyMapSubring ψ (Polynomial.X - Polynomial.C (ML0.toF r)) hlinR =
                Polynomial.X - Polynomial.C (ψ ⟨ML0.toF r, hl r (List.mem_cons_self ..)⟩) := by
              ext k; rw [polyMapSubring_coeff]
              have hsub : (⟨(Polynomial.X - Polynomial.C (ML0.toF r)).coeff k, hlinR k⟩ : R_L) =
                  (if k = 1 then 1 else 0) - (if k = 0 then ⟨ML0.toF r, hl r (List.mem_cons_self ..)⟩ else 0) := by
                apply Subtype.ext
                by_cases h1 : k = 1
                · subst h1; simp [Polynomial.coeff_X, Polynomial.coeff_C]
                · by_cases h0 : k = 0
                  · subst h0; simp [Polynomial.coeff_X, Polynomial.coeff_C]
                  · simp [Polynomial.coeff_X, Polynomial.coeff_C, h1, h0, Ne.symm h1, Ne.symm h0]
              rw [hsub, map_sub, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
              by_cases h1 : k = 1
              · subst h1; simp
              · by_cases h0 : k = 0
                · subst h0; simp
                · simp [h1, h0, Ne.symm h1, Ne.symm h0]
            rw [← hlin_eq, ← polyMapSubring_mul ψ hlinR htlR]
            congr 1
      obtain ⟨hpR, hpEq⟩ := h2 gs.rootsW hrootsW_RL
      have hEq2 : ML0.polyToF Fmon_a0 = (gs.rootsW.map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod := by
        rw [hFmon_a0_eq, hFmonL_a0']
      exact (by ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (congrArg (fun p => p.coeff k) hEq2) :
        polyMapSubring ψ (ML0.polyToF Fmon_a0) hFmon_a0_RL = polyMapSubring ψ _ hpR).trans hpEq
    have hrootsW_ψ_nd : (gs.rootsW.attach.map fun ⟨r, hr⟩ => ψ ⟨ML0.toF r, hrootsW_RL r hr⟩).Nodup := by
      rw [hFmon_a0_ψ_prod] at hFmon_a0_ψ_sep
      exact (separable_list_prod_X_sub_C_iff _).mp (by rwa [List.map_map])
    have hR1_ψ_nd : (R1.attach.map fun ⟨r, hr⟩ => ψ ⟨ML0.toF r, hR1_RL r hr⟩).Nodup := by
      have hsub_map : (R1.attach.map fun ⟨r, hr⟩ => ψ ⟨ML0.toF r, hR1_RL r hr⟩).Sublist
          (gs.rootsW.attach.map fun ⟨r, hr⟩ => ψ ⟨ML0.toF r, hrootsW_RL r hr⟩) := by
        have hgen : ∀ (l₁ l₂ : List (Poly (s'.Elem α₀))) (hl₁ : ∀ r ∈ l₁, ML0.toF r ∈ R_L)
            (hl₂ : ∀ r ∈ l₂, ML0.toF r ∈ R_L), l₁.Sublist l₂ →
            (l₁.attach.map fun ⟨r, hr⟩ => ψ ⟨ML0.toF r, hl₁ r hr⟩).Sublist
              (l₂.attach.map fun ⟨r, hr⟩ => ψ ⟨ML0.toF r, hl₂ r hr⟩) := by
          intro l₁ l₂ hl₁ hl₂ hsub
          induction hsub with
          | slnil => exact List.Sublist.slnil
          | cons a h ih =>
              simp only [List.attach_cons, List.map_cons, List.map_map]
              exact List.Sublist.cons _ (ih hl₁ (fun r hr => hl₂ r (List.mem_cons_of_mem _ hr)))
          | cons_cons a h ih =>
              simp only [List.attach_cons, List.map_cons, List.map_map]
              exact List.Sublist.cons_cons _ (ih (fun r hr => hl₁ r (List.mem_cons_of_mem _ hr))
                (fun r hr => hl₂ r (List.mem_cons_of_mem _ hr)))
        exact hgen R1 gs.rootsW hR1_RL hrootsW_RL hR1_sub
      exact hrootsW_ψ_nd.sublist hsub_map
    have hinv_RL : ∀ r ∈ R1, (((Polynomial.derivative (ML0.bivToF G1)).map
        (Polynomial.evalRingHom (ML0.toF gs.basePt))).eval (ML0.toF r))⁻¹ ∈ R_L := by
      intro r hr
      have hder_eq : (Polynomial.derivative (ML0.bivToF G1)).map (Polynomial.evalRingHom (ML0.toF gs.basePt)) =
          Polynomial.derivative ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))) :=
        (Polynomial.derivative_map _ _).symm
      rw [hder_eq]
      have hG1_a0_RL : ∀ k, ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).coeff k ∈ R_L := fun k => by
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
        exact R_L.sum_mem fun l _ => R_L.mul_mem (hG1_RL k l) (R_L.pow_mem ha0_RL l)
      have hval_RL : (Polynomial.derivative ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt)))).eval (ML0.toF r) ∈ R_L := by
        rw [Polynomial.eval_eq_sum_range]
        refine R_L.sum_mem fun k _ => R_L.mul_mem ?_ (R_L.pow_mem (hR1_RL r hr) k)
        rw [Polynomial.coeff_derivative]
        exact R_L.mul_mem (hG1_a0_RL (k + 1)) (R_L.add_mem (natCast_mem R_L k) R_L.one_mem)
      refine (adjoinRootLocHom_inv_mem (iK.comp φ') hm_mon hm_R' hα₀_comp hval_RL ?_).1
      have hG1_a0_ψ_prod : polyMapSubring ψ ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))) hG1_a0_RL =
          (R1.attach.map fun ⟨x, hx⟩ => Polynomial.X - Polynomial.C (ψ ⟨ML0.toF x, hR1_RL x hx⟩)).prod := by
        have h2 : ∀ (l : List (Poly (s'.Elem α₀))) (hl : ∀ x ∈ l, ML0.toF x ∈ R_L),
            ∃ hpR : ∀ k, ((l.map fun x => Polynomial.X - Polynomial.C (ML0.toF x)).prod).coeff k ∈ R_L,
              polyMapSubring ψ ((l.map fun x => Polynomial.X - Polynomial.C (ML0.toF x)).prod) hpR =
                (l.attach.map fun ⟨x, hx⟩ => Polynomial.X - Polynomial.C (ψ ⟨ML0.toF x, hl x hx⟩)).prod := by
          intro l; induction l with
          | nil =>
              intro _
              have h1_RL : ∀ k, ((([] : List (Poly (s'.Elem α₀))).map fun x => Polynomial.X - Polynomial.C (ML0.toF x)).prod).coeff k ∈ R_L := fun k => by
                rw [List.map_nil, List.prod_nil, Polynomial.coeff_one]; split_ifs <;> simp [R_L.one_mem, R_L.zero_mem]
              refine ⟨h1_RL, ?_⟩
              ext k; rw [polyMapSubring_coeff]
              conv_rhs => rw [List.attach_nil, List.map_nil, List.prod_nil, Polynomial.coeff_one]
              split_ifs with hk
              · subst hk
                have hsub : (⟨((([] : List (Poly (s'.Elem α₀))).map fun x => Polynomial.X - Polynomial.C (ML0.toF x)).prod).coeff 0, h1_RL 0⟩ : R_L) = 1 :=
                  Subtype.ext (by simp)
                rw [hsub, map_one]
              · have hsub : (⟨((([] : List (Poly (s'.Elem α₀))).map fun x => Polynomial.X - Polynomial.C (ML0.toF x)).prod).coeff k, h1_RL k⟩ : R_L) = 0 :=
                  Subtype.ext (by simp [Polynomial.coeff_one, hk])
                rw [hsub, map_zero]
          | cons x tl ih =>
              intro hl
              obtain ⟨htlR, htlEq⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
              have hlinR : ∀ k, (Polynomial.X - Polynomial.C (ML0.toF x)).coeff k ∈ R_L := fun k => by
                rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
                refine R_L.sub_mem (by split_ifs <;> simp [R_L.one_mem, R_L.zero_mem])
                  (by split_ifs; exact hl x (List.mem_cons_self ..); exact R_L.zero_mem)
              have hmulR : ∀ k, ((Polynomial.X - Polynomial.C (ML0.toF x)) *
                  (tl.map fun y => Polynomial.X - Polynomial.C (ML0.toF y)).prod).coeff k ∈ R_L := fun k => by
                rw [Polynomial.coeff_mul]; exact R_L.sum_mem fun p _ => R_L.mul_mem (hlinR p.1) (htlR p.2)
              refine ⟨by simpa only [List.map_cons, List.prod_cons] using hmulR, ?_⟩
              have hcons : ((x :: tl).attach.map fun ⟨y, hy⟩ => Polynomial.X - Polynomial.C (ψ ⟨ML0.toF y, hl y hy⟩)) =
                  (Polynomial.X - Polynomial.C (ψ ⟨ML0.toF x, hl x (List.mem_cons_self ..)⟩)) ::
                  (tl.attach.map fun ⟨y, hy⟩ => Polynomial.X - Polynomial.C (ψ ⟨ML0.toF y, hl y (List.mem_cons_of_mem _ hy)⟩)) := by
                simp [List.attach_cons]
              rw [hcons, List.prod_cons, ← htlEq]
              have hlin_eq : polyMapSubring ψ (Polynomial.X - Polynomial.C (ML0.toF x)) hlinR =
                  Polynomial.X - Polynomial.C (ψ ⟨ML0.toF x, hl x (List.mem_cons_self ..)⟩) := by
                ext k; rw [polyMapSubring_coeff]
                have hsub : (⟨(Polynomial.X - Polynomial.C (ML0.toF x)).coeff k, hlinR k⟩ : R_L) =
                    (if k = 1 then 1 else 0) - (if k = 0 then ⟨ML0.toF x, hl x (List.mem_cons_self ..)⟩ else 0) := by
                  apply Subtype.ext
                  by_cases h1 : k = 1
                  · subst h1; simp [Polynomial.coeff_X, Polynomial.coeff_C]
                  · by_cases h0 : k = 0
                    · subst h0; simp [Polynomial.coeff_X, Polynomial.coeff_C]
                    · simp [Polynomial.coeff_X, Polynomial.coeff_C, h1, h0, Ne.symm h1, Ne.symm h0]
                rw [hsub, map_sub, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
                by_cases h1 : k = 1
                · subst h1; simp
                · by_cases h0 : k = 0
                  · subst h0; simp
                  · simp [h1, h0, Ne.symm h1, Ne.symm h0]
              rw [← hlin_eq, ← polyMapSubring_mul ψ hlinR htlR]; congr 1
        obtain ⟨hpR, hpEq⟩ := h2 R1 hR1_RL
        exact (by ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (congrArg (fun p => p.coeff k) hG1_a0_split) :
          polyMapSubring ψ _ hG1_a0_RL = polyMapSubring ψ _ hpR).trans hpEq
      have hG1_a0_ψ_sep : (polyMapSubring ψ ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))) hG1_a0_RL).Separable := by
        rw [hG1_a0_ψ_prod]
        have h1 := (separable_list_prod_X_sub_C_iff _).mpr hR1_ψ_nd
        rwa [List.map_map] at h1
      have hψ_der : ψ ⟨_, hval_RL⟩ = (Polynomial.derivative (polyMapSubring ψ
          ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))) hG1_a0_RL)).eval
          (ψ ⟨ML0.toF r, hR1_RL r hr⟩) := by
        set Q := (ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))
        have h1 : (⟨(Polynomial.derivative Q).eval (ML0.toF r), hval_RL⟩ : R_L) =
            ∑ k ∈ Finset.range ((Polynomial.derivative Q).natDegree + 1),
              ⟨Q.coeff (k + 1), hG1_a0_RL (k + 1)⟩ * ((k + 1 : ℕ) : R_L) * ⟨ML0.toF r, hR1_RL r hr⟩ ^ k := by
          apply Subtype.ext; simp [Polynomial.eval_eq_sum_range, Polynomial.coeff_derivative]
        rw [h1, map_sum, Polynomial.eval_eq_sum_range]
        have hdeg_le : (Polynomial.derivative (polyMapSubring ψ Q hG1_a0_RL)).natDegree ≤
            (Polynomial.derivative Q).natDegree := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [Polynomial.coeff_derivative, polyMapSubring_coeff]
          have h0 : (Polynomial.derivative Q).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
          rw [Polynomial.coeff_derivative] at h0
          by_cases hc0 : Q.coeff (k + 1) = 0
          · have hsub : (⟨Q.coeff (k + 1), hG1_a0_RL (k + 1)⟩ : R_L) = 0 := Subtype.ext hc0
            rw [hsub, map_zero, zero_mul]
          · have hsub : (⟨Q.coeff (k + 1), hG1_a0_RL (k + 1)⟩ : R_L) * ((k + 1 : ℕ) : R_L) = 0 := by
              apply Subtype.ext; simpa using h0
            have hmap := congrArg ψ hsub
            rw [map_mul, map_natCast, map_zero] at hmap
            simpa only [Nat.cast_add, Nat.cast_one] using hmap
        rw [Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdeg_le 1))]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_mul, map_pow, map_natCast, Polynomial.coeff_derivative, polyMapSubring_coeff, Nat.cast_add, Nat.cast_one]
        · intro k _ hk_not
          have hk_gt : (Polynomial.derivative (polyMapSubring ψ Q hG1_a0_RL)).natDegree < k := by
            simp only [Finset.mem_range] at hk_not; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, zero_mul]
      rw [hψ_der]
      have hr_root : (polyMapSubring ψ ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))) hG1_a0_RL).eval
          (ψ ⟨ML0.toF r, hR1_RL r hr⟩) = 0 := by
        rw [hG1_a0_ψ_prod, Polynomial.eval_list_prod]
        exact List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩,
          by simp⟩)
      exact fun h0 => not_isRoot_deriv_of_sep hG1_a0_ψ_sep hr_root h0
    -- Apply `ostrowskiWitnesses_spec`!
    have hG1_bivInR : ML0.BivInSubring R_L G1 := by
      intro p hp c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have h1 := hG1_RL j k
      rw [ML0.bivToF_coeff, List.getElem?_eq_getElem hj] at h1
      dsimp only [Option.getD] at h1
      rw [ML0.polyToF_coeff, List.getElem?_eq_getElem hk] at h1
      exact h1
    have host := (ML0.ostrowskiWitnesses_spec hG1_v hG1_mon (by omega) ha0_v' hR1_v hR1_nd hG1_a0_split).2
      hG1_irred R_L hG1_bivInR ha0_RL hR1_RL hinv_RL Ω ψ hR1_ψ_nd fun w hw => by
        have hw_gs : w ∈ gs.witnesses := by
          rw [hwit_eq', hG1_head]
          exact ostrowskiWitnesses_sublist_subset L0 G1 gs.basePt hR1_sub w hw
        have hw_valid_nz := ostrowskiWitnesses_valid_nonzero ML0 hG1_v ha0_v' hroots_v' w (by rw [hwit_eq', hG1_head] at hw_gs; exact hw_gs)
        have hw_norm_ne : M'.toF (polyResultant K' gs.minpoly w) ≠ 0 := by
          obtain ⟨_, _, hiff⟩ := polyResultant_spec_subring (⊤ : Subring F').subtype hm_v hw_valid_nz.1.1
            hm_mon hm_irred.natDegree_pos (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
          refine hiff.mpr fun β hβ => ?_
          have hm_top : polyMapSubring (⊤ : Subring F').subtype m (fun _ => Subring.mem_top _) = m := by
            ext j; rw [polyMapSubring_coeff]; rfl
          have hw_top : polyMapSubring (⊤ : Subring F').subtype (M'.polyToF w) (fun _ => Subring.mem_top _) =
              M'.polyToF w := by ext j; rw [polyMapSubring_coeff]; rfl
          rw [hm_top] at hβ; rw [hw_top]
          intro h0
          have hmin : minpoly F' β = m :=
            (minpoly.eq_of_irreducible_of_monic hm_irred (by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]) hm_mon).symm
          exact hw_valid_nz.2 (AdjoinRoot.mk_eq_zero.mpr (by
            change m ∣ M'.polyToF w
            rw [← hmin]; exact minpoly.dvd F' β (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact h0)))
        exact adjoinRootLocHom_ne_zero_of_resultant φ' hm_v hw_valid_nz.1.1 hm_irred hm_mon hm_R'
          (hgs_wit_R' w hw_gs) hα₀_comp fun _ => by
            have hw_in : polyResultant K' gs.minpoly w ∈ witNorms := List.mem_map.mpr ⟨w, hw_gs, rfl⟩
            obtain ⟨_, hnz⟩ := hbad_nz (polyResultant K' gs.minpoly w) (by simp [hw_in])
              (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v hw_valid_nz.1.1).1 hw_norm_ne
            exact hnz
    change Irreducible (bivMapSubring ψ (ML0.bivToF G1) hG1_RL)
    rw [bivMapSubring_eq_bivToR ψ G1 hG1_bivInR hG1_RL]
    exact host
  -- 11. Build `P : G_grp → Polynomial (Polynomial K)` via `buildPgal_over_K` and verify all Chebotarev hypotheses!
  have hdG_ge1 : 1 ≤ dG := le_trans (hfold_max _ FmonK 1).1 (le_max_left _ _)
  have hD_K_deg_le_dG : D_K.natDegree ≤ dG :=
    le_trans (polyMapSubring_natDegree_le φ' _ _) (le_trans hD_deg (le_max_left _ _))
  -- Build `P_gal : G_grp → Polynomial (Polynomial K)` using `buildPgal_over_K`!
  have hmaxGalNum := maxGalNum_bound M' galElems (fun γ hγ => (hwf.gal_valid γ hγ).1)
  have hP_gal_ex : ∀ g : G_grp,
      let γ := galElems[(e_G.symm g).val]
      let γt := γ.take df
      let γ_K : List (Polynomial K × Polynomial K) := γt.attach.map fun ⟨rf, hrf⟩ =>
        (polyMapSubring φ' (M'.polyToF rf.num) (hgal_num_den_R' γ (List.getElem_mem _) rf (List.mem_of_mem_take hrf)).1,
         polyMapSubring φ' (M'.polyToF rf.den) (hgal_num_den_R' γ (List.getElem_mem _) rf (List.mem_of_mem_take hrf)).2)
      ∃ P : Polynomial (Polynomial K),
        hasWtLe dG P W_G ∧
        ∀ (x₀ : K) (w : Ω),
          cGal_K.eval x₀ ≠ 0 → D_K.eval x₀ ≠ 0 →
          evalXY P (iK x₀) w / iK (cGal_K.eval x₀) =
            iK (D_K.eval x₀) *
              ∑ j ∈ Finset.range γ_K.length,
                (iK ((γ_K.getD j (0, 1)).1.eval x₀) / iK ((γ_K.getD j (0, 1)).2.eval x₀)) *
                  (w / iK (D_K.eval x₀)) ^ j := by
    intro g
    set γ := galElems[(e_G.symm g).val]
    have hγ_mem : γ ∈ galElems := List.getElem_mem _
    set γt := γ.take df
    set γ_K : List (Polynomial K × Polynomial K) := γt.attach.map fun ⟨rf, hrf⟩ =>
      (polyMapSubring φ' (M'.polyToF rf.num) (hgal_num_den_R' γ hγ_mem rf (List.mem_of_mem_take hrf)).1,
       polyMapSubring φ' (M'.polyToF rf.den) (hgal_num_den_R' γ hγ_mem rf (List.mem_of_mem_take hrf)).2)
    have hγ_len : γ_K.length ≤ df := by
      simp only [γ_K, γt, List.length_map, List.length_attach]
      exact List.length_take_le df γ
    have hγ_dvd : ∀ p ∈ γ_K, D_K ^ df * p.2 ∣ cGal_K := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨⟨rf, hrf_t⟩, _, rfl⟩ := hp
      have hrf : rf ∈ γ := List.mem_of_mem_take hrf_t
      -- Use `buildPgal_subring`'s `R'`-divisibility: `cGal = D^df * rf.den * r` with `r ∈ R'[X]`!
      have hacc_dvd : ∀ (l : List (Poly (RatFuncPoly (s'.Elem α₀)))) (acc : Poly (s'.Elem α₀)),
          (∀ g' ∈ l, (ratFuncModel M').PolyValid g') →
          (∀ g' ∈ l, ∀ u ∈ g', ∀ k, (M'.polyToF u.den).coeff k ∈ R') →
          M'.PolyValid acc → (∀ k, (M'.polyToF acc).coeff k ∈ R') →
          ∀ g' ∈ l, ∀ u ∈ g',
            ∃ r : Polynomial F', (∀ k, r.coeff k ∈ R') ∧
              M'.polyToF (l.foldl (fun a g'' => g''.foldl (fun a2 rf' => polyMul K' a2 rf'.den) a) acc) =
                M'.polyToF acc * M'.polyToF u.den * r := by
        have hinner : ∀ (g' : Poly (RatFuncPoly (s'.Elem α₀))) (acc : Poly (s'.Elem α₀)),
            (ratFuncModel M').PolyValid g' →
            (∀ u ∈ g', ∀ k, (M'.polyToF u.den).coeff k ∈ R') →
            M'.PolyValid acc → (∀ k, (M'.polyToF acc).coeff k ∈ R') →
            M'.PolyValid (g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) ∧
            (∀ k, (M'.polyToF (g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc)).coeff k ∈ R') ∧
            (∃ q : Polynomial F', (∀ k, q.coeff k ∈ R') ∧
              M'.polyToF (g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) = M'.polyToF acc * q) ∧
            (∀ u ∈ g', ∃ r : Polynomial F', (∀ k, r.coeff k ∈ R') ∧
              M'.polyToF (g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) = M'.polyToF acc * M'.polyToF u.den * r) := by
          intro g'; induction g' with
          | nil =>
              intro acc _ _ hv hR
              refine ⟨hv, hR, ⟨1, fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem], by simp⟩,
                fun _ h => nomatch h⟩
          | cons u tl ih =>
              intro acc hgv hgR hv hR
              have hu_v := (hgv u (List.mem_cons_self ..)).2.1
              have hu_R := hgR u (List.mem_cons_self ..)
              have hmul_R : ∀ k, (M'.polyToF (polyMul K' acc u.den)).coeff k ∈ R' := by
                rw [M'.polyToF_mul hv hu_v]; intro k; rw [Polynomial.coeff_mul]
                exact R'.sum_mem fun y _ => R'.mul_mem (hR y.1) (hu_R y.2)
              obtain ⟨h1, h2, ⟨q, hqR, hqEq⟩, h4⟩ := ih (polyMul K' acc u.den)
                (fun x hx => hgv x (List.mem_cons_of_mem _ hx))
                (fun x hx => hgR x (List.mem_cons_of_mem _ hx))
                (M'.polyValid_mul hv hu_v) hmul_R
              refine ⟨h1, h2, ⟨M'.polyToF u.den * q, fun k => by
                rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hu_R y.1) (hqR y.2),
                by rw [List.foldl_cons, hqEq, M'.polyToF_mul hv hu_v, mul_assoc]⟩, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨q, hqR, by rw [List.foldl_cons, hqEq, M'.polyToF_mul hv hu_v]⟩
              · obtain ⟨r, hrR, hrEq⟩ := h4 x hx'
                refine ⟨M'.polyToF u.den * r, fun k => by
                  rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hu_R y.1) (hrR y.2), ?_⟩
                rw [List.foldl_cons, hrEq, M'.polyToF_mul hv hu_v]; ring
        intro l; induction l with
        | nil => intro _ _ _ _ _ _ h; cases h
        | cons g' tl ih =>
            intro acc hl hR hv haccR g0 hg0 u hu
            obtain ⟨h1, h2, ⟨q, hqR, hqEq⟩, h4⟩ := hinner g' acc (hl g' (List.mem_cons_self ..))
              (hR g' (List.mem_cons_self ..)) hv haccR
            rcases List.mem_cons.mp hg0 with rfl | hg0'
            · obtain ⟨r, hrR, hrEq⟩ := h4 u hu
              have htail : ∀ (m : List (Poly (RatFuncPoly (s'.Elem α₀)))) (a : Poly (s'.Elem α₀)),
                  (∀ g'' ∈ m, (ratFuncModel M').PolyValid g'') →
                  (∀ g'' ∈ m, ∀ v ∈ g'', ∀ k, (M'.polyToF v.den).coeff k ∈ R') →
                  M'.PolyValid a → (∀ k, (M'.polyToF a).coeff k ∈ R') →
                  ∃ s : Polynomial F', (∀ k, s.coeff k ∈ R') ∧
                    M'.polyToF (m.foldl (fun a1 g'' => g''.foldl (fun a2 rf' => polyMul K' a2 rf'.den) a1) a) =
                      M'.polyToF a * s := by
                intro m; induction m with
                | nil => intro a _ _ _ _; exact ⟨1, fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem], by simp⟩
                | cons g'' t ih2 =>
                    intro a hm hmR ha haR
                    obtain ⟨ha1, ha2, ⟨q1, hq1R, hq1Eq⟩, _⟩ := hinner g'' a (hm g'' (List.mem_cons_self ..))
                      (hmR g'' (List.mem_cons_self ..)) ha haR
                    obtain ⟨s, hsR, hsEq⟩ := ih2 _ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
                      (fun x hx => hmR x (List.mem_cons_of_mem _ hx)) ha1 ha2
                    exact ⟨q1 * s, fun k => by rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hq1R y.1) (hsR y.2),
                      by rw [List.foldl_cons, hsEq, hq1Eq, mul_assoc]⟩
              obtain ⟨s, hsR, hsEq⟩ := htail tl _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                (fun x hx => hR x (List.mem_cons_of_mem _ hx)) h1 h2
              exact ⟨r * s, fun k => by rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hrR y.1) (hsR y.2),
                by rw [List.foldl_cons, hsEq, hrEq, mul_assoc]⟩
            · obtain ⟨r, hrR, hrEq⟩ := ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                (fun x hx => hR x (List.mem_cons_of_mem _ hx)) h1 h2 g0 hg0' u hu
              exact ⟨q * r, fun k => by rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hqR y.1) (hrR y.2),
                by rw [List.foldl_cons, hrEq, hqEq]; ring⟩
      obtain ⟨hDpow_v, hDpow_eq⟩ := polyPow_spec M' hD_v df
      have hDpow_R' : ∀ k, (M'.polyToF (polyPow K' D df)).coeff k ∈ R' := by
        rw [hDpow_eq]
        have hpow : ∀ e k, ((M'.polyToF D) ^ e).coeff k ∈ R' := by
          intro e; induction e with
          | zero => intro k; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
          | succ e ih => intro k; rw [pow_succ, Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (ih y.1) (hD_R' y.2)
        exact hpow df
      obtain ⟨r, hrR, hrEq⟩ := hacc_dvd galElems (polyPow K' D df)
        (fun g' hg' => (hwf.gal_valid g' hg').1)
        (fun g' hg' u hu => (hgal_num_den_R' g' hg' u hu).2)
        hDpow_v hDpow_R' γ hγ_mem rf hrf
      refine ⟨polyMapSubring φ' r hrR, ?_⟩
      have hDpow_map : polyMapSubring φ' (M'.polyToF (polyPow K' D df)) hDpow_R' = D_K ^ df := by
        have h1 : ∀ e (hR : ∀ k, ((M'.polyToF D) ^ e).coeff k ∈ R'),
            polyMapSubring φ' ((M'.polyToF D) ^ e) hR = D_K ^ e := by
          intro e; induction e with
          | zero => intro _; simp [polyMapSubring_one]
          | succ e ih =>
              intro hR
              have heR : ∀ k, ((M'.polyToF D) ^ e).coeff k ∈ R' := by
                clear ih hR; induction e with
                | zero => intro k; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
                | succ e ih2 => intro k; rw [pow_succ, Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (ih2 y.1) (hD_R' y.2)
              have hmul : polyMapSubring φ' ((M'.polyToF D) ^ (e + 1)) hR =
                  polyMapSubring φ' ((M'.polyToF D) ^ e) heR * D_K := by
                rw [← polyMapSubring_mul φ' heR hD_R']
                ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
              rw [hmul, ih heR, pow_succ]
        have hR' : ∀ k, ((M'.polyToF D) ^ df).coeff k ∈ R' := hDpow_eq ▸ hDpow_R'
        have h2 : polyMapSubring φ' (M'.polyToF (polyPow K' D df)) hDpow_R' =
            polyMapSubring φ' ((M'.polyToF D) ^ df) hR' := by
          ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (congrArg (fun q => q.coeff k) hDpow_eq)
        rw [h2, h1 df hR']
      have hmul1_R : ∀ k, (M'.polyToF (polyPow K' D df) * M'.polyToF rf.den).coeff k ∈ R' := fun k => by
        rw [Polynomial.coeff_mul]
        exact R'.sum_mem fun y _ => R'.mul_mem (hDpow_R' y.1) ((hgal_num_den_R' γ hγ_mem rf hrf).2 y.2)
      rw [← hDpow_map, ← polyMapSubring_mul φ' hDpow_R' (hgal_num_den_R' γ hγ_mem rf hrf).2,
          ← polyMapSubring_mul φ' hmul1_R hrR]
      ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]
      congr 1; exact Subtype.ext (congrArg (fun q => q.coeff k) hrEq)
    have hγ_num_deg : ∀ p ∈ γ_K, p.1.natDegree ≤ maxGalNum := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨⟨rf, hrf_t⟩, _, rfl⟩ := hp
      exact le_trans (polyMapSubring_natDegree_le φ' _ _) (hmaxGalNum γ hγ_mem rf (List.mem_of_mem_take hrf_t))
    obtain ⟨P, hP_wt, hP_ev⟩ := buildPgal_over_K D_K cGal_K df dG maxGalNum hD_K_ne hcGal_K_ne
      hD_K_deg_le_dG γ_K hγ_len hγ_dvd hγ_num_deg
    refine ⟨P, hasWtLe_mono_W hP_wt ?_, hP_ev⟩
    have hc_le : cGal_K.natDegree ≤ polyDeg K' cGal :=
      le_trans (polyMapSubring_natDegree_le φ' _ _) (natDegree_le_polyDeg M' hcGal_v)
    dsimp only [W_G]; omega
  let P_gal : G_grp → Polynomial (Polynomial K) := fun g => (hP_gal_ex g).choose
  have hP_gal_wt : ∀ g : G_grp, hasWtLe dG (P_gal g) W_G := fun g => (hP_gal_ex g).choose_spec.1
  have hP_gal_ev : ∀ (g : G_grp) (x₀ : K) (w : Ω),
      cGal_K.eval x₀ ≠ 0 → D_K.eval x₀ ≠ 0 →
      let γ := galElems[(e_G.symm g).val]
      let γt := γ.take df
      let γ_K : List (Polynomial K × Polynomial K) := γt.attach.map fun ⟨rf, hrf⟩ =>
        (polyMapSubring φ' (M'.polyToF rf.num) (hgal_num_den_R' γ (List.getElem_mem _) rf (List.mem_of_mem_take hrf)).1,
         polyMapSubring φ' (M'.polyToF rf.den) (hgal_num_den_R' γ (List.getElem_mem _) rf (List.mem_of_mem_take hrf)).2)
      evalXY (P_gal g) (iK x₀) w / iK (cGal_K.eval x₀) =
        iK (D_K.eval x₀) *
          ∑ j ∈ Finset.range γ_K.length,
            (iK ((γ_K.getD j (0, 1)).1.eval x₀) / iK ((γ_K.getD j (0, 1)).2.eval x₀)) *
              (w / iK (D_K.eval x₀)) ^ j := fun g => (hP_gal_ex g).choose_spec.2
  -- Helper: unpack `D_bad.eval x₀ ≠ 0` into nonvanishing of `D_K`, `discNum_K`, `discDen_K`, and `nonzeros`:
  have hD_bad_unpack : ∀ x₀ : K, D_bad.eval x₀ ≠ 0 →
      D_K.eval x₀ ≠ 0 ∧ discNum_K.eval x₀ ≠ 0 ∧ discDen_K.eval x₀ ≠ 0 ∧
      (∀ u, ∀ hu : u ∈ nonzeros,
        (polyMapSubring φ' (M'.polyToF u.num) (hnz_num_den_R' u hu).1).eval x₀ ≠ 0 ∧
        (polyMapSubring φ' (M'.polyToF u.den) (hnz_num_den_R' u hu).2).eval x₀ ≠ 0) := by
    intro x₀ hne
    dsimp only [D_bad] at hne
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul] at hne
    have h1 : D_K.eval x₀ ≠ 0 := fun h => hne (by simp [h])
    have h2 : discNum_K.eval x₀ ≠ 0 := fun h => hne (by simp [h])
    have h3 : discDen_K.eval x₀ ≠ 0 := fun h => hne (by simp [h])
    have h4 : nzPolys_K.prod.eval x₀ ≠ 0 := fun h => hne (by simp [h])
    refine ⟨h1, h2, h3, fun u hu => ?_⟩
    rw [Polynomial.eval_list_prod] at h4
    have hnum_in : polyMapSubring φ' (M'.polyToF u.num) (hnz_num_den_R' u hu).1 ∈ nzPolys_K :=
      List.mem_flatMap.mpr ⟨⟨u, hu⟩, List.mem_attach _ _, List.mem_cons_self ..⟩
    have hden_in : polyMapSubring φ' (M'.polyToF u.den) (hnz_num_den_R' u hu).2 ∈ nzPolys_K :=
      List.mem_flatMap.mpr ⟨⟨u, hu⟩, List.mem_attach _ _, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    exact ⟨fun h0 => h4 (List.prod_eq_zero (List.mem_map.mpr ⟨_, hnum_in, h0⟩)),
           fun h0 => h4 (List.prod_eq_zero (List.mem_map.mpr ⟨_, hden_in, h0⟩))⟩
  -- Helper: at any good `x₀ : K` (`D_bad.eval x₀ ≠ 0` and `cGal_K.eval x₀ ≠ 0`),
  --   `f` and all `γ ∈ galElems` are regular at `x₀` (`∈ ratFuncSpecSubring φ' x₀`),
  --   `f` at `x₀` is separable, and `evalXY (P_gal g) (iK x₀) w / iK (cGal_K.eval x₀)` equals
  --   `iK (D_K.eval x₀) * (γ at x₀).eval (w / iK (D_K.eval x₀))`!
  have hgood_x0_props : ∀ x₀ : K, D_bad.eval x₀ ≠ 0 → cGal_K.eval x₀ ≠ 0 →
      let R2 := ratFuncSpecSubring φ' x₀
      let φ2 := ratFuncSpecHom φ' x₀
      ∃ (hcov_R2 : ∀ j, f.coeff j ∈ R2)
        (hgal_R2 : ∀ g : G_grp, ∀ j, ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]).coeff j ∈ R2),
        (polyMapSubring φ2 f hcov_R2).Separable ∧
        (∀ w : Ω, evalXY Fmon_K (iK x₀) w = 0 ↔
          ((polyMapSubring φ2 f hcov_R2).map iK).eval (w / iK (D_K.eval x₀)) = 0) ∧
        (∀ (g : G_grp) (w : Ω),
          evalXY (P_gal g) (iK x₀) w / iK (cGal_K.eval x₀) =
            iK (D_K.eval x₀) * ((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val])
              (hgal_R2 g)).map iK).eval (w / iK (D_K.eval x₀))) := by
    intro x₀ hDb hcG R2 φ2
    obtain ⟨hDx0, hdnx0, hddx0, _⟩ := hD_bad_unpack x₀ hDb
    have hpow_R' : ∀ e k, ((M'.polyToF D) ^ e).coeff k ∈ R' := by
      intro e; induction e with
      | zero => intro k; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
      | succ e ih => intro k; rw [pow_succ, Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (ih y.1) (hD_R' y.2)
    have hpow_map : ∀ e, polyMapSubring φ' ((M'.polyToF D) ^ e) (hpow_R' e) = D_K ^ e := by
      intro e; induction e with
      | zero => simp [polyMapSubring_one]
      | succ e ih =>
          have h1 : polyMapSubring φ' ((M'.polyToF D) ^ (e + 1)) (hpow_R' (e + 1)) =
              polyMapSubring φ' ((M'.polyToF D) ^ e) (hpow_R' e) * D_K := by
            rw [← polyMapSubring_mul φ' (hpow_R' e) hD_R']
            ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
          rw [h1, ih, pow_succ]
    -- `hcov_R2`: `f.coeff j = ((FmonK.coeff j) * D^j) / D^df` and `D_K(x₀)^df ≠ 0`!
    have hcov_R2 : ∀ j, f.coeff j ∈ R2 := by
      intro j
      have hscale_j := congrArg (fun p : Polynomial (RatFunc F') => p.coeff j) hFmonK_scale
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, Polynomial.coeff_C_mul] at hscale_j
      have hDrf : polyToRF F' (M'.polyToF D) ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hD_ne
      have hfj : f.coeff j = polyToRF F' (((M'.bivToF FmonK).coeff j) * (M'.polyToF D) ^ j) /
          polyToRF F' ((M'.polyToF D) ^ df) := by
        rw [map_mul, map_pow, map_pow, eq_div_iff (pow_ne_zero df hDrf)]
        exact (mul_comm _ _).trans hscale_j.symm
      refine ⟨((M'.bivToF FmonK).coeff j) * (M'.polyToF D) ^ j, (M'.polyToF D) ^ df,
        fun k => by rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hFmonK_R' j y.1) (hpow_R' j y.2),
        hpow_R' df, ?_, hfj⟩
      rw [hpow_map df, Polynomial.eval_pow]; exact pow_ne_zero df hDx0
    -- `hgal_R2`: for each `γ ∈ galElems`, every `rf ∈ γ` has `rf.den_K ∣ cGal_K`, so `rf.den_K(x₀) ≠ 0`!
    have hrf_den_ne : ∀ (g : G_grp) (rf : RatFuncPoly (s'.Elem α₀)) (hrf : rf ∈ galElems[(e_G.symm g).val]),
        (polyMapSubring φ' (M'.polyToF rf.den) (hgal_num_den_R' _ (List.getElem_mem _) rf hrf).2).eval x₀ ≠ 0 := by
      intro g rf hrf h0
      -- `D_K^df * rf.den_K ∣ cGal_K` (already proved in `hP_gal_ex`, or directly from `cGal_divisibility`!):
      set γ := galElems[(e_G.symm g).val]
      have hγ_mem : γ ∈ galElems := List.getElem_mem _
      have hrf_dvd : polyMapSubring φ' (M'.polyToF rf.den) (hgal_num_den_R' γ hγ_mem rf hrf).2 ∣ cGal_K := by
        have hacc_dvd : ∀ (l : List (Poly (RatFuncPoly (s'.Elem α₀)))) (acc : Poly (s'.Elem α₀)),
            (∀ g' ∈ l, (ratFuncModel M').PolyValid g') →
            (∀ g' ∈ l, ∀ u ∈ g', ∀ k, (M'.polyToF u.den).coeff k ∈ R') →
            M'.PolyValid acc → (∀ k, (M'.polyToF acc).coeff k ∈ R') →
            ∀ g' ∈ l, ∀ u ∈ g',
              ∃ r : Polynomial F', (∀ k, r.coeff k ∈ R') ∧
                M'.polyToF (l.foldl (fun a g'' => g''.foldl (fun a2 rf' => polyMul K' a2 rf'.den) a) acc) =
                  M'.polyToF u.den * r := by
          -- Directly from `cGal` foldl:
          have hstep : ∀ (g' : Poly (RatFuncPoly (s'.Elem α₀))) (acc : Poly (s'.Elem α₀)),
              (ratFuncModel M').PolyValid g' →
              (∀ u ∈ g', ∀ k, (M'.polyToF u.den).coeff k ∈ R') →
              M'.PolyValid acc → (∀ k, (M'.polyToF acc).coeff k ∈ R') →
              M'.PolyValid (g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) ∧
              (∀ k, (M'.polyToF (g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc)).coeff k ∈ R') ∧
              (∃ q : Polynomial F', (∀ k, q.coeff k ∈ R') ∧
                M'.polyToF (g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) = M'.polyToF acc * q) ∧
              (∀ u ∈ g', ∃ r : Polynomial F', (∀ k, r.coeff k ∈ R') ∧
                M'.polyToF (g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) = M'.polyToF u.den * r) := by
            intro g'; induction g' with
            | nil => intro acc _ _ hv hR; exact ⟨hv, hR, ⟨1, fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem], by simp⟩, fun _ h => nomatch h⟩
            | cons u tl ih =>
                intro acc hgv hgR hv hR
                have hu_v := (hgv u (List.mem_cons_self ..)).2.1
                have hu_R := hgR u (List.mem_cons_self ..)
                have hmul_R : ∀ k, (M'.polyToF (polyMul K' acc u.den)).coeff k ∈ R' := by
                  rw [M'.polyToF_mul hv hu_v]; intro k; rw [Polynomial.coeff_mul]
                  exact R'.sum_mem fun y _ => R'.mul_mem (hR y.1) (hu_R y.2)
                obtain ⟨h1, h2, ⟨q, hqR, hqEq⟩, h4⟩ := ih (polyMul K' acc u.den)
                  (fun x hx => hgv x (List.mem_cons_of_mem _ hx)) (fun x hx => hgR x (List.mem_cons_of_mem _ hx))
                  (M'.polyValid_mul hv hu_v) hmul_R
                refine ⟨h1, h2, ⟨M'.polyToF u.den * q, fun k => by rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hu_R y.1) (hqR y.2),
                  by rw [List.foldl_cons, hqEq, M'.polyToF_mul hv hu_v, mul_assoc]⟩, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨M'.polyToF acc * q, fun k => by rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hR y.1) (hqR y.2),
                    by rw [List.foldl_cons, hqEq, M'.polyToF_mul hv hu_v]; ring⟩
                · exact h4 x hx'
          intro l; induction l with
          | nil => intro _ _ _ _ _ _ h; cases h
          | cons g' tl ih =>
              intro acc hl hR hv haccR g0 hg0 u hu
              obtain ⟨h1, h2, _, h4⟩ := hstep g' acc (hl g' (List.mem_cons_self ..)) (hR g' (List.mem_cons_self ..)) hv haccR
              rcases List.mem_cons.mp hg0 with rfl | hg0'
              · obtain ⟨r, hrR, hrEq⟩ := h4 u hu
                have htail : ∀ (m : List (Poly (RatFuncPoly (s'.Elem α₀)))) (a : Poly (s'.Elem α₀)),
                    (∀ g'' ∈ m, (ratFuncModel M').PolyValid g'') →
                    (∀ g'' ∈ m, ∀ v ∈ g'', ∀ k, (M'.polyToF v.den).coeff k ∈ R') →
                    M'.PolyValid a → (∀ k, (M'.polyToF a).coeff k ∈ R') →
                    ∃ s : Polynomial F', (∀ k, s.coeff k ∈ R') ∧
                      M'.polyToF (m.foldl (fun a1 g'' => g''.foldl (fun a2 rf' => polyMul K' a2 rf'.den) a1) a) =
                        M'.polyToF a * s := by
                  intro m; induction m with
                  | nil => intro a _ _ _ _; exact ⟨1, fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem], by simp⟩
                  | cons g'' t ih2 =>
                      intro a hm hmR ha haR
                      obtain ⟨ha1, ha2, ⟨q1, hq1R, hq1Eq⟩, _⟩ := hstep g'' a (hm g'' (List.mem_cons_self ..)) (hmR g'' (List.mem_cons_self ..)) ha haR
                      obtain ⟨s, hsR, hsEq⟩ := ih2 _ (fun x hx => hm x (List.mem_cons_of_mem _ hx)) (fun x hx => hmR x (List.mem_cons_of_mem _ hx)) ha1 ha2
                      exact ⟨q1 * s, fun k => by rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hq1R y.1) (hsR y.2),
                        by rw [List.foldl_cons, hsEq, hq1Eq, mul_assoc]⟩
                obtain ⟨s, hsR, hsEq⟩ := htail tl _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hR x (List.mem_cons_of_mem _ hx)) h1 h2
                exact ⟨r * s, fun k => by rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hrR y.1) (hsR y.2),
                  by rw [List.foldl_cons, hsEq, hrEq, mul_assoc]⟩
              · exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hR x (List.mem_cons_of_mem _ hx)) h1 h2 g0 hg0' u hu
        obtain ⟨hDpow_v, hDpow_eq⟩ := polyPow_spec M' hD_v df
        have hDpow_R' : ∀ k, (M'.polyToF (polyPow K' D df)).coeff k ∈ R' := by
          rw [hDpow_eq]; exact hpow_R' df
        obtain ⟨r, hrR, hrEq⟩ := hacc_dvd galElems (polyPow K' D df)
          (fun g' hg' => (hwf.gal_valid g' hg').1) (fun g' hg' u hu => (hgal_num_den_R' g' hg' u hu).2)
          hDpow_v hDpow_R' γ hγ_mem rf hrf
        refine ⟨polyMapSubring φ' r hrR, ?_⟩
        rw [← polyMapSubring_mul φ' (hgal_num_den_R' γ hγ_mem rf hrf).2 hrR]
        ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]
        congr 1; exact Subtype.ext (congrArg (fun q => q.coeff k) hrEq)
      obtain ⟨q, hq⟩ := hrf_dvd
      exact hcG (by rw [hq, Polynomial.eval_mul, h0, zero_mul])
    have hgal_R2 : ∀ g : G_grp, ∀ j, ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]).coeff j ∈ R2 := by
      intro g j
      set γ := galElems[(e_G.symm g).val]
      have hγ_mem : γ ∈ galElems := List.getElem_mem _
      rw [(ratFuncModel M').polyToF_coeff]
      by_cases hj : j < γ.length
      · rw [List.getElem?_eq_getElem hj]; dsimp only [Option.getD]
        exact ⟨M'.polyToF γ[j].num, M'.polyToF γ[j].den,
          (hgal_num_den_R' γ hγ_mem γ[j] (List.getElem_mem hj)).1,
          (hgal_num_den_R' γ hγ_mem γ[j] (List.getElem_mem hj)).2,
          hrf_den_ne g γ[j] (List.getElem_mem hj), rfl⟩
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]; dsimp only [Option.getD]
        exact R2.zero_mem
    refine ⟨hcov_R2, hgal_R2, ?_, ?_, ?_⟩
    · -- Separability of `polyMapSubring φ2 f hcov_R2` via `polyResultant_deriv_sep_iff φ2`:
      have htrim_eq : (ratFuncModel M').polyToF covTrim = f := (ratFuncModel M').polyToF_trim hwf.cover_valid
      have hcov_trim_R2 : ∀ j, ((ratFuncModel M').polyToF covTrim).coeff j ∈ R2 := htrim_eq.symm ▸ hcov_R2
      obtain ⟨_, hres_R2, hiff⟩ := polyResultant_deriv_sep_iff φ2 ((ratFuncModel M').polyValid_trim hwf.cover_valid)
        (htrim_eq.symm ▸ hwf.cover_monic) (by rw [htrim_eq]; omega) hcov_trim_R2
      have hmap_eq : polyMapSubring φ2 ((ratFuncModel M').polyToF covTrim) hcov_trim_R2 =
          polyMapSubring φ2 f hcov_R2 := by
        ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
        congr 1; exact Subtype.ext (congrArg (fun p => p.coeff j) htrim_eq)
      rw [← hmap_eq, ← hiff]
      obtain ⟨hdiv_mem, hdiv_eq⟩ := ratFuncSpecHom_div φ' x₀ hdiscNum_R' hdiscDen_R' hddx0
      have hsub : (⟨(ratFuncModel M').toF discCov, hres_R2⟩ : R2) = ⟨_, hdiv_mem⟩ := Subtype.ext rfl
      rw [hsub, hdiv_eq]
      exact div_ne_zero hdnx0 hddx0
    · -- `evalXY Fmon_K (iK x₀) w = 0 ↔ ((polyMapSubring φ2 f hcov_R2).map iK).eval (w / iK (D_K.eval x₀)) = 0`:
      intro w
      have hDx0_Ω : iK (D_K.eval x₀) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx0
      have heval_eq : evalXY Fmon_K (iK x₀) w =
          (iK (D_K.eval x₀)) ^ df * ((polyMapSubring φ2 f hcov_R2).map iK).eval (w / iK (D_K.eval x₀)) := by
        rw [evalXY_map_algebraMap]
        conv_lhs => rw [Polynomial.eval_eq_sum_range]
        conv_rhs => arg 2; rw [Polynomial.eval_eq_sum_range]
        have hdeg1 : ((Fmon_K.map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).natDegree = df := by
          rw [(hFmon_K_mon.map _).natDegree_map, hFmon_K_mon.natDegree_map, hFmon_K_deg]
        have hdeg2 : ((polyMapSubring φ2 f hcov_R2).map iK).natDegree = df := by
          rw [Polynomial.natDegree_map_eq_of_injective iK.injective,
              (polyMapSubring_monic φ2 hcov_R2 hwf.cover_monic).2]
          exact hdf_eq.symm
        rw [hdeg1, hdeg2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ df := by have := Finset.mem_range.mp hj; omega
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
            Polynomial.coeff_map, polyMapSubring_coeff, Polynomial.eval_map_apply]
        have hscale_j := congrArg (fun p : Polynomial (RatFunc F') => p.coeff j) hFmonK_scale
        rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, Polynomial.coeff_C_mul] at hscale_j
        have hDrf : polyToRF F' (M'.polyToF D) ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hD_ne
        have hfj : f.coeff j = polyToRF F' (((M'.bivToF FmonK).coeff j) * (M'.polyToF D) ^ j) /
            polyToRF F' ((M'.polyToF D) ^ df) := by
          rw [map_mul, map_pow, map_pow, eq_div_iff (pow_ne_zero df hDrf)]
          exact (mul_comm _ _).trans hscale_j.symm
        have hnum_R : ∀ k, (((M'.bivToF FmonK).coeff j) * (M'.polyToF D) ^ j).coeff k ∈ R' := fun k => by
          rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hFmonK_R' j y.1) (hpow_R' j y.2)
        obtain ⟨hdiv_mem, hdiv_eq⟩ := ratFuncSpecHom_div φ' x₀ hnum_R (hpow_R' df) (by rw [hpow_map, Polynomial.eval_pow]; exact pow_ne_zero df hDx0)
        have hφ2_j : φ2 ⟨f.coeff j, hcov_R2 j⟩ =
            ((Fmon_K.coeff j).eval x₀ * (D_K.eval x₀) ^ j) / (D_K.eval x₀) ^ df := by
          have hsub : (⟨f.coeff j, hcov_R2 j⟩ : R2) = ⟨_, hdiv_mem⟩ := Subtype.ext hfj
          have hFj : polyMapSubring φ' ((M'.bivToF FmonK).coeff j) (hFmonK_R' j) = Fmon_K.coeff j := by
            ext k; rw [polyMapSubring_coeff, bivMapSubring_coeff]
          rw [hsub, hdiv_eq, polyMapSubring_mul φ' (hFmonK_R' j) (hpow_R' j), hFj, hpow_map, hpow_map,
              Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow]
        rw [hφ2_j, map_div₀, map_mul, map_pow, map_pow, div_pow]
        change iK ((Fmon_K.coeff j).eval x₀) * w ^ j = _
        field_simp [hDx0_Ω]
      have hdf_ne0 : df ≠ 0 := by
        have hdf_f : df = f.natDegree := hdf_eq
        omega
      rw [heval_eq, mul_eq_zero, pow_eq_zero_iff hdf_ne0, or_iff_right hDx0_Ω]
    · -- `evalXY (P_gal g) (iK x₀) w / iK (cGal_K.eval x₀) = iK (D_K.eval x₀) * (γ at x₀).eval (w / iK (D_K.eval x₀))`!
      intro g w
      rw [hP_gal_ev g x₀ w hcG hDx0]
      congr 1
      set γ := galElems[(e_G.symm g).val]
      have hγ_mem : γ ∈ galElems := List.getElem_mem _
      set γt := γ.take df
      rw [Polynomial.eval_eq_sum_range (p := (polyMapSubring φ2 ((ratFuncModel M').polyToF γ) (hgal_R2 g)).map iK)]
      have hlen_eq : (γt.attach.map fun ⟨rf, hrf⟩ =>
          (polyMapSubring φ' (M'.polyToF rf.num) (hgal_num_den_R' γ hγ_mem rf (List.mem_of_mem_take hrf)).1,
           polyMapSubring φ' (M'.polyToF rf.den) (hgal_num_den_R' γ hγ_mem rf (List.mem_of_mem_take hrf)).2)).length = γt.length := by
        simp
      rw [hlen_eq]
      have hdeg_lt : ((polyMapSubring φ2 ((ratFuncModel M').polyToF γ) (hgal_R2 g)).map iK).natDegree < γt.length ∨
          (polyMapSubring φ2 ((ratFuncModel M').polyToF γ) (hgal_R2 g)).map iK = 0 := by
        by_cases h0 : (polyMapSubring φ2 ((ratFuncModel M').polyToF γ) (hgal_R2 g)).map iK = 0
        · exact Or.inr h0
        · left
          rw [Polynomial.natDegree_map_eq_of_injective iK.injective]
          have h1 := polyMapSubring_natDegree_le φ2 _ (hgal_R2 g)
          have hγ_ne : (ratFuncModel M').polyToF γ ≠ 0 := by
            intro hp0; apply h0
            ext k; rw [Polynomial.coeff_map, polyMapSubring_coeff, Polynomial.coeff_zero]
            have h0k : ((ratFuncModel M').polyToF γ).coeff k = 0 := by rw [hp0, Polynomial.coeff_zero]
            have hsub : (⟨((ratFuncModel M').polyToF γ).coeff k, hgal_R2 g k⟩ : R2) = 0 := Subtype.ext h0k
            rw [hsub, map_zero, map_zero]
          have hlt_df : ((ratFuncModel M').polyToF γ).natDegree < df := by
            have hdf_f : df = f.natDegree := hdf_eq
            rcases (hwf.gal_valid γ hγ_mem).2 with hzero | hlt
            · exact absurd hzero hγ_ne
            · have hlt' : ((ratFuncModel M').polyToF γ).natDegree < f.natDegree := hlt
              omega
          have hlt_len : ((ratFuncModel M').polyToF γ).natDegree < γ.length := by
            by_contra hge; push Not at hge
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hγ_ne
            rw [Polynomial.leadingCoeff, (ratFuncModel M').polyToF_coeff,
                List.getElem?_eq_none hge] at hlc
            dsimp only [Option.getD] at hlc
            exact hlc rfl
          have hγt_len : γt.length = min df γ.length := List.length_take
          have hlt_min : ((ratFuncModel M').polyToF γ).natDegree < min df γ.length := lt_min hlt_df hlt_len
          rw [hγt_len]
          exact lt_of_le_of_lt h1 hlt_min
      have hterm_eq : ∀ j < γt.length,
          iK (((γt.attach.map fun (x : {rf // rf ∈ γt}) =>
            (polyMapSubring φ' (M'.polyToF x.1.num) (hgal_num_den_R' γ hγ_mem x.1 (List.mem_of_mem_take x.2)).1,
             polyMapSubring φ' (M'.polyToF x.1.den) (hgal_num_den_R' γ hγ_mem x.1 (List.mem_of_mem_take x.2)).2)).getD j (0, 1)).1.eval x₀) /
          iK (((γt.attach.map fun (x : {rf // rf ∈ γt}) =>
            (polyMapSubring φ' (M'.polyToF x.1.num) (hgal_num_den_R' γ hγ_mem x.1 (List.mem_of_mem_take x.2)).1,
             polyMapSubring φ' (M'.polyToF x.1.den) (hgal_num_den_R' γ hγ_mem x.1 (List.mem_of_mem_take x.2)).2)).getD j (0, 1)).2.eval x₀) =
          ((polyMapSubring φ2 ((ratFuncModel M').polyToF γ) (hgal_R2 g)).map iK).coeff j := by
        intro j hj
        have hj_γ : j < γ.length := lt_of_lt_of_le hj (List.length_take_le' df γ)
        have hlen_map : j < (γt.attach.map fun (x : {rf // rf ∈ γt}) =>
            (polyMapSubring φ' (M'.polyToF x.1.num) (hgal_num_den_R' γ hγ_mem x.1 (List.mem_of_mem_take x.2)).1,
             polyMapSubring φ' (M'.polyToF x.1.den) (hgal_num_den_R' γ hγ_mem x.1 (List.mem_of_mem_take x.2)).2)).length := by
          simpa using hj
        have hget : (γt.attach.map fun (x : {rf // rf ∈ γt}) =>
            (polyMapSubring φ' (M'.polyToF x.1.num) (hgal_num_den_R' γ hγ_mem x.1 (List.mem_of_mem_take x.2)).1,
             polyMapSubring φ' (M'.polyToF x.1.den) (hgal_num_den_R' γ hγ_mem x.1 (List.mem_of_mem_take x.2)).2)).getD j (0, 1) =
            (polyMapSubring φ' (M'.polyToF γ[j].num) (hgal_num_den_R' γ hγ_mem γ[j] (List.getElem_mem hj_γ)).1,
             polyMapSubring φ' (M'.polyToF γ[j].den) (hgal_num_den_R' γ hγ_mem γ[j] (List.getElem_mem hj_γ)).2) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_map]
          dsimp only [Option.getD]
          simp only [List.getElem_map, List.getElem_attach, γt, List.getElem_take]
        rw [hget, Polynomial.coeff_map, polyMapSubring_coeff]
        obtain ⟨hdiv_mem, hdiv_eq⟩ := ratFuncSpecHom_div φ' x₀
          (hgal_num_den_R' γ hγ_mem γ[j] (List.getElem_mem hj_γ)).1
          (hgal_num_den_R' γ hγ_mem γ[j] (List.getElem_mem hj_γ)).2
          (hrf_den_ne g γ[j] (List.getElem_mem hj_γ))
        have hcoeff_j : ((ratFuncModel M').polyToF γ).coeff j = (ratFuncModel M').toF γ[j] := by
          rw [(ratFuncModel M').polyToF_coeff, List.getElem?_eq_getElem hj_γ]
        have hsub : (⟨((ratFuncModel M').polyToF γ).coeff j, hgal_R2 g j⟩ : R2) = ⟨_, hdiv_mem⟩ :=
          Subtype.ext hcoeff_j
        rw [hsub, hdiv_eq, map_div₀]
      rcases hdeg_lt with hlt | h0
      · rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hlt))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [hterm_eq j (Finset.mem_range.mp hj)]
        · intro j hj hjnot
          have hgt : ((polyMapSubring φ2 ((ratFuncModel M').polyToF γ) (hgal_R2 g)).map iK).natDegree < j := by
            simp only [Finset.mem_range] at hjnot; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      · rw [h0, Polynomial.natDegree_zero, Finset.sum_range_one, Polynomial.coeff_zero, zero_mul]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hterm_eq j (Finset.mem_range.mp hj), h0, Polynomial.coeff_zero, zero_mul]
  -- 12. Verify `hact_root`, `hact_one`, `hact_mul`, `hact_inj`, `hf1_fiber`, `hcoset`, and `hq`!
  -- Key algebraic identity at any good `x₀`: `φ2` sends `f` to a separable polynomial of degree `df`
  -- whose `df` roots at `x₀` are `{ (γ at x₀).eval z | γ ∈ galElems }` for ANY root `z` of `f` at `x₀`!
  have hgal_at_x0 : ∀ (x₀ : K) (hDb : D_bad.eval x₀ ≠ 0) (hcG : cGal_K.eval x₀ ≠ 0),
      let R2 := ratFuncSpecSubring φ' x₀
      let φ2 := ratFuncSpecHom φ' x₀
      let hcov_R2 := (hgood_x0_props x₀ hDb hcG).choose
      let hgal_R2 := (hgood_x0_props x₀ hDb hcG).choose_spec.choose
      ∀ (z : Ω), ((polyMapSubring φ2 f hcov_R2).map iK).eval z = 0 →
      (∀ g : G_grp, ((polyMapSubring φ2 f hcov_R2).map iK).eval
          (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z) = 0) ∧
      (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm 1).val]) (hgal_R2 1)).map iK).eval z = z) ∧
      (∀ g h : G_grp,
        ((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm (g * h)).val]) (hgal_R2 (g * h))).map iK).eval z =
        ((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm h).val]) (hgal_R2 h)).map iK).eval
          (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z)) ∧
      (Function.Injective fun g : G_grp =>
        ((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z) := by
    intro x₀ hDb hcG R2 φ2 hcov_R2 hgal_R2 z hz
    have hsep := (hgood_x0_props x₀ hDb hcG).choose_spec.choose_spec.1
    -- Lift `f` to `R2[X]` (monic) and use `Polynomial.modByMonic` / divisibility in `R2[X]`!
    -- For any `p q ∈ R2[X]`, if `f ∣ p` in `(RatFunc F')[X]`, then since `f` is monic in `R2[X]`,
    -- `p = f * q` with `q ∈ R2[X]`, so `f^φ2 ∣ p^φ2` in `K[X]`, so `p^φ2(z) = 0`!!
    have hdvd_spec : ∀ (p : Polynomial (RatFunc F')) (hp : ∀ j, p.coeff j ∈ R2),
        f ∣ p → ((polyMapSubring φ2 p hp).map iK).eval z = 0 := by
      intro p hp ⟨q, hq⟩
      have hfR_mon : (polyLiftSubring f hcov_R2).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply Subtype.ext
        have hdeg : (polyLiftSubring f hcov_R2).natDegree = f.natDegree := by
          have := Polynomial.natDegree_map_eq_of_injective R2.subtype_injective (polyLiftSubring f hcov_R2)
          rw [polyLiftSubring_map_subtype] at this; exact this.symm
        rw [hdeg, polyLiftSubring_coeff]; exact hwf.cover_monic.leadingCoeff
      have hdiv_mod := Polynomial.modByMonic_add_div (polyLiftSubring p hp) (polyLiftSubring f hcov_R2)
      have hmod0 : (polyLiftSubring p hp) %ₘ (polyLiftSubring f hcov_R2) = 0 := by
        apply Polynomial.map_injective R2.subtype R2.subtype_injective
        rw [Polynomial.map_modByMonic _ hfR_mon, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
            Polynomial.map_zero, Polynomial.modByMonic_eq_zero_iff_dvd (show f.Monic from hwf.cover_monic)]
        exact ⟨q, hq⟩
      rw [hmod0, zero_add] at hdiv_mod
      have hmap := congrArg (Polynomial.map (iK.comp φ2)) hdiv_mod
      rw [Polynomial.map_mul, ← Polynomial.map_map, ← Polynomial.map_map, ← Polynomial.map_map] at hmap
      have hp_eq : (polyLiftSubring p hp).map φ2 = polyMapSubring φ2 p hp := by
        ext k; rw [Polynomial.coeff_map, polyMapSubring_coeff, polyLiftSubring_coeff]
      have hf_eq : (polyLiftSubring f hcov_R2).map φ2 = polyMapSubring φ2 f hcov_R2 := by
        ext k; rw [Polynomial.coeff_map, polyMapSubring_coeff, polyLiftSubring_coeff]
      rw [hp_eq, hf_eq] at hmap
      rw [← hmap, Polynomial.eval_mul, hz, zero_mul]
    have hcomp_R2 : ∀ (p q : Polynomial (RatFunc F')) (hp : ∀ j, p.coeff j ∈ R2) (hq : ∀ j, q.coeff j ∈ R2),
        ∃ hR : ∀ j, (p.comp q).coeff j ∈ R2,
          ((polyMapSubring φ2 (p.comp q) hR).map iK).eval z =
            ((polyMapSubring φ2 p hp).map iK).eval (((polyMapSubring φ2 q hq).map iK).eval z) := by
      intro p q hp hq
      have hcomp_eq : p.comp q = ((polyLiftSubring p hp).comp (polyLiftSubring q hq)).map R2.subtype := by
        rw [Polynomial.map_comp, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
      have hR : ∀ j, (p.comp q).coeff j ∈ R2 := fun j => by
        rw [hcomp_eq, Polynomial.coeff_map]; exact (((polyLiftSubring p hp).comp (polyLiftSubring q hq)).coeff j).2
      refine ⟨hR, ?_⟩
      have hmap : polyMapSubring φ2 (p.comp q) hR = (polyMapSubring φ2 p hp).comp (polyMapSubring φ2 q hq) := by
        have h1 : polyMapSubring φ2 (p.comp q) hR = ((polyLiftSubring p hp).comp (polyLiftSubring q hq)).map φ2 := by
          ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]
          congr 1; apply Subtype.ext; exact (congrArg (fun r => r.coeff j) hcomp_eq).trans (Polynomial.coeff_map _ _)
        rw [h1, Polynomial.map_comp]
        congr 1 <;> (ext j; rw [Polynomial.coeff_map, polyMapSubring_coeff, polyLiftSubring_coeff])
      rw [hmap, Polynomial.map_comp, Polynomial.eval_comp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `hact_root`: `f ∣ f.comp γ`!
      intro g
      set γ := (ratFuncModel M').polyToF galElems[(e_G.symm g).val]
      obtain ⟨hR, hEq⟩ := hcomp_R2 f γ hcov_R2 (hgal_R2 g)
      rw [← hEq]
      refine hdvd_spec (f.comp γ) hR ?_
      rw [← AdjoinRoot.mk_eq_zero]
      have h1 : AdjoinRoot.mk f (f.comp γ) = Polynomial.aeval (AdjoinRoot.mk f γ) f := by
        rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, AdjoinRoot.aeval_eq]
      rw [h1]
      have hmk : AdjoinRoot.mk f γ = (e_G (e_G.symm g)).toAlgHom (AdjoinRoot.root f) := (heG_root (e_G.symm g)).symm
      rw [hmk, Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    · -- `hact_one`: `f ∣ γ_1 - X`!
      set γ1 := (ratFuncModel M').polyToF galElems[(e_G.symm 1).val]
      have hsub_R : ∀ j, (γ1 - Polynomial.X).coeff j ∈ R2 := fun j => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X]
        exact R2.sub_mem (hgal_R2 1 j) (by split_ifs <;> simp [R2.one_mem, R2.zero_mem])
      have h0 : ((polyMapSubring φ2 (γ1 - Polynomial.X) hsub_R).map iK).eval z = 0 := by
        refine hdvd_spec (γ1 - Polynomial.X) hsub_R ?_
        have hmk1 : AdjoinRoot.mk f γ1 = e_G (e_G.symm 1) (AdjoinRoot.root f) := (heG_root (e_G.symm 1)).symm
        rw [← AdjoinRoot.mk_eq_zero, map_sub, hmk1, e_G.apply_symm_apply]
        change AdjoinRoot.root f - AdjoinRoot.root f = 0
        exact sub_self _
      have hmap_sub : polyMapSubring φ2 (γ1 - Polynomial.X) hsub_R =
          polyMapSubring φ2 γ1 (hgal_R2 1) - Polynomial.X := by
        ext j; rw [polyMapSubring_coeff]
        have h1 : (⟨(γ1 - Polynomial.X).coeff j, hsub_R j⟩ : R2) =
            ⟨γ1.coeff j, hgal_R2 1 j⟩ - (if j = 1 then 1 else 0) := by
          apply Subtype.ext
          by_cases h1j : j = 1
          · subst h1j; simp [Polynomial.coeff_X]
          · simp [Polynomial.coeff_X, h1j, Ne.symm h1j]
        rw [h1, map_sub, Polynomial.coeff_sub, polyMapSubring_coeff, Polynomial.coeff_X]
        by_cases h1j : j = 1
        · subst h1j; simp
        · simp [h1j, Ne.symm h1j]
      rw [hmap_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_X, sub_eq_zero] at h0
      exact h0
    · -- `hact_mul`: `f ∣ γ_{g*h} - γ_h.comp γ_g`!
      intro g h
      set γg := (ratFuncModel M').polyToF galElems[(e_G.symm g).val]
      set γh := (ratFuncModel M').polyToF galElems[(e_G.symm h).val]
      set γgh := (ratFuncModel M').polyToF galElems[(e_G.symm (g * h)).val]
      obtain ⟨hcompR, hcompEq⟩ := hcomp_R2 γh γg (hgal_R2 h) (hgal_R2 g)
      have hsub_R : ∀ j, (γgh - γh.comp γg).coeff j ∈ R2 := fun j => by
        rw [Polynomial.coeff_sub]; exact R2.sub_mem (hgal_R2 (g * h) j) (hcompR j)
      have h0 : ((polyMapSubring φ2 (γgh - γh.comp γg) hsub_R).map iK).eval z = 0 := by
        refine hdvd_spec (γgh - γh.comp γg) hsub_R ?_
        have hmkgh : AdjoinRoot.mk f γgh = e_G (e_G.symm (g * h)) (AdjoinRoot.root f) := (heG_root (e_G.symm (g * h))).symm
        have hmkg : AdjoinRoot.mk f γg = e_G (e_G.symm g) (AdjoinRoot.root f) := (heG_root (e_G.symm g)).symm
        have hmkh : AdjoinRoot.mk f γh = e_G (e_G.symm h) (AdjoinRoot.root f) := (heG_root (e_G.symm h)).symm
        rw [← AdjoinRoot.mk_eq_zero, map_sub, hmkgh]
        have hcomp_mk : AdjoinRoot.mk f (γh.comp γg) = (g * h) (AdjoinRoot.root f) := by
          calc AdjoinRoot.mk f (γh.comp γg)
              = Polynomial.aeval (AdjoinRoot.mk f γg) γh := by
                rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, AdjoinRoot.aeval_eq]
            _ = Polynomial.aeval (g.toAlgHom (AdjoinRoot.root f)) γh := by rw [hmkg, e_G.apply_symm_apply]; rfl
            _ = g (AdjoinRoot.mk f γh) := by rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq]; rfl
            _ = g (h (AdjoinRoot.root f)) := by rw [hmkh, e_G.apply_symm_apply]
            _ = (g * h) (AdjoinRoot.root f) := rfl
        rw [hcomp_mk, e_G.apply_symm_apply, sub_self]
      have hmap_sub : polyMapSubring φ2 (γgh - γh.comp γg) hsub_R =
          polyMapSubring φ2 γgh (hgal_R2 (g * h)) - polyMapSubring φ2 (γh.comp γg) hcompR := by
        ext j; rw [polyMapSubring_coeff]
        have h1 : (⟨(γgh - γh.comp γg).coeff j, hsub_R j⟩ : R2) =
            ⟨γgh.coeff j, hgal_R2 (g * h) j⟩ - ⟨(γh.comp γg).coeff j, hcompR j⟩ := Subtype.ext (Polynomial.coeff_sub _ _ _)
        rw [h1, map_sub, Polynomial.coeff_sub, polyMapSubring_coeff, polyMapSubring_coeff]
      rw [hmap_sub, Polynomial.map_sub, Polynomial.eval_sub, sub_eq_zero, hcompEq] at h0
      exact h0
    · -- `hact_inj`: `f(Y) = ∏_{g ∈ G} (Y - γ_g(X))` mod `f(X)`! Specializing at `X = z` gives
      --   `(polyMapSubring φ2 f hcov_R2).map iK = ∏_{g ∈ G} (Y - γ_g(z))`, which is separable, so `γ_g(z)` are distinct!
      have hsplit_z : (polyMapSubring φ2 f hcov_R2).map iK =
          ∏ g : G_grp, (Polynomial.X - Polynomial.C
            (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z)) := by
        -- From `hwf.gal_splits`: `f.map (AdjoinRoot.of f) = ∏_{g ∈ G} (Y - AdjoinRoot.mk f γ_g)`!
        -- Equivalently, for each `k`, `f.coeff k - (∏_{g ∈ G} (Y - γ_g)).coeff k` is divisible by `f` in `(RatFunc F')[X]`!
        let prod_Y : Polynomial (Polynomial (RatFunc F')) :=
          ∏ g : G_grp, (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))
        have hprod_R2 : ∀ k j, (prod_Y.coeff k).coeff j ∈ R2 := by
          have hfin : ∀ (s : Finset G_grp), ∀ k j,
              ((∏ g ∈ s, (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))).coeff k).coeff j ∈ R2 := by
            intro s; induction s using Finset.induction_on with
            | empty =>
                intro k j; rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs
                · rw [Polynomial.coeff_one]; split_ifs <;> simp [R2.one_mem, R2.zero_mem]
                · rw [Polynomial.coeff_zero]; exact R2.zero_mem
            | @insert g s hg ih =>
                intro k j; rw [Finset.prod_insert hg, Polynomial.coeff_mul]
                change Polynomial.lcoeff (RatFunc F') j _ ∈ R2; rw [map_sum]
                refine R2.sum_mem fun y _ => ?_
                change (((Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) :
                  Polynomial (Polynomial (RatFunc F'))).coeff y.1) * _).coeff j ∈ R2
                rw [Polynomial.coeff_mul]
                refine R2.sum_mem fun u _ => R2.mul_mem ?_ (ih y.2 u.2)
                rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
                refine R2.sub_mem ?_ ?_
                · split_ifs
                  · change (1 : Polynomial (RatFunc F')).coeff u.1 ∈ R2; rw [Polynomial.coeff_one]; split_ifs <;> simp [R2.one_mem, R2.zero_mem]
                  · change (0 : Polynomial (RatFunc F')).coeff u.1 ∈ R2; rw [Polynomial.coeff_zero]; exact R2.zero_mem
                · split_ifs
                  · exact hgal_R2 g u.1
                  · change (0 : Polynomial (RatFunc F')).coeff u.1 ∈ R2; rw [Polynomial.coeff_zero]; exact R2.zero_mem
          exact hfin Finset.univ
        -- Show `f ∣ C (f.coeff k) - prod_Y.coeff k` for every `k`:
        have hcoeff_eq : ∀ k, ((polyMapSubring φ2 f hcov_R2).map iK).coeff k =
            (∏ g : G_grp, (Polynomial.X - Polynomial.C
              (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z))).coeff k := by
          intro k
          have hdiff_R2 : ∀ j, (Polynomial.C (f.coeff k) - prod_Y.coeff k).coeff j ∈ R2 := fun j => by
            rw [Polynomial.coeff_sub, Polynomial.coeff_C]
            exact R2.sub_mem (by split_ifs; exact hcov_R2 k; exact R2.zero_mem) (hprod_R2 k j)
          have hdiff_dvd : f ∣ Polynomial.C (f.coeff k) - prod_Y.coeff k := by
            rw [← AdjoinRoot.mk_eq_zero, map_sub]
            have h1 : AdjoinRoot.mk f (Polynomial.C (f.coeff k)) = (f.map (AdjoinRoot.of f)).coeff k := by
              rw [Polynomial.coeff_map]; rfl
            have h2 : AdjoinRoot.mk f (prod_Y.coeff k) =
                (∏ g : G_grp, (Polynomial.X - Polynomial.C (AdjoinRoot.mk f ((ratFuncModel M').polyToF galElems[(e_G.symm g).val])))).coeff k := by
              have hmap_prod : prod_Y.map (AdjoinRoot.mk f) =
                  ∏ g : G_grp, (Polynomial.X - Polynomial.C (AdjoinRoot.mk f ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))) := by
                dsimp only [prod_Y]; rw [Polynomial.map_prod]
                refine Finset.prod_congr rfl fun g _ => ?_
                rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
              rw [← hmap_prod, Polynomial.coeff_map]
            have hsplit_eq : f.map (AdjoinRoot.of f) =
                ∏ g : G_grp, (Polynomial.X - Polynomial.C (AdjoinRoot.mk f ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))) := by
              have hgal_sp : f.map (AdjoinRoot.of f) =
                  (galElems.map fun g => Polynomial.X - Polynomial.C (AdjoinRoot.mk f ((ratFuncModel M').polyToF g))).prod :=
                hwf.gal_splits
              rw [hgal_sp]
              symm
              rw [Finset.prod_equiv e_G.symm (s := Finset.univ) (t := Finset.univ)
                (g := fun i : Fin galElems.length =>
                  Polynomial.X - Polynomial.C (AdjoinRoot.mk f ((ratFuncModel M').polyToF galElems[i.val])))
                (by simp) (fun _ _ => rfl)]
              rw [← List.prod_ofFn]
              congr 1; apply List.ext_getElem (by simp)
              intro i h1 h2; simp
            rw [h1, h2, hsplit_eq, sub_self]
          have h0 := hdvd_spec _ hdiff_R2 hdiff_dvd
          -- Evaluate `((polyMapSubring φ2 (C (f.coeff k) - prod_Y.coeff k) hdiff_R2).map iK).eval z = 0`:
          have hmap_ev : ((polyMapSubring φ2 (Polynomial.C (f.coeff k) - prod_Y.coeff k) hdiff_R2).map iK).eval z =
              ((polyMapSubring φ2 f hcov_R2).map iK).coeff k -
              (∏ g : G_grp, (Polynomial.X - Polynomial.C
                (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z))).coeff k := by
            have hprod_ev : ((polyMapSubring φ2 (prod_Y.coeff k) (hprod_R2 k)).map iK).eval z =
                (∏ g : G_grp, (Polynomial.X - Polynomial.C
                  (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z))).coeff k := by
              -- Use `bivMapSubring` / induction on `Finset`:
              have hfin : ∀ (s : Finset G_grp) (hR : ∀ k j,
                  ((∏ g ∈ s, (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))).coeff k).coeff j ∈ R2),
                  ∀ k, ((polyMapSubring φ2 ((∏ g ∈ s, (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))).coeff k) (hR k)).map iK).eval z =
                    (∏ g ∈ s, (Polynomial.X - Polynomial.C
                      (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z))).coeff k := by
                intro s; induction s using Finset.induction_on with
                | empty =>
                    intro hR k
                    have h1 : polyMapSubring φ2 ((∏ g ∈ (∅ : Finset G_grp), (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))).coeff k) (hR k) =
                        if k = 0 then 1 else 0 := by
                      ext j; rw [polyMapSubring_coeff]
                      split_ifs with hk
                      · subst hk
                        rw [Polynomial.coeff_one]
                        split_ifs with hj
                        · have hsub : (⟨((∏ g ∈ (∅ : Finset G_grp), (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))).coeff 0).coeff j, hR 0 j⟩ : R2) = 1 :=
                            Subtype.ext (by simp [hj])
                          rw [hsub, map_one]
                        · have hsub : (⟨((∏ g ∈ (∅ : Finset G_grp), (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))).coeff 0).coeff j, hR 0 j⟩ : R2) = 0 :=
                            Subtype.ext (by simp [Polynomial.coeff_one, hj])
                          rw [hsub, map_zero]
                      · rw [Polynomial.coeff_zero]
                        have hsub : (⟨((∏ g ∈ (∅ : Finset G_grp), (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]))).coeff k).coeff j, hR k j⟩ : R2) = 0 :=
                          Subtype.ext (by simp [Polynomial.coeff_one, hk])
                        rw [hsub, map_zero]
                    rw [h1, Finset.prod_empty, Polynomial.coeff_one]
                    by_cases hk : k = 0
                    · subst hk; simp
                    · simp [hk, Ne.symm hk]
                | @insert g s hg ih =>
                    intro hR k
                    have hsR : ∀ k j, ((∏ g' ∈ s, (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g').val]))).coeff k).coeff j ∈ R2 := by
                      clear ih hR k hg; induction s using Finset.induction_on with
                      | empty =>
                          intro k j; rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs
                          · rw [Polynomial.coeff_one]; split_ifs <;> simp [R2.one_mem, R2.zero_mem]
                          · rw [Polynomial.coeff_zero]; exact R2.zero_mem
                      | @insert g' s' hg' ih' =>
                          intro k j; rw [Finset.prod_insert hg', Polynomial.coeff_mul]
                          change Polynomial.lcoeff (RatFunc F') j _ ∈ R2; rw [map_sum]
                          refine R2.sum_mem fun y _ => ?_
                          change (((Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g').val]) :
                            Polynomial (Polynomial (RatFunc F'))).coeff y.1) * _).coeff j ∈ R2
                          rw [Polynomial.coeff_mul]
                          refine R2.sum_mem fun u _ => R2.mul_mem ?_ (ih' y.2 u.2)
                          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
                          refine R2.sub_mem ?_ ?_
                          · split_ifs
                            · change (1 : Polynomial (RatFunc F')).coeff u.1 ∈ R2; rw [Polynomial.coeff_one]; split_ifs <;> simp [R2.one_mem, R2.zero_mem]
                            · change (0 : Polynomial (RatFunc F')).coeff u.1 ∈ R2; rw [Polynomial.coeff_zero]; exact R2.zero_mem
                          · split_ifs; exact hgal_R2 g' u.1; change (0 : Polynomial (RatFunc F')).coeff u.1 ∈ R2; rw [Polynomial.coeff_zero]; exact R2.zero_mem
                    have hlinR : ∀ k j, ((Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val])).coeff k).coeff j ∈ R2 := by
                      intro k j; rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
                      refine R2.sub_mem ?_ ?_
                      · split_ifs
                        · change (1 : Polynomial (RatFunc F')).coeff j ∈ R2; rw [Polynomial.coeff_one]; split_ifs <;> simp [R2.one_mem, R2.zero_mem]
                        · change (0 : Polynomial (RatFunc F')).coeff j ∈ R2; rw [Polynomial.coeff_zero]; exact R2.zero_mem
                      · split_ifs; exact hgal_R2 g j; change (0 : Polynomial (RatFunc F')).coeff j ∈ R2; rw [Polynomial.coeff_zero]; exact R2.zero_mem
                    set lin := Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val])
                    set rest := ∏ g' ∈ s, (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g').val]))
                    have hlin_rest_eq : (∏ g' ∈ insert g s, (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g').val]))) = lin * rest :=
                      Finset.prod_insert hg
                    have hlin_rest_R : ∀ j, ((lin * rest).coeff k).coeff j ∈ R2 := by
                      intro j; rw [← hlin_rest_eq]; exact hR k j
                    have hsum_map : polyMapSubring φ2 ((lin * rest).coeff k) hlin_rest_R =
                        ∑ y ∈ Finset.antidiagonal k,
                          polyMapSubring φ2 (lin.coeff y.1) (hlinR y.1) * polyMapSubring φ2 (rest.coeff y.2) (hsR y.2) := by
                      ext j; rw [polyMapSubring_coeff]; change _ = (Polynomial.lcoeff K j) _; rw [map_sum]
                      have h1 : ((lin * rest).coeff k).coeff j =
                          ∑ y ∈ Finset.antidiagonal k, (lin.coeff y.1 * rest.coeff y.2).coeff j := by
                        rw [Polynomial.coeff_mul]; change (Polynomial.lcoeff (RatFunc F') j) _ = _; rw [map_sum]; rfl
                      have h2 : (⟨((lin * rest).coeff k).coeff j, hlin_rest_R j⟩ : R2) =
                          ∑ y ∈ Finset.antidiagonal k, ⟨(lin.coeff y.1 * rest.coeff y.2).coeff j, by
                            rw [Polynomial.coeff_mul]; exact R2.sum_mem fun u _ => R2.mul_mem (hlinR y.1 u.1) (hsR y.2 u.2)⟩ := by
                        apply Subtype.ext; change ((lin * rest).coeff k).coeff j = _
                        rw [h1]; push_cast; rfl
                      rw [h2, map_sum]
                      refine Finset.sum_congr rfl fun y _ => ?_
                      change _ = (polyMapSubring φ2 (lin.coeff y.1) (hlinR y.1) * polyMapSubring φ2 (rest.coeff y.2) (hsR y.2)).coeff j
                      rw [← polyMapSubring_mul φ2 (hlinR y.1) (hsR y.2), polyMapSubring_coeff]
                    have hEq_k : polyMapSubring φ2 ((∏ g' ∈ insert g s, (Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g').val]))).coeff k) (hR k) =
                        polyMapSubring φ2 ((lin * rest).coeff k) hlin_rest_R := by
                      ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; apply Subtype.ext
                      exact congrArg (fun p : Polynomial (Polynomial (RatFunc F')) => (p.coeff k).coeff j) hlin_rest_eq
                    rw [hEq_k, hsum_map, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum,
                        Finset.prod_insert hg, Polynomial.coeff_mul]
                    refine Finset.sum_congr rfl fun y _ => ?_
                    rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.eval_mul, ih hsR y.2]
                    congr 1
                    have hlin_ev : polyMapSubring φ2 (lin.coeff y.1) (hlinR y.1) =
                        (if y.1 = 1 then 1 else 0) -
                        (if y.1 = 0 then polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g) else 0) := by
                      ext j; rw [polyMapSubring_coeff]
                      have hsub : (⟨(lin.coeff y.1).coeff j, hlinR y.1 j⟩ : R2) =
                          (if y.1 = 1 then if j = 0 then 1 else 0 else 0) -
                          (if y.1 = 0 then ⟨((ratFuncModel M').polyToF galElems[(e_G.symm g).val]).coeff j, hgal_R2 g j⟩ else 0) := by
                        apply Subtype.ext; dsimp only [lin]
                        change ((Polynomial.X - Polynomial.C ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) :
                          Polynomial (Polynomial (RatFunc F'))).coeff y.1).coeff j = _
                        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_sub]
                        by_cases h1y : y.1 = 1
                        · by_cases h0j : j = 0
                          · simp [h1y, h0j, Polynomial.coeff_one]
                          · simp [h1y, h0j, Polynomial.coeff_one, Ne.symm h0j]
                        · by_cases h0y : y.1 = 0
                          · simp [h1y, h0y]
                          · simp [h1y, h0y, Ne.symm h1y]
                      rw [hsub, map_sub, Polynomial.coeff_sub]
                      by_cases h1y : y.1 = 1
                      · by_cases h0j : j = 0
                        · simp [h1y, h0j, Polynomial.coeff_one]
                        · simp [h1y, h0j, Polynomial.coeff_one, Ne.symm h0j]
                      · by_cases h0y : y.1 = 0
                        · simp [h1y, h0y, polyMapSubring_coeff]
                        · simp [h1y, h0y]
                    rw [hlin_ev, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
                    by_cases h1y : y.1 = 1
                    · simp [h1y]
                    · by_cases h0y : y.1 = 0
                      · simp [h1y, h0y]
                      · simp [h1y, h0y, Ne.symm h1y]
              exact hfin Finset.univ hprod_R2 k
            have hmap_sub : polyMapSubring φ2 (Polynomial.C (f.coeff k) - prod_Y.coeff k) hdiff_R2 =
                Polynomial.C (φ2 ⟨f.coeff k, hcov_R2 k⟩) - polyMapSubring φ2 (prod_Y.coeff k) (hprod_R2 k) := by
              ext j; rw [polyMapSubring_coeff]
              have h1 : (⟨(Polynomial.C (f.coeff k) - prod_Y.coeff k).coeff j, hdiff_R2 j⟩ : R2) =
                  (if j = 0 then ⟨f.coeff k, hcov_R2 k⟩ else 0) - ⟨(prod_Y.coeff k).coeff j, hprod_R2 k j⟩ := by
                apply Subtype.ext; change (Polynomial.C (f.coeff k) - prod_Y.coeff k).coeff j = _
                rw [Polynomial.coeff_sub, Polynomial.coeff_C]; split_ifs <;> simp
              rw [h1, map_sub, Polynomial.coeff_sub, Polynomial.coeff_C, polyMapSubring_coeff]; split_ifs <;> simp
            rw [hmap_sub, Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C, hprod_ev]
            congr 1; rw [Polynomial.coeff_map, polyMapSubring_coeff]
          rw [hmap_ev, sub_eq_zero] at h0; exact h0
        ext k; exact hcoeff_eq k
      have hsep_Ω : ((polyMapSubring φ2 f hcov_R2).map iK).Separable := hsep.map
      rw [hsplit_z] at hsep_Ω
      intro g₁ g₂ heq
      dsimp only at heq
      by_contra hne
      let r1 := ((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g₁).val]) (hgal_R2 g₁)).map iK).eval z
      have hdvd2 : (Polynomial.X - Polynomial.C r1) ^ 2 ∣
          ∏ g : G_grp, (Polynomial.X - Polynomial.C (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z)) := by
        rw [sq]
        have h1 : (Finset.univ : Finset G_grp) = insert g₁ (insert g₂ ((Finset.univ.erase g₁).erase g₂)) := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
          by_cases hx1 : x = g₁
          · exact Or.inl hx1
          · by_cases hx2 : x = g₂
            · exact Or.inr (Or.inl hx2)
            · exact Or.inr (Or.inr ⟨hx2, hx1, trivial⟩)
        have hnot1 : g₁ ∉ insert g₂ ((Finset.univ.erase g₁).erase g₂) := by
          simp only [Finset.mem_insert, Finset.mem_erase]; push Not
          exact ⟨hne, fun _ h => absurd rfl h⟩
        have hnot2 : g₂ ∉ (Finset.univ.erase g₁).erase g₂ := Finset.notMem_erase g₂ _
        rw [h1, Finset.prod_insert hnot1, Finset.prod_insert hnot2, ← mul_assoc]
        change (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r1) ∣
          (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C _) * _
        rw [show ((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g₂).val]) (hgal_R2 g₂)).map iK).eval z = r1 from heq.symm]
        exact dvd_mul_right _ _
      have hroot : (∏ g : G_grp, (Polynomial.X - Polynomial.C (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z))).IsRoot r1 := by
        obtain ⟨u, hu⟩ := hdvd2; rw [hu]; simp [Polynomial.IsRoot]
      have hdroot : (Polynomial.derivative (∏ g : G_grp, (Polynomial.X - Polynomial.C (((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) (hgal_R2 g)).map iK).eval z)))).IsRoot r1 := by
        obtain ⟨u, hu⟩ := hdvd2; rw [hu, Polynomial.derivative_mul, Polynomial.derivative_pow, sq]; simp [Polynomial.IsRoot]
      exact not_isRoot_deriv_of_sep hsep_Ω hroot hdroot
  -- 13. Verify `hf1_fiber` and `hcoset` for `f₁ = bivMapSubring ψ (ML0.bivToF G1) hG1_RL`!
  -- First show `f₁` divides `Fmon_K.map iK` and for every `g : G_grp`, `G1` acted on by `g` maps via `P_gal g`!
  have hFmonL_ψ_eq_K : bivMapSubring ψ (ML0.bivToF FmonL) hFmonL_RL =
      Fmon_K.map (Polynomial.mapRingHom iK) := by
    ext j k
    rw [bivMapSubring_coeff, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, bivMapSubring_coeff]
    have hcoeff_L : ((ML0.bivToF FmonL).coeff j).coeff k =
        AdjoinRoot.of m (((M'.bivToF FmonK).coeff j).coeff k) := by
      rw [hFmonL_eq, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    obtain ⟨hbase_mem, hbase_eq⟩ :=
      adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp (((M'.bivToF FmonK).coeff j).coeff k) (hFmonK_R' j k)
    have hsub : (⟨((ML0.bivToF FmonL).coeff j).coeff k, hFmonL_RL j k⟩ : R_L) =
        ⟨AdjoinRoot.of m (((M'.bivToF FmonK).coeff j).coeff k), hbase_mem⟩ := Subtype.ext hcoeff_L
    rw [hsub, hbase_eq]; rfl
  -- Helper: for any `G ∈ gs.geomFactors`, `bivMapSubring ψ (ML0.bivToF G)` divides `Fmon_K.map (mapRingHom iK)`!
  have hG_dvd_Fmon_Ω : ∀ G (hG : G ∈ gs.geomFactors),
      bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG) ∣ Fmon_K.map (Polynomial.mapRingHom iK) := by
    intro G hG
    rw [← hFmonL_ψ_eq_K]
    -- `ML0.bivToF FmonL = (gs.geomFactors.map ML0.bivToF).prod`!
    have hprod_eq : (gs.geomFactors.map ML0.bivToF).prod = ML0.bivToF FmonL := hgf_spec.2
    have hprod_biv : (gs.geomFactors.attach.map fun ⟨G0, hG0⟩ => bivMapSubring ψ (ML0.bivToF G0) (hgf_RL G0 hG0)).prod =
        bivMapSubring ψ (ML0.bivToF FmonL) hFmonL_RL := by
      have haux : ∀ (l : List (Poly (Poly (Poly (s'.Elem α₀)))))
          (hl : ∀ G0 ∈ l, ∀ j k, ((ML0.bivToF G0).coeff j).coeff k ∈ R_L)
          (hpr : ∀ j k, ((l.map ML0.bivToF).prod.coeff j).coeff k ∈ R_L),
          (l.attach.map fun ⟨G0, hG0⟩ => bivMapSubring ψ (ML0.bivToF G0) (hl G0 hG0)).prod =
            bivMapSubring ψ (l.map ML0.bivToF).prod hpr := by
        intro l; induction l with
        | nil =>
            intro _ h1; simp only [List.attach_nil, List.map_nil, List.prod_nil]
            ext j k; rw [bivMapSubring_coeff, Polynomial.coeff_one]; split_ifs with hj
            · subst hj; rw [Polynomial.coeff_one]; split_ifs with hk
              · subst hk; have : (⟨((1 : Polynomial (Polynomial (AdjoinRoot m))).coeff 0).coeff 0, h1 0 0⟩ : R_L) = 1 := Subtype.ext (by simp)
                rw [this, map_one]
              · have : (⟨((1 : Polynomial (Polynomial (AdjoinRoot m))).coeff 0).coeff k, h1 0 k⟩ : R_L) = 0 := Subtype.ext (by simp [Polynomial.coeff_one, hk])
                rw [this, map_zero]
            · rw [Polynomial.coeff_zero]; have : (⟨((1 : Polynomial (Polynomial (AdjoinRoot m))).coeff j).coeff k, h1 j k⟩ : R_L) = 0 := Subtype.ext (by simp [Polynomial.coeff_one, hj])
              rw [this, map_zero]
        | cons G0 tl ih =>
            intro hl hpr
            have hG0 := hl G0 (List.mem_cons_self ..)
            have htl : ∀ G' ∈ tl, ∀ j k, ((ML0.bivToF G').coeff j).coeff k ∈ R_L := fun G' hG' => hl G' (List.mem_cons_of_mem _ hG')
            have htlR : ∀ j k, ((tl.map ML0.bivToF).prod.coeff j).coeff k ∈ R_L := by
              have hprod_R : ∀ (l' : List (Poly (Poly (Poly (s'.Elem α₀))))),
                  (∀ G' ∈ l', ∀ j k, ((ML0.bivToF G').coeff j).coeff k ∈ R_L) →
                  ∀ j k, ((l'.map ML0.bivToF).prod.coeff j).coeff k ∈ R_L := by
                intro l'; induction l' with
                | nil =>
                    intro _ j k; simp only [List.map_nil, List.prod_nil, Polynomial.coeff_one]; split_ifs
                    · rw [Polynomial.coeff_one]; split_ifs <;> simp [R_L.one_mem, R_L.zero_mem]
                    · rw [Polynomial.coeff_zero]; exact R_L.zero_mem
                | cons g t ih2 =>
                    intro hlt' j k; simp only [List.map_cons, List.prod_cons, Polynomial.coeff_mul]
                    change Polynomial.lcoeff (AdjoinRoot m) k _ ∈ R_L; rw [map_sum]
                    refine R_L.sum_mem fun y _ => ?_
                    change ((ML0.bivToF g).coeff y.1 * _).coeff k ∈ R_L; rw [Polynomial.coeff_mul]
                    exact R_L.sum_mem fun z _ => R_L.mul_mem (hlt' g (List.mem_cons_self ..) y.1 z.1)
                      (ih2 (fun g' hg' => hlt' g' (List.mem_cons_of_mem _ hg')) y.2 z.2)
              exact hprod_R tl htl
            have hcons : ((G0 :: tl).attach.map fun ⟨x, hx⟩ => bivMapSubring ψ (ML0.bivToF x) (hl x hx)) =
                bivMapSubring ψ (ML0.bivToF G0) hG0 :: (tl.attach.map fun ⟨x, hx⟩ => bivMapSubring ψ (ML0.bivToF x) (htl x hx)) := by
              simp [List.attach_cons, List.map_map]
            rw [hcons, List.prod_cons, ih htl htlR, ← bivMapSubring_mul ψ hG0 htlR]
            · ext j k; rw [bivMapSubring_coeff, bivMapSubring_coeff]; congr 1
            · exact hpr
      have hpr : ∀ j k, ((gs.geomFactors.map ML0.bivToF).prod.coeff j).coeff k ∈ R_L := hprod_eq ▸ hFmonL_RL
      rw [haux gs.geomFactors hgf_RL hpr]
      ext j k; rw [bivMapSubring_coeff, bivMapSubring_coeff]
      congr 1; apply Subtype.ext; change ((gs.geomFactors.map ML0.bivToF).prod.coeff j).coeff k = _; rw [hprod_eq]
    rw [← hprod_biv]
    exact List.dvd_prod (List.mem_map.mpr ⟨⟨G, hG⟩, List.mem_attach _ _, rfl⟩)
  -- Helper: `actG g G` specializes to `P_gal g`!
  have hact_spec_x0 : ∀ (g : G_grp) (G : Poly (Poly (Poly (s'.Elem α₀)))) (hG : G ∈ gs.geomFactors)
      (hactG_RL : ∀ j k, ((actG g (ML0.bivToF G)).coeff j).coeff k ∈ R_L)
      (x₀ : K), D_bad.eval x₀ ≠ 0 → cGal_K.eval x₀ ≠ 0 →
      ∀ (b : Ω), evalXY (bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG)) (iK x₀) b = 0 →
      evalXY (bivMapSubring ψ (actG g (ML0.bivToF G)) hactG_RL) (iK x₀)
        (evalXY (P_gal g) (iK x₀) b / iK (cGal_K.eval x₀)) = 0 := by
    intro g G hG hactG_RL x₀ hDb hcG b hb
    obtain ⟨hDx0, _, _, _⟩ := hD_bad_unpack x₀ hDb
    have hγ_mem : galElems[(e_G.symm g).val] ∈ galElems := List.getElem_mem _
    have hγ_deg : ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]).natDegree ≤ df := by
      have hdf_f : df = f.natDegree := hdf_eq
      rcases (hwf.gal_valid _ hγ_mem).2 with h0 | hlt
      · have h0' : (ratFuncModel M').polyToF galElems[(e_G.symm g).val] = 0 := h0
        rw [h0', Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have hlt' : ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]).natDegree < f.natDegree := hlt
        omega
    obtain ⟨P_F', hP_R', _, _, hP_comp_F'⟩ := buildPgal_subring M' D hD_v hD_ne hD_R' df galElems
      (fun γ hγ => (hwf.gal_valid γ hγ).1) hgal_num_den_R' galElems[(e_G.symm g).val] hγ_mem hγ_deg
    let P_L0 : Polynomial (Polynomial (AdjoinRoot m)) := P_F'.map (Polynomial.mapRingHom (AdjoinRoot.of m))
    let c_L0 : Polynomial (AdjoinRoot m) := (M'.polyToF cGal).map (AdjoinRoot.of m)
    have hP_L0_RL : ∀ j k, (P_L0.coeff j).coeff k ∈ R_L := fun j k => by
      dsimp only [P_L0]; rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      exact (adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp _ (hP_R' j k)).1
    have hc_L0_RL : ∀ k, c_L0.coeff k ∈ R_L := fun k => by
      dsimp only [c_L0]; rw [Polynomial.coeff_map]
      exact (adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp _ (hcGal_R' k)).1
    have hc_L0_ne : c_L0 ≠ 0 := fun h0 => hcGal_ne (Polynomial.map_injective (AdjoinRoot.of m)
      (AdjoinRoot.of m).injective (h0.trans (Polynomial.map_zero _).symm))
    -- Show `P_L0^ψ(iK x₀, b) / iK(cGal_K(x₀)) = P_gal g(iK x₀, b) / iK(cGal_K(x₀))`:
    have hP_eq_at_x0 : evalXY (bivMapSubring ψ P_L0 hP_L0_RL) (iK x₀) b / iK (cGal_K.eval x₀) =
        evalXY (P_gal g) (iK x₀) b / iK (cGal_K.eval x₀) := by
      rw [(hgood_x0_props x₀ hDb hcG).choose_spec.choose_spec.2.2 g b]
      set R2 := ratFuncSpecSubring φ' x₀
      set φ2 := ratFuncSpecHom φ' x₀
      set hgal_R2 := (hgood_x0_props x₀ hDb hcG).choose_spec.choose
      set γ := (ratFuncModel M').polyToF galElems[(e_G.symm g).val]
      have hP_L0_ψ : bivMapSubring ψ P_L0 hP_L0_RL = (bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK) := by
        ext j k; rw [bivMapSubring_coeff]
        conv_rhs => rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, bivMapSubring_coeff]
        obtain ⟨hm, he⟩ := adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp _ (hP_R' j k)
        have hsub : (⟨(P_L0.coeff j).coeff k, hP_L0_RL j k⟩ : R_L) = ⟨AdjoinRoot.of m ((P_F'.coeff j).coeff k), hm⟩ := by
          apply Subtype.ext; dsimp only [P_L0]; rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
        rw [hsub, he]; rfl
      rw [hP_L0_ψ]
      -- Specialize `hP_comp_F'` via `φ2`:
      have hP_comp_j : ∀ j, ((Polynomial.C (polyToRF F' (M'.polyToF cGal))⁻¹ * P_F'.map (polyToRF F')).comp
          (Polynomial.C (polyToRF F' (M'.polyToF D)) * Polynomial.X)).coeff j =
          polyToRF F' (M'.polyToF D) * γ.coeff j := fun j => by
        rw [hP_comp_F', Polynomial.coeff_C_mul]
      have hDx0_Ω : iK (D_K.eval x₀) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx0
      have hcG_Ω : iK (cGal_K.eval x₀) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hcG
      -- Evaluate `evalXY ((bivMapSubring φ' P_F' hP_R').map (mapRingHom iK)) (iK x₀) b`:
      rw [evalXY_eq_eval_map]
      conv_lhs => arg 1; rw [Polynomial.eval_eq_sum_range]
      conv_rhs => arg 2; rw [Polynomial.eval_eq_sum_range]
      have hLHS_eq : ∑ j ∈ Finset.range ((((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).natDegree + 1),
          (((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).coeff j * b ^ j / iK (cGal_K.eval x₀) =
          iK (D_K.eval x₀) * ∑ j ∈ Finset.range (((polyMapSubring φ2 γ (hgal_R2 g)).map iK).natDegree + 1),
            ((polyMapSubring φ2 γ (hgal_R2 g)).map iK).coeff j * (b / iK (D_K.eval x₀)) ^ j := by
        -- Compare coefficient by coefficient using `hP_comp_j`!
        have hcoeff_match : ∀ j,
            (((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).coeff j / iK (cGal_K.eval x₀) *
              (iK (D_K.eval x₀)) ^ j =
            iK (D_K.eval x₀) * ((polyMapSubring φ2 γ (hgal_R2 g)).map iK).coeff j := by
          intro j
          have h1 := hP_comp_j j
          rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map] at h1
          have h2 : polyToRF F' (M'.polyToF D) * γ.coeff j =
              polyToRF F' (P_F'.coeff j * (M'.polyToF D) ^ j) / polyToRF F' (M'.polyToF cGal) := by
            rw [← h1, map_mul, map_pow, inv_mul_eq_div]; ring
          have hpow_R' : ∀ e k, ((M'.polyToF D) ^ e).coeff k ∈ R' := by
            intro e; induction e with
            | zero => intro k; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
            | succ e ih => intro k; rw [pow_succ, Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (ih y.1) (hD_R' y.2)
          have hpow_map : ∀ e, polyMapSubring φ' ((M'.polyToF D) ^ e) (hpow_R' e) = D_K ^ e := by
            intro e; induction e with
            | zero => simp [polyMapSubring_one]
            | succ e ih =>
                have h3 : polyMapSubring φ' ((M'.polyToF D) ^ (e + 1)) (hpow_R' (e + 1)) =
                    polyMapSubring φ' ((M'.polyToF D) ^ e) (hpow_R' e) * D_K := by
                  rw [← polyMapSubring_mul φ' (hpow_R' e) hD_R']
                  ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
                rw [h3, ih, pow_succ]
          have hnum_R : ∀ k, (P_F'.coeff j * (M'.polyToF D) ^ j).coeff k ∈ R' := fun k => by
            rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hP_R' j y.1) (hpow_R' j y.2)
          obtain ⟨hdiv_mem, hdiv_eq⟩ := ratFuncSpecHom_div φ' x₀ hnum_R hcGal_R' hcG
          have hD_mem : polyToRF F' (M'.polyToF D) ∈ R2 :=
            ⟨M'.polyToF D, 1, hD_R', fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem],
              by rw [polyMapSubring_one, Polynomial.eval_one]; exact one_ne_zero, by simp⟩
          have hD_φ2 : φ2 ⟨polyToRF F' (M'.polyToF D), hD_mem⟩ = D_K.eval x₀ := by
            obtain ⟨hm, he⟩ := ratFuncSpecHom_div φ' x₀ hD_R' (fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem])
              (by rw [polyMapSubring_one, Polynomial.eval_one]; exact one_ne_zero)
            have hsub : (⟨polyToRF F' (M'.polyToF D), hD_mem⟩ : R2) = ⟨_, hm⟩ := Subtype.ext (by simp)
            rw [hsub, he, polyMapSubring_one, Polynomial.eval_one, div_one]
          have hprod_eq : (⟨polyToRF F' (M'.polyToF D), hD_mem⟩ : R2) * ⟨γ.coeff j, hgal_R2 g j⟩ = ⟨_, hdiv_mem⟩ :=
            Subtype.ext h2
          have hφ2_eq := congrArg (fun x => iK (φ2 x)) hprod_eq
          rw [map_mul, map_mul, hD_φ2, hdiv_eq, polyMapSubring_mul φ' (hP_R' j) (hpow_R' j), hpow_map,
              Polynomial.eval_mul, Polynomial.eval_pow, map_div₀, map_mul, map_pow] at hφ2_eq
          rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
              Polynomial.eval_map_apply, Polynomial.coeff_map, polyMapSubring_coeff]
          have hPF_j : (bivMapSubring φ' P_F' hP_R').coeff j = polyMapSubring φ' (P_F'.coeff j) (hP_R' j) := by
            ext k; rw [bivMapSubring_coeff, polyMapSubring_coeff]
          dsimp only [cGal_K]
          rw [hPF_j, div_mul_eq_mul_div, ← hφ2_eq]
        let Nmax := max (((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).natDegree
          (((polyMapSubring φ2 γ (hgal_R2 g)).map iK).natDegree) + 1
        have hL : ∑ j ∈ Finset.range ((((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).natDegree + 1),
            (((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).coeff j * b ^ j / iK (cGal_K.eval x₀) =
            ∑ j ∈ Finset.range Nmax,
              (((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).coeff j * b ^ j / iK (cGal_K.eval x₀) := by
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun j _ hjnot => ?_
          have hgt : (((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).natDegree < j := by
            simp only [Finset.mem_range] at hjnot; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_div]
        have hR : ∑ j ∈ Finset.range (((polyMapSubring φ2 γ (hgal_R2 g)).map iK).natDegree + 1),
            ((polyMapSubring φ2 γ (hgal_R2 g)).map iK).coeff j * (b / iK (D_K.eval x₀)) ^ j =
            ∑ j ∈ Finset.range Nmax, ((polyMapSubring φ2 γ (hgal_R2 g)).map iK).coeff j * (b / iK (D_K.eval x₀)) ^ j := by
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) fun j _ hjnot => ?_
          have hgt : ((polyMapSubring φ2 γ (hgal_R2 g)).map iK).natDegree < j := by
            simp only [Finset.mem_range] at hjnot; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
        rw [hL, hR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm := hcoeff_match j
        rw [div_pow]
        have hpow_ne : (iK (D_K.eval x₀)) ^ j ≠ 0 := pow_ne_zero j hDx0_Ω
        calc (((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).coeff j * b ^ j / iK (cGal_K.eval x₀)
            = ((((bivMapSubring φ' P_F' hP_R').map (Polynomial.mapRingHom iK)).map (Polynomial.evalRingHom (iK x₀))).coeff j / iK (cGal_K.eval x₀) * (iK (D_K.eval x₀)) ^ j) *
                (b ^ j / (iK (D_K.eval x₀)) ^ j) := by field_simp [hpow_ne, hcG_Ω]
          _ = iK (D_K.eval x₀) * (((polyMapSubring φ2 γ (hgal_R2 g)).map iK).coeff j * (b ^ j / (iK (D_K.eval x₀)) ^ j)) := by rw [hm]; ring
      rw [Finset.sum_div]
      exact hLHS_eq
    rw [← hP_eq_at_x0]
    have hdvd_L0 : (ML0.bivToF G).map (polyToRF (AdjoinRoot m)) ∣
        ((actG g (ML0.bivToF G)).map (polyToRF (AdjoinRoot m))).comp
          (Polynomial.C (polyToRF (AdjoinRoot m) c_L0)⁻¹ * P_L0.map (polyToRF (AdjoinRoot m))) := by
      let RF_L0 := RatFunc (AdjoinRoot m)
      let Ω_X := AlgebraicClosure RF_L0
      let i_X := algebraMap RF_L0 Ω_X
      set G_rf := (ML0.bivToF G).map (polyToRF (AdjoinRoot m))
      set RHS := ((actG g (ML0.bivToF G)).map (polyToRF (AdjoinRoot m))).comp
        (Polynomial.C (polyToRF (AdjoinRoot m) c_L0)⁻¹ * P_L0.map (polyToRF (AdjoinRoot m)))
      have hG_rf_mon : G_rf.Monic := (hgf_spec.1 G hG).2.1.map _
      have hG_rf_sep : G_rf.Separable := by
        have hDrf : polyToRF F' (M'.polyToF D) ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hD_ne
        have hFmonK_sep : ((M'.bivToF FmonK).map (polyToRF F')).Separable := by
          have h1 : (Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) * f).Separable := by
            obtain ⟨a1, b1, hab⟩ := hwf.cover_sep
            have hcne : (polyToRF F' (M'.polyToF D)) ^ df ≠ 0 := pow_ne_zero df hDrf
            refine ⟨Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ * a1,
                    Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ * b1, ?_⟩
            rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
            have hcu : Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ *
                Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) = (1 : Polynomial (RatFunc F')) := by
              rw [← Polynomial.C_mul, inv_mul_cancel₀ hcne, Polynomial.C_1]
            have hab' : a1 * f + b1 * Polynomial.derivative f = 1 := hab
            calc _ = (Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ *
                      Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)) * (a1 * f + b1 * Polynomial.derivative f) := by ring
              _ = 1 := by rw [hcu, one_mul, hab']
          rw [← hFmonK_scale] at h1
          set cD := Polynomial.C (polyToRF F' (M'.polyToF D))
          set cDi := Polynomial.C (polyToRF F' (M'.polyToF D))⁻¹
          have hcu : cD * cDi = (1 : Polynomial (RatFunc F')) := by
            dsimp only [cD, cDi]; rw [← Polynomial.C_mul, mul_inv_cancel₀ hDrf, Polynomial.C_1]
          have heq : (M'.bivToF FmonK).map (polyToRF F') =
              (((M'.bivToF FmonK).map (polyToRF F')).comp (cD * Polynomial.X)).comp (cDi * Polynomial.X) := by
            rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
                ← mul_assoc, hcu, one_mul, Polynomial.comp_X]
          rw [heq]; obtain ⟨a1, b1, hab⟩ := h1
          refine ⟨a1.comp (cDi * Polynomial.X), cD * b1.comp (cDi * Polynomial.X), ?_⟩
          rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
              Polynomial.derivative_X, mul_one]
          have hcomp1 := congrArg (fun r => r.comp (cDi * Polynomial.X)) hab
          rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.one_comp] at hcomp1
          calc _ = a1.comp (cDi * Polynomial.X) * (((M'.bivToF FmonK).map (polyToRF F')).comp (cD * Polynomial.X)).comp (cDi * Polynomial.X) +
                   b1.comp (cDi * Polynomial.X) * (Polynomial.derivative (((M'.bivToF FmonK).map (polyToRF F')).comp (cD * Polynomial.X))).comp (cDi * Polynomial.X) * (cD * cDi) := by ring
            _ = 1 := by rw [hcu, mul_one]; exact hcomp1
        have hFmonL_sep : ((ML0.bivToF FmonL).map (polyToRF (AdjoinRoot m))).Separable := by
          have hlift : (ML0.bivToF FmonL).map (polyToRF (AdjoinRoot m)) =
              ((M'.bivToF FmonK).map (polyToRF F')).map (ratFuncMapRingHom (AdjoinRoot.of m)) := by
            ext j
            rw [hFmonL_eq, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
                Polynomial.coeff_map, Polynomial.coeff_map, ratFuncMapRingHom_polyToRF]
          rw [hlift]; exact hFmonK_sep.map
        have hdvd : G_rf ∣ (ML0.bivToF FmonL).map (polyToRF (AdjoinRoot m)) := by
          obtain ⟨Q, hQ⟩ := List.dvd_prod (List.mem_map_of_mem (f := ML0.bivToF) hG)
          rw [hgf_spec.2] at hQ
          exact ⟨Q.map (polyToRF (AdjoinRoot m)), by rw [hQ, Polynomial.map_mul]⟩
        exact hFmonL_sep.of_dvd hdvd
      have hroot_imp : ∀ w : Ω_X, (G_rf.map i_X).eval w = 0 → (RHS.map i_X).eval w = 0 := by
        intro w hw
        have hg_root : g (AdjoinRoot.root f) = AdjoinRoot.mk f ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) := by
          have h := heG_root (e_G.symm g)
          rw [e_G.apply_symm_apply] at h
          exact h
        have h1 := hact_root g (ML0.bivToF G) (List.mem_map_of_mem hG)
          ((ratFuncModel M').polyToF galElems[(e_G.symm g).val]) hg_root Ω_X i_X w hw
        have hP_eval : ((Polynomial.C (polyToRF (AdjoinRoot m) c_L0)⁻¹ * P_L0.map (polyToRF (AdjoinRoot m))).map i_X).eval w =
            i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))) *
              ((((ratFuncModel M').polyToF galElems[(e_G.symm g).val]).map (i_X.comp (ratFuncMapRingHom (AdjoinRoot.of m)))).eval
                (w / i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))))) := by
          have hD_L0_ne : polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m)) ≠ 0 :=
            mt (polyToRF_eq_zero_iff _).mp (fun h0 => hD_ne (Polynomial.map_injective (AdjoinRoot.of m) (AdjoinRoot.of m).injective (h0.trans (Polynomial.map_zero _).symm)))
          have hD_iX_ne : i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))) ≠ 0 :=
            mt (map_eq_zero_iff i_X i_X.injective).mp hD_L0_ne
          have hcomp_L0 : (Polynomial.C (polyToRF (AdjoinRoot m) c_L0)⁻¹ * P_L0.map (polyToRF (AdjoinRoot m))).comp
              (Polynomial.C (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))) * Polynomial.X) =
              Polynomial.C (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))) *
                (((ratFuncModel M').polyToF galElems[(e_G.symm g).val]).map (ratFuncMapRingHom (AdjoinRoot.of m))) := by
            have hmap := congrArg (Polynomial.map (ratFuncMapRingHom (AdjoinRoot.of m))) hP_comp_F'
            rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
                Polynomial.map_X, map_inv₀, ratFuncMapRingHom_polyToRF, ratFuncMapRingHom_polyToRF,
                Polynomial.map_mul, Polynomial.map_C, ratFuncMapRingHom_polyToRF,
                Polynomial.map_map] at hmap
            have hP_map : P_F'.map ((ratFuncMapRingHom (AdjoinRoot.of m)).comp (polyToRF F')) =
                P_L0.map (polyToRF (AdjoinRoot m)) := by
              dsimp only [P_L0]; rw [Polynomial.map_map]
              congr 1; apply RingHom.ext; intro p
              simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, ratFuncMapRingHom_polyToRF]
            rw [hP_map] at hmap; exact hmap
          have hev := congrArg (fun p => (p.map i_X).eval (w / i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))))) hcomp_L0
          rw [Polynomial.map_comp, Polynomial.eval_comp] at hev
          have harg : ((Polynomial.C (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))) * Polynomial.X).map i_X).eval
              (w / i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m)))) = w := by
            rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_div_cancel₀ _ hD_iX_ne]
          rw [harg] at hev
          conv_rhs at hev => rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.map_map]
          exact hev
        rw [Polynomial.map_comp, Polynomial.eval_comp, hP_eval]; exact h1
      rw [← Polynomial.map_dvd_map' i_X]
      have hG_iX_sep : (G_rf.map i_X).Separable := hG_rf_sep.map
      have hG_iX_splits : (G_rf.map i_X).Splits := IsAlgClosed.splits _
      have hG_iX_eq : G_rf.map i_X = ((G_rf.map i_X).roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
        hG_iX_splits.eq_prod_roots_of_monic (hG_rf_mon.map i_X)
      rw [hG_iX_eq]
      have hnd : (G_rf.map i_X).roots.Nodup := Polynomial.nodup_roots hG_iX_sep
      have hms_dvd : ∀ (s : Multiset Ω_X), s.Nodup →
          (∀ r ∈ s, Polynomial.X - Polynomial.C r ∣ RHS.map i_X) →
          (s.map fun r => Polynomial.X - Polynomial.C r).prod ∣ RHS.map i_X := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _ _; simp
        | cons r t ih =>
            intro hnd_rt hall
            rw [Multiset.nodup_cons] at hnd_rt
            rw [Multiset.map_cons, Multiset.prod_cons]
            have hr_dvd := hall r (Multiset.mem_cons_self r t)
            have ht_dvd := ih hnd_rt.2 fun x hx => hall x (Multiset.mem_cons_of_mem hx)
            have hcop : IsCoprime (Polynomial.X - Polynomial.C r) (t.map fun x => Polynomial.X - Polynomial.C x).prod := by
              rw [(Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd]
              intro hdvd
              have h0 : ((t.map fun x => Polynomial.X - Polynomial.C x).prod).eval r = 0 :=
                Polynomial.dvd_iff_isRoot.mp hdvd
              rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
              obtain ⟨p, hp, hp0⟩ := h0
              obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp
              simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
              exact hnd_rt.1 (hp0 ▸ hx)
            exact hcop.mul_dvd hr_dvd ht_dvd
      exact hms_dvd _ hnd fun r hr => Polynomial.dvd_iff_isRoot.mpr (hroot_imp r (Polynomial.isRoot_of_mem_roots hr))
    -- Apply `biv_monic_div_comp_spec` with `ψ : R_L →+* Ω`!
    have hc_L0_ψ : polyMapSubring ψ c_L0 hc_L0_RL = cGal_K.map iK := by
      ext k; rw [polyMapSubring_coeff]
      conv_rhs => dsimp only [cGal_K]; rw [Polynomial.coeff_map, polyMapSubring_coeff]
      obtain ⟨hm, he⟩ := adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp _ (hcGal_R' k)
      have hsub : (⟨c_L0.coeff k, hc_L0_RL k⟩ : R_L) = ⟨AdjoinRoot.of m ((M'.polyToF cGal).coeff k), hm⟩ := by
        apply Subtype.ext; dsimp only [c_L0]; rw [Polynomial.coeff_map]
      rw [hsub, he]; rfl
    have hc_L0_ψ_ne : polyMapSubring ψ c_L0 hc_L0_RL ≠ 0 := by
      rw [hc_L0_ψ]
      exact fun h0 => hcGal_K_ne (Polynomial.map_injective iK iK.injective (h0.trans (Polynomial.map_zero _).symm))
    have hdiv_Ω := (biv_monic_div_comp_spec ψ (hgf_RL G hG) (hgf_spec.1 G hG).2.1 hactG_RL hP_L0_RL hc_L0_RL
      hc_L0_ne hdvd_L0).1 hc_L0_ψ_ne
    -- Specialize `hdiv_Ω` at `X = iK x₀` and `Z = b`!
    obtain ⟨Q_Ω, hQ_Ω⟩ := hdiv_Ω
    -- Evaluate both sides at `iK x₀` and `b` using `ratFuncSpecHom (⊤ : Subring Ω).subtype (iK x₀)`!
    let R_x0 := ratFuncSpecSubring (⊤ : Subring Ω).subtype (iK x₀)
    let ev_x0 := ratFuncSpecHom (⊤ : Subring Ω).subtype (iK x₀)
    have htop : ∀ r : Polynomial Ω, polyMapSubring (⊤ : Subring Ω).subtype r (fun _ => Subring.mem_top _) = r := fun r => by
      ext k; rw [polyMapSubring_coeff]; rfl
    have hpoly_reg : ∀ r : Polynomial Ω, ∃ hm : polyToRF Ω r ∈ R_x0,
        ev_x0 ⟨polyToRF Ω r, hm⟩ = r.eval (iK x₀) := fun r => by
      obtain ⟨hm, he⟩ := ratFuncSpecHom_div (⊤ : Subring Ω).subtype (iK x₀)
        (p := r) (q := 1) (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
        (by rw [htop, Polynomial.eval_one]; exact one_ne_zero)
      have hdiv1 : polyToRF Ω r / polyToRF Ω 1 = polyToRF Ω r := by rw [map_one, div_one]
      refine ⟨hdiv1 ▸ hm, ?_⟩
      have hsub : (⟨polyToRF Ω r, hdiv1 ▸ hm⟩ : R_x0) = ⟨polyToRF Ω r / polyToRF Ω 1, hm⟩ :=
        Subtype.ext hdiv1.symm
      rw [hsub, he, htop, htop, Polynomial.eval_one, div_one]
    have hc_inv_reg : (polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹ ∈ R_x0 := by
      refine ⟨1, polyMapSubring ψ c_L0 hc_L0_RL, fun _ => Subring.mem_top _, fun _ => Subring.mem_top _, ?_, by rw [map_one, inv_eq_one_div]⟩
      rw [htop, hc_L0_ψ, Polynomial.eval_map_apply]
      exact mt (map_eq_zero_iff iK iK.injective).mp hcG
    have hG_reg : ∀ j, ((bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG)).map (polyToRF Ω)).coeff j ∈ R_x0 := fun j => by
      rw [Polynomial.coeff_map]; exact (hpoly_reg _).choose
    have hactG_reg : ∀ j, ((bivMapSubring ψ (actG g (ML0.bivToF G)) hactG_RL).map (polyToRF Ω)).coeff j ∈ R_x0 := fun j => by
      rw [Polynomial.coeff_map]; exact (hpoly_reg _).choose
    have hP_reg : ∀ j, ((Polynomial.C (polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹ *
        (bivMapSubring ψ P_L0 hP_L0_RL).map (polyToRF Ω))).coeff j ∈ R_x0 := fun j => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]; exact R_x0.mul_mem hc_inv_reg (hpoly_reg _).choose
    have hcomp_reg : ∀ j, (((bivMapSubring ψ (actG g (ML0.bivToF G)) hactG_RL).map (polyToRF Ω)).comp
        (Polynomial.C (polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹ *
          (bivMapSubring ψ P_L0 hP_L0_RL).map (polyToRF Ω))).coeff j ∈ R_x0 := by
      have h1 : ∀ (p q : Polynomial (RatFunc Ω)), (∀ j, p.coeff j ∈ R_x0) → (∀ j, q.coeff j ∈ R_x0) →
          ∀ j, (p.comp q).coeff j ∈ R_x0 := fun p q hp hq j => by
        have : p.comp q = ((polyLiftSubring p hp).comp (polyLiftSubring q hq)).map R_x0.subtype := by
          rw [Polynomial.map_comp, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
        rw [this, Polynomial.coeff_map]; exact (((polyLiftSubring p hp).comp (polyLiftSubring q hq)).coeff j).2
      exact h1 _ _ hactG_reg hP_reg
    have hQ_reg : ∀ j, Q_Ω.coeff j ∈ R_x0 := by
      have hG_mon_Ω : ((bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG)).map (polyToRF Ω)).Monic :=
        ((bivMapSubring_monic ψ (hgf_RL G hG) (hgf_spec.1 G hG).2.1).1).map _
      have hG_mon_R : (polyLiftSubring _ hG_reg).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply Subtype.ext
        have hdeg : (polyLiftSubring _ hG_reg).natDegree = ((bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG)).map (polyToRF Ω)).natDegree := by
          have := Polynomial.natDegree_map_eq_of_injective R_x0.subtype_injective (polyLiftSubring _ hG_reg)
          rw [polyLiftSubring_map_subtype] at this; exact this.symm
        rw [hdeg, polyLiftSubring_coeff]; exact hG_mon_Ω.leadingCoeff
      have hQ_eq : Q_Ω = ((polyLiftSubring _ hcomp_reg) /ₘ (polyLiftSubring _ hG_reg)).map R_x0.subtype := by
        rw [Polynomial.map_divByMonic _ hG_mon_R, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
            hQ_Ω, Polynomial.mul_divByMonic_cancel_left _ hG_mon_Ω]
      intro j; rw [hQ_eq, Polynomial.coeff_map]
      exact (((polyLiftSubring _ hcomp_reg) /ₘ (polyLiftSubring _ hG_reg)).coeff j).2
    have hmap_mul_eq : polyMapSubring ev_x0 _ hcomp_reg =
        polyMapSubring ev_x0 _ hG_reg * polyMapSubring ev_x0 Q_Ω hQ_reg := by
      rw [← polyMapSubring_mul ev_x0 hG_reg hQ_reg]
      ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (congrArg (fun p => p.coeff j) hQ_Ω)
    have hG_ev_eq : polyMapSubring ev_x0 _ hG_reg =
        (bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG)).map (Polynomial.evalRingHom (iK x₀)) := by
      ext j; rw [polyMapSubring_coeff]
      conv_rhs => rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      have hsub : (⟨((bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG)).map (polyToRF Ω)).coeff j, hG_reg j⟩ : R_x0) =
          ⟨polyToRF Ω ((bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG)).coeff j), (hpoly_reg _).choose⟩ :=
        Subtype.ext (Polynomial.coeff_map _ _)
      rw [hsub]; exact (hpoly_reg _).choose_spec
    have hactG_ev_eq : polyMapSubring ev_x0 _ hactG_reg =
        (bivMapSubring ψ (actG g (ML0.bivToF G)) hactG_RL).map (Polynomial.evalRingHom (iK x₀)) := by
      ext j; rw [polyMapSubring_coeff]
      conv_rhs => rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      have hsub : (⟨((bivMapSubring ψ (actG g (ML0.bivToF G)) hactG_RL).map (polyToRF Ω)).coeff j, hactG_reg j⟩ : R_x0) =
          ⟨polyToRF Ω ((bivMapSubring ψ (actG g (ML0.bivToF G)) hactG_RL).coeff j), (hpoly_reg _).choose⟩ :=
        Subtype.ext (Polynomial.coeff_map _ _)
      rw [hsub]; exact (hpoly_reg _).choose_spec
    have hP_ev_eq : polyMapSubring ev_x0 _ hP_reg =
        Polynomial.C (iK (cGal_K.eval x₀))⁻¹ *
          (bivMapSubring ψ P_L0 hP_L0_RL).map (Polynomial.evalRingHom (iK x₀)) := by
      ext j; rw [polyMapSubring_coeff]
      conv_rhs => rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      obtain ⟨hm, he⟩ := ratFuncSpecHom_div (⊤ : Subring Ω).subtype (iK x₀)
        (p := 1) (q := polyMapSubring ψ c_L0 hc_L0_RL) (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
        (by rw [htop, hc_L0_ψ, Polynomial.eval_map_apply]; exact mt (map_eq_zero_iff iK iK.injective).mp hcG)
      have hc_ev : ev_x0 ⟨(polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹, hc_inv_reg⟩ = (iK (cGal_K.eval x₀))⁻¹ := by
        have hinv1 : (polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹ =
            polyToRF Ω 1 / polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL) := by
          rw [map_one, inv_eq_one_div]
        have hsub : (⟨(polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹, hc_inv_reg⟩ : R_x0) = ⟨_, hm⟩ :=
          Subtype.ext hinv1
        rw [hsub, he, htop, htop, Polynomial.eval_one, hc_L0_ψ, Polynomial.eval_map_apply, one_div]
      have hsub : (⟨((Polynomial.C (polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹ *
          (bivMapSubring ψ P_L0 hP_L0_RL).map (polyToRF Ω))).coeff j, hP_reg j⟩ : R_x0) =
          ⟨(polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹, hc_inv_reg⟩ *
          ⟨polyToRF Ω ((bivMapSubring ψ P_L0 hP_L0_RL).coeff j), (hpoly_reg _).choose⟩ := by
        apply Subtype.ext
        change ((Polynomial.C (polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹ *
          (bivMapSubring ψ P_L0 hP_L0_RL).map (polyToRF Ω))).coeff j =
          (polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹ * polyToRF Ω ((bivMapSubring ψ P_L0 hP_L0_RL).coeff j)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      rw [hsub, map_mul, hc_ev, (hpoly_reg _).choose_spec]
    have hcomp_ev_eq : polyMapSubring ev_x0 _ hcomp_reg =
        (polyMapSubring ev_x0 _ hactG_reg).comp (polyMapSubring ev_x0 _ hP_reg) := by
      have h1 : (((bivMapSubring ψ (actG g (ML0.bivToF G)) hactG_RL).map (polyToRF Ω)).comp
          (Polynomial.C (polyToRF Ω (polyMapSubring ψ c_L0 hc_L0_RL))⁻¹ *
            (bivMapSubring ψ P_L0 hP_L0_RL).map (polyToRF Ω))) =
          ((polyLiftSubring _ hactG_reg).comp (polyLiftSubring _ hP_reg)).map R_x0.subtype := by
        rw [Polynomial.map_comp, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
      have h2 : polyMapSubring ev_x0 _ hcomp_reg =
          ((polyLiftSubring _ hactG_reg).comp (polyLiftSubring _ hP_reg)).map ev_x0 := by
        ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]
        congr 1; apply Subtype.ext; exact (congrArg (fun r => r.coeff j) h1).trans (Polynomial.coeff_map _ _)
      rw [h2, Polynomial.map_comp]
      congr 1 <;> (ext j; rw [Polynomial.coeff_map, polyMapSubring_coeff, polyLiftSubring_coeff])
    have hev := congrArg (Polynomial.eval b) hmap_mul_eq
    rw [hcomp_ev_eq, Polynomial.eval_comp, hactG_ev_eq, hP_ev_eq, hG_ev_eq,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        show ((bivMapSubring ψ (ML0.bivToF G) (hgf_RL G hG)).map (Polynomial.evalRingHom (iK x₀))).eval b = 0 from
          (evalXY_eq_eval_map _ _ _).symm.trans hb,
        zero_mul] at hev
    rw [evalXY_eq_eval_map, evalXY_eq_eval_map]
    simpa only [div_eq_inv_mul] using hev
  -- 14. Apply `function_field_chebotarev_curves_constField`!
  have hq_cheb : chebotarevCurveThreshold (Fintype.card H) dG W_G (D_bad.natDegree + cGal_K.natDegree) <
      Fintype.card K := by
    have hH_le_df : Fintype.card H ≤ df := by
      have h1 : (ML0.bivToF G1).natDegree ≤ (ML0.bivToF FmonL).natDegree :=
        Polynomial.natDegree_le_of_dvd (by rw [← hgf_spec.2]; exact List.dvd_prod (List.mem_map_of_mem hG1_mem))
          hFmonL_mon.ne_zero
      omega
    have hle := chebotarevCurveThreshold_le_tower hH_le_df (le_refl dG) (le_refl W_G) hD_bad_deg
    exact lt_of_le_of_lt (le_trans hle hcheb_le) (engM.card_gt_bound hK)
  have hf1_x : hasXDegLe f₁ dG := by
    refine hasXDegLe_mono (hasXDegLe_bivMapSubring ψ (ML0.bivToF G1) hG1_RL fun j => ?_) (le_max_right _ _)
    have hG1_le : G1.foldl (fun a2 c => max a2 (polyDeg L0 c)) 0 ≤
        gs.geomFactors.foldl (fun acc G => max acc (G.foldl (fun a2 c => max a2 (polyDeg L0 c)) 0)) 1 :=
      (hfold_max _ gs.geomFactors 1).2 G1 hG1_mem
    refine le_trans ?_ hG1_le
    rw [ML0.bivToF_coeff]
    by_cases hj : j < G1.length
    · rw [List.getElem?_eq_getElem hj]; dsimp only [Option.getD]
      exact le_trans (natDegree_le_polyDeg ML0 (hG1_v _ (List.getElem_mem hj)))
        ((hfold_max _ G1 0).2 G1[j] (List.getElem_mem hj))
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]; dsimp only [Option.getD]
      simp [CompFieldModel.polyToF]
  obtain ⟨x₀, b, hDb, hcG, hb_root, hb_frob⟩ :=
    function_field_chebotarev_curves_constField (k := K) (G := G_grp)
      Fmon_K df dG W_G hdG_ge1 hFmon_K_mon hFmon_K_deg cGal_K D_bad hcGal_K_ne hD_bad_ne
      P_gal hP_gal_wt
      (fun a_x hDb_x hcG_x b_x hb_x g => by
        have hDx := (hD_bad_unpack a_x hDb_x).1
        have hDx_Ω : iK (D_K.eval a_x) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx
        rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.1] at hb_x ⊢
        rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 g b_x, mul_div_cancel_left₀ _ hDx_Ω]
        exact (hgal_at_x0 a_x hDb_x hcG_x _ hb_x).1 g)
      (fun a_x hDb_x hcG_x b_x hb_x => by
        have hDx := (hD_bad_unpack a_x hDb_x).1
        have hDx_Ω : iK (D_K.eval a_x) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx
        rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.1] at hb_x
        rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 1 b_x,
            (hgal_at_x0 a_x hDb_x hcG_x _ hb_x).2.1, mul_div_cancel₀ _ hDx_Ω])
      (fun a_x hDb_x hcG_x b_x hb_x g h => by
        have hDx := (hD_bad_unpack a_x hDb_x).1
        have hDx_Ω : iK (D_K.eval a_x) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx
        rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.1] at hb_x
        rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 (g * h) b_x,
            (hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 g b_x,
            (hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 h _,
            mul_div_cancel_left₀ _ hDx_Ω, (hgal_at_x0 a_x hDb_x hcG_x _ hb_x).2.2.1 g h])
      (fun a_x hDb_x hcG_x b_x hb_x g₁ g₂ heq => by
        dsimp only at heq
        have hDx := (hD_bad_unpack a_x hDb_x).1
        have hDx_Ω : iK (D_K.eval a_x) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx
        rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.1] at hb_x
        rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 g₁ b_x,
            (hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 g₂ b_x] at heq
        exact (hgal_at_x0 a_x hDb_x hcG_x _ hb_x).2.2.2 (mul_left_cancel₀ hDx_Ω heq))
      H (Fintype.card H) hmH_pos rfl f₁ hf1_mon (by rw [hf1_deg, hG1_deg_eq_H]) hf1_x hf1_irred
      (fun a_x hDb_x hcG_x => by
        have hf1_a_mon : (f₁.map (Polynomial.evalRingHom (iK a_x))).Monic := hf1_mon.map _
        have hf1_a_deg : (f₁.map (Polynomial.evalRingHom (iK a_x))).natDegree = Fintype.card H := by
          rw [hf1_mon.natDegree_map, hf1_deg, hG1_deg_eq_H]
        have hf1_a_deg_ne0 : (f₁.map (Polynomial.evalRingHom (iK a_x))).degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hf1_a_mon.ne_zero, hf1_a_deg]
          intro h0
          have h0' : Fintype.card H = 0 := by exact_mod_cast h0
          omega
        obtain ⟨b₁, hb₁_root⟩ := IsAlgClosed.exists_root (f₁.map (Polynomial.evalRingHom (iK a_x))) hf1_a_deg_ne0
        have hb₁_ev : evalXY f₁ (iK a_x) b₁ = 0 := by
          rw [evalXY_eq_eval_map]; exact Polynomial.IsRoot.eq_zero hb₁_root
        have hb₁_Fmon : evalXY Fmon_K (iK a_x) b₁ = 0 := by
          obtain ⟨Q, hQ⟩ := hG_dvd_Fmon_Ω G1 hG1_mem
          have h1 := congrArg (fun P => (P.map (Polynomial.evalRingHom (iK a_x))).eval b₁) hQ
          rw [Polynomial.map_mul, Polynomial.eval_mul] at h1
          rw [evalXY_map_algebraMap, h1, show ((f₁.map (Polynomial.evalRingHom (iK a_x))).eval b₁) = 0 from Polynomial.IsRoot.eq_zero hb₁_root, zero_mul]
        refine ⟨b₁, hb₁_Fmon, ?_⟩
        have hH_roots : ∀ h : H, (f₁.map (Polynomial.evalRingHom (iK a_x))).eval
            (evalXY (P_gal h.1) (iK a_x) b₁ / iK (cGal_K.eval a_x)) = 0 := fun h => by
          have hact_eq : actG h.1 (ML0.bivToF G1) = ML0.bivToF G1 := (hH_mem h.1).mp h.2
          have hRL : ∀ j k, ((actG h.1 (ML0.bivToF G1)).coeff j).coeff k ∈ R_L := hact_eq.symm ▸ hG1_RL
          have h1 := hact_spec_x0 h.1 G1 hG1_mem hRL a_x hDb_x hcG_x b₁ hb₁_ev
          have hf1_eq : bivMapSubring ψ (actG h.1 (ML0.bivToF G1)) hRL = f₁ := by
            ext j k; rw [bivMapSubring_coeff, bivMapSubring_coeff]
            congr 1; apply Subtype.ext; change ((actG h.1 (ML0.bivToF G1)).coeff j).coeff k = _; rw [hact_eq]
          rw [hf1_eq, evalXY_eq_eval_map] at h1; exact h1
        have hH_inj : Function.Injective fun h : H => evalXY (P_gal h.1) (iK a_x) b₁ / iK (cGal_K.eval a_x) := by
          intro h₁ h₂ heq
          dsimp only at heq
          have hDx := (hD_bad_unpack a_x hDb_x).1
          have hDx_Ω : iK (D_K.eval a_x) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx
          have hb₁_f := ((hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.1 b₁).mp hb₁_Fmon
          have heq1 := (hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 h₁.1 b₁
          have heq2 := (hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 h₂.1 b₁
          rw [heq1, heq2] at heq
          exact Subtype.ext ((hgal_at_x0 a_x hDb_x hcG_x _ hb₁_f).2.2.2 (mul_left_cancel₀ hDx_Ω heq))
        have hprod_dvd : (∏ h : H, (Polynomial.X - Polynomial.C (evalXY (P_gal h.1) (iK a_x) b₁ / iK (cGal_K.eval a_x)))) ∣
            f₁.map (Polynomial.evalRingHom (iK a_x)) := by
          refine Finset.prod_dvd_of_coprime (fun h₁ _ h₂ _ hne => ?_) (fun h _ => Polynomial.dvd_iff_isRoot.mpr (hH_roots h))
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq => hne (hH_inj heq)))
        have hprod_mon : (∏ h : H, (Polynomial.X - Polynomial.C (evalXY (P_gal h.1) (iK a_x) b₁ / iK (cGal_K.eval a_x)))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
        have hprod_deg : (∏ h : H, (Polynomial.X - Polynomial.C (evalXY (P_gal h.1) (iK a_x) b₁ / iK (cGal_K.eval a_x)))).natDegree = Fintype.card H := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
          simp
        exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_mon hf1_a_mon hprod_dvd (by rw [hprod_deg, hf1_a_deg])))
      τ₀
      (fun a_x hDb_x hcG_x b₁ hb₁_Fmon hb₁_f1 => by
        have hb₁_f1_ev : evalXY f₁ (iK a_x) b₁ = 0 := by rw [evalXY_eq_eval_map]; exact hb₁_f1
        have hactτ_mem : actG τ₀ (ML0.bivToF G1) ∈ gs.geomFactors.map ML0.bivToF :=
          hact_mem τ₀ (ML0.bivToF G1) (List.mem_map_of_mem hG1_mem)
        obtain ⟨G_τ, hGτ_mem, hGτ_eq⟩ := List.mem_map.mp hactτ_mem
        have hactτ_RL : ∀ j k, ((actG τ₀ (ML0.bivToF G1)).coeff j).coeff k ∈ R_L := hGτ_eq ▸ hgf_RL G_τ hGτ_mem
        have heL_RL : ∀ j k, (((ML0.bivToF G1).map (Polynomial.mapRingHom (e_L idx).toRingHom)).coeff j).coeff k ∈ R_L :=
          hτ₀_act.symm ▸ hactτ_RL
        have hf1_frob : bivMapSubring ψ (actG τ₀ (ML0.bivToF G1)) hactτ_RL =
            f₁.map (Polynomial.mapRingHom (frobCardHom K)) := by
          rw [← bivMapSubring_frob_eq φ' hm_mon hm_R' hidx_R' hα₀_comp (e_L idx) (heL_root idx) hidx_frob
              (ML0.bivToF G1) hG1_RL heL_RL]
          ext j k; rw [bivMapSubring_coeff, bivMapSubring_coeff]; congr 1; apply Subtype.ext
          change ((actG τ₀ (ML0.bivToF G1)).coeff j).coeff k = _; rw [← hτ₀_act]
        have hb₁_frob_root : evalXY (bivMapSubring ψ (actG τ₀ (ML0.bivToF G1)) hactτ_RL) (iK a_x) (b₁ ^ Fintype.card K) = 0 := by
          rw [hf1_frob, evalXY_frobCardHom, hb₁_f1_ev, zero_pow Fintype.card_ne_zero]
        have hHτ_roots : ∀ h : H, ((bivMapSubring ψ (actG τ₀ (ML0.bivToF G1)) hactτ_RL).map (Polynomial.evalRingHom (iK a_x))).eval
            (evalXY (P_gal (h.1 * τ₀)) (iK a_x) b₁ / iK (cGal_K.eval a_x)) = 0 := fun h => by
          have hact_eq : actG (h.1 * τ₀) (ML0.bivToF G1) = actG τ₀ (ML0.bivToF G1) := by
            rw [hact_mul h.1 τ₀ (ML0.bivToF G1) (List.mem_map_of_mem hG1_mem), (hH_mem h.1).mp h.2]
          have hRL : ∀ j k, ((actG (h.1 * τ₀) (ML0.bivToF G1)).coeff j).coeff k ∈ R_L := hact_eq.symm ▸ hactτ_RL
          have h1 := hact_spec_x0 (h.1 * τ₀) G1 hG1_mem hRL a_x hDb_x hcG_x b₁ hb₁_f1_ev
          have heq : bivMapSubring ψ (actG (h.1 * τ₀) (ML0.bivToF G1)) hRL =
              bivMapSubring ψ (actG τ₀ (ML0.bivToF G1)) hactτ_RL := by
            ext j k; rw [bivMapSubring_coeff, bivMapSubring_coeff]; congr 1; apply Subtype.ext
            change ((actG (h.1 * τ₀) (ML0.bivToF G1)).coeff j).coeff k = _; rw [hact_eq]
          rw [heq, evalXY_eq_eval_map] at h1; exact h1
        have hHτ_inj : Function.Injective fun h : H => evalXY (P_gal (h.1 * τ₀)) (iK a_x) b₁ / iK (cGal_K.eval a_x) := by
          intro h₁ h₂ heq
          dsimp only at heq
          have hDx := (hD_bad_unpack a_x hDb_x).1
          have hDx_Ω : iK (D_K.eval a_x) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx
          have hb₁_f := ((hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.1 b₁).mp hb₁_Fmon
          rw [(hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 (h₁.1 * τ₀) b₁,
              (hgood_x0_props a_x hDb_x hcG_x).choose_spec.choose_spec.2.2 (h₂.1 * τ₀) b₁] at heq
          exact Subtype.ext (mul_right_cancel ((hgal_at_x0 a_x hDb_x hcG_x _ hb₁_f).2.2.2 (mul_left_cancel₀ hDx_Ω heq)))
        have hactτ_mon : ((bivMapSubring ψ (actG τ₀ (ML0.bivToF G1)) hactτ_RL).map (Polynomial.evalRingHom (iK a_x))).Monic :=
          ((bivMapSubring_monic ψ hactτ_RL (hGτ_eq ▸ (hgf_spec.1 G_τ hGτ_mem).2.1)).1).map _
        have hactτ_deg : ((bivMapSubring ψ (actG τ₀ (ML0.bivToF G1)) hactτ_RL).map (Polynomial.evalRingHom (iK a_x))).natDegree = Fintype.card H := by
          rw [((bivMapSubring_monic ψ hactτ_RL (hGτ_eq ▸ (hgf_spec.1 G_τ hGτ_mem).2.1)).1).natDegree_map,
              hf1_frob, hf1_mon.natDegree_map, hf1_deg, hG1_deg_eq_H]
        have hprod_dvd : (∏ h : H, (Polynomial.X - Polynomial.C (evalXY (P_gal (h.1 * τ₀)) (iK a_x) b₁ / iK (cGal_K.eval a_x)))) ∣
            (bivMapSubring ψ (actG τ₀ (ML0.bivToF G1)) hactτ_RL).map (Polynomial.evalRingHom (iK a_x)) := by
          refine Finset.prod_dvd_of_coprime (fun h₁ _ h₂ _ hne => ?_) (fun h _ => Polynomial.dvd_iff_isRoot.mpr (hHτ_roots h))
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq => hne (hHτ_inj heq)))
        have hprod_mon : (∏ h : H, (Polynomial.X - Polynomial.C (evalXY (P_gal (h.1 * τ₀)) (iK a_x) b₁ / iK (cGal_K.eval a_x)))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
        have hprod_deg : (∏ h : H, (Polynomial.X - Polynomial.C (evalXY (P_gal (h.1 * τ₀)) (iK a_x) b₁ / iK (cGal_K.eval a_x)))).natDegree = Fintype.card H := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
          simp
        have hactτ_eq_prod := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_mon hactτ_mon hprod_dvd (by omega)
        rw [evalXY_eq_eval_map, hactτ_eq_prod, ← Polynomial.coe_evalRingHom, map_prod] at hb₁_frob_root
        obtain ⟨h_a, _, hh_a⟩ := Finset.prod_eq_zero_iff.mp hb₁_frob_root
        exact ⟨h_a, sub_eq_zero.mp (by simpa [Polynomial.coe_evalRingHom] using hh_a)⟩)
      hq_cheb
  -- 15. Conclude `st.Holds engM hK (Fin.cons x₀ a)` using `(x₀, z := b / iK (D_K.eval x₀), j_gal := e_G.symm τ₀)`!
  obtain ⟨hDx0, _, _, hnz_x0⟩ := hD_bad_unpack x₀ hDb
  have hDx0_Ω : iK (D_K.eval x₀) ≠ 0 := mt (map_eq_zero_iff iK iK.injective).mp hDx0
  set R2 := ratFuncSpecSubring φ' x₀
  set φ2 := ratFuncSpecHom φ' x₀
  have hsp2 : TowerSpec engM hK (.free hB') (Fin.cons x₀ a) R2 φ2 := TowerSpec.free hsp'
  set hcov_R2 := (hgood_x0_props x₀ hDb hcG).choose
  set hgal_R2 := (hgood_x0_props x₀ hDb hcG).choose_spec.choose
  have hsep2 := (hgood_x0_props x₀ hDb hcG).choose_spec.choose_spec.1
  have hz_root := ((hgood_x0_props x₀ hDb hcG).choose_spec.choose_spec.2.1 b).mp hb_root
  have hz_frob : (b / iK (D_K.eval x₀)) ^ Fintype.card K =
      ((polyMapSubring φ2 ((ratFuncModel M').polyToF galElems[(e_G.symm τ₀).val]) (hgal_R2 τ₀)).map iK).eval
        (b / iK (D_K.eval x₀)) := by
    rw [div_pow, ← frobCardHom_apply K (iK (D_K.eval x₀)), frobCardHom_algebraMap, hb_frob,
        (hgood_x0_props x₀ hDb hcG).choose_spec.choose_spec.2.2 τ₀ b, mul_div_cancel_left₀ _ hDx0_Ω]
  have hnz_holds : ∀ u ∈ nonzeros, ElemDefinedAt engM hK (.free B') (Fin.cons x₀ a) u ∧
      ∃ hu : (ratFuncModel M').toF u ∈ R2, φ2 ⟨(ratFuncModel M').toF u, hu⟩ ≠ 0 := by
    intro u hu
    obtain ⟨hnum_ne, hden_ne⟩ := hnz_x0 u hu
    obtain ⟨hmem, hev⟩ := ratFuncSpecHom_div φ' x₀ (hnz_num_den_R' u hu).1 (hnz_num_den_R' u hu).2 hden_ne
    have hu_v := hwf.nonzeros_valid u hu
    have hu_h : elemHeightTower (s := .free s') eng.elemHeight u ≤ bound := by
      have h1 : elemHeightTower (s := .free s') eng.elemHeight u ≤
          nonzeros.foldl (fun acc v => max acc (elemHeightTower (s := .free s') eng.elemHeight v)) (towerHeight eng.elemHeight st.tower) :=
        (hfold_max _ nonzeros _).2 u hu
      have h2 : nonzeros.foldl (fun acc v => max acc (elemHeightTower (s := .free s') eng.elemHeight v)) (towerHeight eng.elemHeight st.tower) ≤
          towerStratumHeight eng.elemHeight st :=
        le_trans (le_max_left _ _) (hfold_max _ galElems _).1
      exact le_trans h1 (le_trans h2 hst_h)
    have hnum_h : polyHeightTower eng.elemHeight u.num ≤ bound := le_trans (hfold_max _ u.den _).1 hu_h
    have hden_h : polyHeightTower eng.elemHeight u.den ≤ bound := le_trans (hfold_mono _ u.den (hfold_max _ u.num 1).1) hu_h
    have hdef_poly : ∀ (p : Poly (s'.Elem α₀)), M'.PolyValid p → polyHeightTower eng.elemHeight p ≤ bound →
        (∀ d ∈ polyDenoms eng.K₀ B' p, d ∈ gsDens) →
        ∀ c ∈ p, ElemDefinedAt engM hK B' a c := fun p hp_v hp_h hp_d c hc => by
      have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
        le_trans ((hfold_max (elemHeightTower eng.elemHeight) p 1).2 c hc) hp_h
      refine elemDefinedAt_of_elemDenoms hsp' c (hp_v c hc) hc_h fun d hd => ?_
      have hdv := elemDenoms_valid hB' c (hp_v c hc) d hd
      have hd_in_p : d ∈ polyDenoms eng.K₀ B' p := List.mem_flatMap.mpr ⟨c, hc, hd⟩
      have hdbad : d ∈ badList := List.mem_filter.mpr ⟨by
        exact List.mem_append_left _ (List.mem_append_right _ (hp_d d hd_in_p)), by
        simp only [Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr fun h => hdv.2 ((M'.isZero_iff hdv.1).mp h)⟩
      exact (hnzMain d hdbad).2
    refine ⟨⟨?_, ?_, ?_⟩, hmem, ?_⟩
    · exact hdef_poly u.num hu_v.1 hnum_h (fun d hd => by
        simp only [gsDens, List.mem_append]; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hd⟩)
    · exact hdef_poly u.den hu_v.2.1 hden_h (fun d hd => by
        simp only [gsDens, List.mem_append]; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hd⟩)
    · intro F3 instF3 M3 hB3 R3 φ3 hsp3
      obtain ⟨rfl, hinst3, hM3⟩ := TowerWF.det hB' hB3; cases hinst3; cases hM3
      obtain ⟨rfl, hφ3⟩ := TowerSpec.det hsp' hsp3; subst hφ3
      exact ⟨(hnz_num_den_R' u hu).2, hden_ne⟩
    · change φ2 ⟨_, hmem⟩ ≠ 0; rw [hev]; exact div_ne_zero hnum_ne hden_ne
  obtain ⟨hcov_def_x0, hgal_def_x0⟩ := hcov K bound hK hst_h (Fin.cons x₀ a) hsp2 hnz_holds
  exact ⟨x₀, RatFunc F', inferInstance, ratFuncModel M', .free hB', R2, φ2, hsp2,
    hnz_holds, hcov_def_x0, hgal_def_x0, hcov_R2, hsep2,
    b / iK (D_K.eval x₀), e_G.symm τ₀, hgal_R2 τ₀, hz_root, hz_frob, hcon_τ₀⟩

end FODecide.FinFields
