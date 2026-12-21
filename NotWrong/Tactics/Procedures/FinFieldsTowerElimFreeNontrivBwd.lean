module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeNontrivSpec

@[expose] public section

set_option maxHeartbeats 6400000

namespace FODecide.FinFields

/-! ## Section 1: Frobenius Homomorphism on `AlgebraicClosure K` and `adjoinRootLocHom` -/

/-- The `|K|`-power Frobenius ring endomorphism on `AlgebraicClosure K`. -/
noncomputable def frobCardHom (K : Type) [Field K] [Fintype K] :
    AlgebraicClosure K →+* AlgebraicClosure K :=
  let p := ringChar K
  have hpr : p.Prime := CharP.char_is_prime K p
  haveI : Fact p.Prime := ⟨hpr⟩
  haveI : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (R := K) (A := AlgebraicClosure K)
      (algebraMap K (AlgebraicClosure K)).injective p
  have hcard := FiniteField.card K p
  { toFun := fun x => x ^ Fintype.card K
    map_one' := one_pow _
    map_mul' := fun x y => mul_pow x y _
    map_zero' := zero_pow (Fintype.card_ne_zero)
    map_add' := fun x y => by
      obtain ⟨e, _, he⟩ := hcard
      rw [he, add_pow_char_pow] }

lemma frobCardHom_apply (K : Type) [Field K] [Fintype K] (x : AlgebraicClosure K) :
    frobCardHom K x = x ^ Fintype.card K := rfl

lemma frobCardHom_algebraMap (K : Type) [Field K] [Fintype K] (c : K) :
    frobCardHom K (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K (AlgebraicClosure K) c := by
  rw [frobCardHom_apply, ← map_pow, FiniteField.pow_card]

/-- Helper: applying `polyMapSubring (iK.comp φ')` equals mapping `polyMapSubring φ'` by `iK`. -/
lemma polyMapSubring_comp_left {F' K Ω : Type*} [CommRing F'] [CommRing K] [CommRing Ω]
    {R' : Subring F'} (φ' : R' →+* K) (iK : K →+* Ω) (p : Polynomial F')
    (hp : ∀ j, p.coeff j ∈ R') :
    polyMapSubring (iK.comp φ') p hp = (polyMapSubring φ' p hp).map iK := by
  ext j
  rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
  rfl

/-- On `R_L = adjoinRootLocSubring (iK.comp φ') hm_mon hm_R' hα₀'`, if `τ ∈ Gal(L₀/F')` matches
Frobenius `α₀ ^ |K|` on `AdjoinRoot.root m`, then `τ` preserves `R_L` and
`ψ (τ y) = frobCardHom K (ψ y)`. -/
lemma adjoinRootLocHom_gal_eq_frob {F' K : Type} [Field F'] [Field K] [Fintype K]
    {R' : Subring F'} (φ' : R' →+* K)
    {m g_τ : Polynomial F'} [Fact (Irreducible m)]
    (hm_mon : m.Monic) (hm_R' : ∀ j, m.coeff j ∈ R')
    (hg_R' : ∀ j, g_τ.coeff j ∈ R')
    {α₀ : AlgebraicClosure K}
    (hα₀ : (polyMapSubring ((algebraMap K (AlgebraicClosure K)).comp φ') m hm_R').eval α₀ = 0)
    (τ : AdjoinRoot m ≃ₐ[F'] AdjoinRoot m)
    (hτ_root : τ (AdjoinRoot.root m) = AdjoinRoot.mk m g_τ)
    (hτ_frob : α₀ ^ Fintype.card K =
      ((polyMapSubring φ' g_τ hg_R').map (algebraMap K (AlgebraicClosure K))).eval α₀) :
    let iK := algebraMap K (AlgebraicClosure K)
    let R_L := adjoinRootLocSubring (iK.comp φ') hm_mon hm_R' hα₀
    let ψ := adjoinRootLocHom (iK.comp φ') hm_mon hm_R' hα₀
    ∀ y (hy : y ∈ R_L), ∃ hτy : τ y ∈ R_L, ψ ⟨τ y, hτy⟩ = frobCardHom K (ψ ⟨y, hy⟩) := by
  intro iK R_L ψ
  let rawR := adjoinRootRawSubring R' m
  let rawHom := adjoinRootRawHom (iK.comp φ') hm_mon hm_R' hα₀
  have hmem_of_raw : ∀ (z : AdjoinRoot m), z ∈ rawR → z ∈ R_L := fun z hz =>
    ⟨⟨z, hz⟩, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  let gR : Polynomial R' := polyLiftSubring g_τ hg_R'
  have hgR_map : gR.map R'.subtype = g_τ := polyLiftSubring_map_subtype g_τ hg_R'
  have hgR_eval : gR.eval₂ (iK.comp φ') α₀ = frobCardHom K α₀ := by
    rw [Polynomial.eval₂_eq_eval_map]
    have hmap : gR.map (iK.comp φ') = (polyMapSubring φ' g_τ hg_R').map iK := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_map, polyMapSubring_coeff]
      change iK (φ' (gR.coeff j)) = iK (φ' ⟨g_τ.coeff j, hg_R' j⟩)
      exact congrArg (fun x => iK (φ' x)) (polyLiftSubring_coeff g_τ hg_R' j)
    rw [hmap, ← hτ_frob, frobCardHom_apply]
  -- First prove the property on `rawR = adjoinRootRawSubring R' m`:
  have hraw : ∀ a : rawR, ∃ hτa : τ a.1 ∈ rawR, rawHom ⟨τ a.1, hτa⟩ = frobCardHom K (rawHom a) := by
    intro a
    obtain ⟨p, hp⟩ := a.2
    have hτ_eq : τ a.1 = AdjoinRoot.mk m ((p.comp gR).map R'.subtype) := by
      have hp' : a.1 = AdjoinRoot.mk m (p.map R'.subtype) := hp.symm
      rw [hp']
      calc τ (AdjoinRoot.mk m (p.map R'.subtype))
          = τ (Polynomial.aeval (AdjoinRoot.root m) (p.map R'.subtype)) := by rw [AdjoinRoot.aeval_eq]
        _ = Polynomial.aeval (τ (AdjoinRoot.root m)) (p.map R'.subtype) := by rw [Polynomial.aeval_algHom_apply]
        _ = Polynomial.aeval (AdjoinRoot.mk m g_τ) (p.map R'.subtype) := by rw [hτ_root]
        _ = Polynomial.aeval (Polynomial.aeval (AdjoinRoot.root m) g_τ) (p.map R'.subtype) := by rw [AdjoinRoot.aeval_eq]
        _ = Polynomial.aeval (AdjoinRoot.root m) ((p.map R'.subtype).comp g_τ) := by rw [Polynomial.aeval_comp]
        _ = AdjoinRoot.mk m ((p.comp gR).map R'.subtype) := by rw [AdjoinRoot.aeval_eq, Polynomial.map_comp, hgR_map]
    have hτa : τ a.1 ∈ rawR := ⟨p.comp gR, hτ_eq.symm⟩
    refine ⟨hτa, ?_⟩
    have hraw_eq_eval : ∀ (x : rawR) (q : Polynomial R'),
        AdjoinRoot.mk m (q.map R'.subtype) = x.1 → rawHom x = q.eval₂ (iK.comp φ') α₀ := by
      intro x q hq
      obtain ⟨hx_mem, h1⟩ := adjoinRootLocHom_of_raw (iK.comp φ') hm_mon hm_R' hα₀ x
      obtain ⟨hq_mem, h2⟩ := adjoinRootLocHom_mk_poly (iK.comp φ') hm_mon hm_R' hα₀ (q.map R'.subtype)
        (fun j => by rw [Polynomial.coeff_map]; exact (q.coeff j).2)
      have hψ_eq : rawHom x =
          (polyMapSubring (iK.comp φ') (q.map R'.subtype)
            (fun j => by rw [Polynomial.coeff_map]; exact (q.coeff j).2)).eval α₀ :=
        calc rawHom x = ψ ⟨x.1, hx_mem⟩ := h1.symm
          _ = ψ ⟨AdjoinRoot.mk m (q.map R'.subtype), hq_mem⟩ := congrArg ψ (Subtype.ext hq.symm)
          _ = _ := h2
      rw [hψ_eq, Polynomial.eval₂_eq_eval_map]
      congr 1; ext j
      rw [polyMapSubring_coeff, Polynomial.coeff_map (f := iK.comp φ')]
      congr 1; exact Subtype.ext (Polynomial.coeff_map R'.subtype j)
    have hraw_a : rawHom a = p.eval₂ (iK.comp φ') α₀ := hraw_eq_eval a p hp
    have hraw_τa : rawHom ⟨τ a.1, hτa⟩ = (p.comp gR).eval₂ (iK.comp φ') α₀ :=
      hraw_eq_eval ⟨τ a.1, hτa⟩ (p.comp gR) hτ_eq.symm
    rw [hraw_τa, hraw_a, Polynomial.eval₂_comp, hgR_eval, Polynomial.hom_eval₂]
    congr 1
    ext c
    exact (frobCardHom_algebraMap K (φ' c)).symm
  -- Now lift from `rawR` to `R_L`:
  intro y hy
  obtain ⟨a, b, hb_ne, hyb⟩ := hy
  obtain ⟨hτa, hraw_a⟩ := hraw a
  obtain ⟨hτb, hraw_b⟩ := hraw b
  have hτb_ne : rawHom ⟨τ b.1, hτb⟩ ≠ 0 := by
    rw [hraw_b, frobCardHom_apply]
    exact pow_ne_zero _ hb_ne
  have hτy_mem : τ y ∈ R_L :=
    ⟨⟨τ a.1, hτa⟩, ⟨τ b.1, hτb⟩, hτb_ne, by rw [← map_mul, hyb]⟩
  refine ⟨hτy_mem, ?_⟩
  have hmul_b : ψ ⟨y, ⟨a, b, hb_ne, hyb⟩⟩ * rawHom b = rawHom a := by
    obtain ⟨hb_mem, hb_eq⟩ := adjoinRootLocHom_of_raw (iK.comp φ') hm_mon hm_R' hα₀ b
    obtain ⟨ha_mem, ha_eq⟩ := adjoinRootLocHom_of_raw (iK.comp φ') hm_mon hm_R' hα₀ a
    calc ψ ⟨y, ⟨a, b, hb_ne, hyb⟩⟩ * rawHom b
        = ψ ⟨y, ⟨a, b, hb_ne, hyb⟩⟩ * ψ ⟨b.1, hb_mem⟩ := by rw [hb_eq]
      _ = ψ (⟨y, ⟨a, b, hb_ne, hyb⟩⟩ * ⟨b.1, hb_mem⟩) := (map_mul ψ _ _).symm
      _ = ψ ⟨a.1, ha_mem⟩ := congrArg ψ (Subtype.ext hyb)
      _ = rawHom a := ha_eq
  have hmul_τb : ψ ⟨τ y, hτy_mem⟩ * rawHom ⟨τ b.1, hτb⟩ = rawHom ⟨τ a.1, hτa⟩ := by
    obtain ⟨hb_mem, hb_eq⟩ := adjoinRootLocHom_of_raw (iK.comp φ') hm_mon hm_R' hα₀ ⟨τ b.1, hτb⟩
    obtain ⟨ha_mem, ha_eq⟩ := adjoinRootLocHom_of_raw (iK.comp φ') hm_mon hm_R' hα₀ ⟨τ a.1, hτa⟩
    calc ψ ⟨τ y, hτy_mem⟩ * rawHom ⟨τ b.1, hτb⟩
        = ψ ⟨τ y, hτy_mem⟩ * ψ ⟨τ b.1, hb_mem⟩ := by rw [hb_eq]
      _ = ψ (⟨τ y, hτy_mem⟩ * ⟨τ b.1, hb_mem⟩) := (map_mul ψ _ _).symm
      _ = ψ ⟨τ a.1, ha_mem⟩ := congrArg ψ (Subtype.ext (by change τ y * τ b.1 = τ a.1; rw [← map_mul, hyb]))
      _ = rawHom ⟨τ a.1, hτa⟩ := ha_eq
  have h1 : ψ ⟨τ y, hτy_mem⟩ * frobCardHom K (rawHom b) =
      frobCardHom K (ψ ⟨y, ⟨a, b, hb_ne, hyb⟩⟩) * frobCardHom K (rawHom b) :=
    calc ψ ⟨τ y, hτy_mem⟩ * frobCardHom K (rawHom b)
        = ψ ⟨τ y, hτy_mem⟩ * rawHom ⟨τ b.1, hτb⟩ := by rw [hraw_b]
      _ = rawHom ⟨τ a.1, hτa⟩ := hmul_τb
      _ = frobCardHom K (rawHom a) := hraw_a
      _ = frobCardHom K (ψ ⟨y, ⟨a, b, hb_ne, hyb⟩⟩ * rawHom b) := by rw [hmul_b]
      _ = _ := map_mul _ _ _
  exact mul_right_cancel₀ (by rw [← hraw_b]; exact hτb_ne) h1

/-! ## Section 2: Scaling Bivariate Polynomials to `RatFunc Ω[Z]` and Specialization at `x₀` -/

/-- Scale a bivariate polynomial `G ∈ Ω[X][W]` to `H_G ∈ (RatFunc Ω)[Z]` via `W = D * Z`,
dividing by `D ^ G.natDegree` so that monic `G` maps to monic `H_G`. -/
noncomputable def scalePolyRF {Ω : Type*} [Field Ω] (D : Polynomial Ω)
    (G : Polynomial (Polynomial Ω)) : Polynomial (RatFunc Ω) :=
  Polynomial.C ((polyToRF Ω D) ^ G.natDegree)⁻¹ *
    (G.map (polyToRF Ω)).comp (Polynomial.C (polyToRF Ω D) * Polynomial.X)

lemma scalePolyRF_coeff {Ω : Type*} [Field Ω] {D : Polynomial Ω} (hD : D ≠ 0)
    (G : Polynomial (Polynomial Ω)) (j : ℕ) :
    (scalePolyRF D G).coeff j =
      ((polyToRF Ω D) ^ G.natDegree)⁻¹ * (polyToRF Ω (G.coeff j) * (polyToRF Ω D) ^ j) := by
  dsimp only [scalePolyRF]
  rw [Polynomial.coeff_C_mul]
  congr 1
  rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map]

lemma scalePolyRF_monic {Ω : Type*} [Field Ω] {D : Polynomial Ω} (hD : D ≠ 0)
    {G : Polynomial (Polynomial Ω)} (hG : G.Monic) :
    (scalePolyRF D G).Monic ∧ (scalePolyRF D G).natDegree = G.natDegree := by
  have hDrf : polyToRF Ω D ≠ 0 := mt (polyToRF_eq_zero_iff D).mp hD
  have hdeg_le : (scalePolyRF D G).natDegree ≤ G.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [scalePolyRF_coeff hD, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero, zero_mul, mul_zero]
  have hlead : (scalePolyRF D G).coeff G.natDegree = 1 := by
    rw [scalePolyRF_coeff hD, hG.coeff_natDegree, map_one, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hDrf)]
  have hdeg_ge : G.natDegree ≤ (scalePolyRF D G).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)
  have hdeg : (scalePolyRF D G).natDegree = G.natDegree := le_antisymm hdeg_le hdeg_ge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]; exact hlead, hdeg⟩

lemma scalePolyRF_mul {Ω : Type*} [Field Ω] {D : Polynomial Ω} (hD : D ≠ 0)
    {G₁ G₂ : Polynomial (Polynomial Ω)} (h₁ : G₁.Monic) (h₂ : G₂.Monic) :
    scalePolyRF D (G₁ * G₂) = scalePolyRF D G₁ * scalePolyRF D G₂ := by
  dsimp only [scalePolyRF]
  rw [h₁.natDegree_mul h₂, pow_add, mul_inv, Polynomial.map_mul, Polynomial.mul_comp]
  rw [Polynomial.C_mul]; ring

lemma scalePolyRF_list_prod {Ω : Type*} [Field Ω] {D : Polynomial Ω} (hD : D ≠ 0)
    (l : List (Polynomial (Polynomial Ω))) (hl : ∀ G ∈ l, G.Monic) :
    scalePolyRF D l.prod = (l.map (scalePolyRF D)).prod := by
  induction l with
  | nil =>
      simp only [List.prod_nil, List.map_nil, scalePolyRF, Polynomial.natDegree_one, pow_zero,
        inv_one, map_one, Polynomial.map_one, Polynomial.one_comp, mul_one]
  | cons G tl ih =>
      have hG := hl G (List.mem_cons_self ..)
      have htl : ∀ G' ∈ tl, G'.Monic := fun G' hG' => hl G' (List.mem_cons_of_mem _ hG')
      have htl_mon : tl.prod.Monic := by
        have haux : ∀ (l' : List (Polynomial (Polynomial Ω))), (∀ g ∈ l', g.Monic) → l'.prod.Monic := by
          intro l'; induction l' with
          | nil => intro _; exact Polynomial.monic_one
          | cons g t ih2 =>
              intro hl'
              exact (hl' g (List.mem_cons_self ..)).mul
                (ih2 fun g' hg' => hl' g' (List.mem_cons_of_mem _ hg'))
        exact haux tl htl
      simp only [List.prod_cons, List.map_cons]
      rw [scalePolyRF_mul hD hG htl_mon, ih htl]

lemma scalePolyRF_dvd_comp {Ω : Type*} [Field Ω] {D c : Polynomial Ω} (hD : D ≠ 0)
    {G H P : Polynomial (Polynomial Ω)} {γ : Polynomial (RatFunc Ω)}
    (hdvd : G.map (polyToRF Ω) ∣
      (H.map (polyToRF Ω)).comp (Polynomial.C (polyToRF Ω c)⁻¹ * P.map (polyToRF Ω)))
    (hP_eq : (Polynomial.C (polyToRF Ω c)⁻¹ * P.map (polyToRF Ω)).comp
      (Polynomial.C (polyToRF Ω D) * Polynomial.X) = Polynomial.C (polyToRF Ω D) * γ) :
    scalePolyRF D G ∣ (scalePolyRF D H).comp γ := by
  have hDrf : polyToRF Ω D ≠ 0 := mt (polyToRF_eq_zero_iff D).mp hD
  obtain ⟨Q, hQ⟩ := hdvd
  let sD := Polynomial.C (polyToRF Ω D) * Polynomial.X
  have hcomp := congrArg (fun p => p.comp sD) hQ
  rw [Polynomial.comp_assoc, hP_eq, Polynomial.mul_comp] at hcomp
  refine ⟨Polynomial.C ((polyToRF Ω D) ^ H.natDegree)⁻¹ *
      Polynomial.C ((polyToRF Ω D) ^ G.natDegree) * Q.comp sD, ?_⟩
  dsimp only [scalePolyRF]
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, hcomp]
  have hinv : Polynomial.C ((polyToRF Ω D) ^ G.natDegree)⁻¹ * Polynomial.C ((polyToRF Ω D) ^ G.natDegree) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero _ hDrf), Polynomial.C_1]
  calc Polynomial.C ((polyToRF Ω D) ^ H.natDegree)⁻¹ * ((G.map (polyToRF Ω)).comp sD * Q.comp sD)
      = (Polynomial.C ((polyToRF Ω D) ^ G.natDegree)⁻¹ * Polynomial.C ((polyToRF Ω D) ^ G.natDegree)) *
          Polynomial.C ((polyToRF Ω D) ^ H.natDegree)⁻¹ * ((G.map (polyToRF Ω)).comp sD * Q.comp sD) := by
            rw [hinv, one_mul]
    _ = Polynomial.C ((polyToRF Ω D) ^ G.natDegree)⁻¹ * (G.map (polyToRF Ω)).comp sD *
          (Polynomial.C ((polyToRF Ω D) ^ H.natDegree)⁻¹ * Polynomial.C ((polyToRF Ω D) ^ G.natDegree) * Q.comp sD) := by
            ring

/-- `frobCardHom K` commutes with `ratFuncSpecHom (⊤ : Subring K̄).subtype (iK x₀)`. -/
lemma ratFuncSpecHom_frob (K : Type) [Field K] [Fintype K] (x₀ : K) :
    let Ω := AlgebraicClosure K
    let iK := algebraMap K Ω
    let frob := frobCardHom K
    let R_x0 := ratFuncSpecSubring (⊤ : Subring Ω).subtype (iK x₀)
    let ev_x0 := ratFuncSpecHom (⊤ : Subring Ω).subtype (iK x₀)
    ∀ y (hy : y ∈ R_x0),
      ∃ hfy : ratFuncMapRingHom frob y ∈ R_x0,
        ev_x0 ⟨ratFuncMapRingHom frob y, hfy⟩ = frob (ev_x0 ⟨y, hy⟩) := by
  intro Ω iK frob R_x0 ev_x0 y hy
  obtain ⟨p, q, hp_mem, hq_mem, hq_ev, hy_eq⟩ := hy
  have hmap_top : ∀ r : Polynomial Ω,
      polyMapSubring (⊤ : Subring Ω).subtype r (fun _ => Subring.mem_top _) = r := by
    intro r; ext j; rw [polyMapSubring_coeff]; rfl
  have hq_ev' : q.eval (iK x₀) ≠ 0 := by rwa [hmap_top] at hq_ev
  have hev_frob : ∀ r : Polynomial Ω, (r.map frob).eval (iK x₀) = frob (r.eval (iK x₀)) := fun r => by
    rw [Polynomial.eval_map]
    conv_lhs => rw [← frobCardHom_algebraMap K x₀]
    change Polynomial.eval₂ (frob.comp (RingHom.id Ω)) (frob (iK x₀)) r = _
    rw [← Polynomial.hom_eval₂]; rfl
  have hqf_ev : (q.map frob).eval (iK x₀) ≠ 0 := by
    rw [hev_frob q, frobCardHom_apply]
    exact pow_ne_zero _ hq_ev'
  have hfy : ratFuncMapRingHom frob y ∈ R_x0 := by
    refine ⟨p.map frob, q.map frob, fun _ => Subring.mem_top _, fun _ => Subring.mem_top _, ?_, ?_⟩
    · rw [hmap_top]; exact hqf_ev
    · rw [hy_eq, map_div₀, ratFuncMapRingHom_polyToRF, ratFuncMapRingHom_polyToRF]
  refine ⟨hfy, ?_⟩
  have hev1 : ev_x0 ⟨y, ⟨p, q, hp_mem, hq_mem, hq_ev, hy_eq⟩⟩ = p.eval (iK x₀) / q.eval (iK x₀) := by
    obtain ⟨hmem1, h⟩ := ratFuncSpecHom_div (⊤ : Subring Ω).subtype (iK x₀) hp_mem hq_mem hq_ev
    have hsub : (⟨y, ⟨p, q, hp_mem, hq_mem, hq_ev, hy_eq⟩⟩ : R_x0) =
        ⟨polyToRF Ω p / polyToRF Ω q, hmem1⟩ := Subtype.ext hy_eq
    rw [hsub, h]
    have hp_top : polyMapSubring (⊤ : Subring Ω).subtype p hp_mem = p := by
      ext j; rw [polyMapSubring_coeff]; rfl
    have hq_top : polyMapSubring (⊤ : Subring Ω).subtype q hq_mem = q := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rw [hp_top, hq_top]
  have hev2 : ev_x0 ⟨ratFuncMapRingHom frob y, hfy⟩ =
      (p.map frob).eval (iK x₀) / (q.map frob).eval (iK x₀) := by
    obtain ⟨hmem2, h⟩ := ratFuncSpecHom_div (⊤ : Subring Ω).subtype (iK x₀)
      (p := p.map frob) (q := q.map frob)
      (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _) (by rw [hmap_top]; exact hqf_ev)
    have hsub : (⟨ratFuncMapRingHom frob y, hfy⟩ : R_x0) =
        ⟨polyToRF Ω (p.map frob) / polyToRF Ω (q.map frob), hmem2⟩ :=
      Subtype.ext (by
        have h1 : ratFuncMapRingHom frob y = polyToRF Ω (p.map frob) / polyToRF Ω (q.map frob) := by
          rw [hy_eq, map_div₀, ratFuncMapRingHom_polyToRF, ratFuncMapRingHom_polyToRF]
        exact h1)
    rw [hsub, h]
    rw [hmap_top, hmap_top]
  rw [hev1, hev2, map_div₀, hev_frob p, hev_frob q]

/-! ## Section 3: Subring-Integral `P_γ ∈ F'[X][W]` Clearing `cGal` -/

/-- Build `P_γ ∈ F'[X][W]` for any `γ ∈ galElems` such that:
1. All coefficients of `P_γ` lie in `R'`.
2. `(C (polyToRF F' cGal)⁻¹ * P_γ.map (polyToRF F')).comp (C (polyToRF F' D) * X) = C (polyToRF F' D) * γ_F'`.
3. For any ring hom `φ : R' →+* Ω` with `cGal^φ ≠ 0` and `D^φ ≠ 0`, the specialized polynomial
   `P_Ω := bivMapSubring φ P_γ` satisfies the same identity over `RatFunc Ω`! -/
lemma buildPgal_subring {α : Type} {K' : CompField α} {F' : Type} [Field F']
    (M' : CompFieldModel K' F') {R' : Subring F'}
    (D : Poly α) (hD_v : M'.PolyValid D) (hD_ne : M'.polyToF D ≠ 0)
    (hD_R' : ∀ k, (M'.polyToF D).coeff k ∈ R')
    (df : ℕ)
    (galElems : List (Poly (RatFuncPoly α)))
    (hgal_v : ∀ γ ∈ galElems, (ratFuncModel M').PolyValid γ)
    (hgal_R' : ∀ γ ∈ galElems, ∀ rf ∈ γ,
      (∀ k, (M'.polyToF rf.num).coeff k ∈ R') ∧ (∀ k, (M'.polyToF rf.den).coeff k ∈ R'))
    (γ : Poly (RatFuncPoly α)) (hγ : γ ∈ galElems)
    (hγ_deg : ((ratFuncModel M').polyToF γ).natDegree ≤ df) :
    let cGal : Poly α := galElems.foldl (fun acc g =>
      g.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) (polyPow K' D df)
    ∃ P : Polynomial (Polynomial F'),
      (∀ j k, (P.coeff j).coeff k ∈ R') ∧
      (∀ j, (P.coeff j).natDegree ≤
        (M'.polyToF cGal).natDegree +
          (galElems.foldl (fun acc g => max acc (g.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) 0)) 0) +
          (df + 1 - j) * (M'.polyToF D).natDegree) ∧
      P.natDegree ≤ df ∧
      (Polynomial.C (polyToRF F' (M'.polyToF cGal))⁻¹ * P.map (polyToRF F')).comp
        (Polynomial.C (polyToRF F' (M'.polyToF D)) * Polynomial.X) =
        Polynomial.C (polyToRF F' (M'.polyToF D)) * (ratFuncModel M').polyToF γ := by
  intro cGal
  -- First show `cGal` factors in `R'[X]` as `(M'.polyToF D)^df * (M'.polyToF rf.den) * r` with `r ∈ R'[X]`!
  have hprod_mem : ∀ (l : List (Poly (RatFuncPoly α))) (acc : Poly α),
      (∀ g ∈ l, (ratFuncModel M').PolyValid g) →
      (∀ g ∈ l, ∀ rf ∈ g, ∀ k, (M'.polyToF rf.den).coeff k ∈ R') →
      M'.PolyValid acc → (∀ k, (M'.polyToF acc).coeff k ∈ R') →
      ∀ g ∈ l, ∀ rf ∈ g,
        ∃ r : Polynomial F', (∀ k, r.coeff k ∈ R') ∧
          M'.polyToF (l.foldl (fun a g' => g'.foldl (fun a2 rf' => polyMul K' a2 rf'.den) a) acc) =
            M'.polyToF acc * M'.polyToF rf.den * r := by
    have hinner : ∀ (g : Poly (RatFuncPoly α)) (acc : Poly α),
        (ratFuncModel M').PolyValid g →
        (∀ rf ∈ g, ∀ k, (M'.polyToF rf.den).coeff k ∈ R') →
        M'.PolyValid acc → (∀ k, (M'.polyToF acc).coeff k ∈ R') →
        M'.PolyValid (g.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) ∧
        (∀ k, (M'.polyToF (g.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc)).coeff k ∈ R') ∧
        (∃ q : Polynomial F', (∀ k, q.coeff k ∈ R') ∧
          M'.polyToF (g.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) = M'.polyToF acc * q) ∧
        (∀ rf ∈ g, ∃ r : Polynomial F', (∀ k, r.coeff k ∈ R') ∧
          M'.polyToF (g.foldl (fun a2 rf' => polyMul K' a2 rf'.den) acc) =
            M'.polyToF acc * M'.polyToF rf.den * r) := by
      intro g; induction g with
      | nil =>
          intro acc _ _ hacc_v hacc_R
          exact ⟨hacc_v, hacc_R, ⟨1, fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem], by simp⟩,
            fun _ h => by simp at h⟩
      | cons rf tl ih =>
          intro acc hg_v hg_R hacc_v hacc_R
          have hrf_v := hg_v rf (List.mem_cons_self ..)
          have hrf_R := hg_R rf (List.mem_cons_self ..)
          have hmul_v := M'.polyValid_mul hacc_v hrf_v.2.1
          have hmul_eq := M'.polyToF_mul hacc_v hrf_v.2.1
          have hmul_R : ∀ k, (M'.polyToF (polyMul K' acc rf.den)).coeff k ∈ R' := by
            intro k; rw [hmul_eq, Polynomial.coeff_mul]
            exact R'.sum_mem fun x _ => R'.mul_mem (hacc_R x.1) (hrf_R x.2)
          obtain ⟨hr_v, hr_R, ⟨q, hq_R, hq_eq⟩, hr_all⟩ :=
            ih (polyMul K' acc rf.den) (fun x hx => hg_v x (List.mem_cons_of_mem _ hx))
              (fun x hx => hg_R x (List.mem_cons_of_mem _ hx)) hmul_v hmul_R
          refine ⟨hr_v, hr_R, ⟨M'.polyToF rf.den * q, fun k => by
              rw [Polynomial.coeff_mul]; exact R'.sum_mem fun x _ => R'.mul_mem (hrf_R x.1) (hq_R x.2), by
              change M'.polyToF (tl.foldl _ _) = _; rw [hq_eq, hmul_eq]; ring⟩, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨q, hq_R, by change M'.polyToF (tl.foldl _ _) = _; rw [hq_eq, hmul_eq]⟩
          · obtain ⟨r, hr_R', hr_eq⟩ := hr_all x hx'
            exact ⟨M'.polyToF rf.den * r, fun k => by
                rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hrf_R y.1) (hr_R' y.2), by
                change M'.polyToF (tl.foldl _ _) = _; rw [hr_eq, hmul_eq]; ring⟩
    intro l; induction l with
    | nil => intro _ _ _ _ _ _ h; simp at h
    | cons g tl ih =>
        intro acc hl_v hl_R hacc_v hacc_R g' hg' rf hrf
        obtain ⟨h1_v, h1_R, ⟨q1, hq1_R, hq1_eq⟩, h1_all⟩ :=
          hinner g acc (hl_v g (List.mem_cons_self ..)) (hl_R g (List.mem_cons_self ..)) hacc_v hacc_R
        have htl_mul : ∀ (l' : List (Poly (RatFuncPoly α))) (a0 : Poly α),
            (∀ g0 ∈ l', (ratFuncModel M').PolyValid g0) →
            (∀ g0 ∈ l', ∀ rf0 ∈ g0, ∀ k, (M'.polyToF rf0.den).coeff k ∈ R') →
            M'.PolyValid a0 → (∀ k, (M'.polyToF a0).coeff k ∈ R') →
            ∃ q : Polynomial F', (∀ k, q.coeff k ∈ R') ∧
              M'.polyToF (l'.foldl (fun a g0 => g0.foldl (fun a2 rf0 => polyMul K' a2 rf0.den) a) a0) =
                M'.polyToF a0 * q := by
          intro l'; induction l' with
          | nil =>
              intro a0 _ _ _ _
              exact ⟨1, fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem], by simp⟩
          | cons g0 tl0 ih0 =>
              intro a0 hl0_v hl0_R ha0_v ha0_R
              obtain ⟨h0_v, h0_R, ⟨qa, hqa_R, hqa_eq⟩, _⟩ :=
                hinner g0 a0 (hl0_v g0 (List.mem_cons_self ..)) (hl0_R g0 (List.mem_cons_self ..)) ha0_v ha0_R
              obtain ⟨qb, hqb_R, hqb_eq⟩ :=
                ih0 _ (fun x hx => hl0_v x (List.mem_cons_of_mem _ hx))
                  (fun x hx => hl0_R x (List.mem_cons_of_mem _ hx)) h0_v h0_R
              exact ⟨qa * qb, fun k => by
                  rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hqa_R y.1) (hqb_R y.2), by
                  change M'.polyToF (tl0.foldl _ _) = _; rw [hqb_eq, hqa_eq]; ring⟩
        rcases List.mem_cons.mp hg' with rfl | hg''
        · obtain ⟨r1, hr1_R, hr1_eq⟩ := h1_all rf hrf
          obtain ⟨qt, hqt_R, hqt_eq⟩ :=
            htl_mul tl _ (fun x hx => hl_v x (List.mem_cons_of_mem _ hx))
              (fun x hx => hl_R x (List.mem_cons_of_mem _ hx)) h1_v h1_R
          exact ⟨r1 * qt, fun k => by
              rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hr1_R y.1) (hqt_R y.2), by
              change M'.polyToF (tl.foldl _ _) = _; rw [hqt_eq, hr1_eq]; ring⟩
        · obtain ⟨r2, hr2_R, hr2_eq⟩ :=
            ih _ (fun x hx => hl_v x (List.mem_cons_of_mem _ hx))
              (fun x hx => hl_R x (List.mem_cons_of_mem _ hx)) h1_v h1_R g' hg'' rf hrf
          exact ⟨q1 * r2, fun k => by
              rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hq1_R y.1) (hr2_R y.2), by
              change M'.polyToF (tl.foldl _ _) = _; rw [hr2_eq, hq1_eq]; ring⟩
  obtain ⟨hpow_v, hpow_eq⟩ := polyPow_spec M' hD_v df
  have hpow_R : ∀ n k, ((M'.polyToF D) ^ n).coeff k ∈ R' := by
    intro n; induction n with
    | zero => intro k; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
    | succ m ih =>
        intro k; rw [pow_succ, Polynomial.coeff_mul]
        exact R'.sum_mem fun y _ => R'.mul_mem (ih y.1) (hD_R' y.2)
  have hDdf_R : ∀ k, (M'.polyToF (polyPow K' D df)).coeff k ∈ R' := by
    rw [hpow_eq]; exact hpow_R df
  have hrf_factor : ∀ rf ∈ γ, ∃ r : Polynomial F', (∀ k, r.coeff k ∈ R') ∧
      M'.polyToF cGal = (M'.polyToF D) ^ df * M'.polyToF rf.den * r := by
    intro rf hrf
    obtain ⟨r, hr_R, hr_eq⟩ := hprod_mem galElems (polyPow K' D df) hgal_v
      (fun g hg rf' hrf' => (hgal_R' g hg rf' hrf').2) hpow_v hDdf_R γ hγ rf hrf
    exact ⟨r, hr_R, by rw [← hpow_eq]; exact hr_eq⟩
  have hcGal_spec := cGal_divisibility M' D df hD_v hD_ne galElems hgal_v
  have hcGal_ne : M'.polyToF cGal ≠ 0 := hcGal_spec.2.1
  -- Construct `P`:
  classical
  let coeffP (j : ℕ) : Polynomial F' :=
    if hj : j < γ.length ∧ j ≤ df then
      let rf := γ[j]'(hj.1)
      let r := (hrf_factor rf (List.getElem_mem hj.1)).choose
      M'.polyToF rf.num * r * (M'.polyToF D) ^ (df + 1 - j)
    else 0
  let P : Polynomial (Polynomial F') :=
    ∑ j ∈ Finset.range (df + 1), Polynomial.monomial j (coeffP j)
  have hP_coeff : ∀ j, P.coeff j = coeffP j := by
    intro j
    dsimp only [P]
    change Polynomial.lcoeff (Polynomial F') j _ = _
    rw [map_sum]
    by_cases hj : j < df + 1
    · rw [Finset.sum_eq_single j]
      · exact Polynomial.coeff_monomial_same j _
      · intro k _ hkj; exact Polynomial.coeff_monomial_of_ne _ hkj.symm
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero (fun k hk => by
        change (Polynomial.monomial k (coeffP k)).coeff j = 0
        exact Polynomial.coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hk; omega))]
      dsimp only [coeffP]
      rw [dif_neg (by omega)]
  have hP_R' : ∀ j k, (P.coeff j).coeff k ∈ R' := by
    intro j k; rw [hP_coeff]; dsimp only [coeffP]
    split_ifs with hj
    · set rf := γ[j]'(hj.1)
      have hrf_mem : rf ∈ γ := List.getElem_mem hj.1
      have hr_R := (hrf_factor rf hrf_mem).choose_spec.1
      have hnum_R := (hgal_R' γ hγ rf hrf_mem).1
      rw [Polynomial.coeff_mul]
      refine R'.sum_mem fun y _ => R'.mul_mem ?_ (hpow_R _ y.2)
      rw [Polynomial.coeff_mul]
      exact R'.sum_mem fun z _ => R'.mul_mem (hnum_R z.1) (hr_R z.2)
    · rw [Polynomial.coeff_zero]; exact R'.zero_mem
  have hP_deg_j : ∀ j, (P.coeff j).natDegree ≤
      (M'.polyToF cGal).natDegree +
        (galElems.foldl (fun acc g => max acc (g.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) 0)) 0) +
        (df + 1 - j) * (M'.polyToF D).natDegree := by
    intro j; rw [hP_coeff]; dsimp only [coeffP]
    split_ifs with hj
    · set rf := γ[j]'(hj.1)
      have hrf_mem : rf ∈ γ := List.getElem_mem hj.1
      have hr_eq := (hrf_factor rf hrf_mem).choose_spec.2
      have hnum_le := maxGalNum_bound M' galElems hgal_v γ hγ rf hrf_mem
      have hr_le : (hrf_factor rf hrf_mem).choose.natDegree ≤ (M'.polyToF cGal).natDegree :=
        Polynomial.natDegree_le_of_dvd ⟨(M'.polyToF D) ^ df * M'.polyToF rf.den, hr_eq.trans (mul_comm _ _)⟩ hcGal_ne
      calc (M'.polyToF rf.num * (hrf_factor rf hrf_mem).choose * (M'.polyToF D) ^ (df + 1 - j)).natDegree
          ≤ (M'.polyToF rf.num * (hrf_factor rf hrf_mem).choose).natDegree +
              ((M'.polyToF D) ^ (df + 1 - j)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (M'.polyToF rf.num).natDegree + (hrf_factor rf hrf_mem).choose.natDegree +
              (df + 1 - j) * (M'.polyToF D).natDegree := by
            have h1 := Polynomial.natDegree_mul_le (p := M'.polyToF rf.num) (q := (hrf_factor rf hrf_mem).choose)
            have h2 := Polynomial.natDegree_pow_le (p := M'.polyToF D) (n := df + 1 - j)
            omega
        _ ≤ _ := by omega
    · simp
  have hP_deg : P.natDegree ≤ df := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hP_coeff]; dsimp only [coeffP]; rw [dif_neg (by omega)]
  have hP_comp :
      (Polynomial.C (polyToRF F' (M'.polyToF cGal))⁻¹ * P.map (polyToRF F')).comp
        (Polynomial.C (polyToRF F' (M'.polyToF D)) * Polynomial.X) =
        Polynomial.C (polyToRF F' (M'.polyToF D)) * (ratFuncModel M').polyToF γ := by
    have hDrf : polyToRF F' (M'.polyToF D) ≠ 0 := mt (polyToRF_eq_zero_iff (M'.polyToF D)).mp hD_ne
    have hcrf : polyToRF F' (M'.polyToF cGal) ≠ 0 := mt (polyToRF_eq_zero_iff (M'.polyToF cGal)).mp hcGal_ne
    ext j
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul,
        Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, hP_coeff,
        Polynomial.coeff_C_mul]
    dsimp only [coeffP]
    by_cases hj : j < γ.length ∧ j ≤ df
    · rw [dif_pos hj]
      set rf := γ[j]'(hj.1)
      have hrf_mem : rf ∈ γ := List.getElem_mem hj.1
      have hrf_v := hgal_v γ hγ rf hrf_mem
      have hden_rf : polyToRF F' (M'.polyToF rf.den) ≠ 0 := mt (polyToRF_eq_zero_iff (M'.polyToF rf.den)).mp hrf_v.2.2
      have hr_eq := (hrf_factor rf hrf_mem).choose_spec.2
      have hγ_coeff : ((ratFuncModel M').polyToF γ).coeff j =
          polyToRF F' (M'.polyToF rf.num) / polyToRF F' (M'.polyToF rf.den) := by
        rw [(ratFuncModel M').polyToF_coeff, List.getElem?_eq_getElem hj.1]; rfl
      rw [hγ_coeff]
      have hcrf_eq : polyToRF F' (M'.polyToF cGal) =
          (polyToRF F' (M'.polyToF D)) ^ df * polyToRF F' (M'.polyToF rf.den) *
            polyToRF F' (hrf_factor rf hrf_mem).choose := by
        have h := congrArg (polyToRF F') hr_eq
        simpa only [map_mul, map_pow] using h
      have hr_rf : polyToRF F' (hrf_factor rf hrf_mem).choose ≠ 0 := by
        intro h0; exact hcrf (by rw [hcrf_eq, h0, mul_zero])
      rw [map_mul, map_mul, map_pow, hcrf_eq]
      have hexp : (polyToRF F' (M'.polyToF D)) ^ (df + 1 - j) * (polyToRF F' (M'.polyToF D)) ^ j =
          (polyToRF F' (M'.polyToF D)) ^ df * polyToRF F' (M'.polyToF D) := by
        rw [← pow_add, show df + 1 - j + j = df + 1 by omega, pow_succ]
      set rF := polyToRF F' (hrf_factor rf hrf_mem).choose
      field_simp [hDrf, hden_rf, hr_rf]
      rw [mul_assoc, hexp]; ring
    · rw [dif_neg hj, map_zero, zero_mul, mul_zero]
      have h0 : ((ratFuncModel M').polyToF γ).coeff j = 0 := by
        by_cases h1 : j < γ.length
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [(ratFuncModel M').polyToF_coeff, List.getElem?_eq_none (by omega)]
      rw [h0, mul_zero]
  exact ⟨P, hP_R', hP_deg_j, hP_deg, hP_comp⟩

/-! ## Section 4: Backward Direction (`elimExFree_nontriv_bwd`) -/

/-- Backward direction of nontrivial free-variable elimination:
if `a` lies on `stMain` and there exists `x₀ : K` such that `st.Holds engM hK (Fin.cons x₀ a)`,
then `stMain.Holds engM hK a`. -/
theorem elimExFree_nontriv_bwd {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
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
    (hnontriv : ¬ galElems.length ≤ 1)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound)
    (a : Fin n → K)
    (hst_h : towerStratumHeight eng.elemHeight
      (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con) ≤ bound) :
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
    let cGal : Poly (s'.Elem α₀) :=
      galElems.foldl (fun acc γ =>
        γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) (polyPow K' D df)
    let discCov := polyResultant (ratFuncField K') covTrim (polyDeriv (ratFuncField K') covTrim)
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
    let hGS1 := max (polyHeightTower eng.elemHeight gs.basePt)
      (max (polyListHeightTower eng.elemHeight gs.rootsW)
        (max (polyListHeightTower eng.elemHeight gs.witnesses)
          (gs.geomFactors.foldl (fun acc G =>
            max acc (G.foldl (fun a2 p => max a2 (polyListHeightTower eng.elemHeight p)) 1)) 1)))
    let hGS2 := max (elemHeightTower eng.elemHeight discGS)
      (max (elemHeightTower eng.elemHeight da0Norm)
        (max (elemHeightTower eng.elemHeight discFa0Norm)
          (max (polyHeightTower eng.elemHeight D)
            (max (polyHeightTower eng.elemHeight gs.minpoly)
              (max (polyListHeightTower eng.elemHeight gs.galElems)
                (max (polyHeightTower eng.elemHeight discCov.num)
                  (max (polyHeightTower eng.elemHeight discCov.den)
                    (max (polyHeightTower eng.elemHeight cGal)
                      (witNorms.foldl (fun acc w => max acc (elemHeightTower eng.elemHeight w)) 1)))))))))
    let hGS := max hGS1 hGS2
    hGS ≤ bound →
    stMain.PointOn engM hK a →
    (∃ x₀ : K, (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con).Holds engM hK (Fin.cons x₀ a)) →
    stMain.Holds engM hK a := by
  intro K' covTrim gs L0 df Fbiv D FmonK cGal discCov D_a0 con' witNorms da0Norm FmonL Fmon_a0
    discFa0 discFa0Norm nzLCs discGS gsDens badList stMain hGS1 hGS2 hGS hh_bound hptMain ⟨x₀, hholds⟩
  set st : TowerStratum α₀ (n + 1) :=
    TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con
  -- 1. Unpack `elimExFree_nontriv_con_and_wf` and `elimExFree_nontriv_covering`:
  obtain ⟨hm_v, hm_irred, G1, e_G, e_L, act, H, hH_norm, hG1_head, hG1_mem, heG_root, heL_root,
    hact_one, hact_mul, hact_mem, hact_trans, hact_comm, hH_mem, hH_card, hact_root, hcon'_iff,
    hstMain_wf, hcov_def_nz, htd_mem, hbad_wf⟩ :=
    elimExFree_nontriv_con_and_wf engM hB' hwf hnontriv
  haveI : Fact (Irreducible (M'.polyToF gs.minpoly)) := ⟨hm_irred⟩
  haveI : Fact (Irreducible ((ratFuncModel M').polyToF coverPoly)) := ⟨hwf.cover_irred⟩
  set ML0 := M'.extFieldModel gs.minpoly hm_v
  set m := M'.polyToF gs.minpoly
  set f := (ratFuncModel M').polyToF coverPoly
  -- 2. Unpack `hptMain` and align with `(F', M', hB')`:
  obtain ⟨F1, instF1, M1, hB1, R', φ', hsp', hnzMain, hm_def, hgal_def, hm_R', hm_sep⟩ := hptMain
  obtain ⟨rfl, hinst1, hM1⟩ := TowerWF.det hB' hB1
  cases hinst1; cases hM1
  -- 3. Unpack `hholds` and align with `(RatFunc F', ratFuncModel M', .free hB')`:
  obtain ⟨F2, instF2, M2, hB2, R2, φ2, hsp2, hnz_st, hcov_st, hgal_st, hcov_R2, hcov_sep2,
    z, j_gal, hγ_R2, hz_root, hz_frob, hcon_j⟩ := hholds
  obtain ⟨rfl, hinst2, hM2⟩ := TowerWF.det (.free hB') hB2
  cases hinst2; cases hM2
  have hsp_free : TowerSpec engM hK (.free hB') (Fin.cons x₀ a)
      (ratFuncSpecSubring φ' x₀) (ratFuncSpecHom φ' x₀) := TowerSpec.free hsp'
  obtain ⟨rfl, hφ2⟩ := TowerSpec.det hsp_free hsp2
  subst hφ2
  -- 4. Pick a root `α₀_K : K̄` of `gs.minpoly^φ'` and the matching Frobenius index `idx : Fin gs.galElems.length`:
  let Ω := AlgebraicClosure K
  let iK := algebraMap K Ω
  have hm_mon : m.Monic := hstMain_wf.cover_monic
  have hm_deg_pos : 1 ≤ m.natDegree := by
    by_contra h0
    have h0' : m.natDegree = 0 := by omega
    exact hm_irred.not_isUnit (by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0']; exact isUnit_one)
  have hmK_mon : (polyMapSubring φ' m hm_R').Monic := (polyMapSubring_monic φ' hm_R' hm_mon).1
  have hmK_deg : (polyMapSubring φ' m hm_R').natDegree = m.natDegree := (polyMapSubring_monic φ' hm_R' hm_mon).2
  have hmΩ_deg : ((polyMapSubring φ' m hm_R').map iK).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective iK.injective, Polynomial.degree_eq_natDegree hmK_mon.ne_zero, hmK_deg]
    intro h0
    have h0' : m.natDegree = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨α₀_K, hα₀_root⟩ := IsAlgClosed.exists_root ((polyMapSubring φ' m hm_R').map iK) hmΩ_deg
  have hα₀_ev : ((polyMapSubring φ' m hm_R').map iK).eval α₀_K = 0 := Polynomial.IsRoot.eq_zero hα₀_root
  obtain ⟨idx, hidx_R', hidx_frob, _, hholds_iff_idx⟩ :=
    TowerStratum.holds_iff_at_root hstMain_wf hsp' hnzMain hm_def hgal_def hm_R' hm_sep α₀_K hα₀_ev
  refine hholds_iff_idx.mpr ?_
  -- 5. Build `R_L = adjoinRootLocSubring (iK.comp φ') ...` and `ψ = adjoinRootLocHom ...`:
  have hα₀_comp : (polyMapSubring (iK.comp φ') m hm_R').eval α₀_K = 0 := by
    rw [polyMapSubring_comp_left]; exact hα₀_ev
  let R_L := adjoinRootLocSubring (iK.comp φ') hm_mon hm_R' hα₀_comp
  let ψ := adjoinRootLocHom (iK.comp φ') hm_mon hm_R' hα₀_comp
  have hψ_frob := adjoinRootLocHom_gal_eq_frob φ' hm_mon hm_R' hidx_R'
    hα₀_comp (e_L idx) (heL_root idx) hidx_frob
  -- 6. Show `D`, `cGal`, `gs.geomFactors`, `coverPoly`, `galElems` all have coefficients in `R'` / `R_L`!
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
  obtain ⟨hm_v', hm_irred', hm_mon', _, _, _, _, _, ha0_v', hroots_v', hroots_nd', _, _, hFmonL_a0', hgf_eq', _⟩ :=
    hgs_spec
  obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M' hm_v hstMain_wf.cover_monic FmonK hFmonK_v
  have hFmonL_mon : (ML0.bivToF FmonL).Monic := by rw [hFmonL_eq]; exact hFmonK_mon.map _
  have hFmonL_deg : (ML0.bivToF FmonL).natDegree = df := by
    rw [hFmonL_eq, hFmonK_mon.natDegree_map, hFmonK_deg]
  have htrim_idem_gen : ∀ {α : Type} (Kc : CompField α) (l : Poly α),
      polyTrim Kc (polyTrim Kc l) = polyTrim Kc l := by
    intro α Kc l; induction l with
    | nil => rfl
    | cons a tl ih =>
        have h1 : polyTrim Kc (a :: tl) =
            if (polyTrim Kc tl).isEmpty && Kc.isZero a then [] else a :: polyTrim Kc tl := rfl
        rw [h1]
        by_cases h : ((polyTrim Kc tl).isEmpty && Kc.isZero a) = true
        · rw [if_pos h]; rfl
        · rw [if_neg h]
          have h2 : polyTrim Kc (a :: polyTrim Kc tl) =
              if (polyTrim Kc (polyTrim Kc tl)).isEmpty && Kc.isZero a then []
              else a :: polyTrim Kc (polyTrim Kc tl) := rfl
          rw [h2, ih, if_neg h]
  have hcovTrim_idem : polyTrim (ratFuncField K') covTrim = covTrim := htrim_idem_gen _ coverPoly
  rw [hcovTrim_idem] at hFmonL_a0' hgf_eq'
  have hgf_spec := ML0.geomFactor_spec.{0, 0} hFmonL_v hFmonL_mon
    (by rw [hFmonL_deg]; have : df = f.natDegree := hdf_eq; omega)
    ha0_v' hroots_v' hroots_nd' hFmonL_a0'
  rw [← hgf_eq'] at hgf_spec
  -- Helper: `ElemDefinedAt` for elements whose denoms are in `gsDens`:
  have hfold_max : ∀ {α : Type} (f : α → ℕ) (l : List α) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init := by
    intro α f l; induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a tl ih =>
        intro init; obtain ⟨ha, hb⟩ := ih (max init (f a))
        refine ⟨le_trans (le_max_left _ _) ha, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans (le_max_right _ _) ha
        · exact hb x hx'
  have hfold_mono : ∀ {α : Type} (f : α → ℕ) (l : List α) {i₁ i₂ : ℕ}, i₁ ≤ i₂ →
      l.foldl (fun acc x => max acc (f x)) i₁ ≤ l.foldl (fun acc x => max acc (f x)) i₂ := by
    intro α f l; induction l with
    | nil => intro _ _ h; exact h
    | cons a tl ih => intro _ _ h; exact ih (max_le_max_right _ h)
  have hmem_bad : ∀ d, M'.valid d → M'.toF d ≠ 0 →
      d ∈ (discGS :: da0Norm :: discFa0Norm ::
        polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
        elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
        elemDenoms eng.K₀ B' discFa0Norm ++
        witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++ gsDens ++
        towerDenoms eng.K₀ B') → d ∈ badList := fun d hdv hd_ne hmem => by
    refine List.mem_filter.mpr ⟨hmem, ?_⟩
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun h => hd_ne ((M'.isZero_iff hdv).mp h)
  have hdef_of_gsDens : ∀ (p : Poly (s'.Elem α₀)), M'.PolyValid p →
      polyHeightTower eng.elemHeight p ≤ bound →
      (∀ d ∈ polyDenoms eng.K₀ B' p, d ∈ gsDens) →
      ∀ j, (M'.polyToF p).coeff j ∈ R' := by
    intro p hp hp_h hp_dens
    refine poly_mem_subring_of_defined hsp' fun c hc => ?_
    have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
      le_trans ((hfold_max _ p 1).2 c hc) hp_h
    refine elemDefinedAt_of_elemDenoms hsp' c (hp c hc) hc_h fun d hd => ?_
    have hdv := elemDenoms_valid hB' c (hp c hc) d hd
    have hdbad : d ∈ badList := hmem_bad d hdv.1 hdv.2 (List.mem_append_left _
      (List.mem_append_right _ (hp_dens d (List.mem_flatMap.mpr ⟨c, hc, hd⟩))))
    exact (hnzMain d hdbad).2
  have hD_R' : ∀ k, (M'.polyToF D).coeff k ∈ R' := by
    refine hdef_of_gsDens D hD_v
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hh_bound))))) fun d hd => ?_
    simp only [gsDens, List.mem_append]; left; left; left; right; exact hd
  have hD_LC_nz : (polyMapSubring φ' (M'.polyToF D) hD_R') ≠ 0 := by
    have hlc_pair := polyLC_toF M' hD_v hD_ne
    have hlc_idem : polyLC K' (polyTrim K' D) = polyLC K' D := by
      dsimp only [polyLC]; rw [htrim_idem_gen]
    rw [hlc_idem] at hlc_pair
    obtain ⟨hlc_v, hlc_eq⟩ := hlc_pair
    have hlc_ne : M'.toF (polyLC K' D) ≠ 0 := by
      rw [hlc_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    have hlc_bad : polyLC K' D ∈ badList :=
      hmem_bad _ hlc_v hlc_ne (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))
    obtain ⟨_, hlc_R', hlc_φ⟩ := hnzMain _ hlc_bad
    intro h0
    have hc := congrArg (fun p : Polynomial K => p.coeff (M'.polyToF D).natDegree) h0
    rw [polyMapSubring_coeff, Polynomial.coeff_zero] at hc
    have hsub : (⟨(M'.polyToF D).coeff (M'.polyToF D).natDegree, hD_R' _⟩ : R') = ⟨M'.toF (polyLC K' D), hlc_R'⟩ :=
      Subtype.ext hlc_eq.symm
    rw [hsub] at hc; exact hlc_φ hc
  have hD_Ω_ne : (polyMapSubring φ' (M'.polyToF D) hD_R').map iK ≠ 0 := fun h0 =>
    hD_LC_nz (Polynomial.map_injective iK iK.injective (h0.trans (Polynomial.map_zero _).symm))
  have hcGal_spec := cGal_divisibility M' D df hD_v hD_ne galElems (fun g hg => (hwf.gal_valid g hg).1)
  have hcGal_R' : ∀ k, (M'.polyToF cGal).coeff k ∈ R' := by
    have hcGal_h : polyHeightTower eng.elemHeight cGal ≤ bound := by
      simp only [hGS, hGS2, max_le_iff] at hh_bound
      exact hh_bound.2.2.2.2.2.2.2.2.2.1
    refine hdef_of_gsDens cGal hcGal_spec.1 hcGal_h fun d hd => ?_
    simp only [gsDens, List.mem_append]; right; exact hd
  have hcGal_LC_nz : (polyMapSubring φ' (M'.polyToF cGal) hcGal_R') ≠ 0 := by
    have hlc_pair := polyLC_toF M' hcGal_spec.1 hcGal_spec.2.1
    have hlc_idem : polyLC K' (polyTrim K' cGal) = polyLC K' cGal := by
      dsimp only [polyLC]; rw [htrim_idem_gen]
    rw [hlc_idem] at hlc_pair
    obtain ⟨hlc_v, hlc_eq⟩ := hlc_pair
    have hlc_ne : M'.toF (polyLC K' cGal) ≠ 0 := by
      rw [hlc_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hcGal_spec.2.1
    have hlc_bad : polyLC K' cGal ∈ badList :=
      hmem_bad _ hlc_v hlc_ne (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))))
    obtain ⟨_, hlc_R', hlc_φ⟩ := hnzMain _ hlc_bad
    intro h0
    have hc := congrArg (fun p : Polynomial K => p.coeff (M'.polyToF cGal).natDegree) h0
    rw [polyMapSubring_coeff, Polynomial.coeff_zero] at hc
    have hsub : (⟨(M'.polyToF cGal).coeff (M'.polyToF cGal).natDegree, hcGal_R' _⟩ : R') =
        ⟨M'.toF (polyLC K' cGal), hlc_R'⟩ := Subtype.ext hlc_eq.symm
    rw [hsub] at hc; exact hlc_φ hc
  -- Every `G ∈ gs.geomFactors` has all coefficients in `R_L`!
  have hgf_R_L : ∀ G ∈ gs.geomFactors, ∀ j k, ((ML0.bivToF G).coeff j).coeff k ∈ R_L := by
    intro G hG j k
    rw [ML0.bivToF_coeff]
    by_cases hj : j < G.length
    · rw [List.getElem?_eq_getElem hj, ML0.polyToF_coeff]
      by_cases hk : k < G[j].length
      · rw [List.getElem?_eq_getElem hk]
        set p := G[j][k]
        have hp_v : M'.PolyValid p := ((hgf_spec.1 G hG).1 _ (List.getElem_mem hj) _ (List.getElem_mem hk)).1
        have hp_h : polyHeightTower eng.elemHeight p ≤ bound := by
          have h1 : polyHeightTower eng.elemHeight p ≤ polyListHeightTower eng.elemHeight G[j] :=
            (hfold_max _ G[j] 1).2 p (List.getElem_mem hk)
          have h2 : polyListHeightTower eng.elemHeight G[j] ≤
              G.foldl (fun a2 q => max a2 (polyListHeightTower eng.elemHeight q)) 1 :=
            (hfold_max _ G 1).2 G[j] (List.getElem_mem hj)
          have h3 := (hfold_max (fun G' => G'.foldl (fun a2 q => max a2 (polyListHeightTower eng.elemHeight q)) 1)
            gs.geomFactors 1).2 G hG
          exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_left _ _) hh_bound))))))
        have hp_R' : ∀ l, (M'.polyToF p).coeff l ∈ R' :=
          hdef_of_gsDens p hp_v hp_h fun d hd => by
            simp only [gsDens, List.mem_append]
            left; left; left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨G, hG, List.mem_flatMap.mpr ⟨G[j], List.getElem_mem hj,
              List.mem_flatMap.mpr ⟨p, List.getElem_mem hk, hd⟩⟩⟩
        change AdjoinRoot.mk m (M'.polyToF p) ∈ R_L
        exact ⟨⟨AdjoinRoot.mk m (M'.polyToF p), ⟨polyLiftSubring (M'.polyToF p) hp_R',
          congrArg (AdjoinRoot.mk m) (polyLiftSubring_map_subtype _ hp_R')⟩⟩,
          1, by rw [map_one]; exact one_ne_zero, by simp⟩
      · rw [List.getElem?_eq_none (by omega)]; exact R_L.zero_mem
    · rw [List.getElem?_eq_none (by omega), Polynomial.coeff_zero]; exact R_L.zero_mem
  have hgf_mapped_R_L : ∀ G ∈ gs.geomFactors.map ML0.bivToF, ∀ j k, (G.coeff j).coeff k ∈ R_L := by
    intro G hG; obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG; exact hgf_R_L G0 hG0
  -- 7. Define `H_G := scalePolyRF D_Ω (bivMapSubring ψ G _)` for `G ∈ gs.geomFactors.map ML0.bivToF`:
  let D_Ω : Polynomial Ω := (polyMapSubring φ' (M'.polyToF D) hD_R').map iK
  let c_Ω : Polynomial Ω := (polyMapSubring φ' (M'.polyToF cGal) hcGal_R').map iK
  have hFmonL_R_L : ∀ j k, ((ML0.bivToF FmonL).coeff j).coeff k ∈ R_L := by
    rw [← hgf_spec.2]
    have haux : ∀ (l : List (Poly (Poly (Poly (s'.Elem α₀))))),
        (∀ G ∈ l, ∀ j k, ((ML0.bivToF G).coeff j).coeff k ∈ R_L) →
        ∀ j k, (((l.map ML0.bivToF).prod).coeff j).coeff k ∈ R_L := by
      intro l; induction l with
      | nil =>
          intro _ j k
          simp only [List.map_nil, List.prod_nil, Polynomial.coeff_one]
          split_ifs
          · rw [Polynomial.coeff_one]; split_ifs <;> simp [R_L.one_mem, R_L.zero_mem]
          · rw [Polynomial.coeff_zero]; exact R_L.zero_mem
      | cons G0 tl ih =>
          intro hl j k
          simp only [List.map_cons, List.prod_cons, Polynomial.coeff_mul]
          have hG0 := hl G0 (List.mem_cons_self ..)
          have htl := ih (fun G' hG' => hl G' (List.mem_cons_of_mem _ hG'))
          change Polynomial.lcoeff (AdjoinRoot m) k _ ∈ R_L
          rw [map_sum]
          refine R_L.sum_mem fun x _ => ?_
          change ((ML0.bivToF G0).coeff x.1 * (tl.map ML0.bivToF).prod.coeff x.2).coeff k ∈ R_L
          rw [Polynomial.coeff_mul]
          exact R_L.sum_mem fun y _ => R_L.mul_mem (hG0 x.1 y.1) (htl x.2 y.2)
    exact haux gs.geomFactors hgf_R_L
  -- Product of `H_G` equals `f_Ω` (the cover poly `f` mapped to `(RatFunc Ω)[Z]`):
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
  -- Define `f_Ω : Polynomial (RatFunc Ω)` via `scalePolyRF D_Ω (bivMapSubring ψ (ML0.bivToF FmonL) hFmonL_R_L)`:
  let f_Ω : Polynomial (RatFunc Ω) := scalePolyRF D_Ω (bivMapSubring ψ (ML0.bivToF FmonL) hFmonL_R_L)
  have hf_Ω_mon : f_Ω.Monic :=
    (scalePolyRF_monic hD_Ω_ne (bivMapSubring_monic ψ hFmonL_R_L hFmonL_mon).1).1
  -- Show `f_Ω` equals the specialization of `f` to `RatFunc Ω` (and is regular at `iK x₀` with value `(polyMapSubring φ2 f hcov_R2).map iK`)!
  let R_x0 := ratFuncSpecSubring (⊤ : Subring Ω).subtype (iK x₀)
  let ev_x0 := ratFuncSpecHom (⊤ : Subring Ω).subtype (iK x₀)
  have hmap_R'_to_Ω : ∀ (u : RatFunc F') (hu : u ∈ ratFuncSpecSubring φ' x₀),
      ∃ (u_Ω : RatFunc Ω) (hu_Ω : u_Ω ∈ R_x0),
        ev_x0 ⟨u_Ω, hu_Ω⟩ = iK (ratFuncSpecHom φ' x₀ ⟨u, hu⟩) ∧
        ∀ (p q : Polynomial F') (hp : ∀ k, p.coeff k ∈ R') (hq : ∀ k, q.coeff k ∈ R'),
          (polyMapSubring φ' q hq) ≠ 0 →
          u = polyToRF F' p / polyToRF F' q →
          u_Ω = polyToRF Ω ((polyMapSubring φ' p hp).map iK) /
                polyToRF Ω ((polyMapSubring φ' q hq).map iK) := by
    intro u hu
    obtain ⟨p0, q0, hp0, hq0, hq0_ev, hu_eq⟩ := hu
    have hmap_top : ∀ r : Polynomial Ω,
        polyMapSubring (⊤ : Subring Ω).subtype r (fun _ => Subring.mem_top _) = r := by
      intro r; ext j; rw [polyMapSubring_coeff]; rfl
    have hq0_Ω_ev : ((polyMapSubring φ' q0 hq0).map iK).eval (iK x₀) ≠ 0 := by
      rw [Polynomial.eval_map_apply]; exact mt (map_eq_zero_iff iK iK.injective).mp hq0_ev
    let u_Ω := polyToRF Ω ((polyMapSubring φ' p0 hp0).map iK) / polyToRF Ω ((polyMapSubring φ' q0 hq0).map iK)
    have hu_Ω_mem : u_Ω ∈ R_x0 :=
      ⟨_, _, fun _ => Subring.mem_top _, fun _ => Subring.mem_top _, by rw [hmap_top]; exact hq0_Ω_ev, rfl⟩
    refine ⟨u_Ω, hu_Ω_mem, ?_, ?_⟩
    · obtain ⟨hmem1, h1⟩ := ratFuncSpecHom_div (⊤ : Subring Ω).subtype (iK x₀)
        (p := (polyMapSubring φ' p0 hp0).map iK) (q := (polyMapSubring φ' q0 hq0).map iK)
        (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _) (by rw [hmap_top]; exact hq0_Ω_ev)
      obtain ⟨hmem2, h2⟩ := ratFuncSpecHom_div φ' x₀ hp0 hq0 hq0_ev
      have h1' : ev_x0 ⟨u_Ω, hu_Ω_mem⟩ =
          ((polyMapSubring φ' p0 hp0).map iK).eval (iK x₀) /
          ((polyMapSubring φ' q0 hq0).map iK).eval (iK x₀) := by
        have hsub : (⟨u_Ω, hu_Ω_mem⟩ : R_x0) = ⟨_, hmem1⟩ := Subtype.ext rfl
        rw [hsub, h1, hmap_top, hmap_top]
      have h2' : ratFuncSpecHom φ' x₀ ⟨u, ⟨p0, q0, hp0, hq0, hq0_ev, hu_eq⟩⟩ =
          (polyMapSubring φ' p0 hp0).eval x₀ / (polyMapSubring φ' q0 hq0).eval x₀ := by
        have hsub : (⟨u, ⟨p0, q0, hp0, hq0, hq0_ev, hu_eq⟩⟩ : ratFuncSpecSubring φ' x₀) = ⟨_, hmem2⟩ :=
          Subtype.ext hu_eq
        rw [hsub, h2]
      rw [h1', h2', map_div₀, Polynomial.eval_map_apply, Polynomial.eval_map_apply]
    · intro p q hp hq hq_K_ne hu_pq
      have hq0_K_ne : polyMapSubring φ' q0 hq0 ≠ 0 := fun h0 => hq0_ev (by rw [h0, Polynomial.eval_zero])
      have hq0_ne : q0 ≠ 0 := fun h0 => hq0_K_ne (by
        ext k; rw [polyMapSubring_coeff, Polynomial.coeff_zero]
        have h0k : q0.coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
        have hsub : (⟨q0.coeff k, hq0 k⟩ : R') = 0 := Subtype.ext h0k
        rw [hsub, map_zero])
      have hq_ne : q ≠ 0 := fun h0 => hq_K_ne (by
        ext k; rw [polyMapSubring_coeff, Polynomial.coeff_zero]
        have h0k : q.coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
        have hsub : (⟨q.coeff k, hq k⟩ : R') = 0 := Subtype.ext h0k
        rw [hsub, map_zero])
      have hcross : p0 * q = p * q0 := by
        have h := hu_eq.symm.trans hu_pq
        rw [div_eq_div_iff (mt (polyToRF_eq_zero_iff q0).mp hq0_ne) (mt (polyToRF_eq_zero_iff q).mp hq_ne),
            ← map_mul, ← map_mul] at h
        exact polyToRF_injective h
      have hcross_K : polyMapSubring φ' p0 hp0 * polyMapSubring φ' q hq =
          polyMapSubring φ' p hp * polyMapSubring φ' q0 hq0 := by
        rw [← polyMapSubring_mul φ' hp0 hq, ← polyMapSubring_mul φ' hp hq0]
        congr 1
      have hcross_Ω : (polyMapSubring φ' p0 hp0).map iK * (polyMapSubring φ' q hq).map iK =
          (polyMapSubring φ' p hp).map iK * (polyMapSubring φ' q0 hq0).map iK := by
        rw [← Polynomial.map_mul, ← Polynomial.map_mul, hcross_K]
      have hq0_Ω_ne : polyToRF Ω ((polyMapSubring φ' q0 hq0).map iK) ≠ 0 :=
        mt (polyToRF_eq_zero_iff _).mp (fun h0 => hq0_K_ne (Polynomial.map_injective iK iK.injective (h0.trans (Polynomial.map_zero _).symm)))
      have hq_Ω_ne : polyToRF Ω ((polyMapSubring φ' q hq).map iK) ≠ 0 :=
        mt (polyToRF_eq_zero_iff _).mp (fun h0 => hq_K_ne (Polynomial.map_injective iK iK.injective (h0.trans (Polynomial.map_zero _).symm)))
      dsimp only [u_Ω]
      rw [div_eq_div_iff hq0_Ω_ne hq_Ω_ne, ← map_mul, ← map_mul, hcross_Ω]
  -- Show that `FmonK` has all coefficients in `R'`:
  have hFmonK_R' : ∀ j k, ((M'.bivToF FmonK).coeff j).coeff k ∈ R' := by
    have hpoly_mul_R' : ∀ (p q : Polynomial F'),
        (∀ k, p.coeff k ∈ R') → (∀ k, q.coeff k ∈ R') → ∀ k, (p * q).coeff k ∈ R' := by
      intro p q hp hq k; rw [Polynomial.coeff_mul]
      exact R'.sum_mem fun y _ => R'.mul_mem (hp y.1) (hq y.2)
    have hpoly_one_R' : ∀ k, (1 : Polynomial F').coeff k ∈ R' := fun k => by
      rw [Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
    have hpoly_pow_R' : ∀ (p : Polynomial F') (n : ℕ),
        (∀ k, p.coeff k ∈ R') → ∀ k, (p ^ n).coeff k ∈ R' := by
      intro p n hp; induction n with
      | zero => simpa using hpoly_one_R'
      | succ m ih => rw [pow_succ]; exact hpoly_mul_R' _ _ ih hp
    have htrim_mem : ∀ (l : Poly (RatFuncPoly (s'.Elem α₀))) (u : RatFuncPoly (s'.Elem α₀)),
        u ∈ polyTrim (ratFuncField K') l → u ∈ l := by
      intro l; induction l with
      | nil => intro _ h; simp [polyTrim] at h
      | cons a tl ih =>
          intro u hu
          unfold polyTrim at hu; dsimp only at hu
          split_ifs at hu
          · simp at hu
          · rcases List.mem_cons.mp hu with rfl | hu'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih u hu')
    have hcovTrim_R' : ∀ u ∈ covTrim,
        (∀ k, (M'.polyToF u.num).coeff k ∈ R') ∧ (∀ k, (M'.polyToF u.den).coeff k ∈ R') :=
      fun u hu => hcov_num_den_R' u (htrim_mem coverPoly u hu)
    have hcovTrim_v : (ratFuncModel M').PolyValid covTrim :=
      (ratFuncModel M').polyValid_trim hwf.cover_valid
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
    have hFbiv_R' : ∀ p ∈ Fbiv, ∀ k, (M'.polyToF p).coeff k ∈ R' :=
      hgo_R' covTrim (polyOne K') hcovTrim_v hcovTrim_R' M'.polyValid_one (by rw [M'.polyToF_one]; exact hpoly_one_R')
    intro j k
    rw [M'.bivToF_coeff]
    by_cases hj : j < FmonK.length
    · rw [List.getElem?_eq_getElem hj]
      dsimp only [Option.getD]
      have hj_fb : j < Fbiv.length := by simpa [FmonK] using hj
      have hcj : FmonK[j] = if j == df then polyOne K' else polyMul K' Fbiv[j] (polyPow K' D (df - 1 - j)) := by
        dsimp only [FmonK]; simp
      rw [hcj]
      have hc_mem : Fbiv[j] ∈ Fbiv := List.getElem_mem hj_fb
      split_ifs
      · rw [M'.polyToF_one]; exact hpoly_one_R' k
      · obtain ⟨hpow_v, hpow_eq⟩ := polyPow_spec M' hD_v (df - 1 - j)
        have hmul_eq := M'.polyToF_mul (hFbiv_v _ hc_mem) hpow_v
        rw [hmul_eq, hpow_eq]
        exact hpoly_mul_R' _ _ (hFbiv_R' _ hc_mem) (hpoly_pow_R' _ _ hD_R') k
    · rw [List.getElem?_eq_none (by omega), Polynomial.coeff_zero]; exact R'.zero_mem
  have hFmonL_ψ_eq : ∀ j, (bivMapSubring ψ (ML0.bivToF FmonL) hFmonL_R_L).coeff j =
      (polyMapSubring φ' ((M'.bivToF FmonK).coeff j) (hFmonK_R' j)).map iK := by
    intro j; ext k
    rw [bivMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
    have hcoeff_L : ((ML0.bivToF FmonL).coeff j).coeff k =
        AdjoinRoot.of m (((M'.bivToF FmonK).coeff j).coeff k) := by
      rw [hFmonL_eq, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    obtain ⟨hbase_mem, hbase_eq⟩ :=
      adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp
        (((M'.bivToF FmonK).coeff j).coeff k) (hFmonK_R' j k)
    have hsub : (⟨((ML0.bivToF FmonL).coeff j).coeff k, hFmonL_R_L j k⟩ : R_L) =
        ⟨AdjoinRoot.of m (((M'.bivToF FmonK).coeff j).coeff k), hbase_mem⟩ := Subtype.ext hcoeff_L
    rw [hsub, hbase_eq]; rfl
  -- Show `f_Ω` is regular at `iK x₀` and `polyMapSubring ev_x0 f_Ω hf_Ω_reg = (polyMapSubring φ2 f hcov_R2).map iK`!
  have hf_Ω_spec : ∀ j, ∃ hreg : f_Ω.coeff j ∈ R_x0,
      ev_x0 ⟨f_Ω.coeff j, hreg⟩ = iK ((polyMapSubring (ratFuncSpecHom φ' x₀) f hcov_R2).coeff j) := by
    intro j
    obtain ⟨u_Ω, hu_Ω_mem, hu_Ω_ev, hu_Ω_eq⟩ := hmap_R'_to_Ω (f.coeff j) (hcov_R2 j)
    have hFmonL_deg_ψ : (bivMapSubring ψ (ML0.bivToF FmonL) hFmonL_R_L).natDegree = df := by
      rw [(bivMapSubring_monic ψ hFmonL_R_L hFmonL_mon).2, hFmonL_deg]
    have hscale_j := congrArg (fun p : Polynomial (RatFunc F') => p.coeff j) hFmonK_scale
    rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, Polynomial.coeff_C_mul] at hscale_j
    have hDrf_F' : polyToRF F' (M'.polyToF D) ≠ 0 := mt (polyToRF_eq_zero_iff (M'.polyToF D)).mp hD_ne
    have hf_j_eq : f.coeff j =
        polyToRF F' (((M'.bivToF FmonK).coeff j) * (M'.polyToF D) ^ j) /
        polyToRF F' ((M'.polyToF D) ^ df) := by
      rw [map_mul, map_pow, map_pow, eq_div_iff (pow_ne_zero df hDrf_F')]
      exact (mul_comm _ _).trans hscale_j.symm
    have hpow_R' : ∀ n k, ((M'.polyToF D) ^ n).coeff k ∈ R' := by
      intro n; induction n with
      | zero => intro k; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
      | succ t ih => intro k; rw [pow_succ, Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (ih y.1) (hD_R' y.2)
    have hnum_R' : ∀ k, (((M'.bivToF FmonK).coeff j) * (M'.polyToF D) ^ j).coeff k ∈ R' := by
      intro k; rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hFmonK_R' j y.1) (hpow_R' j y.2)
    have hpow_map_K : ∀ n, polyMapSubring φ' ((M'.polyToF D) ^ n) (hpow_R' n) =
        (polyMapSubring φ' (M'.polyToF D) hD_R') ^ n := by
      intro n; induction n with
      | zero => simp [polyMapSubring_one]
      | succ t ih =>
          have hmul_R : ∀ k, ((M'.polyToF D) ^ t * M'.polyToF D).coeff k ∈ R' := by
            rw [← pow_succ]; exact hpow_R' (t + 1)
          have h1 : polyMapSubring φ' ((M'.polyToF D) ^ (t + 1)) (hpow_R' (t + 1)) =
              polyMapSubring φ' ((M'.polyToF D) ^ t * M'.polyToF D) hmul_R := by
            ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]; rfl
          rw [h1, polyMapSubring_mul φ' (hpow_R' t) hD_R', ih, pow_succ]
    have hDdf_K_ne : polyMapSubring φ' ((M'.polyToF D) ^ df) (hpow_R' df) ≠ 0 := by
      rw [hpow_map_K]; exact pow_ne_zero df hD_LC_nz
    have hu_eq := hu_Ω_eq _ _ hnum_R' (hpow_R' df) hDdf_K_ne hf_j_eq
    have hcoeff_eq : f_Ω.coeff j = u_Ω := by
      rw [scalePolyRF_coeff hD_Ω_ne, hFmonL_deg_ψ, hFmonL_ψ_eq, hu_eq]
      have hpow_map : ∀ n, (polyMapSubring φ' ((M'.polyToF D) ^ n) (hpow_R' n)).map iK = D_Ω ^ n := fun n => by
        rw [hpow_map_K, Polynomial.map_pow]
      rw [polyMapSubring_mul φ' (hFmonK_R' j) (hpow_R' j), Polynomial.map_mul, hpow_map, hpow_map,
          map_mul, map_pow, map_pow, inv_mul_eq_div]
    refine ⟨hcoeff_eq ▸ hu_Ω_mem, ?_⟩
    calc ev_x0 ⟨f_Ω.coeff j, hcoeff_eq ▸ hu_Ω_mem⟩
        = ev_x0 ⟨u_Ω, hu_Ω_mem⟩ := congrArg ev_x0 (Subtype.ext hcoeff_eq)
      _ = iK (ratFuncSpecHom φ' x₀ ⟨f.coeff j, hcov_R2 j⟩) := hu_Ω_ev
      _ = iK ((polyMapSubring (ratFuncSpecHom φ' x₀) f hcov_R2).coeff j) :=
          congrArg iK (polyMapSubring_coeff (ratFuncSpecHom φ' x₀) f hcov_R2 j).symm
  have hf_Ω_reg : ∀ j, f_Ω.coeff j ∈ R_x0 := fun j => (hf_Ω_spec j).1
  have hf_Ω_x0 : polyMapSubring ev_x0 f_Ω hf_Ω_reg =
      (polyMapSubring (ratFuncSpecHom φ' x₀) f hcov_R2).map iK := by
    ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]; exact (hf_Ω_spec j).2
  -- 8. Factor `f_Ω = ∏_{G ∈ gs.geomFactors.map ML0.bivToF} H_G`, get regularity at `iK x₀` for each `H_G`!
  let Glist := gs.geomFactors.map ML0.bivToF
  have hGlist_mon : ∀ G ∈ Glist, G.Monic := by
    intro G hG; obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG; exact (hgf_spec.1 G0 hG0).2.1
  let H_G (G : Polynomial (Polynomial (AdjoinRoot m))) (hG : ∀ j k, (G.coeff j).coeff k ∈ R_L) :
      Polynomial (RatFunc Ω) :=
    scalePolyRF D_Ω (bivMapSubring ψ G hG)
  have hprod_biv : (Glist.attach.map fun x => bivMapSubring ψ x.1 (hgf_mapped_R_L x.1 x.2)).prod =
      bivMapSubring ψ (ML0.bivToF FmonL) hFmonL_R_L := by
    have haux : ∀ (l : List (Polynomial (Polynomial (AdjoinRoot m))))
        (hl : ∀ G ∈ l, ∀ j k, (G.coeff j).coeff k ∈ R_L)
        (hprod_R : ∀ j k, (l.prod.coeff j).coeff k ∈ R_L),
        (l.attach.map fun x => bivMapSubring ψ x.1 (hl x.1 x.2)).prod =
          bivMapSubring ψ l.prod hprod_R := by
      intro l; induction l with
      | nil =>
          intro _ h1
          simp only [List.attach_nil, List.map_nil, List.prod_nil]
          ext j k; rw [bivMapSubring_coeff, Polynomial.coeff_one]
          split_ifs with hj
          · subst hj; rw [Polynomial.coeff_one]; split_ifs with hk
            · subst hk
              have h1_eq : (⟨((1 : Polynomial (Polynomial (AdjoinRoot m))).coeff 0).coeff 0, h1 0 0⟩ : R_L) = 1 :=
                Subtype.ext (by simp)
              rw [h1_eq, map_one]
            · have h0 : (⟨((1 : Polynomial (Polynomial (AdjoinRoot m))).coeff 0).coeff k, h1 0 k⟩ : R_L) = 0 :=
                Subtype.ext (by simp [Polynomial.coeff_one, hk])
              rw [h0, map_zero]
          · rw [Polynomial.coeff_zero]
            have h0 : (⟨((1 : Polynomial (Polynomial (AdjoinRoot m))).coeff j).coeff k, h1 j k⟩ : R_L) = 0 :=
              Subtype.ext (by simp [Polynomial.coeff_one, hj])
            rw [h0, map_zero]
      | cons G tl ih =>
          intro hl hprod_R
          have hG := hl G (List.mem_cons_self ..)
          have htl : ∀ G' ∈ tl, ∀ j k, (G'.coeff j).coeff k ∈ R_L := fun G' hG' => hl G' (List.mem_cons_of_mem _ hG')
          have htl_R : ∀ j k, (tl.prod.coeff j).coeff k ∈ R_L := by
            have haux_tl : ∀ (l' : List (Polynomial (Polynomial (AdjoinRoot m)))),
                (∀ g ∈ l', ∀ j k, (g.coeff j).coeff k ∈ R_L) →
                ∀ j k, (l'.prod.coeff j).coeff k ∈ R_L := by
              intro l'; induction l' with
              | nil =>
                  intro _ j k; simp only [List.prod_nil, Polynomial.coeff_one]
                  split_ifs
                  · rw [Polynomial.coeff_one]; split_ifs <;> simp [R_L.one_mem, R_L.zero_mem]
                  · rw [Polynomial.coeff_zero]; exact R_L.zero_mem
              | cons g t ih2 =>
                  intro hl' j k; simp only [List.prod_cons, Polynomial.coeff_mul]
                  change Polynomial.lcoeff (AdjoinRoot m) k _ ∈ R_L
                  rw [map_sum]
                  refine R_L.sum_mem fun y _ => ?_
                  change (g.coeff y.1 * t.prod.coeff y.2).coeff k ∈ R_L
                  rw [Polynomial.coeff_mul]
                  exact R_L.sum_mem fun z _ => R_L.mul_mem (hl' g (List.mem_cons_self ..) y.1 z.1)
                    (ih2 (fun g' hg' => hl' g' (List.mem_cons_of_mem _ hg')) y.2 z.2)
            exact haux_tl tl htl
          have hcons : ((G :: tl).attach.map fun x => bivMapSubring ψ x.1 (hl x.1 x.2)) =
              bivMapSubring ψ G hG :: (tl.attach.map fun x => bivMapSubring ψ x.1 (htl x.1 x.2)) := by
            simp [List.attach_cons, List.map_map]
          rw [hcons, List.prod_cons, ih htl htl_R, ← bivMapSubring_mul ψ hG htl_R]
          rfl
    have hprod_eq : Glist.prod = ML0.bivToF FmonL := hgf_spec.2
    have hprod_R : ∀ j k, (Glist.prod.coeff j).coeff k ∈ R_L := hprod_eq ▸ hFmonL_R_L
    rw [haux Glist hgf_mapped_R_L hprod_R]
    ext j k; rw [bivMapSubring_coeff, bivMapSubring_coeff]
    congr 1; apply Subtype.ext; change (Glist.prod.coeff j).coeff k = _; rw [hprod_eq]
  have hprod_H : (Glist.attach.map fun x => H_G x.1 (hgf_mapped_R_L x.1 x.2)).prod = f_Ω := by
    have hmap_eq : (Glist.attach.map fun x => H_G x.1 (hgf_mapped_R_L x.1 x.2)) =
        (Glist.attach.map fun x => bivMapSubring ψ x.1 (hgf_mapped_R_L x.1 x.2)).map (scalePolyRF D_Ω) := by
      rw [List.map_map]; rfl
    rw [hmap_eq, ← scalePolyRF_list_prod hD_Ω_ne, hprod_biv]
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact (bivMapSubring_monic ψ (hgf_mapped_R_L x.1 x.2) (hGlist_mon x.1 x.2)).1
  have hH_reg : ∀ G (hG : G ∈ Glist), ∀ j, (H_G G (hgf_mapped_R_L G hG)).coeff j ∈ R_x0 := by
    intro G hG
    refine ratFunc_monic_factor_regular_at (iK x₀) hf_Ω_mon
      (scalePolyRF_monic hD_Ω_ne (bivMapSubring_monic ψ (hgf_mapped_R_L G hG) (hGlist_mon G hG)).1).1
      hf_Ω_reg ?_
    rw [← hprod_H]
    exact List.dvd_prod (List.mem_map.mpr ⟨⟨G, hG⟩, List.mem_attach _ _, rfl⟩)
  let H_x0 (G : Polynomial (Polynomial (AdjoinRoot m))) (hG : G ∈ Glist) : Polynomial Ω :=
    polyMapSubring ev_x0 (H_G G (hgf_mapped_R_L G hG)) (hH_reg G hG)
  have hprod_H_x0 : (Glist.attach.map fun x => H_x0 x.1 x.2).prod =
      (polyMapSubring (ratFuncSpecHom φ' x₀) f hcov_R2).map iK := by
    rw [← hf_Ω_x0]
    have haux : ∀ (l : List (Polynomial (RatFunc Ω)))
        (hl : ∀ p ∈ l, ∀ j, p.coeff j ∈ R_x0)
        (hpr : ∀ j, l.prod.coeff j ∈ R_x0),
        (l.attach.map fun x => polyMapSubring ev_x0 x.1 (hl x.1 x.2)).prod =
          polyMapSubring ev_x0 l.prod hpr := by
      intro l; induction l with
      | nil => intro _ h1; simp [polyMapSubring_one]
      | cons p tl ih =>
          intro hl hpr
          have htl : ∀ q ∈ tl, ∀ j, q.coeff j ∈ R_x0 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
          have htl_r : ∀ j, tl.prod.coeff j ∈ R_x0 := by
            have haux_tl : ∀ (l' : List (Polynomial (RatFunc Ω))),
                (∀ q ∈ l', ∀ j, q.coeff j ∈ R_x0) → ∀ j, l'.prod.coeff j ∈ R_x0 := by
              intro l'; induction l' with
              | nil => intro _ j; rw [List.prod_nil, Polynomial.coeff_one]; split_ifs <;> simp [R_x0.one_mem, R_x0.zero_mem]
              | cons q t ih2 =>
                  intro hl' j; rw [List.prod_cons, Polynomial.coeff_mul]
                  exact R_x0.sum_mem fun y _ => R_x0.mul_mem (hl' q (List.mem_cons_self ..) y.1)
                    (ih2 (fun q' hq' => hl' q' (List.mem_cons_of_mem _ hq')) y.2)
            exact haux_tl tl htl
          have hcons : ((p :: tl).attach.map fun x => polyMapSubring ev_x0 x.1 (hl x.1 x.2)) =
              polyMapSubring ev_x0 p (hl p (List.mem_cons_self ..)) ::
              (tl.attach.map fun x => polyMapSubring ev_x0 x.1 (htl x.1 x.2)) := by
            simp [List.attach_cons, List.map_map]
          rw [hcons, List.prod_cons, ih htl htl_r, ← polyMapSubring_mul ev_x0 (hl p (List.mem_cons_self ..)) htl_r]
          rfl
    have hhl : ∀ p ∈ (Glist.attach.map fun x => H_G x.1 (hgf_mapped_R_L x.1 x.2)), ∀ j, p.coeff j ∈ R_x0 := by
      intro p hp; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp; exact hH_reg x.1 x.2
    have h1 := haux _ hhl (hprod_H ▸ hf_Ω_reg)
    have hmap_eq : (Glist.attach.map fun x => H_x0 x.1 x.2) =
        ((Glist.attach.map fun x => H_G x.1 (hgf_mapped_R_L x.1 x.2)).attach.map fun x =>
          polyMapSubring ev_x0 x.1 (hhl x.1 x.2)) := by
      have hlen : (Glist.attach.map fun x => H_x0 x.1 x.2).length =
          ((Glist.attach.map fun x => H_G x.1 (hgf_mapped_R_L x.1 x.2)).attach.map fun x =>
            polyMapSubring ev_x0 x.1 (hhl x.1 x.2)).length := by simp
      refine List.ext_getElem hlen fun k hk1 hk2 => ?_
      simp only [List.getElem_map, List.getElem_attach]
      exact polyMapSubring_proof_irrel ev_x0 _ _ _
    rw [hmap_eq, h1]
    ext k; rw [polyMapSubring_coeff, polyMapSubring_coeff]
    congr 1; apply Subtype.ext; change (Glist.attach.map fun x => H_G x.1 _).prod.coeff k = _; rw [hprod_H]
  -- 9. Pick `G ∈ Glist` with `(H_x0 G hG).eval z = 0`:
  have hex_G : ∃ (G : Polynomial (Polynomial (AdjoinRoot m))) (hG : G ∈ Glist),
      (H_x0 G hG).eval z = 0 := by
    have hz0 : ((polyMapSubring (ratFuncSpecHom φ' x₀) f hcov_R2).map iK).eval z = 0 := hz_root
    rw [← hprod_H_x0, Polynomial.eval_list_prod] at hz0
    have h0_mem := List.prod_eq_zero_iff.mp hz0
    obtain ⟨p, hp, hp0⟩ := List.mem_map.mp h0_mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨x.1, x.2, hp0⟩
  obtain ⟨G, hG_mem, hG_z⟩ := hex_G
  -- 10A. Frobenius: `(H_x0 (τ G) _).eval (z ^ |K|) = 0`!
  set τG := G.map (Polynomial.mapRingHom (e_L idx).toRingHom)
  have hτG_mem : τG ∈ Glist := by
    have hτG_mon : τG.Monic := (hGlist_mon G hG_mem).map _
    have hτG_irred : Irreducible τG := by
      obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG_mem
      exact (hgf_spec.1 G0 hG0).2.2.2 (AdjoinRoot m) (e_L idx).toRingHom
    have hτG_dvd : τG ∣ Glist.prod := by
      have h1 : G ∣ Glist.prod := List.dvd_prod hG_mem
      obtain ⟨Q, hQ⟩ := h1
      have h2 := congrArg (Polynomial.map (Polynomial.mapRingHom (e_L idx).toRingHom)) hQ
      rw [Polynomial.map_mul, hgf_spec.2] at h2
      have hfix : (ML0.bivToF FmonL).map (Polynomial.mapRingHom (e_L idx).toRingHom) = ML0.bivToF FmonL := by
        ext j k
        rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, hFmonL_eq,
            Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
        exact (e_L idx).commutes _
      rw [hfix, ← hgf_spec.2] at h2
      exact ⟨Q.map (Polynomial.mapRingHom (e_L idx).toRingHom), h2⟩
    have hdvd_mem : ∀ (l : List (Polynomial (Polynomial (AdjoinRoot m)))),
        (∀ q ∈ l, q.Monic ∧ Irreducible q) → τG ∣ l.prod → τG ∈ l := by
      intro l; induction l with
      | nil =>
          intro _ hdvd
          exact absurd (isUnit_of_dvd_one hdvd) hτG_irred.not_isUnit
      | cons q tl ih =>
          intro hl hdvd
          rw [List.prod_cons] at hdvd
          rcases hτG_irred.prime.dvd_or_dvd hdvd with h1 | h2
          · obtain ⟨hq_mon, hq_irr⟩ := hl q (List.mem_cons_self ..)
            obtain ⟨u, hu⟩ := h1
            have hu_unit : IsUnit u := (hq_irr.isUnit_or_isUnit hu).resolve_left hτG_irred.not_isUnit
            have hassoc : Associated τG q := ⟨hu_unit.unit, by rw [IsUnit.unit_spec]; exact hu.symm⟩
            rw [Polynomial.eq_of_monic_of_associated hτG_mon hq_mon hassoc]
            exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) h2)
    refine hdvd_mem Glist (fun q hq => ?_) hτG_dvd
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    exact ⟨(hgf_spec.1 q0 hq0).2.1, by
      have hi := (hgf_spec.1 q0 hq0).2.2.2 (AdjoinRoot m) (RingHom.id _)
      simpa using hi⟩
  have hτG_frob_eq : H_x0 τG hτG_mem = (H_x0 G hG_mem).map (frobCardHom K) := by
    have hD_fix : D_Ω.map (frobCardHom K) = D_Ω := by
      dsimp only [D_Ω]; rw [Polynomial.map_map]; congr 1; ext c; exact frobCardHom_algebraMap K c
    have hG_frob : bivMapSubring ψ τG (hgf_mapped_R_L τG hτG_mem) =
        (bivMapSubring ψ G (hgf_mapped_R_L G hG_mem)).map (Polynomial.mapRingHom (frobCardHom K)) := by
      ext j k
      simp only [bivMapSubring_coeff, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      obtain ⟨hτ_mem, hτ_eq⟩ := hψ_frob ((G.coeff j).coeff k) (hgf_mapped_R_L G hG_mem j k)
      have hsub : (⟨(τG.coeff j).coeff k, hgf_mapped_R_L τG hτG_mem j k⟩ : R_L) =
          ⟨e_L idx ((G.coeff j).coeff k), hτ_mem⟩ := by
        apply Subtype.ext
        change (((G.map (Polynomial.mapRingHom (e_L idx).toRingHom)).coeff j).coeff k) = _
        rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]; rfl
      rw [hsub, hτ_eq]
    have hH_frob : H_G τG (hgf_mapped_R_L τG hτG_mem) =
        (H_G G (hgf_mapped_R_L G hG_mem)).map (ratFuncMapRingHom (frobCardHom K)) := by
      have hdeg_eq : (bivMapSubring ψ τG (hgf_mapped_R_L τG hτG_mem)).natDegree =
          (bivMapSubring ψ G (hgf_mapped_R_L G hG_mem)).natDegree := by
        rw [(bivMapSubring_monic ψ (hgf_mapped_R_L τG hτG_mem) (hGlist_mon τG hτG_mem)).2,
            (bivMapSubring_monic ψ (hgf_mapped_R_L G hG_mem) (hGlist_mon G hG_mem)).2,
            (hGlist_mon G hG_mem).natDegree_map]
      ext j
      rw [Polynomial.coeff_map, scalePolyRF_coeff hD_Ω_ne, scalePolyRF_coeff hD_Ω_ne, hdeg_eq,
          hG_frob, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
          map_mul, map_inv₀, map_pow, map_mul, map_pow,
          ratFuncMapRingHom_polyToRF, ratFuncMapRingHom_polyToRF, hD_fix]
    ext j
    rw [Polynomial.coeff_map, polyMapSubring_coeff, polyMapSubring_coeff]
    obtain ⟨hfy, hfy_eq⟩ := ratFuncSpecHom_frob K x₀ ((H_G G (hgf_mapped_R_L G hG_mem)).coeff j) (hH_reg G hG_mem j)
    have hsub : (⟨(H_G τG (hgf_mapped_R_L τG hτG_mem)).coeff j, hH_reg τG hτG_mem j⟩ : R_x0) =
        ⟨ratFuncMapRingHom (frobCardHom K) ((H_G G (hgf_mapped_R_L G hG_mem)).coeff j), hfy⟩ := by
      apply Subtype.ext; change (H_G τG _).coeff j = _; rw [hH_frob, Polynomial.coeff_map]
    rw [hsub, hfy_eq]
  have hτG_z_frob : (H_x0 τG hτG_mem).eval (z ^ Fintype.card K) = 0 := by
    rw [hτG_frob_eq, ← frobCardHom_apply K z, Polynomial.eval_map_apply, hG_z, map_zero]
  -- 10B. Galois action of `g := e_G j_gal`: `(H_x0 (act g G) _).eval (z ^ |K|) = 0`!
  set g := e_G j_gal
  have hactG_mem : act g G ∈ Glist := hact_mem g G hG_mem
  have hγ_mem : galElems[j_gal] ∈ galElems := List.getElem_mem j_gal.isLt
  have hγ_deg : ((ratFuncModel M').polyToF galElems[j_gal]).natDegree ≤ df := by
    rcases (hwf.gal_valid galElems[j_gal] hγ_mem).2 with h0 | hlt
    · have h0' : (ratFuncModel M').polyToF galElems[j_gal] = 0 := h0
      rw [h0', Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hlt' : ((ratFuncModel M').polyToF galElems[j_gal]).natDegree < f.natDegree := hlt
      have hdf_eq' : df = f.natDegree := hdf_eq
      omega
  obtain ⟨P_F', hP_R', _, _, hP_comp_F'⟩ := buildPgal_subring M' D hD_v hD_ne hD_R' df galElems
    (fun γ hγ => (hwf.gal_valid γ hγ).1) hgal_num_den_R' galElems[j_gal] hγ_mem hγ_deg
  let P_L0 : Polynomial (Polynomial (AdjoinRoot m)) := P_F'.map (Polynomial.mapRingHom (AdjoinRoot.of m))
  let c_L0 : Polynomial (AdjoinRoot m) := (M'.polyToF cGal).map (AdjoinRoot.of m)
  have hP_L0_R_L : ∀ j k, (P_L0.coeff j).coeff k ∈ R_L := by
    intro j k; dsimp only [P_L0]
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp _ (hP_R' j k)).1
  have hc_L0_R_L : ∀ k, c_L0.coeff k ∈ R_L := by
    intro k; dsimp only [c_L0]; rw [Polynomial.coeff_map]
    exact (adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp _ (hcGal_R' k)).1
  have hc_L0_ne : c_L0 ≠ 0 := fun h0 => hcGal_spec.2.1 (Polynomial.map_injective (AdjoinRoot.of m)
    (AdjoinRoot.of m).injective (h0.trans (Polynomial.map_zero _).symm))
  -- Show `G.map (polyToRF L0) ∣ ((act g G).map (polyToRF L0)).comp (C (polyToRF L0 c_L0)⁻¹ * P_L0.map (polyToRF L0))`:
  have hdvd_L0 : G.map (polyToRF (AdjoinRoot m)) ∣
      ((act g G).map (polyToRF (AdjoinRoot m))).comp
        (Polynomial.C (polyToRF (AdjoinRoot m) c_L0)⁻¹ * P_L0.map (polyToRF (AdjoinRoot m))) := by
    -- `G.map (polyToRF L0)` is separable (divides `FmonL.map (polyToRF L0)` which is scaled `f` and `f` is separable)
    -- and every root `w` in `AlgebraicClosure (RatFunc L0)` of `G.map (polyToRF L0)` is a root of the RHS by `hact_root`!
    let RF_L0 := RatFunc (AdjoinRoot m)
    let Ω_X := AlgebraicClosure RF_L0
    let i_X := algebraMap RF_L0 Ω_X
    set G_rf := G.map (polyToRF (AdjoinRoot m))
    set RHS := ((act g G).map (polyToRF (AdjoinRoot m))).comp
      (Polynomial.C (polyToRF (AdjoinRoot m) c_L0)⁻¹ * P_L0.map (polyToRF (AdjoinRoot m)))
    have hG_rf_mon : G_rf.Monic := (hGlist_mon G hG_mem).map _
    -- Prove `G_rf.Separable` from `hwf.cover_sep`:
    have hG_rf_sep : G_rf.Separable := by
      have hFmonL_rf_sep : ((ML0.bivToF FmonL).map (polyToRF (AdjoinRoot m))).Separable := by
        have hFmonK_rf_sep : ((M'.bivToF FmonK).map (polyToRF F')).Separable := by
          -- `((M'.bivToF FmonK).map (polyToRF F')).comp (C D * X) = C (D^df) * f`, and `f.Separable`!
          have hDrf : polyToRF F' (M'.polyToF D) ≠ 0 := mt (polyToRF_eq_zero_iff (M'.polyToF D)).mp hD_ne
          have h1 : (Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) * f).Separable := by
            obtain ⟨a, b, hab⟩ := hwf.cover_sep
            have hu_ne : (polyToRF F' (M'.polyToF D)) ^ df ≠ 0 := pow_ne_zero df hDrf
            refine ⟨Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ * a,
                    Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ * b, ?_⟩
            simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
            have hcu : Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ *
                Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) = (1 : Polynomial (RatFunc F')) := by
              rw [← Polynomial.C_mul, inv_mul_cancel₀ hu_ne, Polynomial.C_1]
            calc Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ * a *
                  (Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) * f) +
                Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ * b *
                  (Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) * Polynomial.derivative f)
                = (Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)⁻¹ *
                    Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df)) *
                  (a * f + b * Polynomial.derivative f) := by ring
              _ = 1 := by rw [hcu, one_mul]; exact hab
          have hscale : ((M'.bivToF FmonK).map (polyToRF F')).comp
              (Polynomial.C (polyToRF F' (M'.polyToF D)) * Polynomial.X) =
              Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) * f := hFmonK_scale
          rw [← hscale] at h1
          have hcomp_sep : ∀ (p : Polynomial (RatFunc F')) (u : RatFunc F'), u ≠ 0 →
              (p.comp (Polynomial.C u * Polynomial.X)).Separable → p.Separable := by
            intro p u hu hp
            have heq : p = (p.comp (Polynomial.C u * Polynomial.X)).comp (Polynomial.C u⁻¹ * Polynomial.X) := by
              rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
                  ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hu, Polynomial.C_1, one_mul, Polynomial.comp_X]
            rw [heq]
            -- `q.Separable → (q.comp (C u⁻¹ * X)).Separable`:
            -- If `IsCoprime q (derivative q)`, then `IsCoprime (q.comp (C u⁻¹ * X)) (derivative (q.comp (C u⁻¹ * X)))`!
            obtain ⟨a, b, hab⟩ := hp
            refine ⟨a.comp (Polynomial.C u⁻¹ * Polynomial.X),
                    Polynomial.C u * b.comp (Polynomial.C u⁻¹ * Polynomial.X), ?_⟩
            have hderiv : Polynomial.derivative ((p.comp (Polynomial.C u * Polynomial.X)).comp (Polynomial.C u⁻¹ * Polynomial.X)) =
                (Polynomial.derivative (p.comp (Polynomial.C u * Polynomial.X))).comp (Polynomial.C u⁻¹ * Polynomial.X) *
                  Polynomial.C u⁻¹ := by
              rw [Polynomial.derivative_comp]
              simp [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
              ring
            rw [hderiv]
            have hcu : Polynomial.C u * Polynomial.C u⁻¹ = (1 : Polynomial (RatFunc F')) := by
              rw [← Polynomial.C_mul, mul_inv_cancel₀ hu, Polynomial.C_1]
            have hcomp1 := congrArg (fun r => r.comp (Polynomial.C u⁻¹ * Polynomial.X)) hab
            rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.one_comp] at hcomp1
            calc a.comp (Polynomial.C u⁻¹ * Polynomial.X) *
                  (p.comp (Polynomial.C u * Polynomial.X)).comp (Polynomial.C u⁻¹ * Polynomial.X) +
                Polynomial.C u * b.comp (Polynomial.C u⁻¹ * Polynomial.X) *
                  ((Polynomial.derivative (p.comp (Polynomial.C u * Polynomial.X))).comp (Polynomial.C u⁻¹ * Polynomial.X) *
                    Polynomial.C u⁻¹)
                = a.comp (Polynomial.C u⁻¹ * Polynomial.X) *
                    (p.comp (Polynomial.C u * Polynomial.X)).comp (Polynomial.C u⁻¹ * Polynomial.X) +
                  b.comp (Polynomial.C u⁻¹ * Polynomial.X) *
                    (Polynomial.derivative (p.comp (Polynomial.C u * Polynomial.X))).comp (Polynomial.C u⁻¹ * Polynomial.X) *
                    (Polynomial.C u * Polynomial.C u⁻¹) := by ring
              _ = 1 := by rw [hcu, mul_one]; exact hcomp1
          exact hcomp_sep _ _ hDrf h1
        have hlift_rf : (ML0.bivToF FmonL).map (polyToRF (AdjoinRoot m)) =
            ((M'.bivToF FmonK).map (polyToRF F')).map (ratFuncMapRingHom (AdjoinRoot.of m)) := by
          rw [hFmonL_eq, Polynomial.map_map, Polynomial.map_map]
          congr 1; exact RingHom.ext fun p => by
            simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, ratFuncMapRingHom_polyToRF]
            rfl
        rw [hlift_rf]; exact hFmonK_rf_sep.map
      have hdvd_Fmon : G_rf ∣ (ML0.bivToF FmonL).map (polyToRF (AdjoinRoot m)) := by
        obtain ⟨Q, hQ⟩ := List.dvd_prod hG_mem
        rw [hgf_spec.2] at hQ
        exact ⟨Q.map (polyToRF (AdjoinRoot m)), by rw [hQ, Polynomial.map_mul]⟩
      exact hFmonL_rf_sep.of_dvd hdvd_Fmon
    -- Check that every root of `G_rf` in `Ω_X` is a root of `RHS`:
    have hroot_imp : ∀ w : Ω_X, (G_rf.map i_X).eval w = 0 → (RHS.map i_X).eval w = 0 := by
      intro w hw
      have h1 := hact_root g G hG_mem ((ratFuncModel M').polyToF galElems[j_gal]) (heG_root j_gal) Ω_X i_X w hw
      -- Show `((C (polyToRF L0 c_L0)⁻¹ * P_L0.map (polyToRF L0)).map i_X).eval w = i_X D * γ(w / i_X D)`:
      have hP_eval : ((Polynomial.C (polyToRF (AdjoinRoot m) c_L0)⁻¹ * P_L0.map (polyToRF (AdjoinRoot m))).map i_X).eval w =
          i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))) *
            ((((ratFuncModel M').polyToF galElems[j_gal]).map (i_X.comp (ratFuncMapRingHom (AdjoinRoot.of m)))).eval
              (w / i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))))) := by
        have hP_comp_L0 := congrArg (Polynomial.map (ratFuncMapRingHom (AdjoinRoot.of m))) hP_comp_F'
        rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, map_inv₀, ratFuncMapRingHom_polyToRF, ratFuncMapRingHom_polyToRF,
            Polynomial.map_mul, Polynomial.map_C, ratFuncMapRingHom_polyToRF,
            Polynomial.map_map] at hP_comp_L0
        have hP_L0_rf : P_F'.map ((ratFuncMapRingHom (AdjoinRoot.of m)).comp (polyToRF F')) =
            P_L0.map (polyToRF (AdjoinRoot m)) := by
          dsimp only [P_L0]; rw [Polynomial.map_map]
          congr 1; exact RingHom.ext fun p => by
            simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, ratFuncMapRingHom_polyToRF]
        rw [hP_L0_rf] at hP_comp_L0
        have hP_comp_Ω := congrArg (fun p => (p.map i_X).eval
          (w / i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))))) hP_comp_L0
        have hD_ΩX_ne : i_X (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))) ≠ 0 := by
          refine mt (map_eq_zero_iff i_X i_X.injective).mp (mt (polyToRF_eq_zero_iff _).mp ?_)
          intro h0; exact hD_ne (Polynomial.map_injective (AdjoinRoot.of m) (AdjoinRoot.of m).injective
            (h0.trans (Polynomial.map_zero _).symm))
        rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            mul_div_cancel₀ _ hD_ΩX_ne, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.map_map] at hP_comp_Ω
        simpa only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.map_map] using hP_comp_Ω
      dsimp only [RHS]
      rw [Polynomial.map_comp, Polynomial.eval_comp, hP_eval]
      exact h1
    -- Since `G_rf` is monic & separable and every root of `G_rf.map i_X` is a root of `RHS.map i_X`, `G_rf ∣ RHS`:
    have hdvd_Ω : G_rf.map i_X ∣ RHS.map i_X := by
      have hsp : (G_rf.map i_X).Splits := IsAlgClosed.splits _
      have hG_mon_Ω : (G_rf.map i_X).Monic := hG_rf_mon.map i_X
      have hG_sep_Ω : (G_rf.map i_X).Separable := hG_rf_sep.map
      rw [hsp.eq_prod_roots_of_monic hG_mon_Ω]
      have hnd : (G_rf.map i_X).roots.Nodup := Polynomial.nodup_roots hG_sep_Ω
      have hms_dvd : ∀ (s : Multiset Ω_X), s.Nodup → (∀ r ∈ s, (RHS.map i_X).eval r = 0) →
          (s.map fun r => Polynomial.X - Polynomial.C r).prod ∣ RHS.map i_X := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _ _; simp
        | @cons a s ih =>
            intro hnd' hall
            obtain ⟨ha_not, hs_nd⟩ := Multiset.nodup_cons.mp hnd'
            rw [Multiset.map_cons, Multiset.prod_cons]
            have ha_dvd : Polynomial.X - Polynomial.C a ∣ RHS.map i_X :=
              Polynomial.dvd_iff_isRoot.mpr (hall a (Multiset.mem_cons_self a s))
            have hs_dvd : (s.map fun r => Polynomial.X - Polynomial.C r).prod ∣ RHS.map i_X :=
              ih hs_nd fun r hr => hall r (Multiset.mem_cons_of_mem hr)
            have hcop : IsCoprime (Polynomial.X - Polynomial.C a) (s.map fun r => Polynomial.X - Polynomial.C r).prod := by
              clear ih hs_dvd hall hnd'
              induction s using Multiset.induction_on with
              | empty => simp [isCoprime_one_right]
              | @cons b t ih2 =>
                  rw [Multiset.map_cons, Multiset.prod_cons]
                  refine IsCoprime.mul_right ?_ (ih2 (fun h => ha_not (Multiset.mem_cons_of_mem h)) (Multiset.nodup_cons.mp hs_nd).2)
                  have hab : a ≠ b := fun h => ha_not (h ▸ Multiset.mem_cons_self b t)
                  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
            exact hcop.mul_dvd ha_dvd hs_dvd
      exact hms_dvd _ hnd fun r hr => hroot_imp r ((Polynomial.mem_roots hG_mon_Ω.ne_zero).mp hr)
    -- Descend `G_rf.map i_X ∣ RHS.map i_X` to `G_rf ∣ RHS` via `modByMonic`:
    have hrem0 : RHS %ₘ G_rf = 0 := by
      by_contra hne
      have hmap_rem : (RHS %ₘ G_rf).map i_X = 0 := by
        rw [Polynomial.map_modByMonic i_X hG_rf_mon]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (hG_rf_mon.map i_X)).mpr hdvd_Ω
      exact hne (Polynomial.map_injective i_X i_X.injective (hmap_rem.trans (Polynomial.map_zero _).symm))
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hG_rf_mon).mp hrem0
  -- Apply `biv_monic_div_comp_spec` (part 1) to specialize `hdvd_L0` along `ψ`!
  have hdvd_Ω_biv := (biv_monic_div_comp_spec ψ (hgf_mapped_R_L G hG_mem) (hGlist_mon G hG_mem)
    (hgf_mapped_R_L (act g G) hactG_mem) hP_L0_R_L hc_L0_R_L hc_L0_ne hdvd_L0).1
  -- Identify `polyMapSubring ψ c_L0 hc_L0_R_L = c_Ω` and `bivMapSubring ψ P_L0 hP_L0_R_L`:
  have hc_ψ : polyMapSubring ψ c_L0 hc_L0_R_L = c_Ω := by
    ext k; dsimp only [c_Ω]; simp only [polyMapSubring_coeff, Polynomial.coeff_map]
    obtain ⟨hm, he⟩ := adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp _ (hcGal_R' k)
    have hsub : (⟨c_L0.coeff k, hc_L0_R_L k⟩ : R_L) =
        ⟨AdjoinRoot.of m ((M'.polyToF cGal).coeff k), hm⟩ :=
      Subtype.ext (Polynomial.coeff_map _ _)
    rw [hsub, he]; rfl
  rw [hc_ψ] at hdvd_Ω_biv
  -- Build `γ_Ω : Polynomial (RatFunc Ω)` (regular at `iK x₀`, with value `(polyMapSubring φ2 γ hγ_R2).map iK`):
  set γ_F' := (ratFuncModel M').polyToF galElems[j_gal]
  let γ_Ω_coeff (k : ℕ) : RatFunc Ω := (hmap_R'_to_Ω (γ_F'.coeff k) (hγ_R2 k)).choose
  let γ_Ω : Polynomial (RatFunc Ω) :=
    ∑ k ∈ Finset.range (df + 1), Polynomial.monomial k (γ_Ω_coeff k)
  have hγ_Ω_coeff : ∀ k, γ_Ω.coeff k = if k < df + 1 then γ_Ω_coeff k else 0 := by
    intro k; dsimp only [γ_Ω]; change Polynomial.lcoeff (RatFunc Ω) k _ = _; rw [map_sum]
    by_cases hk : k < df + 1
    · rw [if_pos hk, Finset.sum_eq_single k]
      · exact Polynomial.coeff_monomial_same k _
      · intro l _ hlk; exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hlk)
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [if_neg hk]; exact Finset.sum_eq_zero fun l hl =>
        Polynomial.coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hl; omega)
  have hγ_Ω_reg : ∀ k, γ_Ω.coeff k ∈ R_x0 := by
    intro k; rw [hγ_Ω_coeff]; split_ifs
    · exact (hmap_R'_to_Ω (γ_F'.coeff k) (hγ_R2 k)).choose_spec.1
    · exact R_x0.zero_mem
  have hγ_Ω_x0 : polyMapSubring ev_x0 γ_Ω hγ_Ω_reg =
      (polyMapSubring (ratFuncSpecHom φ' x₀) γ_F' hγ_R2).map iK := by
    ext k; rw [polyMapSubring_coeff, Polynomial.coeff_map]
    rw [polyMapSubring_coeff (ratFuncSpecHom φ' x₀) γ_F' hγ_R2 k]
    by_cases hk : k < df + 1
    · have hk_eq : γ_Ω.coeff k = γ_Ω_coeff k := by rw [hγ_Ω_coeff, if_pos hk]
      have hsub : (⟨γ_Ω.coeff k, hγ_Ω_reg k⟩ : R_x0) =
          ⟨γ_Ω_coeff k, (hmap_R'_to_Ω (γ_F'.coeff k) (hγ_R2 k)).choose_spec.1⟩ :=
        Subtype.ext hk_eq
      rw [hsub]; exact (hmap_R'_to_Ω (γ_F'.coeff k) (hγ_R2 k)).choose_spec.2.1
    · have hk_eq : γ_Ω.coeff k = 0 := by rw [hγ_Ω_coeff, if_neg hk]
      have hsub : (⟨γ_Ω.coeff k, hγ_Ω_reg k⟩ : R_x0) = 0 := Subtype.ext hk_eq
      have h0 : γ_F'.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hsub2 : (⟨γ_F'.coeff k, hγ_R2 k⟩ : ratFuncSpecSubring φ' x₀) = 0 := Subtype.ext h0
      rw [hsub, hsub2, map_zero, map_zero, map_zero]
  -- Show `(C (polyToRF Ω c_Ω)⁻¹ * (bivMapSubring ψ P_L0 hP_L0_R_L).map (polyToRF Ω)).comp (C (polyToRF Ω D_Ω) * X) = C (polyToRF Ω D_Ω) * γ_Ω`!
  have hP_Ω_comp : (Polynomial.C (polyToRF Ω c_Ω)⁻¹ * (bivMapSubring ψ P_L0 hP_L0_R_L).map (polyToRF Ω)).comp
      (Polynomial.C (polyToRF Ω D_Ω) * Polynomial.X) = Polynomial.C (polyToRF Ω D_Ω) * γ_Ω := by
    have hD_rf : polyToRF Ω D_Ω ≠ 0 := mt (polyToRF_eq_zero_iff D_Ω).mp hD_Ω_ne
    have hc_Ω_ne : c_Ω ≠ 0 := fun h0 => hcGal_LC_nz (Polynomial.map_injective iK iK.injective
      (h0.trans (Polynomial.map_zero _).symm))
    have hc_rf : polyToRF Ω c_Ω ≠ 0 := mt (polyToRF_eq_zero_iff c_Ω).mp hc_Ω_ne
    ext k
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_map, Polynomial.coeff_C_mul, hγ_Ω_coeff]
    have hP_ψ_k : (bivMapSubring ψ P_L0 hP_L0_R_L).coeff k =
        (polyMapSubring φ' (P_F'.coeff k) (hP_R' k)).map iK := by
      ext l; simp only [bivMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
      obtain ⟨hm, he⟩ := adjoinRootLocHom_of_base (iK.comp φ') hm_mon hm_R' hα₀_comp _ (hP_R' k l)
      have hsub : (⟨(P_L0.coeff k).coeff l, hP_L0_R_L k l⟩ : R_L) =
          ⟨AdjoinRoot.of m ((P_F'.coeff k).coeff l), hm⟩ :=
        Subtype.ext (by dsimp only [P_L0]; rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map])
      rw [hsub, he]; rfl
    rw [hP_ψ_k]
    by_cases hk : k < df + 1
    · rw [if_pos hk]
      have hcomp_k := congrArg (fun p : Polynomial (RatFunc F') => p.coeff k) hP_comp_F'
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff,
          Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcomp_k
      have hDrf_F' : polyToRF F' (M'.polyToF D) ≠ 0 := mt (polyToRF_eq_zero_iff (M'.polyToF D)).mp hD_ne
      have hcrf_F' : polyToRF F' (M'.polyToF cGal) ≠ 0 := mt (polyToRF_eq_zero_iff (M'.polyToF cGal)).mp hcGal_spec.2.1
      have hγ_k_eq : γ_F'.coeff k =
          polyToRF F' (P_F'.coeff k * (M'.polyToF D) ^ k) /
          polyToRF F' (M'.polyToF cGal * M'.polyToF D) := by
        rw [map_mul, map_pow, map_mul, eq_div_iff (mul_ne_zero hcrf_F' hDrf_F')]
        have h1 := congrArg (fun x => polyToRF F' (M'.polyToF cGal) * x) hcomp_k
        rw [← mul_assoc, mul_inv_cancel₀ hcrf_F', one_mul] at h1
        linear_combination h1.symm
      have hpow_R' : ∀ n l, ((M'.polyToF D) ^ n).coeff l ∈ R' := by
        intro n; induction n with
        | zero => intro l; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [R'.one_mem, R'.zero_mem]
        | succ t ih => intro l; rw [pow_succ, Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (ih y.1) (hD_R' y.2)
      have hnum_R' : ∀ l, (P_F'.coeff k * (M'.polyToF D) ^ k).coeff l ∈ R' := by
        intro l; rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hP_R' k y.1) (hpow_R' k y.2)
      have hden_R' : ∀ l, (M'.polyToF cGal * M'.polyToF D).coeff l ∈ R' := by
        intro l; rw [Polynomial.coeff_mul]; exact R'.sum_mem fun y _ => R'.mul_mem (hcGal_R' y.1) (hD_R' y.2)
      have hden_K_ne : polyMapSubring φ' (M'.polyToF cGal * M'.polyToF D) hden_R' ≠ 0 := by
        rw [polyMapSubring_mul φ' hcGal_R' hD_R']; exact mul_ne_zero hcGal_LC_nz hD_LC_nz
      have hγ_Ω_eq := (hmap_R'_to_Ω (γ_F'.coeff k) (hγ_R2 k)).choose_spec.2.2 _ _ hnum_R' hden_R' hden_K_ne hγ_k_eq
      have hpow_map : ∀ n, (polyMapSubring φ' ((M'.polyToF D) ^ n) (hpow_R' n)).map iK = D_Ω ^ n := by
        intro n; induction n with
        | zero => simp [polyMapSubring_one]
        | succ t ih =>
            have hmul_R : ∀ l, ((M'.polyToF D) ^ t * M'.polyToF D).coeff l ∈ R' := by
              rw [← pow_succ]; exact hpow_R' (t + 1)
            have h1 : polyMapSubring φ' ((M'.polyToF D) ^ (t + 1)) (hpow_R' (t + 1)) =
                polyMapSubring φ' ((M'.polyToF D) ^ t * M'.polyToF D) hmul_R := by
              ext l; rw [polyMapSubring_coeff, polyMapSubring_coeff]; rfl
            rw [h1, polyMapSubring_mul φ' (hpow_R' t) hD_R', Polynomial.map_mul, ih, pow_succ]
      change _ = polyToRF Ω D_Ω * γ_Ω_coeff k
      dsimp only [γ_Ω_coeff]
      rw [hγ_Ω_eq, polyMapSubring_mul φ' (hP_R' k) (hpow_R' k), polyMapSubring_mul φ' hcGal_R' hD_R',
          Polynomial.map_mul, Polynomial.map_mul, hpow_map k, map_mul, map_pow, map_mul]
      dsimp only [c_Ω, D_Ω] at hD_rf hc_rf ⊢
      field_simp [hD_rf, hc_rf]
    · rw [if_neg hk, mul_zero]
      have hP_zero : P_F'.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hmap0 : (polyMapSubring φ' (P_F'.coeff k) (hP_R' k)).map iK = 0 := by
        ext l; rw [Polynomial.coeff_map, polyMapSubring_coeff, Polynomial.coeff_zero]
        have h0l : (P_F'.coeff k).coeff l = 0 := by rw [hP_zero, Polynomial.coeff_zero]
        have h0 : (⟨(P_F'.coeff k).coeff l, hP_R' k l⟩ : R') = 0 := Subtype.ext h0l
        rw [h0, map_zero, map_zero]
      rw [hmap0, map_zero, zero_mul, mul_zero]
  -- Scale to `H_G G ∣ (H_G (act g G)).comp γ_Ω`!
  have hc_Ω_ne : c_Ω ≠ 0 := fun h0 => hcGal_LC_nz (Polynomial.map_injective iK iK.injective
    (h0.trans (Polynomial.map_zero _).symm))
  have hH_dvd : H_G G (hgf_mapped_R_L G hG_mem) ∣ (H_G (act g G) (hgf_mapped_R_L (act g G) hactG_mem)).comp γ_Ω :=
    scalePolyRF_dvd_comp hD_Ω_ne (hdvd_Ω_biv hc_Ω_ne) hP_Ω_comp
  obtain ⟨Q_rf, hQ_rf⟩ := hH_dvd
  have hcomp_lift : (H_G (act g G) (hgf_mapped_R_L (act g G) hactG_mem)).comp γ_Ω =
      ((polyLiftSubring (H_G (act g G) (hgf_mapped_R_L (act g G) hactG_mem)) (hH_reg (act g G) hactG_mem)).comp
        (polyLiftSubring γ_Ω hγ_Ω_reg)).map R_x0.subtype := by
    rw [Polynomial.map_comp, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
  have hcomp_reg : ∀ k, ((H_G (act g G) (hgf_mapped_R_L (act g G) hactG_mem)).comp γ_Ω).coeff k ∈ R_x0 := by
    intro k; rw [hcomp_lift, Polynomial.coeff_map]; exact (((polyLiftSubring _ _).comp _).coeff k).2
  have hQ_reg : ∀ k, Q_rf.coeff k ∈ R_x0 :=
    div_by_monic_mem_subring
      (scalePolyRF_monic hD_Ω_ne (bivMapSubring_monic ψ (hgf_mapped_R_L G hG_mem) (hGlist_mon G hG_mem)).1).1
      (hH_reg G hG_mem) hcomp_reg hQ_rf
  have hcomp_x0 : polyMapSubring ev_x0 ((H_G (act g G) (hgf_mapped_R_L (act g G) hactG_mem)).comp γ_Ω) hcomp_reg =
      (H_x0 (act g G) hactG_mem).comp (polyMapSubring ev_x0 γ_Ω hγ_Ω_reg) := by
    have hmap_lift : ∀ (p : Polynomial (RatFunc Ω)) (hp : ∀ j, p.coeff j ∈ R_x0),
        (polyLiftSubring p hp).map ev_x0 = polyMapSubring ev_x0 p hp := by
      intro p hp; ext j; rw [Polynomial.coeff_map, polyMapSubring_coeff, polyLiftSubring_coeff]
    dsimp only [H_x0]
    rw [← hmap_lift _ (hH_reg (act g G) hactG_mem), ← hmap_lift _ hγ_Ω_reg, ← Polynomial.map_comp]
    ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]
    congr 1; apply Subtype.ext
    have h := congrArg (fun q : Polynomial (RatFunc Ω) => q.coeff j) hcomp_lift
    exact h.trans (Polynomial.coeff_map _ _)
  have hmul_x0 : (H_x0 (act g G) hactG_mem).comp (polyMapSubring ev_x0 γ_Ω hγ_Ω_reg) =
      H_x0 G hG_mem * polyMapSubring ev_x0 Q_rf hQ_reg := by
    rw [← hcomp_x0, ← polyMapSubring_mul ev_x0 (hH_reg G hG_mem) hQ_reg]
    ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
    congr 1; exact Subtype.ext (congrArg (fun p => p.coeff j) hQ_rf)
  have hactG_z_frob : (H_x0 (act g G) hactG_mem).eval (z ^ Fintype.card K) = 0 := by
    have hev := congrArg (Polynomial.eval z) hmul_x0
    have hzf : z ^ Fintype.card K = ((polyMapSubring (ratFuncSpecHom φ' x₀) γ_F' hγ_R2).map iK).eval z := hz_frob
    rw [Polynomial.eval_comp, hγ_Ω_x0, ← hzf, Polynomial.eval_mul, hG_z, zero_mul] at hev
    exact hev
  -- 11. Compare (10A) and (10B): `τG = act g G` by separability of `(polyMapSubring φ2 f hcov_R2).map iK`!
  have hτG_eq_actG : τG = act g G := by
    by_contra hne
    -- Both `τG` and `act g G` are distinct elements of `Glist`, so `(H_x0 τG) * (H_x0 (act g G)) ∣ ∏ H_x0`!
    have hsep_prod : (Glist.attach.map fun x => H_x0 x.1 x.2).prod.Separable := by
      rw [hprod_H_x0]; exact hcov_sep2.map
    have hdvd_pair : ∀ (l : List (Polynomial (Polynomial (AdjoinRoot m))))
        (f_p : {x // x ∈ l} → Polynomial Ω)
        (a b : Polynomial (Polynomial (AdjoinRoot m))) (ha : a ∈ l) (hb : b ∈ l), a ≠ b →
        f_p ⟨a, ha⟩ * f_p ⟨b, hb⟩ ∣ (l.attach.map f_p).prod := by
      intro l; induction l with
      | nil => intro _ _ _ h; simp at h
      | cons hd tl ih =>
          intro f_p a b ha hb hab
          have hcons : ((hd :: tl).attach.map f_p) =
              f_p ⟨hd, List.mem_cons_self ..⟩ :: tl.attach.map (fun x => f_p ⟨x.1, List.mem_cons_of_mem _ x.2⟩) := by
            simp [List.attach_cons, List.map_map]
          rw [hcons, List.prod_cons]
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd rfl hab
            · exact mul_dvd_mul_left _ (List.dvd_prod (List.mem_map.mpr ⟨⟨b, hb'⟩, List.mem_attach _ _, rfl⟩))
          · rcases List.mem_cons.mp hb with rfl | hb'
            · rw [mul_comm]
              exact mul_dvd_mul_left _ (List.dvd_prod (List.mem_map.mpr ⟨⟨a, ha'⟩, List.mem_attach _ _, rfl⟩))
            · exact dvd_mul_of_dvd_right (ih (fun x => f_p ⟨x.1, List.mem_cons_of_mem _ x.2⟩) a b ha' hb' hab) _
    have hdvd2 : H_x0 τG hτG_mem * H_x0 (act g G) hactG_mem ∣ (Glist.attach.map fun x => H_x0 x.1 x.2).prod :=
      hdvd_pair Glist (fun x => H_x0 x.1 x.2) τG (act g G) hτG_mem hactG_mem hne
    have hsq_dvd : (Polynomial.X - Polynomial.C (z ^ Fintype.card K)) ^ 2 ∣
        (Glist.attach.map fun x => H_x0 x.1 x.2).prod := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul (Polynomial.dvd_iff_isRoot.mpr hτG_z_frob)
        (Polynomial.dvd_iff_isRoot.mpr hactG_z_frob)) hdvd2
    have hunit : IsUnit (Polynomial.X - Polynomial.C (z ^ Fintype.card K)) := by
      obtain ⟨a1, b1, hab1⟩ := hsep_prod
      obtain ⟨q1, hq1⟩ := hsq_dvd
      have hd1 : Polynomial.X - Polynomial.C (z ^ Fintype.card K) ∣ (Glist.attach.map fun x => H_x0 x.1 x.2).prod :=
        ⟨(Polynomial.X - Polynomial.C (z ^ Fintype.card K)) * q1, by rw [hq1, sq, mul_assoc]⟩
      have hd2 : Polynomial.X - Polynomial.C (z ^ Fintype.card K) ∣
          Polynomial.derivative (Glist.attach.map fun x => H_x0 x.1 x.2).prod := by
        rw [hq1, sq, Polynomial.derivative_mul, Polynomial.derivative_mul]
        refine dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      have hd_one : Polynomial.X - Polynomial.C (z ^ Fintype.card K) ∣ 1 := by
        rw [← hab1]; exact dvd_add (dvd_mul_of_dvd_right hd1 a1) (dvd_mul_of_dvd_right hd2 b1)
      exact isUnit_of_dvd_one hd_one
    exact Polynomial.not_isUnit_X_sub_C (z ^ Fintype.card K) hunit
  -- 12. Transfer `τG = act g G` from `G` to `G1` and conclude `con'.getD idx.val false = true`!
  obtain ⟨h, hh⟩ := hact_trans G hG_mem
  have hG1_Glist : ML0.bivToF G1 ∈ Glist := List.mem_map_of_mem hG1_mem
  have hact_eq : (ML0.bivToF G1).map (Polynomial.mapRingHom (e_L idx).toRingHom) =
      act (h * g * h⁻¹) (ML0.bivToF G1) := by
    have h1 : act h ((ML0.bivToF G1).map (Polynomial.mapRingHom (e_L idx).toRingHom)) =
        act (h * g) (ML0.bivToF G1) := by
      rw [← hact_comm (e_L idx) h (ML0.bivToF G1) hG1_Glist, hh]
      change τG = _
      rw [hτG_eq_actG, ← hh, ← hact_mul h g _ hG1_Glist]
    have hτG1_mem : (ML0.bivToF G1).map (Polynomial.mapRingHom (e_L idx).toRingHom) ∈ Glist := by
      have h2 := congrArg (act h⁻¹) h1
      rw [← hact_mul (h * g) h⁻¹ _ hG1_Glist] at h2
      -- Actually `act h⁻¹ (act h X) = act (h * h⁻¹) X = act 1 X = X`:
      have hτG1_in : (ML0.bivToF G1).map (Polynomial.mapRingHom (e_L idx).toRingHom) ∈ Glist := by
        have h3 : (ML0.bivToF G1).map (Polynomial.mapRingHom (e_L idx).toRingHom) =
            (act h⁻¹ G).map (Polynomial.mapRingHom (e_L idx).toRingHom) := by
          rw [← hh, ← hact_mul h h⁻¹ _ hG1_Glist, mul_inv_cancel, hact_one _ hG1_Glist]
        rw [h3, hact_comm (e_L idx) h⁻¹ G hG_mem]
        exact hact_mem h⁻¹ _ hτG_mem
      exact hτG1_in
    have h2 := congrArg (act h⁻¹) h1
    rw [← hact_mul h h⁻¹ _ hτG1_mem, mul_inv_cancel, hact_one _ hτG1_mem,
        ← hact_mul (h * g) h⁻¹ _ hG1_Glist] at h2
    exact h2
  -- Show `con.getD (e_G.symm (h * g * h⁻¹)).val false = true` using `hwf.con_closed`!
  have hcon_conj : con.getD (e_G.symm (h * g * h⁻¹)).val false = true := by
    let i_idx : Fin galElems.length := j_gal
    let j_idx : Fin galElems.length := e_G.symm h⁻¹
    let k_idx : Fin galElems.length := e_G.symm (h * g * h⁻¹)
    have hcomp_eq : AdjoinRoot.mk f (((ratFuncModel M').polyToF galElems[j_idx]).comp
          ((ratFuncModel M').polyToF galElems[i_idx])) =
        AdjoinRoot.mk f (((ratFuncModel M').polyToF galElems[k_idx]).comp
          ((ratFuncModel M').polyToF galElems[j_idx])) := by
      have heval_comp : ∀ (u v : Fin galElems.length),
          AdjoinRoot.mk f (((ratFuncModel M').polyToF galElems[u]).comp
            ((ratFuncModel M').polyToF galElems[v])) = (e_G v) ((e_G u) (AdjoinRoot.root f)) := by
        intro u v
        calc AdjoinRoot.mk f (((ratFuncModel M').polyToF galElems[u]).comp ((ratFuncModel M').polyToF galElems[v]))
            = Polynomial.aeval (AdjoinRoot.mk f ((ratFuncModel M').polyToF galElems[v]))
                ((ratFuncModel M').polyToF galElems[u]) := by
              rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, AdjoinRoot.aeval_eq]
          _ = Polynomial.aeval ((e_G v) (AdjoinRoot.root f)) ((ratFuncModel M').polyToF galElems[u]) := by
              rw [heG_root v]
          _ = (e_G v) (AdjoinRoot.mk f ((ratFuncModel M').polyToF galElems[u])) := by
              rw [← AdjoinRoot.aeval_eq]
              exact Polynomial.aeval_algHom_apply (e_G v).toAlgHom (AdjoinRoot.root f) _
          _ = (e_G v) ((e_G u) (AdjoinRoot.root f)) := by rw [heG_root u]
      rw [heval_comp j_idx i_idx, heval_comp k_idx j_idx]
      change (e_G i_idx * e_G j_idx) (AdjoinRoot.root f) = (e_G j_idx * e_G k_idx) (AdjoinRoot.root f)
      dsimp only [i_idx, j_idx, k_idx]
      rw [e_G.apply_symm_apply, e_G.apply_symm_apply]
      have hgrp : (g * h⁻¹ : AdjoinRoot f ≃ₐ[RatFunc F'] AdjoinRoot f) = h⁻¹ * (h * g * h⁻¹) := by
        group
      rw [hgrp]
    rw [← hwf.con_closed i_idx j_idx k_idx hcomp_eq]
    exact hcon_j
  exact (hcon'_iff idx).mpr ⟨h * g * h⁻¹, hcon_conj, hact_eq⟩

end FODecide.FinFields
