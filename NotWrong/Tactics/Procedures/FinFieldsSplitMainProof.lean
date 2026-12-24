/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsSplitProof

/-!
# Generic Primitive Element Adjunction & Splitting Field Correctness

Proves `adjoinRootPrimGen_spec`, `splitLoopGenFuel_spec`, and `splittingFieldGen_spec`
over any `CompFieldModel K F` of characteristic 0 equipped with `IsFactorizer M factorK`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

namespace CompFieldModel

variable {α : Type} {K : CompField α} {F : Type*} [Field F]
variable (M : CompFieldModel K F)

/-! ## Section 0: Small `polyCoeff` Helpers -/

lemma polyValid_coeff {p : Poly α} (hp : M.PolyValid p) (k : ℕ) :
    M.valid (polyCoeff K p k) := by
  unfold polyCoeff
  cases h : p.drop k with
  | nil => exact M.valid_zero
  | cons a rest =>
      have hmem : a ∈ p.drop k := by rw [h]; simp
      exact hp a (List.mem_of_mem_drop hmem)

lemma polyToF_coeff_val {p : Poly α} (k : ℕ) :
    M.toF (polyCoeff K p k) = (M.polyToF p).coeff k := by
  rw [M.polyToF_coeff]
  unfold polyCoeff
  induction p generalizing k with
  | nil => simp [M.toF_zero]
  | cons a rest ih =>
      cases k with
      | zero => simp
      | succ k' => simpa using ih k'

lemma irred_isCoprime_deriv {E : Type*} [Field E] [CharZero E] {p : Polynomial E}
    (hp_mon : p.Monic) (hp_irred : Irreducible p) :
    IsCoprime p (Polynomial.derivative p) := by
  have hp_deg_pos : 0 < p.natDegree := by
    by_contra h0; have hdeg0 : p.natDegree = 0 := by omega
    exact hp_irred.not_isUnit (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact (isUnit_iff_ne_zero.mpr fun hc => hp_irred.ne_zero
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
  refine hp_irred.coprime_iff_not_dvd.mpr fun hdvd => ?_
  have hderiv_ne : Polynomial.derivative p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => q.coeff (p.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hidx : p.natDegree - 1 + 1 = p.natDegree := by omega
    rw [hidx, ← Polynomial.leadingCoeff, hp_mon.leadingCoeff, one_mul,
      ← Nat.cast_add_one, hidx] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc
  have hle : p.natDegree ≤ (Polynomial.derivative p).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
  have hlt : (Polynomial.derivative p).natDegree < p.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  omega

/-! ## Section 1: Lifting Elements Along `AdjoinRoot m →+* AdjoinRoot m'` -/

/-- Evaluating `p(θ)` modulo `m'` computes the ring hom `AdjoinRoot.lift (of m') θ hθ`. -/
lemma liftE_spec {m m' θ : Poly α} (hm_v : M.PolyValid m) (hm'_v : M.PolyValid m')
    [hm_fact : Fact (Irreducible (M.polyToF m))]
    [hm'_fact : Fact (Irreducible (M.polyToF m'))]
    (hθ_v : (M.extFieldModel m' hm'_v).valid θ)
    (hθ_root : Polynomial.aeval ((M.extFieldModel m' hm'_v).toF θ) (M.polyToF m) = 0) :
    let ME := M.extFieldModel m hm_v
    let ML := M.extFieldModel m' hm'_v
    let emb : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m') :=
      AdjoinRoot.lift (AdjoinRoot.of (M.polyToF m')) (ML.toF θ)
        (by simpa [Polynomial.aeval_def] using hθ_root)
    ∀ p, ME.valid p →
      ML.valid (polyMod K (polyComp K p θ) m') ∧
      ML.toF (polyMod K (polyComp K p θ) m') = emb (ME.toF p) := by
  intro ME ML emb p hp
  have hm'_nz : M.polyToF m' ≠ 0 := hm'_fact.out.ne_zero
  have hcomp_v : M.PolyValid (polyComp K p θ) := M.polyValid_comp hp.1 hθ_v.1
  have ⟨hr_v, ⟨q, hdiv⟩, hr_deg⟩ := M.polyMod_spec hcomp_v hm'_v hm'_nz
  refine ⟨⟨hr_v, hr_deg⟩, ?_⟩
  have hsub : M.polyToF (polyMod K (polyComp K p θ) m') =
      M.polyToF (polyComp K p θ) - q * M.polyToF m' := by
    linear_combination -hdiv
  change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyMod K (polyComp K p θ) m')) =
    emb (AdjoinRoot.mk (M.polyToF m) (M.polyToF p))
  rw [hsub, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero,
    M.polyToF_comp hp.1 hθ_v.1]
  have h1 : AdjoinRoot.mk (M.polyToF m') ((M.polyToF p).comp (M.polyToF θ)) =
      Polynomial.eval₂ (AdjoinRoot.of (M.polyToF m')) (AdjoinRoot.mk (M.polyToF m') (M.polyToF θ))
        (M.polyToF p) := by
    induction (M.polyToF p) using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        rw [Polynomial.add_comp, map_add, Polynomial.eval₂_add, ih₁, ih₂]
    | monomial n a =>
        rw [Polynomial.monomial_comp, Polynomial.eval₂_monomial, map_mul, map_pow]; rfl
  rw [h1]
  exact (AdjoinRoot.lift_mk _ (M.polyToF p)).symm

/-- Lifting a polynomial `h ∈ E[Y]` coefficientwise via `liftE` computes `h.map emb`. -/
lemma liftP_spec {m m' θ : Poly α} (hm_v : M.PolyValid m) (hm'_v : M.PolyValid m')
    [hm_fact : Fact (Irreducible (M.polyToF m))]
    [hm'_fact : Fact (Irreducible (M.polyToF m'))]
    (hθ_v : (M.extFieldModel m' hm'_v).valid θ)
    (hθ_root : Polynomial.aeval ((M.extFieldModel m' hm'_v).toF θ) (M.polyToF m) = 0) :
    let ME := M.extFieldModel m hm_v
    let ML := M.extFieldModel m' hm'_v
    let emb : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m') :=
      AdjoinRoot.lift (AdjoinRoot.of (M.polyToF m')) (ML.toF θ)
        (by simpa [Polynomial.aeval_def] using hθ_root)
    let liftE (p : Poly α) : Poly α := polyMod K (polyComp K p θ) m'
    ∀ h : Poly (Poly α), ME.PolyValid h →
      ML.PolyValid (h.map liftE) ∧
      ML.polyToF (h.map liftE) = (ME.polyToF h).map emb := by
  intro ME ML emb liftE h hh
  have hE := M.liftE_spec hm_v hm'_v hθ_v hθ_root
  induction h with
  | nil => exact ⟨ML.polyValid_nil, by simp [polyToF]⟩
  | cons c rest ih =>
      have hc_v : ME.valid c := hh c (by simp)
      have hrest_v : ME.PolyValid rest := fun x hx => hh x (by simp [hx])
      have ⟨hce_v, hce_eq⟩ := hE c hc_v
      have ⟨hre_v, hre_eq⟩ := ih hrest_v
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hce_v
        · exact hre_v x hx
      · rw [List.map_cons, ML.polyToF_cons, ME.polyToF_cons, Polynomial.map_add, Polynomial.map_C,
          Polynomial.map_mul, Polynomial.map_X, hce_eq, hre_eq]

/-! ## Section 2: `adjoinRootPrimGen_spec` -/

/-- Helper: `g.foldr (fun c acc => polyAdd L' (c.map (polyC K)) (polyMul L' yOfX acc)) []`
represents `∑ c_i(X) * yOfX^i` in `L'[X]`. -/
lemma gOfX_spec [CharZero F] {m' : Poly α} (hm'_v : M.PolyValid m')
    [hm'_fact : Fact (Irreducible (M.polyToF m'))]
    {yOfX : Poly (Poly α)} (hy_v : (M.extFieldModel m' hm'_v).PolyValid yOfX)
    {g : Poly (Poly α)} (hg_v : ∀ c ∈ g, M.PolyValid c) :
    let ML := M.extFieldModel m' hm'_v
    let gOfX := g.foldr (fun c acc => polyAdd (extField K m') (c.map (polyC K))
      (polyMul (extField K m') yOfX acc)) []
    ML.PolyValid gOfX ∧
    ML.polyToF gOfX =
      (g.map fun c => (M.polyToF c).map (AdjoinRoot.of (M.polyToF m'))).foldr
        (fun c acc => c + ML.polyToF yOfX * acc) 0 := by
  intro ML
  induction g with
  | nil => exact ⟨ML.polyValid_nil, rfl⟩
  | cons c rest ih =>
      have hc_v : M.PolyValid c := hg_v c (by simp)
      have hrest_v : ∀ x ∈ rest, M.PolyValid x := fun x hx => hg_v x (by simp [hx])
      have ⟨hacc_v, hacc_eq⟩ := ih hrest_v
      have ⟨hcm_v, hcm_eq⟩ := M.extPolyToF_map_polyC hm'_v hc_v
      have hmul_v := ML.polyValid_mul hy_v hacc_v
      refine ⟨ML.polyValid_add hcm_v hmul_v, ?_⟩
      simp only [List.foldr_cons, List.map_cons]
      rw [ML.polyToF_add hcm_v hmul_v, ML.polyToF_mul hy_v hacc_v, hcm_eq, hacc_eq]

/-- Evaluating the bivariate polynomial `gOfX` at `α ∈ Ω` (after mapping by `φ : L' →+* Ω`)
gives `(ME.polyToF g).map (liftRoot ι m α hα)` evaluated at `φ(θ') - s * α`. -/
lemma eval_gOfX_map {Ω : Type*} [Field Ω] (ι : F →+* Ω)
    {m m' : Poly α} (hm_v : M.PolyValid m) (hm'_v : M.PolyValid m')
    [hm_fact : Fact (Irreducible (M.polyToF m))]
    [hm'_fact : Fact (Irreducible (M.polyToF m'))]
    (φ : AdjoinRoot (M.polyToF m') →+* Ω) (hφ_of : ∀ c, φ (AdjoinRoot.of (M.polyToF m') c) = ι c)
    (s : ℕ) (r : Ω) (hr : ((M.polyToF m).map ι).IsRoot r)
    {g : Poly (Poly α)} (hg_v : (M.extFieldModel m hm_v).PolyValid g) :
    let ME := M.extFieldModel m hm_v
    let y : Polynomial (AdjoinRoot (M.polyToF m')) :=
      Polynomial.C (AdjoinRoot.root (M.polyToF m')) -
        Polynomial.C (AdjoinRoot.of (M.polyToF m') (s : F)) * Polynomial.X
    let p : Polynomial (AdjoinRoot (M.polyToF m')) :=
      (g.map fun c => (M.polyToF c).map (AdjoinRoot.of (M.polyToF m'))).foldr
        (fun c acc => c + y * acc) 0
    (p.map φ).eval r =
      ((ME.polyToF g).map (liftRoot ι (M.polyToF m) r hr)).eval
        (φ (AdjoinRoot.root (M.polyToF m')) - (s : Ω) * r) := by
  intro ME y p
  have hy_eval : (y.map φ).eval r = φ (AdjoinRoot.root (M.polyToF m')) - (s : Ω) * r := by
    simp [y, hφ_of]
  induction g with
  | nil => simp [p, ME, polyToF]
  | cons c rest ih =>
      have hrest_v : ME.PolyValid rest := fun x hx => hg_v x (by simp [hx])
      simp only [p, List.map_cons, List.foldr_cons, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.eval_add, Polynomial.eval_mul, hy_eval]
      rw [ih hrest_v]
      have hc_eval : (((M.polyToF c).map (AdjoinRoot.of (M.polyToF m'))).map φ).eval r =
          liftRoot ι (M.polyToF m) r hr (ME.toF c) := by
        have hcomp : φ.comp (AdjoinRoot.of (M.polyToF m')) = ι := by ext x; exact hφ_of x
        rw [Polynomial.map_map, hcomp]
        change ((M.polyToF c).map ι).eval r =
          liftRoot ι (M.polyToF m) r hr (AdjoinRoot.mk (M.polyToF m) (M.polyToF c))
        rw [liftRoot_mk, Polynomial.eval_map]
      rw [hc_eval, ME.polyToF_cons]
      simp

/-- Evaluating `gOfX` directly in `L'` at `θ ∈ L'` with `m(θ) = 0` gives
`((ME.polyToF g).map emb).eval (root m' - s * θ)`. -/
lemma eval_gOfX_direct {m m' : Poly α} (hm_v : M.PolyValid m) (hm'_v : M.PolyValid m')
    [hm_fact : Fact (Irreducible (M.polyToF m))]
    [hm'_fact : Fact (Irreducible (M.polyToF m'))]
    (s : ℕ) (θ : AdjoinRoot (M.polyToF m'))
    (hθ : Polynomial.eval₂ (AdjoinRoot.of (M.polyToF m')) θ (M.polyToF m) = 0)
    {g : Poly (Poly α)} (hg_v : (M.extFieldModel m hm_v).PolyValid g) :
    let ME := M.extFieldModel m hm_v
    let emb : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m') :=
      AdjoinRoot.lift (AdjoinRoot.of (M.polyToF m')) θ hθ
    let y : Polynomial (AdjoinRoot (M.polyToF m')) :=
      Polynomial.C (AdjoinRoot.root (M.polyToF m')) -
        Polynomial.C (AdjoinRoot.of (M.polyToF m') (s : F)) * Polynomial.X
    let p : Polynomial (AdjoinRoot (M.polyToF m')) :=
      (g.map fun c => (M.polyToF c).map (AdjoinRoot.of (M.polyToF m'))).foldr
        (fun c acc => c + y * acc) 0
    p.eval θ =
      ((ME.polyToF g).map emb).eval
        (AdjoinRoot.root (M.polyToF m') - (s : AdjoinRoot (M.polyToF m')) * θ) := by
  intro ME emb y p
  have hy_eval : y.eval θ =
      AdjoinRoot.root (M.polyToF m') - (s : AdjoinRoot (M.polyToF m')) * θ := by
    simp [y]
  induction g with
  | nil => simp [p, ME, polyToF]
  | cons c rest ih =>
      have hrest_v : ME.PolyValid rest := fun x hx => hg_v x (by simp [hx])
      simp only [p, List.map_cons, List.foldr_cons, Polynomial.eval_add, Polynomial.eval_mul, hy_eval]
      rw [ih hrest_v]
      have hc_eval : ((M.polyToF c).map (AdjoinRoot.of (M.polyToF m'))).eval θ = emb (ME.toF c) := by
        rw [Polynomial.eval_map]
        exact (AdjoinRoot.lift_mk hθ (M.polyToF c)).symm
      rw [hc_eval, ME.polyToF_cons]
      simp

/-- **Main Specification of `adjoinRootPrimGen`**:
Adjoining a root of a monic irreducible `g ∈ E[Y]` (`deg g ≥ 2`) to `E = F[α]/(m)`
produces a monic irreducible `m' ∈ F[X]` and valid elements `θInL', βInL' ∈ L' = F[θ']/(m')`
such that `m(θInL') = 0`, `g^{emb}(βInL') = 0`, and `θ' = βInL' + s * θInL'` for some `s : ℕ`. -/
theorem adjoinRootPrimGen_spec [CharZero F] {m : Poly α} (hm_v : M.PolyValid m)
    (hm_mon : (M.polyToF m).Monic)
    [hm_fact : Fact (Irreducible (M.polyToF m))]
    {g : Poly (Poly α)} (hg_v : (M.extFieldModel m hm_v).PolyValid g)
    (hg_mon : ((M.extFieldModel m hm_v).polyToF g).Monic)
    (hg_irred : Irreducible ((M.extFieldModel m hm_v).polyToF g))
    (hg_deg2 : 2 ≤ ((M.extFieldModel m hm_v).polyToF g).natDegree)
    {m' θInL' βInL' : Poly α} (hadj : adjoinRootPrimGen K m g = (m', θInL', βInL')) :
    let ME := M.extFieldModel m hm_v
    ∃ (hm'_v : M.PolyValid m') (hm'_irred : Irreducible (M.polyToF m')),
      haveI : Fact (Irreducible (M.polyToF m')) := ⟨hm'_irred⟩
      let ML := M.extFieldModel m' hm'_v
      (M.polyToF m').Monic ∧
      ML.valid θInL' ∧ ML.valid βInL' ∧
      ∃ (hθ_root : Polynomial.aeval (ML.toF θInL') (M.polyToF m) = 0),
        let emb : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m') :=
          AdjoinRoot.lift (AdjoinRoot.of (M.polyToF m')) (ML.toF θInL')
            (by simpa [Polynomial.aeval_def] using hθ_root)
        ((ME.polyToF g).map emb).eval (ML.toF βInL') = 0 ∧
        ∃ s : ℕ, AdjoinRoot.root (M.polyToF m') =
          ML.toF βInL' + (s : AdjoinRoot (M.polyToF m')) * ML.toF θInL' := by
  intro ME
  have hm_irred : Irreducible (M.polyToF m) := hm_fact.out
  have hm_deg_pos : 0 < (M.polyToF m).natDegree := by
    by_contra h0; have hdeg0 : (M.polyToF m).natDegree = 0 := by omega
    exact hm_irred.not_isUnit (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact (isUnit_iff_ne_zero.mpr fun hc => hm_irred.ne_zero
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
  have hdm_eq : polyDeg K m = (M.polyToF m).natDegree := (M.polyToF_natDegree hm_v).symm
  have hdg_eq : polyDeg (extField K m) g = (ME.polyToF g).natDegree :=
    (ME.polyToF_natDegree hg_v).symm
  by_cases hdm1 : polyDeg K m ≤ 1
  · -- Case 1: `deg m = 1`, so `AdjoinRoot m ≅ F`!
    simp only [adjoinRootPrimGen, hdm1, ↓reduceIte, Prod.mk.injEq] at hadj
    obtain ⟨rfl, rfl, rfl⟩ := hadj
    have hm_deg1 : (M.polyToF m).natDegree = 1 := by omega
    set gK := polyMonic K (g.map fun c => polyCoeff K c 0)
    set θ0 := if polyDeg K m == 1 then K.neg (polyCoeff K m 0) else K.zero
    have hdm1_eq : (polyDeg K m == 1) = true := by simp [hdm_eq, hm_deg1]
    have hθ0_eq : θ0 = K.neg (polyCoeff K m 0) := by simp [θ0, hdm1_eq]
    set c0 : F := -((M.polyToF m).coeff 0)
    have hm_lin : M.polyToF m = Polynomial.X - Polynomial.C c0 := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (p := M.polyToF m) (by omega)
      have hc1 : (M.polyToF m).coeff 1 = 1 := by
        rw [← hm_deg1]; exact hm_mon.leadingCoeff
      rw [hc1, map_one, one_mul] at h1
      conv_lhs => rw [h1]
      simp [c0]
    have hg0_v : M.PolyValid (g.map fun c => polyCoeff K c 0) := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact M.polyValid_coeff (hg_v c hc).1 0
    have hg0_map : (M.polyToF (g.map fun c => polyCoeff K c 0)).map (AdjoinRoot.of (M.polyToF m)) =
        ME.polyToF g := by
      have hc0_eq : ∀ c, ME.valid c →
          AdjoinRoot.of (M.polyToF m) (M.toF (polyCoeff K c 0)) = ME.toF c := by
        intro c ⟨hc_v, hc_d⟩
        change AdjoinRoot.mk (M.polyToF m) (Polynomial.C (M.toF (polyCoeff K c 0))) =
          AdjoinRoot.mk (M.polyToF m) (M.polyToF c)
        rw [M.polyToF_coeff_val 0]
        rcases hc_d with hc0 | hlt
        · rw [hc0, Polynomial.coeff_zero, map_zero]
        · have hdeg0 : (M.polyToF c).natDegree = 0 := by omega
          rw [← Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      clear hg0_v hg_mon hg_irred hg_deg2 hdg_eq gK
      induction g with
      | nil => simp [polyToF]
      | cons c rest ih =>
          have hc_v : ME.valid c := hg_v c (by simp)
          have hrest_v : ME.PolyValid rest := fun x hx => hg_v x (by simp [hx])
          rw [List.map_cons, M.polyToF_cons, ME.polyToF_cons, Polynomial.map_add, Polynomial.map_C,
            Polynomial.map_mul, Polynomial.map_X, hc0_eq c hc_v, ih hrest_v]
    have hgK_v : M.PolyValid gK := M.polyValid_monic hg0_v
    have hg0_mon : (M.polyToF (g.map fun c => polyCoeff K c 0)).Monic := by
      have h := hg_mon
      rw [← hg0_map] at h
      exact Polynomial.monic_map_iff.mp h
    have hgK_eq : M.polyToF gK = M.polyToF (g.map fun c => polyCoeff K c 0) := by
      rw [(M.polyToF_monic hg0_v hg0_mon.ne_zero).1, hg0_mon.leadingCoeff, inv_one, map_one, one_mul]
    have hgK_mon : (M.polyToF gK).Monic := by rw [hgK_eq]; exact hg0_mon
    have hgK_map : (M.polyToF gK).map (AdjoinRoot.of (M.polyToF m)) = ME.polyToF g := by
      rw [hgK_eq, hg0_map]
    have hof_surj : Function.Surjective (AdjoinRoot.of (M.polyToF m)) := by
      intro x
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
      refine ⟨p.eval (-((M.polyToF m).coeff 0)), ?_⟩
      change AdjoinRoot.mk (M.polyToF m) (Polynomial.C (p.eval (-((M.polyToF m).coeff 0)))) =
        AdjoinRoot.mk (M.polyToF m) p
      rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero, hm_lin]
      exact Polynomial.dvd_iff_isRoot.mpr (by simp)
    let eF : F ≃+* AdjoinRoot (M.polyToF m) :=
      RingEquiv.ofBijective (AdjoinRoot.of (M.polyToF m))
        ⟨(AdjoinRoot.of (M.polyToF m)).injective, hof_surj⟩
    have hgK_irred : Irreducible (M.polyToF gK) := by
      rw [← MulEquiv.irreducible_iff (Polynomial.mapEquiv eF).toMulEquiv]
      change Irreducible ((M.polyToF gK).map (AdjoinRoot.of (M.polyToF m)))
      rw [hgK_map]; exact hg_irred
    have hgK_deg2 : 2 ≤ (M.polyToF gK).natDegree := by
      have h := hg_deg2
      rw [← hgK_map, Polynomial.natDegree_map_eq_of_injective
        (AdjoinRoot.of (M.polyToF m)).injective] at h
      exact h
    refine ⟨hgK_v, hgK_irred, ?_⟩
    haveI : Fact (Irreducible (M.polyToF gK)) := ⟨hgK_irred⟩
    set ML := M.extFieldModel gK hgK_v
    have hθ0_v : M.valid θ0 := by
      rw [hθ0_eq]; exact M.valid_neg (M.polyValid_coeff hm_v 0)
    have hθ_v : ML.valid (polyC K θ0) := (M.extValid_polyC hgK_v hθ0_v).1
    have hβ_v : ML.valid (polyX K) := by
      refine ⟨M.polyValid_X, Or.inr ?_⟩
      rw [M.polyToF_X, Polynomial.natDegree_X]; omega
    have hθ_toF : ML.toF (polyC K θ0) = AdjoinRoot.of (M.polyToF gK) c0 := by
      change AdjoinRoot.mk (M.polyToF gK) (M.polyToF (polyC K θ0)) = _
      rw [M.polyToF_C hθ0_v, hθ0_eq, M.toF_neg (M.polyValid_coeff hm_v 0), M.polyToF_coeff_val 0]
      rfl
    have hβ_toF : ML.toF (polyX K) = AdjoinRoot.root (M.polyToF gK) := by
      change AdjoinRoot.mk (M.polyToF gK) (M.polyToF (polyX K)) = _
      rw [M.polyToF_X]; rfl
    have hθ_root : Polynomial.aeval (ML.toF (polyC K θ0)) (M.polyToF m) = 0 := by
      rw [hθ_toF, hm_lin, Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      exact sub_self (AdjoinRoot.of (M.polyToF gK) c0)
    refine ⟨hgK_mon, hθ_v, hβ_v, hθ_root, ?_, 0, ?_⟩
    · set emb := AdjoinRoot.lift (AdjoinRoot.of (M.polyToF gK)) (ML.toF (polyC K θ0))
        (by simpa [Polynomial.aeval_def] using hθ_root)
      have hcomp : emb.comp (AdjoinRoot.of (M.polyToF m)) = AdjoinRoot.of (M.polyToF gK) := by
        ext c; exact AdjoinRoot.lift_of (by simpa [Polynomial.aeval_def] using hθ_root)
      rw [← hgK_map, Polynomial.map_map, hcomp, hβ_toF, Polynomial.eval_map]
      exact AdjoinRoot.eval₂_root (M.polyToF gK)
    · rw [hβ_toF, Nat.cast_zero, zero_mul, add_zero]
  · -- Case 2: `deg m ≥ 2`!
    simp only [adjoinRootPrimGen, hdm1, ↓reduceIte] at hadj
    have hdm2 : 2 ≤ (M.polyToF m).natDegree := by omega
    set dm := polyDeg K m
    set dg := polyDeg (extField K m) g
    set maxS := dm * dg * dm * dg + 2
    haveI : CharZero (AdjoinRoot (M.polyToF m)) :=
      charZero_of_injective_algebraMap (AdjoinRoot.of (M.polyToF m)).injective
    have hg_deg2' : 2 ≤ (ME.polyToF g).natDegree := hg_deg2
    have hg_sep : IsCoprime (ME.polyToF g) (Polynomial.derivative (ME.polyToF g)) :=
      irred_isCoprime_deriv hg_mon hg_irred
    have hex := M.exists_good_trager_shift hm_v hm_mon hg_v hg_mon hg_sep
    have hfg := M.findGoodShiftGenAux_spec hm_v hm_mon hg_v hg_mon maxS 0 (by
      obtain ⟨s, hs_lt, hs_sq⟩ := hex
      exact ⟨s, Nat.zero_le s, by
        rw [zero_add]; change s < dm * dg * dm * dg + 2
        rw [hdm_eq, hdg_eq]; exact hs_lt, hs_sq⟩)
    rcases hres : findGoodShiftGenAux K m g maxS 0 with ⟨s, m''⟩
    have hres' : findGoodShiftGenAux K m g (dm * dg * dm * dg + 2) 0 = (s, m'') := hres
    rw [hres'] at hfg hadj
    simp only [Prod.mk.injEq] at hadj
    obtain ⟨hm'_eq, rfl, rfl⟩ := hadj
    subst m''
    obtain ⟨hm'_def, hm'_sq⟩ := hfg
    let Ω := AlgebraicClosure F
    let ι : F →+* Ω := algebraMap F Ω
    have ⟨hfs_v, hfs_eq⟩ := M.shiftByAlphaGen_spec hm_v s hg_v
    have hfs_mon : (ME.polyToF (shiftByAlphaGen K m s g)).Monic := by
      rw [hfs_eq]
      exact hg_mon.comp (Polynomial.monic_X_sub_C _)
        (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
    have ⟨hm'_v, hm'_mon, hm'_norm_Ω⟩ := M.tragerNormGen_spec ι hm_v hm_mon hfs_v hfs_mon
    rw [← hm'_def] at hm'_v hm'_mon hm'_norm_Ω
    have ⟨_, hm'_sep⟩ := (M.isSqfreeGen_iff hm'_v).mp hm'_sq
    have hm'_irred : Irreducible (M.polyToF m') := by
      have hfs_irred : Irreducible (ME.polyToF (shiftByAlphaGen K m s g)) := by
        rw [hfs_eq]
        set cS : AdjoinRoot (M.polyToF m) :=
          (s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)
        let eShift : Polynomial (AdjoinRoot (M.polyToF m)) ≃+* Polynomial (AdjoinRoot (M.polyToF m)) :=
          (Polynomial.algEquivAevalXAddC (-cS)).toRingEquiv
        have heq : (ME.polyToF g).comp (Polynomial.X - Polynomial.C cS) = eShift (ME.polyToF g) := by
          change (ME.polyToF g).comp (Polynomial.X - Polynomial.C cS) =
            Polynomial.aeval (Polynomial.X + Polynomial.C (-cS)) (ME.polyToF g)
          have hsub : Polynomial.X - Polynomial.C cS = Polynomial.X + Polynomial.C (-cS) := by
            rw [map_neg, sub_eq_add_neg]
          rw [hsub, Polynomial.comp_eq_aeval]
        rw [heq]
        exact (MulEquiv.irreducible_iff eShift.toMulEquiv).mpr hg_irred
      exact trager_norm_irreducible ι hm_mon hfs_irred hm'_mon hm'_norm_Ω
        ((isCoprime_deriv_iff_roots_nodup ι hm'_mon.ne_zero).mp hm'_sep)
    refine ⟨hm'_v, hm'_irred, ?_⟩
    haveI : Fact (Irreducible (M.polyToF m')) := ⟨hm'_irred⟩
    let ML := M.extFieldModel m' hm'_v
    have hm'_deg : (M.polyToF m').natDegree = (M.polyToF m).natDegree * (ME.polyToF g).natDegree := by
      have hΩ := hm'_norm_Ω
      have hfs_deg : (ME.polyToF (shiftByAlphaGen K m s g)).natDegree = (ME.polyToF g).natDegree := by
        rw [hfs_eq, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
      have hdeg_map : ((M.polyToF m').map ι).natDegree = (M.polyToF m').natDegree :=
        Polynomial.natDegree_map_eq_of_injective ι.injective (M.polyToF m')
      rw [← hdeg_map, hΩ]
      unfold algPolyNorm
      have hne : (0 : Polynomial Ω) ∉ (Multiset.map (fun x : {r // r ∈ ((M.polyToF m).map ι).roots} =>
          (ME.polyToF (shiftByAlphaGen K m s g)).map
            (liftRoot ι (M.polyToF m) x.1
              ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_irred.ne_zero)).mp x.2)))
          ((M.polyToF m).map ι).roots.attach) := by
        intro h0
        rw [Multiset.mem_map] at h0
        obtain ⟨⟨r, hr⟩, _, heq⟩ := h0
        exact Polynomial.map_ne_zero hfs_mon.ne_zero heq
      rw [Polynomial.natDegree_multiset_prod _ hne]
      have hmap_deg : Multiset.map Polynomial.natDegree
          (Multiset.map (fun x : {r // r ∈ ((M.polyToF m).map ι).roots} =>
            (ME.polyToF (shiftByAlphaGen K m s g)).map
              (liftRoot ι (M.polyToF m) x.1
                ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_irred.ne_zero)).mp x.2)))
            ((M.polyToF m).map ι).roots.attach) =
          Multiset.map (fun _ => (ME.polyToF g).natDegree) ((M.polyToF m).map ι).roots.attach := by
        rw [Multiset.map_map]
        congr 1; funext ⟨r, hr⟩
        exact (Polynomial.natDegree_map_eq_of_injective
          (liftRoot ι (M.polyToF m) r
            ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_irred.ne_zero)).mp hr)).injective _).trans
          hfs_deg
      rw [hmap_deg, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Multiset.card_attach]
      have hm_splits : ((M.polyToF m).map ι).Splits := IsAlgClosed.splits _
      rw [hm_splits.natDegree_eq_card_roots.symm, Polynomial.natDegree_map_eq_of_injective ι.injective _]
    have hm'_deg2 : 2 ≤ (M.polyToF m').natDegree := by
      rw [hm'_deg]; nlinarith
    let L' := extField K m'
    let θ' : Poly α := polyX K
    let negS : Poly α := polyC K (K.neg (K.ofNat s))
    let yOfX : Poly (Poly α) := [θ', negS]
    let gOfX : Poly (Poly α) :=
      g.foldr (fun c acc => polyAdd L' (c.map (polyC K)) (polyMul L' yOfX acc)) []
    let mOfX : Poly (Poly α) := m.map (polyC K)
    let common := polyGcd L' mOfX gOfX
    let θInL' := L'.neg (polyCoeff L' common 0)
    let βInL' := L'.sub θ' (L'.mul (polyC K (K.ofNat s)) θInL')
    have hθ'_v : ML.valid θ' :=
      ⟨M.polyValid_X, Or.inr (by rw [M.polyToF_X, Polynomial.natDegree_X]; omega)⟩
    have hnegS_v : ML.valid negS := (M.extValid_polyC hm'_v (M.valid_neg (M.valid_ofNat s))).1
    have hy_v : ML.PolyValid yOfX := fun c hc => by
      simp only [yOfX, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    have ⟨hmOfX_v, hmOfX_eq⟩ := M.extPolyToF_map_polyC hm'_v hm_v
    have ⟨hgOfX_v, hgOfX_eq⟩ := M.gOfX_spec hm'_v hy_v (fun c hc => (hg_v c hc).1)
    have ⟨hcom_v, hcom_m, hcom_g, hcom_max, hcom_mon_fn⟩ := ML.polyGcd_spec hmOfX_v hgOfX_v
    have hmOfX_nz : ML.polyToF mOfX ≠ 0 := by
      rw [hmOfX_eq]; exact Polynomial.map_ne_zero hm_irred.ne_zero
    have hcom_mon : (ML.polyToF common).Monic := hcom_mon_fn (Or.inl hmOfX_nz)
    have hθ'_toF : ML.toF θ' = AdjoinRoot.root (M.polyToF m') := by
      change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyX K)) = _
      rw [M.polyToF_X]; rfl
    have hy_toF : ML.polyToF yOfX =
        Polynomial.C (AdjoinRoot.root (M.polyToF m')) -
          Polynomial.C (AdjoinRoot.of (M.polyToF m') (s : F)) * Polynomial.X := by
      simp only [yOfX, polyToF_cons, polyToF_nil, mul_zero, add_zero, hθ'_toF]
      have hns : ML.toF negS = -(AdjoinRoot.of (M.polyToF m') (s : F)) := by
        change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyC K (K.neg (K.ofNat s)))) = _
        rw [M.polyToF_C (M.valid_neg (M.valid_ofNat s)), M.toF_neg (M.valid_ofNat s), M.toF_ofNat s,
          map_neg, map_neg]; rfl
      rw [hns, map_neg]; ring
    have hcom_deg1 : (ML.polyToF common).natDegree = 1 := by
      classical
      have hm'_deg_pos_Ω : 0 < ((M.polyToF m').map ι).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective ι.injective]; omega
      obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root ((M.polyToF m').map ι)
        (ne_of_gt (by
          rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hm'_irred.ne_zero)]
          exact_mod_cast hm'_deg_pos_Ω))
      let φ : AdjoinRoot (M.polyToF m') →+* Ω := liftRoot ι (M.polyToF m') γ hγ
      have hφ_of : ∀ c, φ (AdjoinRoot.of (M.polyToF m') c) = ι c := fun c =>
        liftRoot_of ι (M.polyToF m') γ hγ c
      have hφ_root : φ (AdjoinRoot.root (M.polyToF m')) = γ :=
        liftRoot_root ι (M.polyToF m') γ hγ
      have hφ_comp : φ.comp (AdjoinRoot.of (M.polyToF m')) = ι := by ext x; exact hφ_of x
      have hN_nodup : ((M.polyToF m').map ι).roots.Nodup :=
        (isCoprime_deriv_iff_roots_nodup ι hm'_mon.ne_zero).mp hm'_sep
      have hm_nodup : ((M.polyToF m).map ι).roots.Nodup :=
        (isCoprime_deriv_iff_roots_nodup ι hm_mon.ne_zero).mp (irred_isCoprime_deriv hm_mon hm_irred)
      have hγ_norm : (algPolyNorm ι (M.polyToF m) (ME.polyToF (shiftByAlphaGen K m s g))).IsRoot γ := by
        rw [← hm'_norm_Ω]; exact hγ
      have hnorm_nz : algPolyNorm ι (M.polyToF m) (ME.polyToF (shiftByAlphaGen K m s g)) ≠ 0 := by
        rw [← hm'_norm_Ω]; exact Polynomial.map_ne_zero hm'_irred.ne_zero
      have hfs_eval_eq : ∀ (r : Ω) (hr : ((M.polyToF m).map ι).IsRoot r),
          ((ME.polyToF (shiftByAlphaGen K m s g)).map (liftRoot ι (M.polyToF m) r hr)).eval γ =
          ((ML.polyToF gOfX).map φ).eval r := by
        intro r hr
        rw [hgOfX_eq, hy_toF, M.eval_gOfX_map ι hm_v hm'_v φ hφ_of s r hr hg_v, hφ_root]
        rw [hfs_eq, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          map_mul, map_natCast, liftRoot_root, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
      have hγ_mem_norm : γ ∈ (algPolyNorm ι (M.polyToF m) (ME.polyToF (shiftByAlphaGen K m s g))).roots :=
        (Polynomial.mem_roots hnorm_nz).mpr hγ_norm
      unfold algPolyNorm at hγ_mem_norm
      have hprod_nz : (0 : Polynomial Ω) ∉ (Multiset.map (fun x : {r // r ∈ ((M.polyToF m).map ι).roots} =>
          (ME.polyToF (shiftByAlphaGen K m s g)).map
            (liftRoot ι (M.polyToF m) x.1
              ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_irred.ne_zero)).mp x.2)))
          ((M.polyToF m).map ι).roots.attach) := by
        intro h0
        rw [Multiset.mem_map] at h0
        obtain ⟨⟨r, hr⟩, _, heq⟩ := h0
        exact Polynomial.map_ne_zero hfs_mon.ne_zero heq
      rw [Polynomial.roots_multiset_prod _ hprod_nz, Multiset.mem_bind] at hγ_mem_norm
      obtain ⟨p₀, hp₀_mem, hγ_p₀⟩ := hγ_mem_norm
      rw [Multiset.mem_map] at hp₀_mem
      obtain ⟨⟨α₀, hα₀_mem⟩, _, rfl⟩ := hp₀_mem
      have hα₀_root : ((M.polyToF m).map ι).IsRoot α₀ :=
        (Polynomial.mem_roots (Polynomial.map_ne_zero hm_irred.ne_zero)).mp hα₀_mem
      have hγ_fs_α₀ : ((ME.polyToF (shiftByAlphaGen K m s g)).map
          (liftRoot ι (M.polyToF m) α₀ hα₀_root)).eval γ = 0 :=
        (Polynomial.mem_roots (Polynomial.map_ne_zero hfs_mon.ne_zero)).mp hγ_p₀
      have hcom_α₀ : ((ML.polyToF common).map φ).IsRoot α₀ := by
        set d := EuclideanDomain.gcd (ML.polyToF mOfX) (ML.polyToF gOfX)
        have hd_dvd_com : d ∣ ML.polyToF common :=
          hcom_max d (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
        obtain ⟨u, hu⟩ := hd_dvd_com
        have hbez := EuclideanDomain.gcd_eq_gcd_ab (ML.polyToF mOfX) (ML.polyToF gOfX)
        have hcom_eq : ML.polyToF common =
            (ML.polyToF mOfX * EuclideanDomain.gcdA (ML.polyToF mOfX) (ML.polyToF gOfX) +
             ML.polyToF gOfX * EuclideanDomain.gcdB (ML.polyToF mOfX) (ML.polyToF gOfX)) * u := by
          rw [← hbez, ← hu]
        rw [Polynomial.IsRoot, hcom_eq, Polynomial.map_mul, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_mul]
        have hm_α₀ : ((ML.polyToF mOfX).map φ).eval α₀ = 0 := by
          rw [hmOfX_eq, Polynomial.map_map, hφ_comp]; exact hα₀_root
        have hg_α₀ : ((ML.polyToF gOfX).map φ).eval α₀ = 0 := by
          rw [← hfs_eval_eq α₀ hα₀_root]; exact hγ_fs_α₀
        rw [hm_α₀, hg_α₀, zero_mul, zero_mul, add_zero, zero_mul]
      have hcom_uniq : ∀ r ∈ ((ML.polyToF common).map φ).roots, r = α₀ := by
        intro r hr_mem
        have hr_com : ((ML.polyToF common).map φ).IsRoot r :=
          (Polynomial.mem_roots (Polynomial.map_ne_zero hcom_mon.ne_zero)).mp hr_mem
        have hr_m : ((M.polyToF m).map ι).IsRoot r := by
          have hdvd := Polynomial.map_dvd φ hcom_m
          rw [hmOfX_eq, Polynomial.map_map, hφ_comp] at hdvd
          obtain ⟨w, hw⟩ := hdvd
          rw [Polynomial.IsRoot, hw, Polynomial.eval_mul, hr_com, zero_mul]
        have hr_g : ((ML.polyToF gOfX).map φ).eval r = 0 := by
          have hdvd := Polynomial.map_dvd φ hcom_g
          obtain ⟨w, hw⟩ := hdvd
          rw [hw, Polynomial.eval_mul, hr_com, zero_mul]
        have hr_fs : ((ME.polyToF (shiftByAlphaGen K m s g)).map
            (liftRoot ι (M.polyToF m) r hr_m)).eval γ = 0 := by
          rw [hfs_eval_eq r hr_m]; exact hr_g
        by_contra hne
        have hr_m_mem : r ∈ ((M.polyToF m).map ι).roots :=
          (Polynomial.mem_roots (Polynomial.map_ne_zero hm_irred.ne_zero)).mpr hr_m
        set x₁ : {y // y ∈ ((M.polyToF m).map ι).roots} := ⟨r, hr_m_mem⟩
        set x₂ : {y // y ∈ ((M.polyToF m).map ι).roots} := ⟨α₀, hα₀_mem⟩
        have hx_ne : x₁ ≠ x₂ := fun h => hne (congrArg Subtype.val h)
        have hpair : ({x₁, x₂} : Multiset {y // y ∈ ((M.polyToF m).map ι).roots}) ≤
            ((M.polyToF m).map ι).roots.attach := by
          rw [Multiset.le_iff_subset (by simp [hx_ne])]
          intro x _; exact Multiset.mem_attach _ x
        have hprod_dvd :
            ((ME.polyToF (shiftByAlphaGen K m s g)).map (liftRoot ι (M.polyToF m) r hr_m)) *
            ((ME.polyToF (shiftByAlphaGen K m s g)).map (liftRoot ι (M.polyToF m) α₀ hα₀_root)) ∣
            (M.polyToF m').map ι := by
          rw [hm'_norm_Ω]; unfold algPolyNorm
          have hmap_le := Multiset.map_le_map (f := fun x : {y // y ∈ ((M.polyToF m).map ι).roots} =>
            (ME.polyToF (shiftByAlphaGen K m s g)).map
              (liftRoot ι (M.polyToF m) x.1
                ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_irred.ne_zero)).mp x.2))) hpair
          have hpd := Multiset.prod_dvd_prod_of_le hmap_le
          simpa [x₁, x₂] using hpd
        have hsq_dvd : (Polynomial.X - Polynomial.C γ) * (Polynomial.X - Polynomial.C γ) ∣
            (M.polyToF m').map ι :=
          dvd_trans (mul_dvd_mul (Polynomial.dvd_iff_isRoot.mpr hr_fs)
            (Polynomial.dvd_iff_isRoot.mpr hγ_fs_α₀)) hprod_dvd
        have hle := Polynomial.roots.le_of_dvd (Polynomial.map_ne_zero hm'_irred.ne_zero) hsq_dvd
        rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero γ)
          (Polynomial.X_sub_C_ne_zero γ)), Polynomial.roots_X_sub_C] at hle
        have hcnt := Multiset.count_le_of_le γ hle
        have hle1 := Multiset.nodup_iff_count_le_one.mp hN_nodup γ
        simp only [Multiset.count_add, Multiset.count_singleton_self] at hcnt
        omega
      have hcom_nodup : ((ML.polyToF common).map φ).roots.Nodup := by
        have hdvd := Polynomial.map_dvd φ hcom_m
        rw [hmOfX_eq, Polynomial.map_map, hφ_comp] at hdvd
        exact Multiset.nodup_of_le
          (Polynomial.roots.le_of_dvd (Polynomial.map_ne_zero hm_irred.ne_zero) hdvd) hm_nodup
      have hcom_roots_eq : ((ML.polyToF common).map φ).roots = {α₀} := by
        apply Multiset.ext.mpr
        intro x
        by_cases hx : x = α₀
        · subst x
          have hmem : α₀ ∈ ((ML.polyToF common).map φ).roots :=
            (Polynomial.mem_roots (Polynomial.map_ne_zero hcom_mon.ne_zero)).mpr hcom_α₀
          have hle := Multiset.nodup_iff_count_le_one.mp hcom_nodup α₀
          have hpos := Multiset.count_pos.mpr hmem
          simp only [Multiset.count_singleton_self]
          omega
        · simp only [Multiset.count_singleton, hx, ↓reduceIte]
          exact Multiset.count_eq_zero.mpr (fun hm => hx (hcom_uniq x hm))
      have hcom_splits : ((ML.polyToF common).map φ).Splits := IsAlgClosed.splits _
      have hdeg_map : ((ML.polyToF common).map φ).natDegree = (ML.polyToF common).natDegree :=
        Polynomial.natDegree_map_eq_of_injective φ.injective _
      rw [← hdeg_map, hcom_splits.natDegree_eq_card_roots, hcom_roots_eq, Multiset.card_singleton]
    have hθInL'_v : ML.valid θInL' := ML.valid_neg (ML.polyValid_coeff hcom_v 0)
    have hθInL'_toF : ML.toF θInL' = -(ML.polyToF common).coeff 0 := by
      rw [ML.toF_neg (ML.polyValid_coeff hcom_v 0), ML.polyToF_coeff_val 0]
    have hcom_lin : ML.polyToF common = Polynomial.X - Polynomial.C (ML.toF θInL') := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (p := ML.polyToF common) (by omega)
      have hc1 : (ML.polyToF common).coeff 1 = 1 := by
        rw [← hcom_deg1]; exact hcom_mon.leadingCoeff
      rw [hc1, map_one, one_mul] at h1
      rw [h1, hθInL'_toF, map_neg, sub_neg_eq_add]
    have hθ_root_eval : ((M.polyToF m).map (AdjoinRoot.of (M.polyToF m'))).eval (ML.toF θInL') = 0 := by
      rw [← hmOfX_eq]
      obtain ⟨w, hw⟩ := hcom_m
      rw [hw, hcom_lin, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul]
    have hθ_root : Polynomial.aeval (ML.toF θInL') (M.polyToF m) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hθ_root_eval
    have hs_v : ML.valid (polyC K (K.ofNat s)) := (M.extValid_polyC hm'_v (M.valid_ofNat s)).1
    have hβInL'_v : ML.valid βInL' := ML.valid_sub hθ'_v (ML.valid_mul hs_v hθInL'_v)
    have hβInL'_toF : ML.toF βInL' =
        AdjoinRoot.root (M.polyToF m') - (s : AdjoinRoot (M.polyToF m')) * ML.toF θInL' := by
      rw [ML.toF_sub hθ'_v (ML.valid_mul hs_v hθInL'_v), ML.toF_mul hs_v hθInL'_v, hθ'_toF]
      have hs_toF : ML.toF (polyC K (K.ofNat s)) = (s : AdjoinRoot (M.polyToF m')) := by
        change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyC K (K.ofNat s))) = _
        rw [M.polyToF_C (M.valid_ofNat s), M.toF_ofNat s, map_natCast]; rfl
      rw [hs_toF]
    refine ⟨hm'_mon, hθInL'_v, hβInL'_v, hθ_root, ?_, s, by rw [hβInL'_toF]; ring⟩
    have hgOfX_eval0 : (ML.polyToF gOfX).eval (ML.toF θInL') = 0 := by
      obtain ⟨w, hw⟩ := hcom_g
      rw [hw, hcom_lin, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul]
    rw [hgOfX_eq, hy_toF, M.eval_gOfX_direct hm_v hm'_v s (ML.toF θInL')
      (by simpa [Polynomial.aeval_def] using hθ_root) hg_v] at hgOfX_eval0
    rw [hβInL'_toF]
    exact hgOfX_eval0

/-! ## Section 3: Normality of Splitting Fields, `splitLoopGenFuel_spec`, `splittingFieldGen_spec` -/

/-- If `sf ∈ F[Y]` splits completely in `L = AdjoinRoot m` with roots `rs` and `root m` lies in
the subring generated by `F` and `rs`, then `m` splits completely in `L`! -/
lemma splittingField_normal_splits [CharZero F] {m sf : Polynomial F}
    [hm_fact : Fact (Irreducible m)] (hm_mon : m.Monic) (hsf_mon : sf.Monic)
    (rs : List (AdjoinRoot m))
    (hsf_split : sf.map (AdjoinRoot.of m) = (rs.map fun r => Polynomial.X - Polynomial.C r).prod)
    (hgen : AdjoinRoot.root m ∈ Subring.closure
      (Set.range (AdjoinRoot.of m) ∪ {x | x ∈ rs})) :
    ∃ gs : List (AdjoinRoot m),
      m.map (AdjoinRoot.of m) = (gs.map fun g => Polynomial.X - Polynomial.C g).prod := by
  classical
  have hm_irred : Irreducible m := hm_fact.out
  have hm_deg_pos : 0 < m.natDegree := by
    by_contra h0; have hdeg0 : m.natDegree = 0 := by omega
    exact hm_irred.not_isUnit (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact (isUnit_iff_ne_zero.mpr fun hc => hm_irred.ne_zero
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  have hm_deg_pos_Ω : 0 < (m.map ι).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective]; exact hm_deg_pos
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root (m.map ι)
    (ne_of_gt (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hm_irred.ne_zero)]
      exact_mod_cast hm_deg_pos_Ω))
  let φ : AdjoinRoot m →+* Ω := liftRoot ι m r₀ hr₀
  have hφ_comp : φ.comp (AdjoinRoot.of m) = ι := by ext c; exact liftRoot_of ι m r₀ hr₀ c
  -- Every root `r` of `m.map ι` lies in `Set.range φ`!
  have hall_in_range : ∀ r ∈ (m.map ι).roots, ∃ γ : AdjoinRoot m, φ γ = r := by
    intro r hr_mem
    have hr : (m.map ι).IsRoot r :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hm_irred.ne_zero)).mp hr_mem
    let ψ : AdjoinRoot m →+* Ω := liftRoot ι m r hr
    have hψ_comp : ψ.comp (AdjoinRoot.of m) = ι := by ext c; exact liftRoot_of ι m r hr c
    have hsub : ∀ y ∈ Subring.closure (Set.range (AdjoinRoot.of m) ∪ {x | x ∈ rs}),
        ψ y ∈ Set.range φ := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
          rcases hx with ⟨c, rfl⟩ | hx_rs
          · exact ⟨AdjoinRoot.of m c, by
              rw [liftRoot_of, liftRoot_of]⟩
          · -- `x ∈ rs`, so `(sf.map (of m)).eval x = 0`, hence `(sf.map ι).eval (ψ x) = 0`.
            have hsf_eval_x : (sf.map (AdjoinRoot.of m)).eval x = 0 := by
              rw [hsf_split]
              have hdvd : Polynomial.X - Polynomial.C x ∣
                  (rs.map fun r => Polynomial.X - Polynomial.C r).prod :=
                List.dvd_prod (List.mem_map.mpr ⟨x, hx_rs, rfl⟩)
              obtain ⟨w, hw⟩ := hdvd
              rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C, sub_self, zero_mul]
            have hsf_eval_ψx : (sf.map ι).eval (ψ x) = 0 := by
              have h1 := congrArg ψ hsf_eval_x
              rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hψ_comp] at h1
              exact h1
            have hsf_φ : sf.map ι = (rs.map fun z => Polynomial.X - Polynomial.C (φ z)).prod := by
              rw [← hφ_comp, ← Polynomial.map_map, hsf_split, Polynomial.map_list_prod, List.map_map]
              congr 1; apply List.map_congr_left; intro z _; simp
            rw [hsf_φ, Polynomial.eval_list_prod, List.prod_eq_zero_iff] at hsf_eval_ψx
            obtain ⟨_, hmem, hz⟩ := List.mem_map.mp hsf_eval_ψx
            obtain ⟨z, _, rfl⟩ := List.mem_map.mp hmem
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
            exact ⟨z, hz.symm⟩
      | zero => exact ⟨0, by simp⟩
      | one => exact ⟨1, by simp⟩
      | add x y _ _ ih1 ih2 =>
          obtain ⟨a, ha⟩ := ih1; obtain ⟨b, hb⟩ := ih2; exact ⟨a + b, by simp [ha, hb]⟩
      | neg x _ ih1 =>
          obtain ⟨a, ha⟩ := ih1; exact ⟨-a, by simp [ha]⟩
      | mul x y _ _ ih1 ih2 =>
          obtain ⟨a, ha⟩ := ih1; obtain ⟨b, hb⟩ := ih2; exact ⟨a * b, by simp [ha, hb]⟩
    have hroot := hsub (AdjoinRoot.root m) hgen
    rw [liftRoot_root] at hroot
    exact hroot
  -- Lift `(m.map ι).roots` to `gs : List (AdjoinRoot m)`:
  let rList : List Ω := (m.map ι).roots.toList
  have hrList_mem : ∀ r ∈ rList, ∃ γ : AdjoinRoot m, φ γ = r := fun r hr =>
    hall_in_range r (Multiset.mem_toList.mp hr)
  let gs : List (AdjoinRoot m) := rList.attach.map fun ⟨r, hr⟩ => Classical.choose (hrList_mem r hr)
  refine ⟨gs, ?_⟩
  apply Polynomial.map_injective φ φ.injective
  rw [Polynomial.map_map, hφ_comp, Polynomial.map_list_prod, List.map_map]
  have hgs_map : (gs.map (Polynomial.map φ ∘ fun g => Polynomial.X - Polynomial.C g)) =
      rList.map (fun r => Polynomial.X - Polynomial.C r) := by
    apply List.ext_getElem (by simp [gs])
    intro i hi1 hi2
    simp only [gs, List.getElem_map, Function.comp_apply, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, List.getElem_attach]
    have hi : i < rList.length := by simpa [gs] using hi1
    rw [Classical.choose_spec (hrList_mem (rList[i]'hi) (List.getElem_mem hi))]
  rw [hgs_map]
  have hm_splits : (m.map ι).Splits := IsAlgClosed.splits _
  have hm_eq := hm_splits.eq_prod_roots
  rw [(hm_mon.map ι).leadingCoeff, map_one, one_mul] at hm_eq
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  exact hm_eq

/-- Helper: if `p` is monic and `p = ∏ (X - C r_i)` and `IsCoprime p (derivative p)`, then
`(rs).Nodup`. -/
lemma nodup_of_prod_X_sub_C_isCoprime {E : Type*} [Field E] {rs : List E}
    (hcop : IsCoprime ((rs.map fun r => Polynomial.X - Polynomial.C r).prod)
      (Polynomial.derivative (rs.map fun r => Polynomial.X - Polynomial.C r).prod)) :
    rs.Nodup := by
  induction rs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      have hsep : (((a :: rest).map fun r => Polynomial.X - Polynomial.C r).prod).Separable := hcop
      have hsqf : Squarefree (((a :: rest).map fun r => Polynomial.X - Polynomial.C r).prod) :=
        hsep.squarefree
      simp only [List.map_cons, List.prod_cons] at hcop hsep hsqf
      rw [List.nodup_cons]
      refine ⟨fun ha_mem => ?_, ih (Polynomial.Separable.of_dvd hsep (dvd_mul_left _ _))⟩
      have hdvd : Polynomial.X - Polynomial.C a ∣
          (rest.map fun r => Polynomial.X - Polynomial.C r).prod :=
        List.dvd_prod (List.mem_map.mpr ⟨a, ha_mem, rfl⟩)
      have hsq : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) ∣
          (Polynomial.X - Polynomial.C a) *
            (rest.map fun r => Polynomial.X - Polynomial.C r).prod :=
        mul_dvd_mul_left _ hdvd
      exact (Polynomial.irreducible_X_sub_C a).not_isUnit (hsqf _ hsq)

/-- Helper: if `p` is a monic product of linear factors, every irreducible monic divisor of `p`
has `natDegree = 1`. -/
lemma natDegree_eq_one_of_irred_dvd_prod_lin {E : Type*} [Field E] {gs : List E}
    {q : Polynomial E} (hq_irred : Irreducible q)
    (hdvd : q ∣ (gs.map fun g => Polynomial.X - Polynomial.C g).prod) :
    q.natDegree = 1 := by
  induction gs with
  | nil =>
      simp only [List.map_nil, List.prod_nil] at hdvd
      exact absurd (isUnit_of_dvd_one hdvd) hq_irred.not_isUnit
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons] at hdvd
      rcases hq_irred.prime.dvd_or_dvd hdvd with ha | hrest
      · have hle := Polynomial.natDegree_le_of_dvd ha (Polynomial.X_sub_C_ne_zero a)
        rw [Polynomial.natDegree_X_sub_C] at hle
        have hpos : 0 < q.natDegree := by
          by_contra h0; have hdeg0 : q.natDegree = 0 := by omega
          exact hq_irred.not_isUnit (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
            exact (isUnit_iff_ne_zero.mpr fun hc => hq_irred.ne_zero
              (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
        omega
      · exact ih hrest

lemma monic_list_prod {R : Type*} [CommRing R] (ls : List (Polynomial R))
    (h : ∀ p ∈ ls, p.Monic) : ls.prod.Monic := by
  induction ls with
  | nil => exact Polynomial.monic_one
  | cons a rest ih =>
      rw [List.prod_cons]
      exact (h a (by simp)).mul (ih fun p hp => h p (by simp [hp]))

lemma perm_filter_append_filter_not {β : Type*} (p : β → Bool) (l : List β) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      cases h : p a with
      | true =>
          simp only [List.filter_cons, h, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            List.cons_append]
          exact ih.cons a
      | false =>
          simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons a).trans List.perm_middle.symm

/-- **Main Specification of `splitLoopGenFuel`**:
Starting from a monic irreducible `m`, a remaining factor `f` of `sf.map (of m)`, and
`foundRoots` generating `AdjoinRoot m`, `splitLoopGenFuel` terminates within `deg f + 1` steps
with a splitting field `AdjoinRoot m_out` of `sf` generated by `roots_out`. -/
theorem splitLoopGenFuel_spec [CharZero F] {factorK : Poly α → List (Poly α)}
    (hfac : IsFactorizer M factorK)
    {sf : Poly α} (hsf_v : M.PolyValid sf) (hsf_mon : (M.polyToF sf).Monic)
    (hsf_sep : IsCoprime (M.polyToF sf) (Polynomial.derivative (M.polyToF sf))) :
    ∀ (fuel : Nat) (m : Poly α) (f : Poly (Poly α)) (foundRoots : List (Poly α))
      (m_out : Poly α) (roots_out : List (Poly α)),
      splitLoopGenFuel K factorK fuel m f foundRoots = (m_out, roots_out) →
      ∀ (hm_v : M.PolyValid m) (hm_mon : (M.polyToF m).Monic)
        [hm_fact : Fact (Irreducible (M.polyToF m))],
        let ME := M.extFieldModel m hm_v
        ME.PolyValid f → (ME.polyToF f).Monic →
        (∀ r ∈ foundRoots, ME.valid r) →
        (M.polyToF sf).map (AdjoinRoot.of (M.polyToF m)) =
          (foundRoots.map fun r => Polynomial.X - Polynomial.C (ME.toF r)).prod * ME.polyToF f →
        AdjoinRoot.root (M.polyToF m) ∈ Subring.closure
          (Set.range (AdjoinRoot.of (M.polyToF m)) ∪ {x | x ∈ foundRoots.map ME.toF}) →
        (ME.polyToF f).natDegree < fuel →
        ∃ (hm'_v : M.PolyValid m_out) (hm'_irred : Irreducible (M.polyToF m_out)),
          haveI : Fact (Irreducible (M.polyToF m_out)) := ⟨hm'_irred⟩
          let ML := M.extFieldModel m_out hm'_v
          (M.polyToF m_out).Monic ∧
          (∀ r ∈ roots_out, ML.valid r) ∧
          (M.polyToF sf).map (AdjoinRoot.of (M.polyToF m_out)) =
            (roots_out.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod ∧
          AdjoinRoot.root (M.polyToF m_out) ∈ Subring.closure
            (Set.range (AdjoinRoot.of (M.polyToF m_out)) ∪ {x | x ∈ roots_out.map ML.toF}) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
      intro m f foundRoots m_out roots_out hloop hm_v hm_mon hm_fact ME hf_v hf_mon hfound_v
        hprod hgen hfuel
      unfold splitLoopGenFuel at hloop
      dsimp only at hloop
      let E := extField K m
      let factors := factorPolyExtGen K factorK m f
      -- Separability of `ME.polyToF f` follows from `hsf_sep`:
      have hsf_sep_E : ((M.polyToF sf).map (AdjoinRoot.of (M.polyToF m))).Separable := by
        rw [Polynomial.Separable, Polynomial.derivative_map]
        exact hsf_sep.map (Polynomial.mapRingHom (AdjoinRoot.of (M.polyToF m)))
      have hf_sep : IsCoprime (ME.polyToF f) (Polynomial.derivative (ME.polyToF f)) := by
        have hdvd : ME.polyToF f ∣ (M.polyToF sf).map (AdjoinRoot.of (M.polyToF m)) :=
          ⟨_, by rw [hprod, mul_comm]⟩
        exact Polynomial.Separable.of_dvd hsf_sep_E hdvd
      have ⟨hfac_mem, hfac_prod⟩ := M.factorPolyExtGen_spec factorK hfac hm_v hm_mon hf_v hf_mon.ne_zero hf_sep
      -- Since `ME.polyToF f` is monic, `polyMonic E f` equals `ME.polyToF f`:
      have hf_monic_eq : ME.polyToF (polyMonic E f) = ME.polyToF f := by
        rw [(ME.polyToF_monic hf_v hf_mon.ne_zero).1, hf_mon.leadingCoeff, inv_one, map_one, one_mul]
      rw [hf_monic_eq] at hfac_prod
      -- Partition `factors` into linear (`lins`) and nonlinear (`nonlins`):
      rcases hpart : factors.partition (fun g => polyDeg E g == 1) with ⟨lins, nonlins⟩
      rw [hpart] at hloop
      dsimp only at hloop
      have hpart_spec := List.partition_eq_filter_filter (p := fun g => polyDeg E g == 1) (l := factors)
      rw [hpart, Prod.mk.injEq] at hpart_spec
      obtain ⟨hlins_eq, hnonlins_eq⟩ := hpart_spec
      have hperm : factors.Perm (lins ++ nonlins) := by
        rw [hlins_eq, hnonlins_eq]
        exact perm_filter_append_filter_not _ _
      have hfac_prod_split :
          (lins.map ME.polyToF).prod * (nonlins.map ME.polyToF).prod = ME.polyToF f := by
        rw [← List.prod_append, ← List.map_append]
        have hpe := (hperm.map ME.polyToF).prod_eq
        rw [← hpe, hfac_prod]
      -- Each `g ∈ lins` is `X - C (-coeff g 0)`:
      set newRoots := lins.map fun g => E.neg (polyCoeff E g 0)
      set allRoots := foundRoots ++ newRoots
      have hnewRoots_v : ∀ r ∈ newRoots, ME.valid r := by
        intro r hr
        rw [List.mem_map] at hr
        obtain ⟨g, hg, rfl⟩ := hr
        have hg_fac : g ∈ factors := by rw [hlins_eq, List.mem_filter] at hg; exact hg.1
        exact ME.valid_neg (ME.polyValid_coeff (hfac_mem g hg_fac).1 0)
      have hallRoots_v : ∀ r ∈ allRoots, ME.valid r := fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · exact hfound_v r h1
        · exact hnewRoots_v r h2
      have hlins_prod :
          (newRoots.map fun r => Polynomial.X - Polynomial.C (ME.toF r)).prod =
            (lins.map ME.polyToF).prod := by
        simp only [newRoots, List.map_map]
        congr 1
        apply List.map_congr_left
        intro g hg
        rw [hlins_eq, List.mem_filter] at hg
        have ⟨hg_v, hg_mon, _⟩ := hfac_mem g hg.1
        have hg_deg1 : (ME.polyToF g).natDegree = 1 := by
          have h1 : polyDeg E g = 1 := beq_iff_eq.mp hg.2
          rw [ME.polyToF_natDegree hg_v]; exact h1
        simp only [Function.comp_apply]
        have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (p := ME.polyToF g) (by omega)
        have hc1 : (ME.polyToF g).coeff 1 = 1 := by rw [← hg_deg1]; exact hg_mon.leadingCoeff
        rw [hc1, map_one, one_mul] at h1
        rw [ME.toF_neg (ME.polyValid_coeff hg_v 0), ME.polyToF_coeff_val 0, map_neg, sub_neg_eq_add]
        exact h1.symm
      -- Match on `nonlins`:
      cases hnl : nonlins with
      | nil =>
          rw [hnl] at hloop
          simp only [Prod.mk.injEq] at hloop
          obtain ⟨rfl, rfl⟩ := hloop
          refine ⟨hm_v, hm_fact.out, hm_mon, hallRoots_v, ?_, ?_⟩
          · rw [hprod, ← hfac_prod_split, hnl, List.map_nil, List.prod_nil, mul_one,
              ← hlins_prod, List.map_append, List.prod_append]
          · apply Subring.closure_mono _ hgen
            intro x hx
            rcases hx with hx1 | hx2
            · exact Or.inl hx1
            · right; exact List.mem_map.mpr (by
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx2
                exact ⟨r, List.mem_append_left _ hr, rfl⟩)
      | cons g rest =>
          rw [hnl] at hloop
          dsimp only at hloop
          have hg_mem_nl : g ∈ nonlins := by rw [hnl]; simp
          rw [hnonlins_eq, List.mem_filter] at hg_mem_nl
          have ⟨hg_v, hg_mon, hg_irred⟩ := hfac_mem g hg_mem_nl.1
          have hg_deg_ne1 : (ME.polyToF g).natDegree ≠ 1 := by
            intro h1
            have h2 := hg_mem_nl.2
            have hdeg_eq : polyDeg E g = 1 := by
              rw [← ME.polyToF_natDegree hg_v]; exact h1
            change (!(polyDeg E g == 1)) = true at h2
            rw [hdeg_eq] at h2
            simp at h2
          have hg_deg_pos : 0 < (ME.polyToF g).natDegree := by
            by_contra h0; have hdeg0 : (ME.polyToF g).natDegree = 0 := by omega
            exact hg_irred.not_isUnit (by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
              exact (isUnit_iff_ne_zero.mpr fun hc => hg_irred.ne_zero
                (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
          have hg_deg2 : 2 ≤ (ME.polyToF g).natDegree := by omega
          rcases hadj : adjoinRootPrimGen K m g with ⟨m', θInL', βInL'⟩
          rw [hadj] at hloop
          dsimp only at hloop
          obtain ⟨hm'_v, hm'_irred, hm'_mon, hθ_v, hβ_v, hθ_root, hβ_root, s, hroot_s⟩ :=
            M.adjoinRootPrimGen_spec hm_v hm_mon hg_v hg_mon hg_irred hg_deg2 hadj
          haveI : Fact (Irreducible (M.polyToF m')) := ⟨hm'_irred⟩
          let ML := M.extFieldModel m' hm'_v
          let emb : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m') :=
            AdjoinRoot.lift (AdjoinRoot.of (M.polyToF m')) (ML.toF θInL')
              (by simpa [Polynomial.aeval_def] using hθ_root)
          have hemb_comp : emb.comp (AdjoinRoot.of (M.polyToF m)) = AdjoinRoot.of (M.polyToF m') := by
            ext c; exact AdjoinRoot.lift_of (by simpa [Polynomial.aeval_def] using hθ_root)
          let liftE (p : Poly α) : Poly α := polyMod K (polyComp K p θInL') m'
          let liftP (h : Poly (Poly α)) : Poly (Poly α) := h.map liftE
          have hE := M.liftE_spec hm_v hm'_v hθ_v hθ_root
          have hP := M.liftP_spec hm_v hm'_v hθ_v hθ_root
          let liftedRoots := βInL' :: allRoots.map liftE
          let L' := extField K m'
          let gL' := liftP g
          let gQuot := polyDiv L' gL' [L'.neg βInL', L'.one]
          let restProd := rest.foldl (fun acc h => polyMul L' acc (liftP h)) gQuot
          -- Validity & polynomial identity for `gQuot`:
          have ⟨hgL'_v, hgL'_eq⟩ := hP g hg_v
          have hlinβ_v : ML.PolyValid [L'.neg βInL', L'.one] := fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ML.valid_neg hβ_v
            · exact ML.valid_one
          have hlinβ_eq : ML.polyToF [L'.neg βInL', L'.one] =
              Polynomial.X - Polynomial.C (ML.toF βInL') := by
            rw [ML.polyToF_cons, ML.polyToF_cons, ML.polyToF_nil, mul_zero, add_zero,
              ML.toF_neg hβ_v, ML.toF_one, map_neg, map_one]
            ring
          have hlinβ_dvd : ML.polyToF [L'.neg βInL', L'.one] ∣ ML.polyToF gL' := by
            rw [hlinβ_eq, hgL'_eq]; exact Polynomial.dvd_iff_isRoot.mpr hβ_root
          have ⟨hgQuot_v, hgQuot_eq⟩ := ML.polyDiv_exact hgL'_v hlinβ_v
            (by rw [hlinβ_eq]; exact Polynomial.X_sub_C_ne_zero _) hlinβ_dvd
          rw [hlinβ_eq, hgL'_eq] at hgQuot_eq
          have hgQuot_mon : (ML.polyToF gQuot).Monic := by
            have h2 := congrArg Polynomial.leadingCoeff hgQuot_eq
            rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C _).leadingCoeff, one_mul,
              (hg_mon.map emb).leadingCoeff] at h2
            exact h2.symm
          -- Validity & polynomial identity for `restProd`:
          have hrest_v : ∀ h ∈ rest, ME.PolyValid h ∧ (ME.polyToF h).Monic := by
            intro h hh
            have hh_nl : h ∈ nonlins := by rw [hnl]; simp [hh]
            rw [hnonlins_eq, List.mem_filter] at hh_nl
            exact ⟨(hfac_mem h hh_nl.1).1, (hfac_mem h hh_nl.1).2.1⟩
          have hfold_spec : ∀ (ls : List (Poly (Poly α))) (acc : Poly (Poly α)),
              ML.PolyValid acc → (ML.polyToF acc).Monic →
              (∀ h ∈ ls, ME.PolyValid h ∧ (ME.polyToF h).Monic) →
              ML.PolyValid (ls.foldl (fun a h => polyMul L' a (liftP h)) acc) ∧
              (ML.polyToF (ls.foldl (fun a h => polyMul L' a (liftP h)) acc)).Monic ∧
              ML.polyToF (ls.foldl (fun a h => polyMul L' a (liftP h)) acc) =
                ML.polyToF acc * (ls.map fun h => (ME.polyToF h).map emb).prod := by
            intro ls
            induction ls with
            | nil => intro acc hacc hacc_m _; exact ⟨hacc, hacc_m, by simp⟩
            | cons h tl ihl =>
                intro acc hacc hacc_m hls
                have ⟨hh_v, hh_m⟩ := hls h (by simp)
                have ⟨hhP_v, hhP_eq⟩ := hP h hh_v
                have hmul_v := ML.polyValid_mul hacc hhP_v
                have hmul_eq : ML.polyToF (polyMul L' acc (liftP h)) =
                    ML.polyToF acc * (ME.polyToF h).map emb := by
                  rw [ML.polyToF_mul hacc hhP_v, hhP_eq]
                have hmul_m : (ML.polyToF (polyMul L' acc (liftP h))).Monic := by
                  rw [hmul_eq]; exact hacc_m.mul (hh_m.map emb)
                have hres := ihl _ hmul_v hmul_m (fun x hx => hls x (by simp [hx]))
                refine ⟨hres.1, hres.2.1, ?_⟩
                simp only [List.foldl_cons, List.map_cons, List.prod_cons]
                rw [hres.2.2, hmul_eq, mul_assoc]
          have ⟨hrestProd_v, hrestProd_mon, hrestProd_eq⟩ :=
            hfold_spec rest gQuot hgQuot_v hgQuot_mon hrest_v
          -- Validity of `liftedRoots`:
          have hliftedRoots_v : ∀ r ∈ liftedRoots, ML.valid r := by
            intro r hr
            simp only [liftedRoots, List.mem_cons, List.mem_map] at hr
            rcases hr with rfl | ⟨p, hp, rfl⟩
            · exact hβ_v
            · exact (hE p (hallRoots_v p hp)).1
          -- Product identity for `sf.map (of m')`:
          have hprod' : (M.polyToF sf).map (AdjoinRoot.of (M.polyToF m')) =
              (liftedRoots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod *
                ML.polyToF restProd := by
            have h1 := congrArg (Polynomial.map emb) hprod
            rw [Polynomial.map_map, hemb_comp, Polynomial.map_mul, Polynomial.map_list_prod] at h1
            rw [h1, ← hfac_prod_split, Polynomial.map_mul, ← hlins_prod, hnl, List.map_cons,
              List.prod_cons, Polynomial.map_mul, Polynomial.map_list_prod, List.map_map]
            simp only [liftedRoots, List.map_cons, List.prod_cons, allRoots, List.map_append,
              List.prod_append, List.map_map]
            have hmap_lin : ∀ ls : List (Poly α), (∀ p ∈ ls, ME.valid p) →
                (ls.map ((fun r => Polynomial.X - Polynomial.C (ML.toF r)) ∘ liftE)) =
                (ls.map (Polynomial.map emb ∘ fun r => Polynomial.X - Polynomial.C (ME.toF r))) := by
              intro ls hls
              apply List.map_congr_left
              intro p hp
              simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
              rw [(hE p (hls p hp)).2]
            rw [hmap_lin foundRoots hfound_v, hmap_lin newRoots hnewRoots_v, hrestProd_eq, hgQuot_eq]
            have hrm : (rest.map ME.polyToF).prod.map emb =
                (rest.map fun h => (ME.polyToF h).map emb).prod := by
              rw [Polynomial.map_list_prod, List.map_map]; rfl
            rw [hrm]
            ring
          -- Generation invariant for `AdjoinRoot.root (M.polyToF m')`:
          have hgen' : AdjoinRoot.root (M.polyToF m') ∈ Subring.closure
              (Set.range (AdjoinRoot.of (M.polyToF m')) ∪ {x | x ∈ liftedRoots.map ML.toF}) := by
            rw [hroot_s]
            have hβ_in : ML.toF βInL' ∈ Subring.closure
                (Set.range (AdjoinRoot.of (M.polyToF m')) ∪ {x | x ∈ liftedRoots.map ML.toF}) :=
              Subring.subset_closure (Or.inr (by simp [liftedRoots]))
            have hs_in : (s : AdjoinRoot (M.polyToF m')) ∈ Subring.closure
                (Set.range (AdjoinRoot.of (M.polyToF m')) ∪ {x | x ∈ liftedRoots.map ML.toF}) :=
              Subring.subset_closure (Or.inl ⟨(s : F), by simp⟩)
            have hθ_in : ML.toF θInL' ∈ Subring.closure
                (Set.range (AdjoinRoot.of (M.polyToF m')) ∪ {x | x ∈ liftedRoots.map ML.toF}) := by
              have hθ_eq : ML.toF θInL' = emb (AdjoinRoot.root (M.polyToF m)) := by
                exact (AdjoinRoot.lift_root (by simpa [Polynomial.aeval_def] using hθ_root)).symm
              rw [hθ_eq]
              have hsub : ∀ y ∈ Subring.closure
                  (Set.range (AdjoinRoot.of (M.polyToF m)) ∪ {x | x ∈ foundRoots.map ME.toF}),
                  emb y ∈ Subring.closure
                    (Set.range (AdjoinRoot.of (M.polyToF m')) ∪ {x | x ∈ liftedRoots.map ML.toF}) := by
                intro y hy
                induction hy using Subring.closure_induction with
                | mem x hx =>
                    rcases hx with ⟨c, rfl⟩ | hx_r
                    · exact Subring.subset_closure (Or.inl ⟨c,
                        (AdjoinRoot.lift_of (by simpa [Polynomial.aeval_def] using hθ_root)).symm⟩)
                    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx_r
                      apply Subring.subset_closure
                      right
                      refine List.mem_map.mpr ⟨liftE p, ?_, (hE p (hfound_v p hp)).2⟩
                      simp only [liftedRoots, List.mem_cons, List.mem_map]
                      exact Or.inr ⟨p, List.mem_append_left _ hp, rfl⟩
                | zero => simp [Subring.zero_mem]
                | one => simp [Subring.one_mem]
                | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Subring.add_mem _ ih1 ih2
                | neg _ _ ih1 => rw [map_neg]; exact Subring.neg_mem _ ih1
                | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subring.mul_mem _ ih1 ih2
              exact hsub _ hgen
            exact Subring.add_mem _ hβ_in (Subring.mul_mem _ hs_in hθ_in)
          -- Degree strictly decreases: `(ML.polyToF restProd).natDegree < fuel`!
          have hdeg_lt : (ML.polyToF restProd).natDegree < fuel := by
            have hdeg_gQuot : (ML.polyToF gQuot).natDegree + 1 = (ME.polyToF g).natDegree := by
              have h1 := congrArg Polynomial.natDegree hgQuot_eq
              change ((ME.polyToF g).map emb).natDegree =
                ((Polynomial.X - Polynomial.C (ML.toF βInL')) * ML.polyToF gQuot).natDegree at h1
              rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hgQuot_mon.ne_zero,
                Polynomial.natDegree_X_sub_C,
                Polynomial.natDegree_map_eq_of_injective emb.injective] at h1
              omega
            have hdeg_rest_le : (ML.polyToF restProd).natDegree + 1 ≤ (ME.polyToF f).natDegree := by
              have hmon_nonlins : (nonlins.map ME.polyToF).prod.Monic := by
                apply monic_list_prod
                intro p hp
                rw [List.mem_map] at hp
                obtain ⟨h, hh, rfl⟩ := hp
                rw [hnonlins_eq, List.mem_filter] at hh
                exact (hfac_mem h hh.1).2.1
              have hmon_lins : (lins.map ME.polyToF).prod.Monic := by
                apply monic_list_prod
                intro p hp
                rw [List.mem_map] at hp
                obtain ⟨h, hh, rfl⟩ := hp
                rw [hlins_eq, List.mem_filter] at hh
                exact (hfac_mem h hh.1).2.1
              have hf_deg : (ME.polyToF f).natDegree =
                  (lins.map ME.polyToF).prod.natDegree + (nonlins.map ME.polyToF).prod.natDegree := by
                rw [← hfac_prod_split, Polynomial.natDegree_mul hmon_lins.ne_zero hmon_nonlins.ne_zero]
              have hmon_rest : (rest.map fun h => (ME.polyToF h).map emb).prod.Monic := by
                apply monic_list_prod
                intro p hp
                rw [List.mem_map] at hp
                obtain ⟨h, hh, rfl⟩ := hp
                exact (hrest_v h hh).2.map emb
              have hmon_rest_E : (rest.map ME.polyToF).prod.Monic := by
                apply monic_list_prod
                intro p hp
                rw [List.mem_map] at hp
                obtain ⟨h, hh, rfl⟩ := hp
                exact (hrest_v h hh).2
              have hnl_deg : (nonlins.map ME.polyToF).prod.natDegree =
                  (ME.polyToF g).natDegree + (rest.map ME.polyToF).prod.natDegree := by
                rw [hnl, List.map_cons, List.prod_cons,
                  Polynomial.natDegree_mul hg_mon.ne_zero hmon_rest_E.ne_zero]
              have hrest_map_deg : (rest.map fun h => (ME.polyToF h).map emb).prod.natDegree =
                  (rest.map ME.polyToF).prod.natDegree := by
                have h1 : (rest.map fun h => (ME.polyToF h).map emb).prod =
                    ((rest.map ME.polyToF).prod).map emb := by
                  rw [Polynomial.map_list_prod, List.map_map]; rfl
                rw [h1, Polynomial.natDegree_map_eq_of_injective emb.injective]
              rw [hrestProd_eq, Polynomial.natDegree_mul hgQuot_mon.ne_zero hmon_rest.ne_zero,
                hrest_map_deg]
              omega
            omega
          exact ih m' restProd liftedRoots m_out roots_out hloop hm'_v hm'_mon
            hrestProd_v hrestProd_mon hliftedRoots_v hprod' hgen' hdeg_lt

/-- **Main Specification of `splittingFieldGen`**:
Computes a splitting field `L = AdjoinRoot sd.minpoly` of `sf = polySqfreePart K f`, together
with all distinct roots `sd.roots` of `sf` and all `deg(sd.minpoly)` distinct roots
`sd.galElems` of `sd.minpoly` in `L` (encoding `Gal(L/F)`). -/
theorem splittingFieldGen_spec [CharZero F] {factorK : Poly α → List (Poly α)}
    (hfac : IsFactorizer M factorK) {f : Poly α} (hf_v : M.PolyValid f) (hf_nz : M.polyToF f ≠ 0)
    {sd : SplitDataGen α} (hsd : splittingFieldGen K factorK f = sd) :
    let sf := polySqfreePart K f
    ∃ (hm_v : M.PolyValid sd.minpoly) (hm_irred : Irreducible (M.polyToF sd.minpoly)),
      haveI : Fact (Irreducible (M.polyToF sd.minpoly)) := ⟨hm_irred⟩
      let ML := M.extFieldModel sd.minpoly hm_v
      (M.polyToF sd.minpoly).Monic ∧
      (∀ r ∈ sd.roots, ML.valid r) ∧
      (M.polyToF sf).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
        (sd.roots.map fun r =>
          (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF sd.minpoly))) -
            Polynomial.C (ML.toF r)).prod ∧
      (sd.roots.map ML.toF).Nodup ∧
      (∀ g ∈ sd.galElems, ML.valid g) ∧
      (M.polyToF sd.minpoly).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
        (sd.galElems.map fun g =>
          (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF sd.minpoly))) -
            Polynomial.C (ML.toF g)).prod ∧
      (sd.galElems.map ML.toF).Nodup ∧
      sd.galElems.length = (M.polyToF sd.minpoly).natDegree ∧
      AdjoinRoot.root (M.polyToF sd.minpoly) ∈ Subring.closure
        (Set.range (AdjoinRoot.of (M.polyToF sd.minpoly)) ∪ {x | x ∈ sd.roots.map ML.toF}) := by
  have ⟨hsf_v, hsf_mon, _, _, hsf_sep⟩ := M.polySqfreePart_spec hf_v hf_nz
  unfold splittingFieldGen at hsd
  dsimp only at hsd
  set sf := polySqfreePart K f
  set df := polyDeg K sf
  have hdf_eq : df = (M.polyToF sf).natDegree := (M.polyToF_natDegree hsf_v).symm
  by_cases hdf0 : (df == 0) = true
  · simp only [hdf0, ↓reduceIte] at hsd
    subst hsd
    have hsf_deg0 : (M.polyToF sf).natDegree = 0 := by rw [← hdf_eq]; exact beq_iff_eq.mp hdf0
    have hsf_one : M.polyToF sf = 1 := Polynomial.eq_one_of_monic_natDegree_zero hsf_mon hsf_deg0
    have hX_v : M.PolyValid (polyX K) := M.polyValid_X
    have hX_irred : Irreducible (M.polyToF (polyX K)) := by
      rw [M.polyToF_X]; exact Polynomial.irreducible_X
    refine ⟨hX_v, hX_irred, ?_⟩
    haveI : Fact (Irreducible (M.polyToF (polyX K))) := ⟨hX_irred⟩
    let ML := M.extFieldModel (polyX K) hX_v
    have hrootX : AdjoinRoot.root (M.polyToF (polyX K)) = 0 := by
      have h1 := AdjoinRoot.eval₂_root (M.polyToF (polyX K))
      conv_lhs at h1 => arg 3; rw [M.polyToF_X]
      simpa using h1
    refine ⟨by rw [M.polyToF_X]; exact Polynomial.monic_X,
      fun _ h => absurd h (List.not_mem_nil),
      by rw [hsf_one, Polynomial.map_one]; rfl,
      List.nodup_nil,
      fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact ML.valid_zero,
      ?_, by simp, by rw [M.polyToF_X, Polynomial.natDegree_X]; rfl,
      by rw [hrootX]; exact Subring.zero_mem _⟩
    simp only [List.map_singleton, List.prod_singleton, M.polyToF_X, Polynomial.map_X]
    have h0 : ML.toF [] = 0 := ML.toF_zero
    rw [h0, map_zero, sub_zero]
  · simp only [hdf0, Bool.false_eq_true, ↓reduceIte] at hsd
    rcases hloop : splitLoopGenFuel K factorK (df + 1) (polyX K) (sf.map (polyC K)) [] with ⟨m, roots⟩
    rw [hloop] at hsd
    dsimp only at hsd
    subst hsd
    have hX_v : M.PolyValid (polyX K) := M.polyValid_X
    have hX_mon : (M.polyToF (polyX K)).Monic := by rw [M.polyToF_X]; exact Polynomial.monic_X
    have hX_irred : Irreducible (M.polyToF (polyX K)) := by
      rw [M.polyToF_X]; exact Polynomial.irreducible_X
    haveI : Fact (Irreducible (M.polyToF (polyX K))) := ⟨hX_irred⟩
    have ⟨hsfE_v, hsfE_eq⟩ := M.extPolyToF_map_polyC hX_v hsf_v
    have hrootX : AdjoinRoot.root (M.polyToF (polyX K)) = 0 := by
      have h1 := AdjoinRoot.eval₂_root (M.polyToF (polyX K))
      conv_lhs at h1 => arg 3; rw [M.polyToF_X]
      simpa using h1
    obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hsf_split, hgen⟩ :=
      M.splitLoopGenFuel_spec hfac hsf_v hsf_mon hsf_sep (df + 1) (polyX K) (sf.map (polyC K)) []
        m roots hloop hX_v hX_mon hsfE_v (by rw [hsfE_eq]; exact hsf_mon.map _)
        (fun _ h => absurd h (List.not_mem_nil))
        (by rw [hsfE_eq]; simp)
        (by rw [hrootX]; exact Subring.zero_mem _)
        (by rw [hsfE_eq, Polynomial.natDegree_map_eq_of_injective
          (AdjoinRoot.of (M.polyToF (polyX K))).injective, ← hdf_eq]; omega)
    refine ⟨hm_v, hm_irred, ?_⟩
    haveI : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
    let ML := M.extFieldModel m hm_v
    -- `roots` are distinct because `sf` is separable:
    have hroots_nodup : (roots.map ML.toF).Nodup := by
      apply nodup_of_prod_X_sub_C_isCoprime
      have hprod_eq : ((roots.map ML.toF).map fun r => Polynomial.X - Polynomial.C r).prod =
          (M.polyToF sf).map (AdjoinRoot.of (M.polyToF m)) := by
        rw [List.map_map, hsf_split]; rfl
      rw [hprod_eq, Polynomial.derivative_map]
      exact hsf_sep.map (Polynomial.mapRingHom (AdjoinRoot.of (M.polyToF m)))
    -- By `splittingField_normal_splits`, `m.map (of m)` splits completely over `L = AdjoinRoot m`!
    obtain ⟨gs, hgs_split⟩ := splittingField_normal_splits hm_mon hsf_mon (roots.map ML.toF)
      (by rw [List.map_map]; exact hsf_split) hgen
    -- Factor `m.map (polyC K)` over `L`:
    let L := extField K m
    let mFactors := factorPolyExtGen K factorK m (m.map (polyC K))
    have ⟨hmL_v, hmL_eq⟩ := M.extPolyToF_map_polyC hm_v hm_v
    have hm_sep : IsCoprime (M.polyToF m) (Polynomial.derivative (M.polyToF m)) :=
      irred_isCoprime_deriv hm_mon hm_irred
    have hmL_sep : IsCoprime (ML.polyToF (m.map (polyC K)))
        (Polynomial.derivative (ML.polyToF (m.map (polyC K)))) := by
      rw [hmL_eq, Polynomial.derivative_map]
      exact hm_sep.map (Polynomial.mapRingHom (AdjoinRoot.of (M.polyToF m)))
    have ⟨hmf_mem, hmf_prod⟩ := M.factorPolyExtGen_spec factorK hfac hm_v hm_mon hmL_v
      (by rw [hmL_eq]; exact (hm_mon.map _).ne_zero) hmL_sep
    have hmL_monic_eq : ML.polyToF (polyMonic L (m.map (polyC K))) = ML.polyToF (m.map (polyC K)) := by
      have hmL_mon : (ML.polyToF (m.map (polyC K))).Monic := by rw [hmL_eq]; exact hm_mon.map _
      rw [(ML.polyToF_monic hmL_v hmL_mon.ne_zero).1, hmL_mon.leadingCoeff, inv_one, map_one, one_mul]
    rw [hmL_monic_eq] at hmf_prod
    -- Every `g ∈ mFactors` has degree 1!
    have hall_deg1 : ∀ g ∈ mFactors, polyDeg L g = 1 := by
      intro g hg
      have ⟨hg_v, _, hg_irred⟩ := hmf_mem g hg
      rw [← ML.polyToF_natDegree hg_v]
      have hdvd : ML.polyToF g ∣ (gs.map fun x => Polynomial.X - Polynomial.C x).prod := by
        rw [← hgs_split, ← hmL_eq, ← hmf_prod]
        exact List.dvd_prod (List.mem_map.mpr ⟨g, hg, rfl⟩)
      exact natDegree_eq_one_of_irred_dvd_prod_lin hg_irred hdvd
    -- Therefore `galElems` keeps EVERY factor in `mFactors`!
    set galElems := mFactors.filterMap fun g =>
      if polyDeg L g == 1 then some (L.neg (polyCoeff L g 0)) else none
    have hgal_eq_map : galElems = mFactors.map fun g => L.neg (polyCoeff L g 0) := by
      have h : ∀ ls : List (Poly (Poly α)), (∀ g ∈ ls, polyDeg L g = 1) →
          ls.filterMap (fun g => if polyDeg L g == 1 then some (L.neg (polyCoeff L g 0)) else none) =
          ls.map (fun g => L.neg (polyCoeff L g 0)) := by
        intro ls hls
        induction ls with
        | nil => rfl
        | cons g rest ih =>
            simp only [List.filterMap_cons, List.map_cons, hls g (by simp), beq_self_eq_true,
              ↓reduceIte, ih (fun x hx => hls x (by simp [hx]))]
      exact h mFactors hall_deg1
    have hgal_v : ∀ g ∈ galElems, ML.valid g := by
      intro g hg
      rw [hgal_eq_map, List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact ML.valid_neg (ML.polyValid_coeff (hmf_mem p hp).1 0)
    have hgal_prod : (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) =
        (galElems.map fun g => Polynomial.X - Polynomial.C (ML.toF g)).prod := by
      rw [← hmL_eq, ← hmf_prod, hgal_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have ⟨hp_v, hp_mon, _⟩ := hmf_mem p hp
      have hp_deg1 : (ML.polyToF p).natDegree = 1 := by
        rw [ML.polyToF_natDegree hp_v]; exact hall_deg1 p hp
      simp only [Function.comp_apply]
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (p := ML.polyToF p) (by omega)
      have hc1 : (ML.polyToF p).coeff 1 = 1 := by rw [← hp_deg1]; exact hp_mon.leadingCoeff
      rw [hc1, map_one, one_mul] at h1
      rw [ML.toF_neg (ML.polyValid_coeff hp_v 0), ML.polyToF_coeff_val 0, map_neg, sub_neg_eq_add]
      exact h1
    have hgal_nodup : (galElems.map ML.toF).Nodup := by
      apply nodup_of_prod_X_sub_C_isCoprime
      have hprod_eq : ((galElems.map ML.toF).map fun r => Polynomial.X - Polynomial.C r).prod =
          (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) := by
        rw [List.map_map, hgal_prod]; rfl
      rw [hprod_eq, Polynomial.derivative_map]
      exact hm_sep.map (Polynomial.mapRingHom (AdjoinRoot.of (M.polyToF m)))
    have hgal_len : galElems.length = (M.polyToF m).natDegree := by
      have hdeg := congrArg Polynomial.natDegree hgal_prod
      rw [Polynomial.natDegree_map_eq_of_injective (AdjoinRoot.of (M.polyToF m)).injective] at hdeg
      have hprod_deg : ∀ ls : List (Poly α),
          (ls.map fun g => Polynomial.X - Polynomial.C (ML.toF g)).prod.natDegree = ls.length := by
        intro ls
        induction ls with
        | nil => simp
        | cons a rest ih =>
            have hmon : (rest.map fun g => Polynomial.X - Polynomial.C (ML.toF g)).prod.Monic :=
              monic_list_prod _ fun p hp => by
                rw [List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; exact Polynomial.monic_X_sub_C _
            simp only [List.map_cons, List.prod_cons, List.length_cons]
            rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hmon.ne_zero,
              Polynomial.natDegree_X_sub_C, ih]; omega
      rw [hprod_deg] at hdeg
      exact hdeg.symm
    exact ⟨hm_mon, hroots_v, hsf_split, hroots_nodup, hgal_v, hgal_prod, hgal_nodup, hgal_len, hgen⟩

end CompFieldModel

end FODecide.FinFields
