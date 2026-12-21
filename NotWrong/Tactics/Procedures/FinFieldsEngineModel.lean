/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerProof
public import NotWrong.Tactics.Procedures.FinFieldsTowerStrat
public import NotWrong.Tactics.Procedures.FinFieldsFrobeniusMain
public import NotWrong.Tactics.Procedures.FinFieldsChebotarev

/-!
# Abstract `TowerEngineModel` Interface & Characteristic-0 Instantiation (`engineQ_model`)

Defines `TowerEngineModel eng F₀ M₀` capturing the algebraic & arithmetic properties needed by
`FinFieldsTowerStratProof.lean` so that soundness & completeness of `towerStratify` and
`towerDecideStrat0` are proved ONCE for both `engineQ` (characteristic 0) and `engineFp p`
(fixed characteristic `p`).
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Base Ring Specialization & `TowerEngineModel` -/

/-- Specification of a `TowerEngine α₀` over a base field `F₀` modeled by `M₀ : CompFieldModel eng.K₀ F₀`. -/
structure TowerEngineModel {α₀ : Type} (eng : TowerEngine α₀)
    (F₀ : Type) [Field F₀] (M₀ : CompFieldModel eng.K₀ F₀) where
  /-- Predicate selecting the finite fields `K` covered by this engine above `bound`. -/
  validFinField : (K : Type) → [Field K] → [Fintype K] → ℕ → Prop
  /-- Base subring `R₀(bound) ⊆ F₀` of elements that specialize cleanly to every `K` with
  `validFinField K bound`. -/
  baseSubring : ℕ → Subring F₀
  /-- Every base element `c` with `eng.elemHeight c ≤ bound` lies in `baseSubring bound`. -/
  mem_baseSubring : ∀ {bound : ℕ} {c : α₀}, M₀.valid c → eng.elemHeight c ≤ bound →
    M₀.toF c ∈ baseSubring bound
  /-- Specialization homomorphism `baseSubring bound →+* K` for every `K` with `validFinField K bound`. -/
  specHom : ∀ (K : Type) [Field K] [Fintype K] (bound : ℕ),
    validFinField K bound → baseSubring bound →+* K
  /-- Nonzero base elements of height `≤ bound` specialize to nonzero elements of `K`. -/
  specHom_ne_zero : ∀ (K : Type) [Field K] [Fintype K] (bound : ℕ)
    (hK : validFinField K bound) {c : α₀} (hc : M₀.valid c)
    (hh : eng.elemHeight c ≤ bound) (hne : M₀.toF c ≠ 0),
    specHom K bound hK ⟨M₀.toF c, mem_baseSubring hc hh⟩ ≠ 0
  /-- Monotonicity of `validFinField` in `bound`. -/
  validFinField_mono : ∀ {K : Type} [Field K] [Fintype K] {b₁ b₂ : ℕ},
    b₁ ≤ b₂ → validFinField K b₂ → validFinField K b₁
  /-- Monotonicity of `baseSubring` in `bound`. -/
  baseSubring_mono : ∀ {b₁ b₂ : ℕ}, b₁ ≤ b₂ → baseSubring b₁ ≤ baseSubring b₂
  /-- Compatibility of `specHom` across `b₁ ≤ b₂`. -/
  specHom_mono : ∀ (K : Type) [Field K] [Fintype K] {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂)
    (hK₂ : validFinField K b₂) (x : F₀) (hx : x ∈ baseSubring b₁),
    specHom K b₂ hK₂ ⟨x, baseSubring_mono hle hx⟩ =
      specHom K b₁ (validFinField_mono hle hK₂) ⟨x, hx⟩
  /-- Cardinality bound: every `K` satisfying `validFinField K bound` has `bound < Fintype.card K`. -/
  card_gt_bound : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ},
    validFinField K bound → bound < Fintype.card K
  /-- Characteristic specification of `eng.charP`. -/
  charP_spec : (eng.charP = 0 ∧ CharZero F₀) ∨
    (eng.charP.Prime ∧ CharP F₀ eng.charP ∧
      ∀ (K : Type) [Field K] [Fintype K] (bound : ℕ), validFinField K bound → ringChar K = eng.charP)
  /-- In positive characteristic `p`, `specHom` lands in the prime subfield `𝔽_p`, fixed by `x ↦ x^p`. -/
  specHom_frob : ∀ (K : Type) [Field K] [Fintype K] (bound : ℕ)
    (hK : validFinField K bound) (x : baseSubring bound),
    eng.charP ≠ 0 → (specHom K bound hK x) ^ eng.charP = specHom K bound hK x
  /-- Factorizer specification over any well-formed tower `B` (for nonzero separable polynomials). -/
  factorTower_spec : ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field eng.K₀) F},
    TowerWF M₀ B F M →
    ∀ f : Poly (s.Elem α₀), M.PolyValid f → M.polyToF f ≠ 0 → (M.polyToF f).Separable →
      (∀ g ∈ eng.factorTower B f, M.PolyValid g ∧ (M.polyToF g).Monic ∧ Irreducible (M.polyToF g)) ∧
      ((eng.factorTower B f).map M.polyToF).prod =
        Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f
  /-- Splitting-field specification over any well-formed tower `B`. -/
  splitTower_spec : ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field eng.K₀) F},
    TowerWF M₀ B F M →
    ∀ f : Poly (s.Elem α₀), M.PolyValid f → M.polyToF f ≠ 0 → (M.polyToF f).Separable →
      let sd := eng.splitTower B f
      ∃ (hm_v : M.PolyValid sd.minpoly) (hm_irred : Irreducible (M.polyToF sd.minpoly)),
        haveI : Fact (Irreducible (M.polyToF sd.minpoly)) := ⟨hm_irred⟩
        let ML := M.extFieldModel sd.minpoly hm_v
        (M.polyToF sd.minpoly).Monic ∧
        (∀ r ∈ sd.roots, ML.valid r) ∧
        (M.polyToF f).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
          Polynomial.C ((AdjoinRoot.of (M.polyToF sd.minpoly)) (M.polyToF f).leadingCoeff) *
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
        sd.galElems.length = (M.polyToF sd.minpoly).natDegree
  /-- Geometric factorization & constant-field splitting specification over any well-formed tower `B`. -/
  geomSplit_spec : ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field eng.K₀) F},
    TowerWF M₀ B F M →
    ∀ coverPoly : Poly (RatFuncPoly (s.Elem α₀)),
      (ratFuncModel M).PolyValid coverPoly →
      ((ratFuncModel M).polyToF coverPoly).Monic →
      Irreducible ((ratFuncModel M).polyToF coverPoly) →
      ((ratFuncModel M).polyToF coverPoly).Separable →
      2 ≤ ((ratFuncModel M).polyToF coverPoly).natDegree →
      let gs := eng.geomSplit B coverPoly
      let K := B.field eng.K₀
      let sf := polyTrim (ratFuncField K) coverPoly
      let df := polyDeg (ratFuncField K) sf
      let Fbiv := rfClearDenom K sf
      let D := Fbiv.getLastD (polyOne K)
      let FmonK : Poly (Poly (s.Elem α₀)) :=
        (Fbiv.zipIdx).map fun (c, j) =>
          if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
      let FmonL := FmonK.map fun cX => cX.map (polyC K)
      ∃ (hm_v : M.PolyValid gs.minpoly) (hm_irred : Irreducible (M.polyToF gs.minpoly)),
        haveI : Fact (Irreducible (M.polyToF gs.minpoly)) := ⟨hm_irred⟩
        let ML := M.extFieldModel gs.minpoly hm_v
        (M.polyToF gs.minpoly).Monic ∧
        (M.polyToF gs.minpoly).Separable ∧
        (∀ g ∈ gs.galElems, ML.valid g) ∧
        (M.polyToF gs.minpoly).map (AdjoinRoot.of (M.polyToF gs.minpoly)) =
          (gs.galElems.map fun g =>
            (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF gs.minpoly))) -
              Polynomial.C (ML.toF g)).prod ∧
        (gs.galElems.map ML.toF).Nodup ∧
        gs.galElems.length = (M.polyToF gs.minpoly).natDegree ∧
        ML.valid gs.basePt ∧
        (∀ r ∈ gs.rootsW, ML.valid r) ∧
        (gs.rootsW.map ML.toF).Nodup ∧
        gs.rootsW.length = df ∧
        ((M.polyToF D).map (AdjoinRoot.of (M.polyToF gs.minpoly))).eval (ML.toF gs.basePt) ≠ 0 ∧
        (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF gs.basePt)) =
          (gs.rootsW.map fun r =>
            (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF gs.minpoly))) -
              Polynomial.C (ML.toF r)).prod ∧
        gs.geomFactors = geomFactor (extField K gs.minpoly) FmonL gs.basePt gs.rootsW ∧
        gs.witnesses = match gs.geomFactors.head? with
          | some G1 => ostrowskiWitnesses (extField K gs.minpoly) G1 gs.basePt gs.rootsW
          | none => []
  /-- Base Chebotarev (`n = 0`): for any monic irreducible separable `m` over `F₀` with Galois
  roots `galElems` and any `g₀ ∈ galElems`, there exists a finite field `K` satisfying
  `validFinField K bound` whose Frobenius at `m` equals `g₀`! -/
  base_chebotarev : ∀ (bound : ℕ) (m : Poly α₀) (hm_v : M₀.PolyValid m)
    (hm_mon : (M₀.polyToF m).Monic) (hm_irred : Irreducible (M₀.polyToF m))
    (hm_sep : (M₀.polyToF m).Separable),
    haveI : Fact (Irreducible (M₀.polyToF m)) := ⟨hm_irred⟩
    let ML := M₀.extFieldModel m hm_v
    ∀ (galElems : List (Poly α₀)),
      (∀ g ∈ galElems, ML.valid g) →
      (M₀.polyToF m).map (AdjoinRoot.of (M₀.polyToF m)) =
        (galElems.map fun g =>
          (Polynomial.X : Polynomial (AdjoinRoot (M₀.polyToF m))) -
            Polynomial.C (ML.toF g)).prod →
      (galElems.map ML.toF).Nodup →
      galElems.length = (M₀.polyToF m).natDegree →
      ∀ g₀ ∈ galElems,
        ∃ (K : Type) (_ : Field K) (_ : Fintype K) (hK : validFinField K bound)
          (L : Type) (_ : Field L) (_ : Algebra K L) (α_root : L),
          (∀ c ∈ m, M₀.toF c ∈ baseSubring bound) ∧
          (∀ c ∈ g₀, M₀.toF c ∈ baseSubring bound) →
          ∃ (hm_K : Polynomial K) (hg_K : Polynomial K),
            (∀ j (hj : (M₀.polyToF m).coeff j ∈ baseSubring bound),
              hm_K.coeff j = specHom K bound hK ⟨(M₀.polyToF m).coeff j, hj⟩) ∧
            (∀ j (hj : (M₀.polyToF g₀).coeff j ∈ baseSubring bound),
              hg_K.coeff j = specHom K bound hK ⟨(M₀.polyToF g₀).coeff j, hj⟩) ∧
            (hm_K.map (algebraMap K L)).eval α_root = 0 ∧
            α_root ^ Fintype.card K = (hg_K.map (algebraMap K L)).eval α_root

/-! ## Section 2: Base Subring `ℤ[1/N]` for `ℚ` (`engineQ`) -/

/-- The subring of `ℚ` consisting of rationals whose denominator divides `bound!`
(equivalently, all primes dividing the denominator are `≤ bound`). -/
def ratSubring (bound : ℕ) : Subring ℚ where
  carrier := {q : ℚ | ∀ p : ℕ, p.Prime → p ∣ q.den → p ≤ bound}
  mul_mem' := by
    intro a b ha hb p hp hdvd
    have hden : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
    rcases hp.dvd_mul.mp (dvd_trans hdvd hden) with h1 | h2
    · exact ha p hp h1
    · exact hb p hp h2
  one_mem' := by
    intro p hp hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  add_mem' := by
    intro a b ha hb p hp hdvd
    have hden : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    rcases hp.dvd_mul.mp (dvd_trans hdvd hden) with h1 | h2
    · exact ha p hp h1
    · exact hb p hp h2
  zero_mem' := by
    intro p hp hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  neg_mem' := by
    intro a ha p hp hdvd
    exact ha p hp (by simpa using hdvd)

/-- Canonical ring homomorphism `ratSubring bound →+* K` for any field `K` with `ringChar K > bound`. -/
noncomputable def ratSubringHom (K : Type*) [Field K] (bound : ℕ)
    (hchar : ringChar K > bound) : ratSubring bound →+* K where
  toFun q := (q.1.num : K) / (q.1.den : K)
  map_one' := by simp
  map_zero' := by simp
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hchar_prime : (ringChar K).Prime := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with h | h
      · exact h
      · omega
    have hden_ne : ∀ r : ℚ, r ∈ ratSubring bound → (r.den : K) ≠ 0 := by
      intro r hr h0
      have hdvd : ringChar K ∣ r.den := (ringChar.spec K r.den).mp h0
      have := hr (ringChar K) hchar_prime hdvd
      omega
    have ha_ne : (a.den : K) ≠ 0 := hden_ne a ha
    have hb_ne : (b.den : K) ≠ 0 := hden_ne b hb
    have hab_ne : ((a * b).den : K) ≠ 0 := hden_ne (a * b) ((ratSubring bound).mul_mem ha hb)
    change ((a * b).num : K) / ((a * b).den : K) = ((a.num : K) / (a.den : K)) * ((b.num : K) / (b.den : K))
    rw [div_mul_div_comm, div_eq_div_iff hab_ne (mul_ne_zero ha_ne hb_ne)]
    have hq : ((a * b).num : ℚ) * (a.den * b.den : ℚ) = (a.num * b.num : ℚ) * ((a * b).den : ℚ) := by
      have h1 : (a * b).num = (a * b) * (a * b).den := (Rat.mul_den_eq_num (a * b)).symm
      have h2 : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
      have h3 : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
      rw [h1, h2, h3]; ring
    have hint : (a * b).num * ((a.den : ℤ) * (b.den : ℤ)) = a.num * b.num * ((a * b).den : ℤ) := by
      exact_mod_cast hq
    have hcast := congr_arg (Int.cast (R := K)) hint
    push_cast at hcast
    exact hcast
  map_add' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hchar_prime : (ringChar K).Prime := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with h | h
      · exact h
      · omega
    have hden_ne : ∀ r : ℚ, r ∈ ratSubring bound → (r.den : K) ≠ 0 := by
      intro r hr h0
      have hdvd : ringChar K ∣ r.den := (ringChar.spec K r.den).mp h0
      have := hr (ringChar K) hchar_prime hdvd
      omega
    have ha_ne : (a.den : K) ≠ 0 := hden_ne a ha
    have hb_ne : (b.den : K) ≠ 0 := hden_ne b hb
    have hab_ne : ((a + b).den : K) ≠ 0 := hden_ne (a + b) ((ratSubring bound).add_mem ha hb)
    change ((a + b).num : K) / ((a + b).den : K) = (a.num : K) / (a.den : K) + (b.num : K) / (b.den : K)
    rw [div_add_div _ _ ha_ne hb_ne, div_eq_div_iff hab_ne (mul_ne_zero ha_ne hb_ne)]
    have hq : ((a + b).num : ℚ) * (a.den * b.den : ℚ) =
        (a.num * b.den + a.den * b.num : ℚ) * ((a + b).den : ℚ) := by
      have h1 : ((a + b).num : ℚ) = (a + b) * (a + b).den := (Rat.mul_den_eq_num (a + b)).symm
      have h2 : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
      have h3 : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
      rw [h1, h2, h3]; ring
    have hint : (a + b).num * ((a.den : ℤ) * (b.den : ℤ)) =
        (a.num * (b.den : ℤ) + (a.den : ℤ) * b.num) * ((a + b).den : ℤ) := by
      exact_mod_cast hq
    have hcast := congr_arg (Int.cast (R := K)) hint
    push_cast at hcast
    exact hcast

end FODecide.FinFields
