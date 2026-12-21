/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeTrivProof
public import NotWrong.Tactics.Procedures.FinFieldsChebotarev
public import NotWrong.Tactics.Procedures.FinFieldsGeomMainProof
public import NotWrong.Tactics.Procedures.FinFieldsGeomProof

/-!
# Helper Lemmas for Free Existential Elimination (Nontrivial Cover)

Self-contained algebraic & computational helpers used by `FinFieldsTowerElimFreeNontrivProof`:
1. `ostrowskiWitnesses_valid_nonzero` & `ostrowskiWitnesses_sublist_subset`:
   unconditional validity/nonvanishing of `ostrowskiWitnesses` and monotonicity under `Sublist`.
2. `towerChebotarevBound_mono`: `chebotarevCurveThreshold n₁ d₁ W₁ db₁ ≤ towerChebotarevBound n₂ d₂ W₂ db₂`.
3. `bivGalApply_spec`: `ML.bivToF (bivGalApply K' m σ G) = (ML.bivToF G).map (Polynomial.mapRingHom φ_σ)`.
4. `ratFunc_monic_factor_regular_at`: Gauss's lemma at `x₀` — any monic factor in `(RatFunc Ω)[Z]`
   of a monic polynomial regular at `x₀` is also regular at `x₀`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: `ostrowskiWitnesses` Unconditional Validity & Sublist Monotonicity -/

private lemma polyCoeff_valid' {α : Type} {E : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel E F) {p : Poly α} (hp : M.PolyValid p) (m : ℕ) :
    M.valid (polyCoeff E p m) := by
  dsimp only [polyCoeff]
  cases h : p.drop m with
  | nil => exact M.valid_zero
  | cons c _ => exact hp c (List.mem_of_mem_drop (h ▸ List.mem_cons_self ..))

private lemma subsetsOfSize_mem_iff' {β : Type} :
    ∀ (k : ℕ) (xs s : List β), s ∈ subsetsOfSize k xs ↔ s.length = k ∧ s.Sublist xs
  | 0, _, s => by
      simp only [subsetsOfSize, List.mem_singleton]
      exact ⟨fun h => by subst h; exact ⟨rfl, List.nil_sublist _⟩,
             fun ⟨h, _⟩ => List.eq_nil_of_length_eq_zero h⟩
  | _ + 1, [], s => by
      simp only [subsetsOfSize, List.not_mem_nil, false_iff, not_and]
      intro hlen hsub
      have := hsub.length_le; rw [hlen] at this; simp at this
  | k + 1, x :: xs, s => by
      simp only [subsetsOfSize, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | hs)
        · have ⟨hlen, hsub⟩ := (subsetsOfSize_mem_iff' k xs t).mp ht
          exact ⟨by simp [hlen], List.Sublist.cons₂ x hsub⟩
        · have ⟨hlen, hsub⟩ := (subsetsOfSize_mem_iff' (k + 1) xs s).mp hs
          exact ⟨hlen, List.Sublist.cons x hsub⟩
      · rintro ⟨hlen, hsub⟩
        cases hsub with
        | cons _ hsub' => exact Or.inr ((subsetsOfSize_mem_iff' (k + 1) xs s).mpr ⟨hlen, hsub'⟩)
        | cons_cons _ hsub' =>
            rename_i t
            exact Or.inl ⟨t, (subsetsOfSize_mem_iff' k xs t).mpr ⟨by simpa using hlen, hsub'⟩, rfl⟩

lemma henselLiftAux_valid {α : Type} {E : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel E F) {P : Poly (Poly α)} (hP : M.BivValid P)
    {invFy : α} (hinv : M.valid invFy) (m steps : ℕ) {β : Poly α} (hβ : M.PolyValid β) :
    M.PolyValid (henselLiftAux E P invFy m steps β) := by
  induction steps generalizing m β with
  | zero => exact hβ
  | succ k ih =>
      dsimp only [henselLiftAux]
      have hval : M.PolyValid (evalBivPS E (m + 1) P β) :=
        (M.evalBivPS_spec (m + 1) hP hβ).1
      have hcm : M.valid (polyCoeff E (evalBivPS E (m + 1) P β) m) :=
        polyCoeff_valid' M hval m
      have hnc : M.valid (E.neg (E.mul invFy (polyCoeff E (evalBivPS E (m + 1) P β) m))) :=
        M.valid_neg (M.valid_mul hinv hcm)
      have hsh : M.PolyValid (polyShift E m (polyC E (E.neg (E.mul invFy (polyCoeff E (evalBivPS E (m + 1) P β) m))))) := by
        dsimp only [polyShift]
        split_ifs
        · exact fun _ h => by simp at h
        · intro c hc
          simp only [List.mem_append, List.mem_replicate] at hc
          rcases hc with ⟨_, rfl⟩ | hc'
          · exact M.valid_zero
          · exact M.polyValid_C hnc c hc'
      have hβ' : M.PolyValid (polyAdd E β (polyShift E m (polyC E _))) :=
        M.polyValid_add hβ hsh
      exact ih (m + 1) hβ'

lemma henselLift_valid {α : Type} {E : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel E F) {P : Poly (Poly α)} (hP : M.BivValid P)
    {r₀ : α} (hr₀ : M.valid r₀) (prec : ℕ) :
    M.PolyValid (henselLift E P r₀ prec) := by
  dsimp only [henselLift]
  split_ifs with h0
  · exact fun _ h => by simp at h
  · have hF0 : M.PolyValid (P.map fun c => polyCoeff E c 0) := by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact polyCoeff_valid' M (hP p hp) 0
    have hfy0 : M.valid (polyEval E (polyDeriv E (P.map fun c => polyCoeff E c 0)) r₀) :=
      (M.polyToF_eval (M.polyValid_deriv hF0) hr₀).2
    exact henselLiftAux_valid M hP (M.valid_inv hfy0) 1 (prec - 1) (M.polyValid_C hr₀)

lemma ostrowskiWitnesses_valid_nonzero {α : Type} {E : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel E F) {P : Poly (Poly α)} (hP : M.BivValid P)
    {a₀ : α} (ha₀ : M.valid a₀) {roots : List α} (hroots : ∀ r ∈ roots, M.valid r) :
    ∀ w ∈ ostrowskiWitnesses E P a₀ roots, M.valid w ∧ M.toF w ≠ 0 := by
  intro w hw
  unfold ostrowskiWitnesses at hw
  dsimp only at hw
  set Fshift := bivShiftVar E a₀ P
  set maxDegX := Fshift.foldl (fun acc c => max acc (polyDeg E c)) 0
  set prec := maxDegX + 1
  set lifts := roots.map (henselLift E Fshift · prec)
  have hFs_v : M.BivValid Fshift := (M.bivShiftVar_spec ha₀ hP).1
  have hlifts_v : ∀ b ∈ lifts, M.PolyValid b := by
    intro b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    exact henselLift_valid M hFs_v (hroots r hr) prec
  split_ifs at hw with hle1
  · simp at hw
  · rw [List.mem_flatMap] at hw
    obtain ⟨k, _, hw2⟩ := hw
    rw [List.mem_filterMap] at hw2
    obtain ⟨sub, hsub_mem, hfind⟩ := hw2
    have ⟨_, hsub_sub⟩ := (subsetsOfSize_mem_iff' (k + 1) lifts sub).mp hsub_mem
    have hsub_v : ∀ b ∈ sub, M.PolyValid b := fun b hb => hlifts_v b (hsub_sub.subset hb)
    have ⟨hG_v, hG_len, hG_mon, hG_deg, _, _⟩ := M.prodLinearPS_spec prec (by omega) sub hsub_v
    set G := prodLinearPS E prec sub
    have hdm := M.bivMonicDivModFuel_spec hG_v hG_mon (G.length - 1)
      (by have hgl : G.length = sub.length + 1 := hG_len
          have hgd : (M.bivToF G).natDegree = sub.length := hG_deg; omega)
      (Fshift.length + 1) [] Fshift (fun _ h => absurd h (List.not_mem_nil)) hFs_v
      (by have hfl := (M.trimBivAux_spec hFs_v).2.2.1; omega)
    rcases hdm_eq : bivMonicDivModFuel E G (G.length - 1) (Fshift.length + 1) [] Fshift with ⟨q, r⟩
    rw [hdm_eq] at hdm hfind
    dsimp only at hdm hfind
    obtain ⟨_, hr_v, _, _, _⟩ := hdm
    obtain ⟨_, coeffX, _, hr_eq, hcf_find, _⟩ := List.findSome?_eq_some_iff.mp hfind
    have hcoeffX_mem : coeffX ∈ r := by rw [hr_eq]; simp
    have hcoeffX_v : M.PolyValid coeffX := hr_v coeffX hcoeffX_mem
    obtain ⟨hw_nz_b, _, _, hcf_eq, _⟩ := List.find?_eq_some_iff_append.mp hcf_find
    have hw_mem : w ∈ coeffX := by rw [hcf_eq]; simp
    have hw_v : M.valid w := hcoeffX_v w hw_mem
    refine ⟨hw_v, fun h0 => ?_⟩
    have hz := (M.isZero_iff hw_v).mpr h0
    simp [hz] at hw_nz_b

lemma ostrowskiWitnesses_sublist_subset {α : Type} (E : CompField α) (P : Poly (Poly α))
    (a₀ : α) {r1 r2 : List α} (hsub : r1.Sublist r2) :
    ∀ w ∈ ostrowskiWitnesses E P a₀ r1, w ∈ ostrowskiWitnesses E P a₀ r2 := by
  intro w hw
  unfold ostrowskiWitnesses at hw ⊢
  dsimp only at hw ⊢
  set Fshift := bivShiftVar E a₀ P
  set prec := Fshift.foldl (fun acc c => max acc (polyDeg E c)) 0 + 1
  have hlen : (r1.map (henselLift E Fshift · prec)).length ≤ (r2.map (henselLift E Fshift · prec)).length := by
    simp only [List.length_map]; exact hsub.length_le
  split_ifs at hw with h1
  · simp at hw
  · split_ifs with h2
    · omega
    · rw [List.mem_flatMap] at hw ⊢
      obtain ⟨k, hk, hw2⟩ := hw
      rw [List.mem_range] at hk
      refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_filterMap] at hw2 ⊢
      obtain ⟨sub, hsub_mem, hfind⟩ := hw2
      have ⟨hs_len, hs_sub⟩ := (subsetsOfSize_mem_iff' (k + 1) _ sub).mp hsub_mem
      refine ⟨sub, (subsetsOfSize_mem_iff' (k + 1) _ sub).mpr ⟨hs_len, hs_sub.trans (hsub.map _)⟩, hfind⟩

/-! ## Section 2: `towerChebotarevBound` Monotonicity -/

lemma towerStepanovBound_eq (n d : ℕ) : towerStepanovBound n d = stepanovThreshold n d := rfl

lemma towerChebotarevBound_eq (n d W_G d_bad : ℕ) :
    towerChebotarevBound n d W_G d_bad = chebotarevCurveThreshold n d W_G d_bad := rfl

lemma towerStepanovBound_mono {n₁ n₂ d₁ d₂ : ℕ} (hn : n₁ ≤ n₂) (hd : d₁ ≤ d₂) :
    stepanovThreshold n₁ d₁ ≤ towerStepanovBound n₂ d₂ := by
  rw [← towerStepanovBound_eq]
  unfold towerStepanovBound
  dsimp only
  have hD : n₁ * d₁ ≤ n₂ * d₂ := Nat.mul_le_mul hn hd
  have hn2 : n₁ ^ 2 ≤ n₂ ^ 2 := Nat.pow_le_pow_left hn 2
  have hM : 12 * n₁ ^ 2 * (n₁ * d₁) ≤ 12 * n₂ ^ 2 * (n₂ * d₂) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 12 hn2) hD
  have hA2 : 12 * n₁ * (n₁ * d₁) + 2 * (n₁ * d₁) ≤ 12 * n₂ * (n₂ * d₂) + 2 * (n₂ * d₂) :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 12 hn) hD) (Nat.mul_le_mul_left 2 hD)
  have hMD : 2 * (12 * n₁ ^ 2 * (n₁ * d₁)) * (n₁ * d₁) ≤ 2 * (12 * n₂ ^ 2 * (n₂ * d₂)) * (n₂ * d₂) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM) hD
  have hA1 : 6 * n₁ * (12 * n₁ * (n₁ * d₁) + 2 * (n₁ * d₁) + 2 * (12 * n₁ ^ 2 * (n₁ * d₁)) * (n₁ * d₁) + 2 * (n₁ * d₁) + 1) + 1 ≤
      6 * n₂ * (12 * n₂ * (n₂ * d₂) + 2 * (n₂ * d₂) + 2 * (12 * n₂ ^ 2 * (n₂ * d₂)) * (n₂ * d₂) + 2 * (n₂ * d₂) + 1) + 1 := by
    have hinner : 12 * n₁ * (n₁ * d₁) + 2 * (n₁ * d₁) + 2 * (12 * n₁ ^ 2 * (n₁ * d₁)) * (n₁ * d₁) + 2 * (n₁ * d₁) + 1 ≤
        12 * n₂ * (n₂ * d₂) + 2 * (n₂ * d₂) + 2 * (12 * n₂ ^ 2 * (n₂ * d₂)) * (n₂ * d₂) + 2 * (n₂ * d₂) + 1 := by
      omega
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn) hinner) 1
  exact Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add hA1 (Nat.mul_le_mul_left 2 hD))) 1

lemma chebotarevCurveThreshold_le_tower {n₁ n₂ d₁ d₂ W₁ W₂ db₁ db₂ : ℕ}
    (hn : n₁ ≤ n₂) (hd : d₁ ≤ d₂) (hW : W₁ ≤ W₂) (hdb : db₁ ≤ db₂) :
    chebotarevCurveThreshold n₁ d₁ W₁ db₁ ≤ towerChebotarevBound n₂ d₂ W₂ db₂ := by
  unfold chebotarevCurveThreshold towerChebotarevBound
  dsimp only
  have hdtw : n₁ * (W₁ + (n₁ - 1) * d₁) + 1 ≤ n₂ * (W₂ + (n₂ - 1) * d₂) + 1 := by
    have h1 : (n₁ - 1) * d₁ ≤ (n₂ - 1) * d₂ := Nat.mul_le_mul (Nat.sub_le_sub_right hn 1) hd
    exact Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add hW h1)) 1
  refine max_le (le_trans (towerStepanovBound_mono hn hdtw) (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  · have hn2 : n₁ ^ 2 ≤ n₂ ^ 2 := Nat.pow_le_pow_left hn 2
    omega
  · have hn3 : n₁ ^ 3 ≤ n₂ ^ 3 := Nat.pow_le_pow_left hn 3
    have h1 : 2 * n₁ ^ 3 * (n₁ * (W₁ + (n₁ - 1) * d₁) + 1) ≤
        2 * n₂ ^ 3 * (n₂ * (W₂ + (n₂ - 1) * d₂) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn3) hdtw
    have h2 : 2 * n₁ * (db₁ + 2 * n₁ ^ 3 * (n₁ * (W₁ + (n₁ - 1) * d₁) + 1)) ≤
        2 * n₂ * (db₂ + 2 * n₂ ^ 3 * (n₂ * (W₂ + (n₂ - 1) * d₂) + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (Nat.add_le_add hdb h1)
    omega

/-! ## Section 3: `bivGalApply_spec` -/

lemma bivGalApply_spec_alg {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m σ : Poly α} (hm_v : M.PolyValid m)
    [hFact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    (hσ_v : (M.extFieldModel m hm_v).valid σ)
    (φ : AdjoinRoot (M.polyToF m) →ₐ[F] AdjoinRoot (M.polyToF m))
    (hφ_act : ∀ p : Poly α, (M.extFieldModel m hm_v).valid p →
      (M.extFieldModel m hm_v).valid (polyMod K (polyComp K p σ) m) ∧
      (M.extFieldModel m hm_v).toF (polyMod K (polyComp K p σ) m) =
        φ ((M.extFieldModel m hm_v).toF p))
    (G : Poly (Poly (Poly α))) (hG : (M.extFieldModel m hm_v).BivValid G) :
    let ML := M.extFieldModel m hm_v
    ML.BivValid (bivGalApply K m σ G) ∧
    ML.bivToF (bivGalApply K m σ G) = (ML.bivToF G).map (Polynomial.mapRingHom φ.toRingHom) := by
  let ML := M.extFieldModel m hm_v
  have hpoly : ∀ (p : Poly (Poly α)), ML.PolyValid p →
      ML.PolyValid (p.map fun c => polyMod K (polyComp K c σ) m) ∧
      ML.polyToF (p.map fun c => polyMod K (polyComp K c σ) m) = (ML.polyToF p).map φ.toRingHom := by
    intro p
    induction p with
    | nil =>
        intro _
        exact ⟨fun _ h => by simp at h, by simp [CompFieldModel.polyToF]⟩
    | cons c rest ih =>
        intro hp
        have hc := hp c (List.mem_cons_self ..)
        obtain ⟨hrest_v, hrest_eq⟩ := ih (fun c' hc' => hp c' (List.mem_cons_of_mem _ hc'))
        obtain ⟨hcv, hceq⟩ := hφ_act c hc
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hcv
          · exact hrest_v x hx'
        · simp only [List.map_cons, CompFieldModel.polyToF, Polynomial.map_add, Polynomial.map_C,
            Polynomial.map_mul, Polynomial.map_X, hrest_eq]
          rw [show ML.toF (polyMod K (polyComp K c σ) m) = φ (ML.toF c) from hceq]
          rfl
  induction G with
  | nil =>
      exact ⟨fun _ h => by simp [bivGalApply] at h, by simp [bivGalApply, CompFieldModel.bivToF]⟩
  | cons p rest ih =>
      have hp := hG p (List.mem_cons_self ..)
      obtain ⟨hrest_v, hrest_eq⟩ := ih (fun p' hp' => hG p' (List.mem_cons_of_mem _ hp'))
      obtain ⟨hp_v, hp_eq⟩ := hpoly p hp
      refine ⟨fun q hq => ?_, ?_⟩
      · simp only [bivGalApply, List.map_cons, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hp_v
        · exact hrest_v q hq'
      · simp only [bivGalApply, List.map_cons, CompFieldModel.bivToF, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, Polynomial.coe_mapRingHom]
        rw [hp_eq]
        change Polynomial.C _ + Polynomial.X * ML.bivToF (bivGalApply K m σ rest) = _
        rw [hrest_eq]

/-! ## Section 4: Gauss's Lemma for Regular Rational Functions at `x₀` -/

/-- Any polynomial `p ∈ Ω[X]` with `p ≠ 0` can be factored as `(X - C x₀)^k * q` with `q.eval x₀ ≠ 0`. -/
private lemma poly_factor_X_sub_C {Ω : Type*} [Field Ω] (x₀ : Ω) :
    ∀ (n : ℕ) (p : Polynomial Ω), p.natDegree ≤ n → p ≠ 0 →
      ∃ (k : ℕ) (q : Polynomial Ω), p = (Polynomial.X - Polynomial.C x₀) ^ k * q ∧ q.eval x₀ ≠ 0 := by
  intro n
  induction n with
  | zero =>
      intro p hdeg hp
      refine ⟨0, p, by simp, ?_⟩
      have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
      rw [hC, Polynomial.eval_C]
      intro h0; exact hp (by rw [hC, h0, map_zero])
  | succ m ih =>
      intro p hdeg hp
      by_cases h0 : p.eval x₀ = 0
      · obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr h0
        have hr_ne : r ≠ 0 := fun h => hp (by rw [hr, h, mul_zero])
        have hr_deg : r.natDegree ≤ m := by
          have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x₀) hr_ne
          rw [← hr, Polynomial.natDegree_X_sub_C] at h1
          omega
        obtain ⟨k, q, hq, hq_ne⟩ := ih r hr_deg hr_ne
        refine ⟨k + 1, q, ?_, hq_ne⟩
        rw [hr, hq, pow_succ', mul_assoc]
      · exact ⟨0, p, by simp, h0⟩

/-- Every nonzero polynomial `P ∈ (RatFunc Ω)[Z]` can be written as `(polyToRF Ω (X - C x₀))^k * (P₀ / d)`
where `k : ℤ`, `d ∈ Ω[X]` has `d.eval x₀ ≠ 0`, and `P₀ ∈ Ω[X][Z]` has `P₀(x₀, Z) ≠ 0`. -/
lemma ratFuncPoly_extract_val {Ω : Type*} [Field Ω] (x₀ : Ω)
    (P : Polynomial (RatFunc Ω)) (hP : P ≠ 0) :
    ∃ (k : ℤ) (d : Polynomial Ω) (P₀ : Polynomial (Polynomial Ω)),
      d.eval x₀ ≠ 0 ∧
      P₀.map (Polynomial.evalRingHom x₀) ≠ 0 ∧
      P = Polynomial.C ((polyToRF Ω (Polynomial.X - Polynomial.C x₀)) ^ k / polyToRF Ω d) *
          P₀.map (polyToRF Ω) := by
  classical
  -- Write each coefficient `P.coeff j` as `num j / den j` with `den j ≠ 0`:
  have hrep : ∀ j : ℕ, ∃ a b : Polynomial Ω, b ≠ 0 ∧ P.coeff j = polyToRF Ω a / polyToRF Ω b := by
    intro j
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) (P.coeff j)
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, heq.symm⟩
  let numF (j : ℕ) : Polynomial Ω := (hrep j).choose
  let denF (j : ℕ) : Polynomial Ω := (hrep j).choose_spec.choose
  have hden_ne : ∀ j, denF j ≠ 0 := fun j => (hrep j).choose_spec.choose_spec.1
  have hcoeff_eq : ∀ j, P.coeff j = polyToRF Ω (numF j) / polyToRF Ω (denF j) :=
    fun j => (hrep j).choose_spec.choose_spec.2
  -- Common denominator `D := ∏ j ∈ range (P.natDegree + 1), denF j`:
  let S := Finset.range (P.natDegree + 1)
  let D : Polynomial Ω := ∏ j ∈ S, denF j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  -- Clear denominators: `Q ∈ Ω[X][Z]` with `P = C (1 / polyToRF Ω D) * Q.map (polyToRF Ω)`:
  let Q : Polynomial (Polynomial Ω) :=
    ∑ j ∈ S, Polynomial.monomial j (numF j * ∏ i ∈ S.erase j, denF i)
  have hP_eq_Q : Polynomial.C (polyToRF Ω D) * P = Q.map (polyToRF Ω) := by
    ext j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    change polyToRF Ω D * P.coeff j = polyToRF Ω (Polynomial.lcoeff (Polynomial Ω) j Q)
    rw [map_sum]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j]
      · change polyToRF Ω D * P.coeff j = polyToRF Ω ((Polynomial.monomial j _).coeff j)
        rw [Polynomial.coeff_monomial_same, hcoeff_eq j, map_mul]
        have hD_split : D = denF j * ∏ i ∈ S.erase j, denF i := (Finset.mul_prod_erase S denF hj).symm
        have hden_rf : polyToRF Ω (denF j) ≠ 0 := fun h => hden_ne j ((polyToRF_eq_zero_iff (denF j)).mp h)
        rw [hD_split, map_mul]
        field_simp [hden_rf]
      · intro i _ hij; change (Polynomial.monomial i _).coeff j = 0; simp [Polynomial.coeff_monomial, hij]
      · intro h; exact absurd hj h
    · have hj_gt : P.natDegree < j := by
        simp only [S, Finset.mem_range, not_lt] at hj; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, mul_zero]
      symm; rw [map_eq_zero_iff _ (polyToRF_injective)]
      refine Finset.sum_eq_zero fun i hi => ?_
      change (Polynomial.monomial i _).coeff j = 0
      simp [Polynomial.coeff_monomial, show i ≠ j from fun h => hj (h ▸ hi)]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP_eq_Q
    have hCD_ne : Polynomial.C (polyToRF Ω D) ≠ 0 := by
      rw [ne_eq, Polynomial.C_eq_zero, polyToRF_eq_zero_iff]; exact hD_ne
    exact mul_ne_zero hCD_ne hP hP_eq_Q
  -- Factor `X - C x₀` out of `D` and out of all nonzero coefficients of `Q`:
  obtain ⟨kD, d, hD_fac, hd_ne⟩ := poly_factor_X_sub_C x₀ D.natDegree D le_rfl hD_ne
  -- Find minimal power `kQ` of `X - C x₀` dividing every coefficient of `Q`:
  have hQ_fac : ∀ j ∈ Q.support, ∃ (kj : ℕ) (qj : Polynomial Ω),
      Q.coeff j = (Polynomial.X - Polynomial.C x₀) ^ kj * qj ∧ qj.eval x₀ ≠ 0 := fun j hj =>
    poly_factor_X_sub_C x₀ (Q.coeff j).natDegree (Q.coeff j) le_rfl (Polynomial.mem_support_iff.mp hj)
  have hsupp_ne : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ_ne
  let kQ_of (j : ℕ) : ℕ := if hj : j ∈ Q.support then (hQ_fac j hj).choose else 0
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image Q.support kQ_of hsupp_ne
  let kQ := kQ_of j₀
  let P₀ : Polynomial (Polynomial Ω) :=
    ∑ j ∈ Q.support, Polynomial.monomial j (if hj : j ∈ Q.support then
      (Polynomial.X - Polynomial.C x₀) ^ (kQ_of j - kQ) * (hQ_fac j hj).choose_spec.choose else 0)
  have hQ_eq_P0 : Q = Polynomial.C ((Polynomial.X - Polynomial.C x₀) ^ kQ) * P₀ := by
    apply Polynomial.ext; intro j
    rw [Polynomial.coeff_C_mul]
    change Q.coeff j = _ * (Polynomial.lcoeff (Polynomial Ω) j P₀)
    rw [map_sum]
    by_cases hj : j ∈ Q.support
    · rw [Finset.sum_eq_single j]
      · change Q.coeff j = _ * (Polynomial.monomial j _).coeff j
        simp only [Polynomial.coeff_monomial_same, dif_pos hj]
        have hle : kQ ≤ kQ_of j := hmin j hj
        have hspec := (hQ_fac j hj).choose_spec.choose_spec.1
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
        simp only [kQ_of, dif_pos hj]
        exact hspec
      · intro i _ hij; change (Polynomial.monomial i _).coeff j = 0; simp [Polynomial.coeff_monomial, hij]
      · intro h; exact absurd hj h
    · rw [Finset.sum_eq_zero (fun i hi => by
        change (Polynomial.monomial i _).coeff j = 0
        simp [Polynomial.coeff_monomial, show i ≠ j from fun h => hj (h ▸ hi)]),
        mul_zero]
      exact Polynomial.notMem_support_iff.mp hj
  have hP0_ev_ne : P₀.map (Polynomial.evalRingHom x₀) ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun p => p.coeff j₀) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc0
    change Polynomial.evalRingHom x₀ (Polynomial.lcoeff (Polynomial Ω) j₀ P₀) = 0 at hc0
    rw [map_sum, Finset.sum_eq_single j₀] at hc0
    · change Polynomial.evalRingHom x₀ ((Polynomial.monomial j₀ _).coeff j₀) = 0 at hc0
      simp only [Polynomial.coeff_monomial_same, dif_pos hj₀, kQ, Nat.sub_self, pow_zero, one_mul,
        Polynomial.coe_evalRingHom] at hc0
      exact (hQ_fac j₀ hj₀).choose_spec.choose_spec.2 hc0
    · intro i _ hij; change (Polynomial.monomial i _).coeff j₀ = 0; simp [Polynomial.coeff_monomial, hij]
    · intro h; exact absurd hj₀ h
  refine ⟨(kQ : ℤ) - (kD : ℤ), d, P₀, hd_ne, hP0_ev_ne, ?_⟩
  have hD_rf_ne : polyToRF Ω D ≠ 0 := fun h => hD_ne ((polyToRF_eq_zero_iff D).mp h)
  have hX_rf_ne : polyToRF Ω (Polynomial.X - Polynomial.C x₀) ≠ 0 := fun h =>
    Polynomial.X_sub_C_ne_zero x₀ ((polyToRF_eq_zero_iff _).mp h)
  have hd_rf_ne : polyToRF Ω d ≠ 0 := fun h =>
    hd_ne (by rw [(polyToRF_eq_zero_iff d).mp h, Polynomial.eval_zero])
  have h1 : P = Polynomial.C (polyToRF Ω D)⁻¹ * Q.map (polyToRF Ω) := by
    rw [← hP_eq_Q, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hD_rf_ne, map_one, one_mul]
  rw [h1, hQ_eq_P0, Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [hD_fac, map_mul, map_pow, map_pow, zpow_sub₀ hX_rf_ne, zpow_natCast, zpow_natCast]
  field_simp [hX_rf_ne, hd_rf_ne]

/-- **Gauss's Lemma at `x₀`**: if `f ∈ (RatFunc Ω)[Z]` is monic and regular at `x₀`
(every coefficient lies in `ratFuncSpecSubring (RingHom.id Ω) x₀`), and `g ∈ (RatFunc Ω)[Z]`
is a monic factor of `f`, then `g` is also regular at `x₀`! -/
theorem ratFunc_monic_factor_regular_at {Ω : Type*} [Field Ω] (x₀ : Ω)
    {f g : Polynomial (RatFunc Ω)} (hf_mon : f.Monic) (hg_mon : g.Monic)
    (hf_reg : ∀ j, f.coeff j ∈ ratFuncSpecSubring (⊤ : Subring Ω).subtype x₀)
    (hdvd : g ∣ f) :
    ∀ j, g.coeff j ∈ ratFuncSpecSubring (⊤ : Subring Ω).subtype x₀ := by
  obtain ⟨h, hfg⟩ := hdvd
  have hh_ne : h ≠ 0 := fun h0 => hf_mon.ne_zero (by rw [hfg, h0, mul_zero])
  have hh_mon : h.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hfg
    rw [hf_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hg_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  -- Extract valuations of `g` and `h`:
  obtain ⟨kg, dg, G₀, hdg_ne, hG0_ne, hg_eq⟩ := ratFuncPoly_extract_val x₀ g hg_mon.ne_zero
  obtain ⟨kh, dh, H₀, hdh_ne, hH0_ne, hh_eq⟩ := ratFuncPoly_extract_val x₀ h hh_ne
  -- Show `0 ≤ kg` and `0 ≤ kh`!
  -- First, `kg + kh ≥ 0` because `f = g * h` is regular at `x₀` and `G₀(x₀, Z) * H₀(x₀, Z) ≠ 0`!
  -- Actually, since `g` is monic (`g.coeff g.natDegree = 1`), if `kg > 0` then `g.coeff g.natDegree`
  -- would have positive valuation at `x₀` (contradiction with `= 1`), so `kg ≤ 0` and `kh ≤ 0`!
  have hX_ne : polyToRF Ω (Polynomial.X - Polynomial.C x₀) ≠ 0 := fun h0 =>
    Polynomial.X_sub_C_ne_zero x₀ ((polyToRF_eq_zero_iff _).mp h0)
  have hdg_rf : polyToRF Ω dg ≠ 0 := fun h0 =>
    hdg_ne (by rw [(polyToRF_eq_zero_iff dg).mp h0, Polynomial.eval_zero])
  have hdh_rf : polyToRF Ω dh ≠ 0 := fun h0 =>
    hdh_ne (by rw [(polyToRF_eq_zero_iff dh).mp h0, Polynomial.eval_zero])
  have hle0_of_monic : ∀ (P : Polynomial (RatFunc Ω)) (k : ℤ) (d : Polynomial Ω)
      (P₀ : Polynomial (Polynomial Ω)),
      P.Monic → d.eval x₀ ≠ 0 →
      P = Polynomial.C ((polyToRF Ω (Polynomial.X - Polynomial.C x₀)) ^ k / polyToRF Ω d) *
          P₀.map (polyToRF Ω) →
      k ≤ 0 := by
    intro P k d P₀ hPm hd_n hPeq
    by_contra hpos
    push_neg at hpos
    have h1 := congrArg (fun q => q.coeff P.natDegree) hPeq
    rw [← Polynomial.leadingCoeff, hPm.leadingCoeff, Polynomial.coeff_C_mul, Polynomial.coeff_map] at h1
    have hd_rf : polyToRF Ω d ≠ 0 := fun h0 =>
      hd_n (by rw [(polyToRF_eq_zero_iff d).mp h0, Polynomial.eval_zero])
    have hk_nat : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    obtain ⟨m, rfl⟩ := hk_nat
    rw [zpow_natCast, ← map_pow] at h1
    have hmul : polyToRF Ω d = polyToRF Ω ((Polynomial.X - Polynomial.C x₀) ^ (m + 1) * P₀.coeff P.natDegree) := by
      rw [map_mul]
      have h2 := congrArg (· * polyToRF Ω d) h1
      rw [one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hd_rf] at h2
      exact h2
    have hpoly := polyToRF_injective hmul
    have hev := congrArg (Polynomial.eval x₀) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul] at hev
    exact hd_n hev
  have hkg_le : kg ≤ 0 := hle0_of_monic g kg dg G₀ hg_mon hdg_ne hg_eq
  have hkh_le : kh ≤ 0 := hle0_of_monic h kh dh H₀ hh_mon hdh_ne hh_eq
  -- Now show `kg + kh ≥ 0` because `f = g * h` is regular at `x₀`!
  have hsum_ge : 0 ≤ kg + kh := by
    by_contra hneg
    push_neg at hneg
    have hprod_ne : (G₀ * H₀).map (Polynomial.evalRingHom x₀) ≠ 0 := by
      rw [Polynomial.map_mul]; exact mul_ne_zero hG0_ne hH0_ne
    obtain ⟨j, hj⟩ : ∃ j, ((G₀ * H₀).map (Polynomial.evalRingHom x₀)).coeff j ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hprod_ne (Polynomial.ext fun j => by rw [Polynomial.coeff_zero]; exact hall j)
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hj
    -- `f.coeff j` is regular at `x₀`, so `f.coeff j = a / b` with `b.eval x₀ ≠ 0`:
    obtain ⟨a, b, _, hb_R, hb_ne, hf_j⟩ := hf_reg j
    have hb_ne' : b.eval x₀ ≠ 0 := by
      have hmap_b : polyMapSubring (⊤ : Subring Ω).subtype b hb_R = b := by
        ext k; rw [polyMapSubring_coeff]; rfl
      rwa [hmap_b] at hb_ne
    have hfj_eq : f.coeff j = ((polyToRF Ω (Polynomial.X - Polynomial.C x₀)) ^ (kg + kh) /
        polyToRF Ω (dg * dh)) * polyToRF Ω ((G₀ * H₀).coeff j) := by
      have hf1 : f = Polynomial.C ((polyToRF Ω (Polynomial.X - Polynomial.C x₀)) ^ (kg + kh) /
          polyToRF Ω (dg * dh)) * (G₀ * H₀).map (polyToRF Ω) := by
        rw [hfg, hg_eq, hh_eq, Polynomial.map_mul]
        have hc : (polyToRF Ω (Polynomial.X - Polynomial.C x₀)) ^ kg / polyToRF Ω dg *
            ((polyToRF Ω (Polynomial.X - Polynomial.C x₀)) ^ kh / polyToRF Ω dh) =
            (polyToRF Ω (Polynomial.X - Polynomial.C x₀)) ^ (kg + kh) / polyToRF Ω (dg * dh) := by
          rw [zpow_add₀ hX_ne, map_mul]; ring
        rw [← hc, Polynomial.C_mul]
        ring
      rw [hf1, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have hm : ∃ m : ℕ, kg + kh = -((m + 1 : ℕ) : ℤ) := ⟨(-(kg + kh) - 1).toNat, by omega⟩
    obtain ⟨m, hm_eq⟩ := hm
    rw [hm_eq, zpow_neg, zpow_natCast, ← map_pow, hf_j] at hfj_eq
    have hb_rf : polyToRF Ω b ≠ 0 := fun h0 =>
      hb_ne' (by rw [(polyToRF_eq_zero_iff b).mp h0, Polynomial.eval_zero])
    have hmul : polyToRF Ω (a * (dg * dh) * (Polynomial.X - Polynomial.C x₀) ^ (m + 1)) =
        polyToRF Ω (b * (G₀ * H₀).coeff j) := by
      have hXpow_ne : polyToRF Ω ((Polynomial.X - Polynomial.C x₀) ^ (m + 1)) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero _ hX_ne
      have hdgh_ne : polyToRF Ω (dg * dh) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hdg_rf hdh_rf
      rw [map_mul (polyToRF Ω) (a * (dg * dh)), map_mul (polyToRF Ω) a, map_mul (polyToRF Ω) b]
      rw [div_eq_iff hb_rf] at hfj_eq
      have h2 := congrArg (· * polyToRF Ω (dg * dh) * polyToRF Ω ((Polynomial.X - Polynomial.C x₀) ^ (m + 1))) hfj_eq
      rw [h2]
      field_simp [hXpow_ne, hdgh_ne]
    have hpoly := polyToRF_injective hmul
    have hev := congrArg (Polynomial.eval x₀) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero] at hev
    exact mul_ne_zero hb_ne' hj hev.symm
  -- Therefore `kg = 0`!
  have hkg0 : kg = 0 := by omega
  subst hkg0
  intro j
  have hgj := congrArg (fun q => q.coeff j) hg_eq
  rw [zpow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_map, one_div, inv_mul_eq_div] at hgj
  rw [hgj]
  refine ⟨G₀.coeff j, dg, fun _ => Subring.mem_top _, fun _ => Subring.mem_top _, ?_, rfl⟩
  have hmap_id : polyMapSubring (⊤ : Subring Ω).subtype dg (fun _ => Subring.mem_top _) = dg := by
    ext k; rw [polyMapSubring_coeff]; rfl
  rwa [hmap_id]

end FODecide.FinFields
