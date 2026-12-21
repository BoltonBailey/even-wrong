/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsPolyModel

/-!
# Hensel Lifting, Geometric Factorization, and Effective Ostrowski Witnesses

Proves over any `CompFieldModel E F`:
1. `henselLift_spec`: Hensel lifting produces `β(T)` with `β(0) = r₀` and `T^prec ∣ F(T, β(T))`.
2. `irred_of_hensel_no_div`: characteristic-free modular Hensel uniqueness criterion — if no
   proper truncated subset product divides `F` in `Ω[T][Z]`, then `F` is irreducible in `Ω[T][Z]`.
3. `geomFactor_spec`: `geomFactor E F a₀ roots` returns monic factors whose product is `F`, each
   **geometrically irreducible** (irreducible in `Ω[X][Z]` for every field extension `Ω` of `F`).
4. `ostrowskiWitnesses_spec`: every witness returned by `ostrowskiWitnesses` is nonzero in `F`,
   and under any good specialization `φ` (into any field `Ω`, including `AlgebraicClosure (ZMod p)`)
   where `F(a₀, Z)` remains separable and no witness maps to `0`, `F` remains geometrically
   irreducible!
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

namespace CompFieldModel

variable {α : Type} {E : CompField α} {F : Type*} [Field F] (M : CompFieldModel E F)

/-! ## Section 1: Bivariate Model `bivToF` and Basic Operations -/

def BivValid (P : Poly (Poly α)) : Prop := ∀ c ∈ P, M.PolyValid c

noncomputable def bivToF : Poly (Poly α) → Polynomial (Polynomial F)
  | [] => 0
  | c :: rest => Polynomial.C (M.polyToF c) + Polynomial.X * bivToF rest

lemma bivToF_nil : M.bivToF [] = 0 := rfl

lemma bivToF_cons (c : Poly α) (rest : Poly (Poly α)) :
    M.bivToF (c :: rest) = Polynomial.C (M.polyToF c) + Polynomial.X * M.bivToF rest := rfl

lemma bivToF_coeff (P : Poly (Poly α)) (k : ℕ) :
    (M.bivToF P).coeff k = match P[k]? with | some c => M.polyToF c | none => 0 := by
  induction P generalizing k with
  | nil => simp [bivToF]
  | cons c rest ih =>
      cases k with
      | zero => simp [bivToF]
      | succ k' => simp [bivToF, ih]

/-- Divisibility by `X ^ prec` in `R[X]` is equivalent to vanishing of all coefficients `< prec`. -/
lemma X_pow_dvd_iff_coeff_zero {R : Type*} [CommRing R] (p : Polynomial R) (prec : ℕ) :
    Polynomial.X ^ prec ∣ p ↔ ∀ k < prec, p.coeff k = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ k hk
    rw [Polynomial.coeff_X_pow_mul']
    simp [show ¬ prec ≤ k by omega]
  · intro h
    refine ⟨∑ k ∈ p.support, Polynomial.monomial (k - prec) (p.coeff k), ?_⟩
    rw [Finset.mul_sum]
    have hsum : ∑ k ∈ p.support, Polynomial.X ^ prec * Polynomial.monomial (k - prec) (p.coeff k) =
        ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hge : prec ≤ k := by
        by_contra hlt
        exact Polynomial.mem_support_iff.mp hk (h k (by omega))
      rw [Polynomial.X_pow_mul_monomial, Nat.sub_add_cancel hge]
    rw [hsum, ← Polynomial.as_sum_support p]

lemma polyTrunc_spec (prec : ℕ) {p : Poly α} (hp : M.PolyValid p) :
    M.PolyValid (polyTrunc E prec p) ∧
    (∀ k, (M.polyToF (polyTrunc E prec p)).coeff k =
      if k < prec then (M.polyToF p).coeff k else 0) ∧
    (Polynomial.X ^ prec ∣ M.polyToF p - M.polyToF (polyTrunc E prec p)) ∧
    (M.polyToF (polyTrunc E prec p) = 0 ∨ (M.polyToF (polyTrunc E prec p)).natDegree < prec) := by
  have htake_v : M.PolyValid (p.take prec) := fun c hc => hp c (List.mem_of_mem_take hc)
  have htrim_v : M.PolyValid (polyTrunc E prec p) := M.polyValid_trim htake_v
  have hcoeff : ∀ k, (M.polyToF (polyTrunc E prec p)).coeff k =
      if k < prec then (M.polyToF p).coeff k else 0 := by
    intro k
    unfold polyTrunc
    rw [M.polyToF_trim htake_v, M.polyToF_coeff, M.polyToF_coeff]
    by_cases hk : k < prec
    · simp only [hk, ↓reduceIte, List.getElem?_take_of_lt hk]
    · simp only [hk, ↓reduceIte]
      rw [List.getElem?_eq_none (by simp; omega)]
  have hdvd : Polynomial.X ^ prec ∣ M.polyToF p - M.polyToF (polyTrunc E prec p) := by
    rw [X_pow_dvd_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_sub, hcoeff k, if_pos hk, sub_self]
  have hdeg : M.polyToF (polyTrunc E prec p) = 0 ∨
      (M.polyToF (polyTrunc E prec p)).natDegree < prec := by
    by_cases h0 : M.polyToF (polyTrunc E prec p) = 0
    · exact Or.inl h0
    · right
      by_contra hge
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [Polynomial.leadingCoeff, hcoeff, if_neg (by omega)] at hlc
      exact hlc rfl
  exact ⟨htrim_v, hcoeff, hdvd, hdeg⟩

lemma psMul_spec (prec : ℕ) {a b : Poly α} (ha : M.PolyValid a) (hb : M.PolyValid b) :
    M.PolyValid (psMul E prec a b) ∧
    (Polynomial.X ^ prec ∣ M.polyToF a * M.polyToF b - M.polyToF (psMul E prec a b)) := by
  have hmul_v := M.polyValid_mul ha hb
  have ⟨ht_v, _, ht_dvd, _⟩ := M.polyTrunc_spec prec hmul_v
  rw [M.polyToF_mul ha hb] at ht_dvd
  exact ⟨ht_v, ht_dvd⟩

lemma evalBivPS_spec (prec : ℕ) {P : Poly (Poly α)} (hP : M.BivValid P)
    {β : Poly α} (hβ : M.PolyValid β) :
    M.PolyValid (evalBivPS E prec P β) ∧
    (Polynomial.X ^ prec ∣ (M.bivToF P).eval (M.polyToF β) - M.polyToF (evalBivPS E prec P β)) := by
  induction P with
  | nil => exact ⟨M.polyValid_nil, by simp [evalBivPS, bivToF, polyToF]⟩
  | cons c rest ih =>
      have hc_v : M.PolyValid c := hP c (by simp)
      have hrest_v : M.BivValid rest := fun x hx => hP x (by simp [hx])
      have ⟨hacc_v, hacc_dvd⟩ := ih hrest_v
      have ⟨hmul_v, hmul_dvd⟩ := M.psMul_spec prec hβ hacc_v
      have hadd_v := M.polyValid_add hc_v hmul_v
      have ⟨ht_v, _, ht_dvd, _⟩ := M.polyTrunc_spec prec hadd_v
      refine ⟨ht_v, ?_⟩
      unfold evalBivPS at *
      simp only [List.foldr_cons]
      rw [bivToF_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]
      rw [M.polyToF_add hc_v hmul_v] at ht_dvd
      set acc := rest.foldr (fun c a => polyTrunc E prec (polyAdd E c (psMul E prec β a))) []
      have h1 : M.polyToF c + M.polyToF β * (M.bivToF rest).eval (M.polyToF β) -
          M.polyToF (polyTrunc E prec (polyAdd E c (psMul E prec β acc))) =
          M.polyToF β * ((M.bivToF rest).eval (M.polyToF β) - M.polyToF acc) +
          (M.polyToF β * M.polyToF acc - M.polyToF (psMul E prec β acc)) +
          (M.polyToF c + M.polyToF (psMul E prec β acc) -
            M.polyToF (polyTrunc E prec (polyAdd E c (psMul E prec β acc)))) := by
        ring
      rw [h1]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hacc_dvd _) hmul_dvd) ht_dvd

/-- Ring homomorphism substituting `X ↦ X + C a` in `F[X]`. -/
noncomputable def shiftXHom (a : F) : Polynomial F →+* Polynomial F :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C a)

lemma shiftXHom_comp (a : F) (p : Polynomial F) :
    shiftXHom a p = p.comp (Polynomial.X + Polynomial.C a) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n c =>
      simp [shiftXHom, Polynomial.monomial_comp, Polynomial.C_mul_X_pow_eq_monomial]

lemma shiftXHom_neg_left (a : F) (p : Polynomial F) :
    shiftXHom (-a) (shiftXHom a p) = p := by
  rw [shiftXHom_comp, shiftXHom_comp, Polynomial.comp_assoc]
  have h : (Polynomial.X + Polynomial.C a).comp (Polynomial.X + Polynomial.C (-a)) = Polynomial.X := by
    simp [Polynomial.add_comp]
  rw [h, Polynomial.comp_X]

lemma shiftXHom_neg_right (a : F) (p : Polynomial F) :
    shiftXHom a (shiftXHom (-a) p) = p := by
  simpa using shiftXHom_neg_left (-a) p

lemma polyShiftVar_spec {a₀ : α} (ha₀ : M.valid a₀) {p : Poly α} (hp : M.PolyValid p) :
    M.PolyValid (polyShiftVar E a₀ p) ∧
    M.polyToF (polyShiftVar E a₀ p) = shiftXHom (M.toF a₀) (M.polyToF p) := by
  have hlin_v : M.PolyValid [a₀, E.one] := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha₀
    · exact M.valid_one
  refine ⟨M.polyValid_comp hp hlin_v, ?_⟩
  rw [polyShiftVar, M.polyToF_comp hp hlin_v, shiftXHom_comp]
  congr 1
  simp [polyToF, M.toF_one, add_comm]

lemma bivShiftVar_spec {a₀ : α} (ha₀ : M.valid a₀) {P : Poly (Poly α)} (hP : M.BivValid P) :
    M.BivValid (bivShiftVar E a₀ P) ∧
    M.bivToF (bivShiftVar E a₀ P) = (M.bivToF P).map (shiftXHom (M.toF a₀)) := by
  induction P with
  | nil => exact ⟨fun _ h => absurd h (List.not_mem_nil), by simp [bivShiftVar, bivToF]⟩
  | cons c rest ih =>
      have hc_v : M.PolyValid c := hP c (by simp)
      have hrest_v : M.BivValid rest := fun x hx => hP x (by simp [hx])
      have ⟨hcs_v, hcs_eq⟩ := M.polyShiftVar_spec ha₀ hc_v
      have ⟨hrs_v, hrs_eq⟩ := ih hrest_v
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [bivShiftVar, List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hcs_v
        · exact hrs_v x hx
      · unfold bivShiftVar at *
        simp only [List.map_cons, bivToF_cons, Polynomial.map_add, Polynomial.map_C,
          Polynomial.map_mul, Polynomial.map_X, hcs_eq, hrs_eq]

lemma subsetsOfSize_mem_iff {β : Type} :
    ∀ (k : ℕ) (xs : List β) (s : List β),
      s ∈ subsetsOfSize k xs ↔ s.length = k ∧ s.Sublist xs
  | 0, xs, s => by
      simp only [subsetsOfSize, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, List.nil_sublist xs⟩
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | k + 1, [], s => by
      simp only [subsetsOfSize, List.not_mem_nil, false_iff, not_and]
      intro hlen hsub
      have := List.eq_nil_of_sublist_nil hsub
      subst this; simp at hlen
  | k + 1, x :: xs, s => by
      simp only [subsetsOfSize, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | hs)
        · have ⟨hlen, hsub⟩ := (subsetsOfSize_mem_iff k xs t).mp ht
          exact ⟨by simp [hlen], hsub.cons_cons x⟩
        · have ⟨hlen, hsub⟩ := (subsetsOfSize_mem_iff (k + 1) xs s).mp hs
          exact ⟨hlen, hsub.cons x⟩
      · rintro ⟨hlen, hsub⟩
        cases hsub with
        | cons _ hsub' =>
            exact Or.inr ((subsetsOfSize_mem_iff (k + 1) xs s).mpr ⟨hlen, hsub'⟩)
        | cons_cons _ hsub' =>
            rename_i t
            exact Or.inl ⟨t, (subsetsOfSize_mem_iff k xs t).mpr ⟨by simpa using hlen, hsub'⟩, rfl⟩

/-! ## Section 2: Hensel Lifting Specification (`henselLift_spec`) -/

/-- Taylor expansion mod `T^(m+1)` for `m ≥ 1`:
`F(T, β + T^m * C c) ≡ F(T, β) + T^m * C c * F_Z(T, β) [MOD T^(m+1)]`. -/
lemma poly_eval_add_X_pow_mod {R : Type*} [CommRing R] (P : Polynomial (Polynomial R))
    (β : Polynomial R) (c : R) {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.X ^ (m + 1) ∣
      P.eval (β + Polynomial.X ^ m * Polynomial.C c) -
        (P.eval β + Polynomial.X ^ m * Polynomial.C c * (Polynomial.derivative P).eval β) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
      simp only [Polynomial.eval_add, Polynomial.derivative_add]
      have h : P₁.eval (β + Polynomial.X ^ m * Polynomial.C c) +
          P₂.eval (β + Polynomial.X ^ m * Polynomial.C c) -
          (P₁.eval β + P₂.eval β + Polynomial.X ^ m * Polynomial.C c *
            ((Polynomial.derivative P₁).eval β + (Polynomial.derivative P₂).eval β)) =
          (P₁.eval (β + Polynomial.X ^ m * Polynomial.C c) -
            (P₁.eval β + Polynomial.X ^ m * Polynomial.C c * (Polynomial.derivative P₁).eval β)) +
          (P₂.eval (β + Polynomial.X ^ m * Polynomial.C c) -
            (P₂.eval β + Polynomial.X ^ m * Polynomial.C c * (Polynomial.derivative P₂).eval β)) := by
        ring
      rw [h]
      exact dvd_add ih₁ ih₂
  | monomial n a =>
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
      have hpow : Polynomial.X ^ (m + 1) ∣
          (β + Polynomial.X ^ m * Polynomial.C c) ^ n -
            (β ^ n + Polynomial.X ^ m * Polynomial.C c * (n : Polynomial R) * β ^ (n - 1)) := by
        clear a
        induction n with
        | zero => simp
        | succ k ihk =>
            cases k with
            | zero => simp
            | succ k' =>
                set δ := Polynomial.X ^ m * Polynomial.C c
                have hδ2 : Polynomial.X ^ (m + 1) ∣ δ * δ := by
                  have hle : m + 1 ≤ m + m := by omega
                  have h1 : (Polynomial.X : Polynomial R) ^ (m + 1) ∣ Polynomial.X ^ (m + m) :=
                    pow_dvd_pow Polynomial.X hle
                  have h2 : δ * δ = Polynomial.X ^ (m + m) * (Polynomial.C c * Polynomial.C c) := by
                    simp only [δ, pow_add]; ring
                  rw [h2]
                  exact dvd_mul_of_dvd_left h1 _
                have hstep : (β + δ) ^ (k' + 2) -
                    (β ^ (k' + 2) + δ * ((k' + 2 : ℕ) : Polynomial R) * β ^ (k' + 1)) =
                    (β + δ) * ((β + δ) ^ (k' + 1) -
                      (β ^ (k' + 1) + δ * ((k' + 1 : ℕ) : Polynomial R) * β ^ k')) +
                    δ * δ * (((k' + 1 : ℕ) : Polynomial R) * β ^ k') := by
                  have hc : ((k' + 2 : ℕ) : Polynomial R) = ((k' + 1 : ℕ) : Polynomial R) + 1 := by
                    have hnat : k' + 2 = (k' + 1) + 1 := rfl
                    rw [hnat, Nat.cast_add, Nat.cast_one]
                  rw [hc]; ring
                simp only [Nat.add_sub_cancel] at ihk ⊢
                rw [hstep]
                exact dvd_add (dvd_mul_of_dvd_right ihk _) (dvd_mul_of_dvd_left hδ2 _)
      cases n with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel] at hpow ⊢
          have hgoal : a * (β + Polynomial.X ^ m * Polynomial.C c) ^ (k + 1) -
              (a * β ^ (k + 1) + Polynomial.X ^ m * Polynomial.C c *
                (a * ((k + 1 : ℕ) : Polynomial R) * β ^ k)) =
              a * ((β + Polynomial.X ^ m * Polynomial.C c) ^ (k + 1) -
                (β ^ (k + 1) + Polynomial.X ^ m * Polynomial.C c * ((k + 1 : ℕ) : Polynomial R) *
                  β ^ k)) := by ring
          rw [hgoal]
          exact dvd_mul_of_dvd_right hpow a

/-- Evaluating `P(T, β)` at `T = 0` equals `(P.map (evalRingHom 0)).eval (β.coeff 0)`. -/
lemma eval_biv_coeff_zero {R : Type*} [CommRing R] (P : Polynomial (Polynomial R))
    (β : Polynomial R) :
    (P.eval β).coeff 0 = (P.map (Polynomial.evalRingHom 0)).eval (β.coeff 0) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
      simp only [Polynomial.eval_add, Polynomial.coeff_add, Polynomial.map_add, ih₁, ih₂]
  | monomial n a =>
      simp only [Polynomial.eval_monomial, Polynomial.map_monomial, Polynomial.coe_evalRingHom]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.coeff_zero_eq_eval_zero]

lemma henselLiftAux_spec {P : Poly (Poly α)} (hP : M.BivValid P)
    {r₀ invFy : α} (hr₀ : M.valid r₀) (hinv_v : M.valid invFy)
    (hinv_eq : M.toF invFy * ((Polynomial.derivative (M.bivToF P)).map
      (Polynomial.evalRingHom 0)).eval (M.toF r₀) = 1) :
    ∀ (steps m : ℕ) (β : Poly α),
      1 ≤ m → M.PolyValid β → (M.polyToF β).coeff 0 = M.toF r₀ →
      Polynomial.X ^ m ∣ (M.bivToF P).eval (M.polyToF β) →
      let β' := henselLiftAux E P invFy m steps β
      M.PolyValid β' ∧
      (M.polyToF β').coeff 0 = M.toF r₀ ∧
      Polynomial.X ^ (m + steps) ∣ (M.bivToF P).eval (M.polyToF β') := by
  intro steps
  induction steps with
  | zero =>
      intro m β _ hβ_v hβ0 hdvd
      exact ⟨hβ_v, hβ0, by simpa [henselLiftAux] using hdvd⟩
  | succ steps ih =>
      intro m β hm hβ_v hβ0 hdvd
      unfold henselLiftAux
      dsimp only
      set val := evalBivPS E (m + 1) P β
      set cm := polyCoeff E val m
      set nextCoeff := E.neg (E.mul invFy cm)
      set β' := polyAdd E β (polyShift E m (polyC E nextCoeff))
      have ⟨hval_v, hval_dvd⟩ := M.evalBivPS_spec (m + 1) hP hβ_v
      have hcm_v : M.valid cm := by
        unfold cm polyCoeff
        cases h : val.drop m with
        | nil => exact M.valid_zero
        | cons a _ => exact hval_v a (List.mem_of_mem_drop (by rw [h]; simp))
      have hcm_eq : M.toF cm = ((M.bivToF P).eval (M.polyToF β)).coeff m := by
        have h1 : M.toF cm = (M.polyToF val).coeff m := by
          rw [M.polyToF_coeff]; unfold cm polyCoeff
          clear hval_v hval_dvd hcm_v hm hβ_v hβ0 hdvd
          induction val generalizing m with
          | nil => simp [M.toF_zero]
          | cons a rest ihv =>
              cases m with
              | zero => simp
              | succ m' => simpa using ihv m'
        have h2 := (X_pow_dvd_iff_coeff_zero _ (m + 1)).mp hval_dvd m (by omega)
        rw [Polynomial.coeff_sub, sub_eq_zero] at h2
        rw [h1, h2]
      have hnc_v : M.valid nextCoeff := M.valid_neg (M.valid_mul hinv_v hcm_v)
      have hnc_eq : M.toF nextCoeff = -(M.toF invFy * ((M.bivToF P).eval (M.polyToF β)).coeff m) := by
        rw [M.toF_neg (M.valid_mul hinv_v hcm_v), M.toF_mul hinv_v hcm_v, hcm_eq]
      have hshift_v : M.PolyValid (polyShift E m (polyC E nextCoeff)) :=
        M.polyValid_shift (M.polyValid_C hnc_v)
      have hβ'_v : M.PolyValid β' := M.polyValid_add hβ_v hshift_v
      have hβ'_eq : M.polyToF β' = M.polyToF β + Polynomial.X ^ m * Polynomial.C (M.toF nextCoeff) := by
        rw [M.polyToF_add hβ_v hshift_v, M.polyToF_shift (M.polyValid_C hnc_v), M.polyToF_C hnc_v]
      have hβ'0 : (M.polyToF β').coeff 0 = M.toF r₀ := by
        rw [hβ'_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        simp [show ¬ m ≤ 0 by omega, hβ0]
      have hβ'_dvd : Polynomial.X ^ (m + 1) ∣ (M.bivToF P).eval (M.polyToF β') := by
        rw [hβ'_eq]
        have htay := poly_eval_add_X_pow_mod (M.bivToF P) (M.polyToF β) (M.toF nextCoeff) hm
        rw [X_pow_dvd_iff_coeff_zero] at htay hdvd ⊢
        intro k hk
        have htk := htay k hk
        rw [Polynomial.coeff_sub, sub_eq_zero] at htk
        rw [htk, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_X_pow_mul']
        by_cases hkm : k < m
        · simp [show ¬ m ≤ k by omega, hdvd k hkm]
        · have hkeq : k = m := by omega
          subst k
          simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_mul]
          rw [eval_biv_coeff_zero, hβ0, hnc_eq]
          have hmul : -(M.toF invFy * ((M.bivToF P).eval (M.polyToF β)).coeff m) *
              ((Polynomial.derivative (M.bivToF P)).map (Polynomial.evalRingHom 0)).eval (M.toF r₀) =
              -((M.bivToF P).eval (M.polyToF β)).coeff m := by
            calc -(M.toF invFy * ((M.bivToF P).eval (M.polyToF β)).coeff m) *
                  ((Polynomial.derivative (M.bivToF P)).map (Polynomial.evalRingHom 0)).eval (M.toF r₀)
                = -(((M.bivToF P).eval (M.polyToF β)).coeff m *
                  (M.toF invFy * ((Polynomial.derivative (M.bivToF P)).map
                    (Polynomial.evalRingHom 0)).eval (M.toF r₀))) := by ring
              _ = -(((M.bivToF P).eval (M.polyToF β)).coeff m * 1) := by rw [hinv_eq]
              _ = -((M.bivToF P).eval (M.polyToF β)).coeff m := by ring
          rw [hmul, add_neg_cancel]
      have hres := ih (m + 1) β' (by omega) hβ'_v hβ'0 hβ'_dvd
      refine ⟨hres.1, hres.2.1, ?_⟩
      have hadd : m + 1 + steps = m + (steps + 1) := by omega
      rw [← hadd]
      exact hres.2.2

/-- **Main Specification of `henselLift`**:
If `r₀` is a simple root of `P(0, Z) = 0`, then `β := henselLift E P r₀ prec` satisfies
`β(0) = r₀` (for `prec ≥ 1`) and `T ^ prec ∣ P(T, β(T))`. -/
theorem henselLift_spec {P : Poly (Poly α)} (hP : M.BivValid P)
    {r₀ : α} (hr₀ : M.valid r₀)
    (hroot : ((M.bivToF P).map (Polynomial.evalRingHom 0)).eval (M.toF r₀) = 0)
    (hderiv : ((Polynomial.derivative (M.bivToF P)).map (Polynomial.evalRingHom 0)).eval (M.toF r₀) ≠ 0)
    (prec : ℕ) (hprec : 1 ≤ prec) :
    let β := henselLift E P r₀ prec
    M.PolyValid β ∧
    (M.polyToF β).coeff 0 = M.toF r₀ ∧
    Polynomial.X ^ prec ∣ (M.bivToF P).eval (M.polyToF β) := by
  unfold henselLift
  have hprec0 : (prec == 0) = false := by simp [show prec ≠ 0 by omega]
  simp only [hprec0, Bool.false_eq_true, ↓reduceIte]
  set F0 : Poly α := P.map (fun c => polyCoeff E c 0)
  have hF0_v : M.PolyValid F0 := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    unfold polyCoeff
    cases h : p.drop 0 with
    | nil => exact M.valid_zero
    | cons a _ => exact hP p hp a (List.mem_of_mem_drop (by rw [h]; simp))
  have hF0_eq : M.polyToF F0 = (M.bivToF P).map (Polynomial.evalRingHom 0) := by
    clear hF0_v hroot hderiv hP
    induction P with
    | nil => simp [F0, bivToF, polyToF]
    | cons c rest ih =>
        have hc0 : M.toF (polyCoeff E c 0) = (M.polyToF c).eval 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, M.polyToF_coeff]
          cases c <;> simp [polyCoeff, M.toF_zero]
        unfold F0 at *
        simp only [List.map_cons, polyToF_cons, bivToF_cons, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, Polynomial.coe_evalRingHom,
          hc0, ih]
  have ⟨hfy0_eq_raw, hfy0_v⟩ := M.polyToF_eval (M.polyValid_deriv hF0_v) hr₀
  have hfy0_eq : M.toF (polyEval E (polyDeriv E F0) r₀) =
      ((Polynomial.derivative (M.bivToF P)).map (Polynomial.evalRingHom 0)).eval (M.toF r₀) := by
    rw [hfy0_eq_raw, M.polyToF_deriv hF0_v, hF0_eq, Polynomial.derivative_map]
  have hinv_v : M.valid (E.inv (polyEval E (polyDeriv E F0) r₀)) := M.valid_inv hfy0_v
  have hinv_eq : M.toF (E.inv (polyEval E (polyDeriv E F0) r₀)) *
      ((Polynomial.derivative (M.bivToF P)).map (Polynomial.evalRingHom 0)).eval (M.toF r₀) = 1 := by
    rw [M.toF_inv hfy0_v, hfy0_eq, inv_mul_cancel₀ hderiv]
  have hC_v : M.PolyValid (polyC E r₀) := M.polyValid_C hr₀
  have hC0 : (M.polyToF (polyC E r₀)).coeff 0 = M.toF r₀ := by
    rw [M.polyToF_C hr₀, Polynomial.coeff_C_zero]
  have hC_dvd : Polynomial.X ^ 1 ∣ (M.bivToF P).eval (M.polyToF (polyC E r₀)) := by
    rw [X_pow_dvd_iff_coeff_zero]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [eval_biv_coeff_zero, hC0, hroot]
  have hres := M.henselLiftAux_spec hP hr₀ hinv_v hinv_eq (prec - 1) 1 (polyC E r₀)
    (le_refl 1) hC_v hC0 hC_dvd
  have h1p : 1 + (prec - 1) = prec := by omega
  rw [h1p] at hres
  exact hres

/-! ## Section 3: Characteristic-Free Modular Hensel Uniqueness & Geometric Irreducibility -/

/-- For any nonzero `G, H ∈ Ω[T][Z]`, if every `T`-coefficient of `G * H` has degree `≤ D`,
then every `T`-coefficient of `G` has degree `≤ D`! -/
lemma xDeg_le_of_mul_xDeg_le {Ω : Type*} [Field Ω] {G H : Polynomial (Polynomial Ω)}
    (hG : G ≠ 0) (hH : H ≠ 0) {D : ℕ}
    (hGH : ∀ j, ((G * H).coeff j).natDegree ≤ D) :
    ∀ j, (G.coeff j).natDegree ≤ D := by
  classical
  -- Define `dG = max_{j ∈ G.support} deg_T(G.coeff j)` and `dH = max_{j ∈ H.support} deg_T(H.coeff j)`:
  have hGs : G.support.Nonempty := Polynomial.support_nonempty.mpr hG
  have hHs : H.support.Nonempty := Polynomial.support_nonempty.mpr hH
  let dG : ℕ := G.support.sup' hGs fun j => (G.coeff j).natDegree
  let dH : ℕ := H.support.sup' hHs fun j => (H.coeff j).natDegree
  have hdG_le : ∀ j, (G.coeff j).natDegree ≤ dG := fun j => by
    by_cases hj : j ∈ G.support
    · exact Finset.le_sup' (fun k => (G.coeff k).natDegree) hj
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hdH_le : ∀ j, (H.coeff j).natDegree ≤ dH := fun j => by
    by_cases hj : j ∈ H.support
    · exact Finset.le_sup' (fun k => (H.coeff k).natDegree) hj
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]; exact Nat.zero_le _
  -- Top `T`-coefficient polynomials in `Ω[Z]`:
  let topG : Polynomial Ω := ∑ j ∈ G.support, Polynomial.monomial j ((G.coeff j).coeff dG)
  let topH : Polynomial Ω := ∑ j ∈ H.support, Polynomial.monomial j ((H.coeff j).coeff dH)
  have htopG_coeff : ∀ j, topG.coeff j = (G.coeff j).coeff dG := fun j => by
    change Polynomial.lcoeff Ω j topG = _
    simp only [topG, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hj : j ∈ G.support
    · rw [Finset.sum_eq_single j (fun k _ hkj => by simp [hkj]) (fun h => absurd hj h)]
      simp
    · rw [Finset.sum_eq_zero (fun k hk => by simp [show k ≠ j from fun h => hj (h ▸ hk)])]
      rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero]
  have htopH_coeff : ∀ j, topH.coeff j = (H.coeff j).coeff dH := fun j => by
    change Polynomial.lcoeff Ω j topH = _
    simp only [topH, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hj : j ∈ H.support
    · rw [Finset.sum_eq_single j (fun k _ hkj => by simp [hkj]) (fun h => absurd hj h)]
      simp
    · rw [Finset.sum_eq_zero (fun k hk => by simp [show k ≠ j from fun h => hj (h ▸ hk)])]
      rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero]
  have htopG_ne : topG ≠ 0 := by
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' hGs (fun j => (G.coeff j).natDegree)
    intro h0
    have hc := congrArg (fun p => p.coeff j₀) h0
    rw [htopG_coeff, Polynomial.coeff_zero] at hc
    have hdeg_eq : (G.coeff j₀).natDegree = dG := hmax.symm
    rw [← hdeg_eq, ← Polynomial.leadingCoeff] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj₀) hc
  have htopH_ne : topH ≠ 0 := by
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' hHs (fun j => (H.coeff j).natDegree)
    intro h0
    have hc := congrArg (fun p => p.coeff j₀) h0
    rw [htopH_coeff, Polynomial.coeff_zero] at hc
    have hdeg_eq : (H.coeff j₀).natDegree = dH := hmax.symm
    rw [← hdeg_eq, ← Polynomial.leadingCoeff] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj₀) hc
  have htop_prod_ne : topG * topH ≠ 0 := mul_ne_zero htopG_ne htopH_ne
  obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr htop_prod_ne
  have hj₀_ne : (topG * topH).coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀
  -- Show `((G * H).coeff j₀).coeff (dG + dH) = (topG * topH).coeff j₀`:
  have hcoeff_eq : ((G * H).coeff j₀).coeff (dG + dH) = (topG * topH).coeff j₀ := by
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    change Polynomial.lcoeff Ω (dG + dH) (∑ x ∈ Finset.antidiagonal j₀, G.coeff x.1 * H.coeff x.2) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Polynomial.lcoeff_apply, htopG_coeff, htopH_coeff, Polynomial.coeff_mul]
    exact Finset.sum_eq_single (dG, dH)
      (fun y hy hyne => by
        rw [Finset.mem_antidiagonal] at hy
        by_cases h1 : dG < y.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdG_le x.1) h1), zero_mul]
        · have h2 : dH < y.2 := by
            have : y.1 ≠ dG ∨ y.2 ≠ dH := by
              by_contra h; exact hyne (Prod.ext (by tauto) (by tauto))
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdH_le x.2) h2), mul_zero])
      (fun hnot => absurd (Finset.mem_antidiagonal.mpr (rfl : dG + dH = dG + dH)) hnot)
  have hdGH_le : dG + dH ≤ D := by
    have hne : ((G * H).coeff j₀).coeff (dG + dH) ≠ 0 := by rw [hcoeff_eq]; exact hj₀_ne
    have hle1 : dG + dH ≤ ((G * H).coeff j₀).natDegree := Polynomial.le_natDegree_of_ne_zero hne
    exact le_trans hle1 (hGH j₀)
  intro j
  exact le_trans (hdG_le j) (by omega)

/-- Modular division in `Ω[T][Z]` by `∏_{b ∈ s} (Z - b)` when `T^prec ∣ P(T, b)` for all `b ∈ s`
and the constant terms `b.coeff 0` are pairwise distinct. -/
lemma mod_prod_X_sub_C_of_roots {Ω : Type*} [Field Ω] (prec : ℕ) (hprec : 1 ≤ prec) :
    ∀ (s : List (Polynomial Ω)) (P : Polynomial (Polynomial Ω)),
      P.Monic → P.natDegree = s.length →
      (s.map fun b => b.coeff 0).Nodup →
      (∀ b ∈ s, Polynomial.X ^ prec ∣ P.eval b) →
      ∀ j, Polynomial.X ^ prec ∣
        (P - (s.map fun b => Polynomial.X - Polynomial.C b).prod).coeff j := by
  intro s
  induction s with
  | nil =>
      intro P hP_mon hP_deg _ _ j
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hP_deg
      simp [hP1]
  | cons b rest ih =>
      intro P hP_mon hP_deg hnodup hroots j
      -- Divide `P` by `Polynomial.X - Polynomial.C b` in `Ω[T][Z]`:
      have hdiv := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C b)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval P b] at hdiv
      set Q := P /ₘ (Polynomial.X - Polynomial.C b)
      have hP_eq : P = (Polynomial.X - Polynomial.C b) * Q + Polynomial.C (P.eval b) := by
        linear_combination hdiv.symm
      have hPb_dvd : Polynomial.X ^ prec ∣ P.eval b := hroots b (by simp)
      have hQ_deg : Q.natDegree = rest.length := by
        rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C b),
          Polynomial.natDegree_X_sub_C, hP_deg]
        simp
      have hQ_mon : Q.Monic := by
        have hlt : (Polynomial.C (P.eval b)).natDegree < ((Polynomial.X - Polynomial.C b) * Q).natDegree := by
          have hQ_ne : Q ≠ 0 := by
            intro h0
            rw [h0, mul_zero, zero_add] at hP_eq
            have hdeg := congrArg Polynomial.natDegree hP_eq
            rw [Polynomial.natDegree_C, hP_deg] at hdeg
            simp at hdeg
          rw [Polynomial.natDegree_C, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero b) hQ_ne,
            Polynomial.natDegree_X_sub_C]
          omega
        have hlc := congrArg Polynomial.leadingCoeff hP_eq
        rw [Polynomial.leadingCoeff_add_of_degree_lt' (by
          have hne : (Polynomial.X - Polynomial.C b) * Q ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hlt; omega
          rw [Polynomial.degree_eq_natDegree hne]
          rw [Polynomial.natDegree_C] at hlt
          exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hlt)),
          Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C b).leadingCoeff, one_mul,
          hP_mon.leadingCoeff] at hlc
        exact hlc.symm
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hQ_roots : ∀ b' ∈ rest, Polynomial.X ^ prec ∣ Q.eval b' := by
        intro b' hb'
        have hPb' : Polynomial.X ^ prec ∣ P.eval b' := hroots b' (by simp [hb'])
        have hev : P.eval b' = (b' - b) * Q.eval b' + P.eval b := by
          conv_lhs => rw [hP_eq]
          simp
        have hmul_dvd : Polynomial.X ^ prec ∣ (b' - b) * Q.eval b' := by
          have : (b' - b) * Q.eval b' = P.eval b' - P.eval b := by linear_combination -hev
          rw [this]
          exact dvd_sub hPb' hPb_dvd
        have hne0 : (b' - b).coeff 0 ≠ 0 := by
          rw [Polynomial.coeff_sub, sub_ne_zero]
          intro heq
          exact hnodup.1 (List.mem_map.mpr ⟨b', hb', heq⟩)
        have hcop : IsCoprime (Polynomial.X ^ prec) (b' - b) := by
          apply IsCoprime.pow_left
          refine Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun hdvd => hne0 ?_
          obtain ⟨w, hw⟩ := hdvd
          rw [hw, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
        exact hcop.dvd_of_dvd_mul_left hmul_dvd
      have hih := ih Q hQ_mon hQ_deg hnodup.2 hQ_roots
      -- Now `P - (X - C b) * prod_rest = (X - C b) * (Q - prod_rest) + C (P.eval b)`:
      set R := Q - (rest.map fun x => Polynomial.X - Polynomial.C x).prod
      have hdiff : P - ((b :: rest).map fun x => Polynomial.X - Polynomial.C x).prod =
          (Polynomial.X - Polynomial.C b) * R + Polynomial.C (P.eval b) := by
        simp only [List.map_cons, List.prod_cons, R]
        linear_combination hP_eq
      rw [hdiff, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      apply dvd_add
      · apply dvd_sub
        · cases j with
          | zero => simp
          | succ j' => rw [Polynomial.coeff_X_mul]; exact hih j'
        · exact dvd_mul_of_dvd_right (hih j) _
      · cases j with
        | zero => simpa using hPb_dvd
        | succ j' => simp

/-- Helper: if `rs` is a `Nodup` list of roots of `p : Polynomial Ω`, then `∏ (X - C r) ∣ p`. -/
lemma prod_X_sub_C_dvd_of_nodup_roots {Ω : Type*} [Field Ω] {p : Polynomial Ω} :
    ∀ {rs : List Ω}, rs.Nodup → (∀ r ∈ rs, p.IsRoot r) →
      (rs.map fun r => Polynomial.X - Polynomial.C r).prod ∣ p
  | [], _, _ => by simp
  | a :: rest, hnodup, hroots => by
      rw [List.nodup_cons] at hnodup
      simp only [List.map_cons, List.prod_cons]
      have ha_dvd : Polynomial.X - Polynomial.C a ∣ p :=
        Polynomial.dvd_iff_isRoot.mpr (hroots a (by simp))
      have hrest_dvd : (rest.map fun r => Polynomial.X - Polynomial.C r).prod ∣ p :=
        prod_X_sub_C_dvd_of_nodup_roots hnodup.2 (fun r hr => hroots r (by simp [hr]))
      have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
          (rest.map fun r => Polynomial.X - Polynomial.C r).prod := by
        have h : ∀ ls : List Ω, a ∉ ls →
            IsCoprime (Polynomial.X - Polynomial.C a)
              (ls.map fun r => Polynomial.X - Polynomial.C r).prod := by
          intro ls hna
          induction ls with
          | nil => exact isCoprime_one_right
          | cons r tl iht =>
              simp only [List.map_cons, List.prod_cons]
              apply IsCoprime.mul_right
              · have hne : a ≠ r := fun h => hna (by simp [h])
                refine (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun hdvd => hne ?_
                have hroot := Polynomial.dvd_iff_isRoot.mp hdvd
                simpa [Polynomial.IsRoot, sub_eq_zero] using hroot
              · exact iht fun h => hna (by simp [h])
        exact h rest hnodup.1
      exact hcop.mul_dvd ha_dvd hrest_dvd

/-- Helper: if `p` is monic of degree `rs.length` and `∏_{r ∈ rs} (X - C r) ∣ p`, then they are equal. -/
lemma eq_prod_X_sub_C_of_dvd_monic {Ω : Type*} [Field Ω] {p : Polynomial Ω} {rs : List Ω}
    (hp_mon : p.Monic) (hp_deg : p.natDegree = rs.length)
    (hdvd : (rs.map fun r => Polynomial.X - Polynomial.C r).prod ∣ p) :
    p = (rs.map fun r => Polynomial.X - Polynomial.C r).prod := by
  have hprod_mon : (rs.map fun r => Polynomial.X - Polynomial.C r).prod.Monic := by
    clear hp_deg hdvd
    induction rs with
    | nil => exact Polynomial.monic_one
    | cons a rest ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (Polynomial.monic_X_sub_C a).mul ih
  have hprod_deg : (rs.map fun r => Polynomial.X - Polynomial.C r).prod.natDegree = rs.length := by
    clear hp_deg hdvd hprod_mon
    induction rs with
    | nil => simp
    | cons a rest ih =>
        have hrm : (rest.map fun r => Polynomial.X - Polynomial.C r).prod.Monic := by
          clear ih
          induction rest with
          | nil => exact Polynomial.monic_one
          | cons b tl iht => simp only [List.map_cons, List.prod_cons]; exact (Polynomial.monic_X_sub_C b).mul iht
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hrm.ne_zero,
          Polynomial.natDegree_X_sub_C, ih]; omega
  obtain ⟨w, hw⟩ := hdvd
  have hw_ne : w ≠ 0 := fun h0 => hp_mon.ne_zero (by rw [hw, h0, mul_zero])
  have hw_deg : w.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hw
    rw [Polynomial.natDegree_mul hprod_mon.ne_zero hw_ne, hprod_deg, hp_deg] at h1
    omega
  have hw_lc : w.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hw
    rw [Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul, hp_mon.leadingCoeff] at h1
    exact h1.symm
  rw [hw, Polynomial.eq_one_of_monic_natDegree_zero hw_lc hw_deg, mul_one]

/-- **Characteristic-free Modular Hensel Irreducibility Criterion**:
Let `Ω` be ANY field (any characteristic) and `F ∈ Ω[T][Z]` be monic in `Z` of degree `n ≥ 1`,
with every `T`-coefficient of degree `≤ D` (`prec = D + 1`). Suppose `β` is a list of `n`
polynomials in `Ω[T]` with pairwise distinct constant terms such that `T^prec ∣ F(T, b)` for all
`b ∈ β`. If for every sublist `sub` of `β` with `1 ≤ sub.length ≤ n / 2`, no `G` of `T`-degree
`≤ D` congruent to `∏_{b ∈ sub} (Z - b)` mod `T^(D+1)` divides `F` in `Ω[T][Z]`, then `F` is
**irreducible** in `Ω[T][Z]`! -/
theorem irred_of_hensel_no_div {Ω : Type*} [Field Ω] {F : Polynomial (Polynomial Ω)}
    {D : ℕ} (hF_mon : F.Monic) (hF_deg_pos : 1 ≤ F.natDegree)
    (hF_xDeg : ∀ j, (F.coeff j).natDegree ≤ D)
    {β : List (Polynomial Ω)} (hβ_len : β.length = F.natDegree)
    (hβ_nodup : (β.map fun b => b.coeff 0).Nodup)
    (hβ_roots : ∀ b ∈ β, Polynomial.X ^ (D + 1) ∣ F.eval b)
    (hno_div : ∀ sub : List (Polynomial Ω),
      sub.Sublist β → 1 ≤ sub.length → sub.length ≤ F.natDegree / 2 →
      ∀ G : Polynomial (Polynomial Ω),
        (∀ j, (G.coeff j).natDegree ≤ D) →
        (∀ j, Polynomial.X ^ (D + 1) ∣
          (G - (sub.map fun b => Polynomial.X - Polynomial.C b).prod).coeff j) →
        ¬ (G ∣ F)) :
    Irreducible F := by
  classical
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hunit
    obtain ⟨u, hu⟩ := hunit
    have h1 : F * u.inv = 1 := by rw [← hu]; exact u.val_inv
    have hne2 : (u.inv : Polynomial (Polynomial Ω)) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1; exact zero_ne_one h1
    have hdeg := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_mul hF_mon.ne_zero hne2, Polynomial.natDegree_one] at hdeg
    omega
  · intro A B hFAB
    by_contra hnot
    push_neg at hnot
    obtain ⟨hA_nu, hB_nu⟩ := hnot
    have hA_ne : A ≠ 0 := fun h0 => hF_mon.ne_zero (by rw [hFAB, h0, zero_mul])
    have hB_ne : B ≠ 0 := fun h0 => hF_mon.ne_zero (by rw [hFAB, h0, mul_zero])
    have hlc_mul : A.leadingCoeff * B.leadingCoeff = 1 := by
      have h := congrArg Polynomial.leadingCoeff hFAB
      rw [Polynomial.leadingCoeff_mul, hF_mon.leadingCoeff] at h
      exact h.symm
    have hA_lc_unit : IsUnit A.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc_mul⟩
    have hB_lc_unit : IsUnit B.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rw [mul_comm]; exact hlc_mul⟩
    have hA_deg_pos : 1 ≤ A.natDegree := by
      by_contra h0; have hdeg0 : A.natDegree = 0 := by omega
      exact hA_nu (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        have : A.coeff 0 = A.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg0]
        rw [this]; exact hA_lc_unit.map Polynomial.C)
    have hB_deg_pos : 1 ≤ B.natDegree := by
      by_contra h0; have hdeg0 : B.natDegree = 0 := by omega
      exact hB_nu (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        have : B.coeff 0 = B.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg0]
        rw [this]; exact hB_lc_unit.map Polynomial.C)
    have hdeg_sum : A.natDegree + B.natDegree = F.natDegree := by
      rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hFAB]
    obtain ⟨uA, huA⟩ := hA_lc_unit
    let A' := Polynomial.C (uA.inv : Polynomial Ω) * A
    let B' := Polynomial.C (uA.val : Polynomial Ω) * B
    have hA'_mon : A'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← huA,
        uA.inv_val]
    have hB'_mon : B'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, huA, hlc_mul]
    have hF_A'B' : F = A' * B' := by
      simp only [A', B']
      calc F = A * B := hFAB
        _ = Polynomial.C ((uA.inv : Polynomial Ω) * uA.val) * (A * B) := by
            rw [uA.inv_val, map_one, one_mul]
        _ = (Polynomial.C (uA.inv : Polynomial Ω) * A) *
              (Polynomial.C (uA.val : Polynomial Ω) * B) := by
            rw [map_mul]; ring
    have hA'_deg : A'.natDegree = A.natDegree :=
      Polynomial.natDegree_C_mul (Units.ne_zero uA⁻¹)
    have hB'_deg : B'.natDegree = B.natDegree :=
      Polynomial.natDegree_C_mul (Units.ne_zero uA)
    have ⟨G, H, hGH_eq, hG_mon, hH_mon, hG_ge1, hG_le⟩ :
        ∃ G H : Polynomial (Polynomial Ω),
          F = G * H ∧ G.Monic ∧ H.Monic ∧ 1 ≤ G.natDegree ∧ G.natDegree ≤ F.natDegree / 2 := by
      by_cases hle : A'.natDegree ≤ F.natDegree / 2
      · exact ⟨A', B', hF_A'B', hA'_mon, hB'_mon, by omega, hle⟩
      · exact ⟨B', A', by rw [hF_A'B', mul_comm], hB'_mon, hA'_mon, by omega, by omega⟩
    have hG_xDeg : ∀ j, (G.coeff j).natDegree ≤ D :=
      xDeg_le_of_mul_xDeg_le hG_mon.ne_zero hH_mon.ne_zero (by rw [← hGH_eq]; exact hF_xDeg)
    let ev0 := Polynomial.evalRingHom (0 : Ω)
    have hF0_mon : (F.map ev0).Monic := hF_mon.map ev0
    have hG0_mon : (G.map ev0).Monic := hG_mon.map ev0
    have hH0_mon : (H.map ev0).Monic := hH_mon.map ev0
    have hF0_deg : (F.map ev0).natDegree = F.natDegree := hF_mon.natDegree_map ev0
    have hG0_deg : (G.map ev0).natDegree = G.natDegree := hG_mon.natDegree_map ev0
    have hH0_deg : (H.map ev0).natDegree = H.natDegree := hH_mon.natDegree_map ev0
    have hF0_eq : F.map ev0 =
        ((β.map fun b => b.coeff 0).map fun r => Polynomial.X - Polynomial.C r).prod := by
      apply eq_prod_X_sub_C_of_dvd_monic hF0_mon (by rw [hF0_deg, List.length_map, hβ_len])
      apply prod_X_sub_C_dvd_of_nodup_roots hβ_nodup
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      have h0 := (X_pow_dvd_iff_coeff_zero _ (D + 1)).mp (hβ_roots b hb) 0 (by omega)
      rw [eval_biv_coeff_zero] at h0
      exact h0
    have hF0_GH : F.map ev0 = G.map ev0 * H.map ev0 := by
      rw [hGH_eq, Polynomial.map_mul]
    -- Filter `β` to those `b` whose `b.coeff 0` is a root of `G(0, Z)`:
    let sub := β.filter fun b => decide ((G.map ev0).eval (b.coeff 0) = 0)
    let rem := β.filter fun b => !decide ((G.map ev0).eval (b.coeff 0) = 0)
    have hsub_sublist : sub.Sublist β := List.filter_sublist
    have hrem_sublist : rem.Sublist β := List.filter_sublist
    have hsub_nodup : (sub.map fun b => b.coeff 0).Nodup :=
      hβ_nodup.sublist (hsub_sublist.map _)
    have hrem_nodup : (rem.map fun b => b.coeff 0).Nodup :=
      hβ_nodup.sublist (hrem_sublist.map _)
    -- Every `b ∈ sub` is a root of `G(0, Z)`, and every `b ∈ rem` is a root of `H(0, Z)`!
    have hsub_dvd : ((sub.map fun b => b.coeff 0).map fun r => Polynomial.X - Polynomial.C r).prod ∣
        G.map ev0 := by
      apply prod_X_sub_C_dvd_of_nodup_roots hsub_nodup
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      have hfb := (List.mem_filter.mp hb).2
      exact of_decide_eq_true hfb
    have hrem_dvd : ((rem.map fun b => b.coeff 0).map fun r => Polynomial.X - Polynomial.C r).prod ∣
        H.map ev0 := by
      apply prod_X_sub_C_dvd_of_nodup_roots hrem_nodup
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      have ⟨hb_β, hfb⟩ := List.mem_filter.mp hb
      have hG_ne0 : (G.map ev0).eval (b.coeff 0) ≠ 0 := by
        simpa using hfb
      have hF_eq0 : (F.map ev0).eval (b.coeff 0) = 0 := by
        have h0 := (X_pow_dvd_iff_coeff_zero _ (D + 1)).mp (hβ_roots b hb_β) 0 (by omega)
        rw [eval_biv_coeff_zero] at h0; exact h0
      rw [hF0_GH, Polynomial.eval_mul, mul_eq_zero] at hF_eq0
      exact hF_eq0.resolve_left hG_ne0
    -- Degree count forces `sub.length = G.natDegree` and `rem.length = H.natDegree`!
    have hprod_deg : ∀ ls : List Ω,
        (ls.map fun r => Polynomial.X - Polynomial.C r).prod.natDegree = ls.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons a tl iht =>
          have hrm : (tl.map fun r => Polynomial.X - Polynomial.C r).prod.Monic := by
            clear iht
            induction tl with
            | nil => exact Polynomial.monic_one
            | cons b tl' i => simp only [List.map_cons, List.prod_cons]; exact (Polynomial.monic_X_sub_C b).mul i
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hrm.ne_zero,
            Polynomial.natDegree_X_sub_C, iht]; omega
    have hsub_le_G : sub.length ≤ G.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hsub_dvd hG0_mon.ne_zero
      rw [hprod_deg, List.length_map, hG0_deg] at h1; exact h1
    have hrem_le_H : rem.length ≤ H.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hrem_dvd hH0_mon.ne_zero
      rw [hprod_deg, List.length_map, hH0_deg] at h1; exact h1
    have hlen_add : sub.length + rem.length = β.length := by
      have h : ∀ (p : Polynomial Ω → Bool) (l : List (Polynomial Ω)),
          (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
        intro p l
        induction l with
        | nil => simp
        | cons a tl ihl =>
            cases hp : p a <;> simp [List.filter_cons, hp] <;> omega
      exact h _ β
    have hGH_deg : G.natDegree + H.natDegree = F.natDegree := by
      rw [← Polynomial.natDegree_mul hG_mon.ne_zero hH_mon.ne_zero, ← hGH_eq]
    have hsub_len : sub.length = G.natDegree := by omega
    have hrem_len : rem.length = H.natDegree := by omega
    have hH0_eq : H.map ev0 =
        ((rem.map fun b => b.coeff 0).map fun r => Polynomial.X - Polynomial.C r).prod :=
      eq_prod_X_sub_C_of_dvd_monic hH0_mon (by rw [hH0_deg, List.length_map, hrem_len]) hrem_dvd
    -- For every `b ∈ sub`, `H(0, b.coeff 0) ≠ 0`, so `T ∤ H.eval b`, hence `T^(D+1) ∣ G.eval b`!
    have hG_roots : ∀ b ∈ sub, Polynomial.X ^ (D + 1) ∣ G.eval b := by
      intro b hb
      have ⟨hb_β, hfb⟩ := List.mem_filter.mp hb
      have hH_ne0 : (H.map ev0).eval (b.coeff 0) ≠ 0 := by
        rw [hH0_eq, Polynomial.eval_list_prod]
        intro h0
        rw [List.prod_eq_zero_iff] at h0
        obtain ⟨_, hmem, hz⟩ := List.mem_map.mp h0
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hr
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
        have hfb' := (List.mem_filter.mp hb').2
        have hb'_ne : (G.map ev0).eval (b'.coeff 0) ≠ 0 := by simpa using hfb'
        exact hb'_ne (by rw [← hz]; exact of_decide_eq_true hfb)
      have hHb_coeff0 : (H.eval b).coeff 0 ≠ 0 := by
        rw [eval_biv_coeff_zero]; exact hH_ne0
      have hcop : IsCoprime (Polynomial.X ^ (D + 1)) (H.eval b) := by
        apply IsCoprime.pow_left
        refine Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun hdvd => hHb_coeff0 ?_
        obtain ⟨w, hw⟩ := hdvd
        rw [hw, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
      have hFb : Polynomial.X ^ (D + 1) ∣ G.eval b * H.eval b := by
        rw [← Polynomial.eval_mul, ← hGH_eq]; exact hβ_roots b hb_β
      exact hcop.dvd_of_dvd_mul_right hFb
    -- Apply `mod_prod_X_sub_C_of_roots` to `G` and `sub`!
    have hG_mod := mod_prod_X_sub_C_of_roots (D + 1) (by omega) sub G hG_mon hsub_len.symm
      hsub_nodup hG_roots
    exact hno_div sub hsub_sublist (by omega) (by omega) G hG_xDeg hG_mod ⟨H, hGH_eq⟩

/-! ## Section 4: `prodLinearPS_spec`, `bivExactDiv?_spec`, `geomFactor_spec`, `ostrowskiWitnesses_spec` -/

lemma addBiv_spec {addBiv : Poly (Poly α) → Poly (Poly α) → Poly (Poly α)}
    (hadd : ∀ p q, addBiv p q = match p, q with
      | [], y => y
      | x, [] => x
      | a :: x, b :: y => polyAdd E a b :: addBiv x y)
    {p q : Poly (Poly α)} (hp : M.BivValid p) (hq : M.BivValid q) :
    M.BivValid (addBiv p q) ∧ M.bivToF (addBiv p q) = M.bivToF p + M.bivToF q := by
  induction p generalizing q with
  | nil =>
      rw [hadd [] q]
      cases q <;> exact ⟨hq, by simp [bivToF]⟩
  | cons a x ih =>
      cases q with
      | nil => rw [hadd (a :: x) []]; exact ⟨hp, by simp [bivToF]⟩
      | cons b y =>
          rw [hadd (a :: x) (b :: y)]
          have ha : M.PolyValid a := hp a (by simp)
          have hb : M.PolyValid b := hq b (by simp)
          have hx : M.BivValid x := fun c hc => hp c (by simp [hc])
          have hy : M.BivValid y := fun c hc => hq c (by simp [hc])
          have ⟨hxy_v, hxy_eq⟩ := ih hx hy
          refine ⟨fun c hc => ?_, ?_⟩
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact M.polyValid_add ha hb
            · exact hxy_v c hc
          · rw [M.bivToF_cons, M.bivToF_cons, M.bivToF_cons, M.polyToF_add ha hb, hxy_eq,
              map_add]
            ring

lemma prodLinearPS_spec (prec : ℕ) (hprec : 1 ≤ prec)
    (βs : List (Poly α)) (hβs : ∀ b ∈ βs, M.PolyValid b) :
    let G := prodLinearPS E prec βs
    M.BivValid G ∧
    G.length = βs.length + 1 ∧
    (M.bivToF G).Monic ∧
    (M.bivToF G).natDegree = βs.length ∧
    (∀ j, ((M.bivToF G).coeff j).natDegree < prec ∨ (M.bivToF G).coeff j = 0) ∧
    (∀ j, Polynomial.X ^ prec ∣
      (M.bivToF G - (βs.map fun b => Polynomial.X - Polynomial.C (M.polyToF b)).prod).coeff j) := by
  -- Prove the invariant for `foldl mulLin` starting from any valid monic `acc`!
  have hstep : ∀ (acc : Poly (Poly α)) (b : Poly α),
      M.BivValid acc → acc ≠ [] →
      (M.bivToF acc).Monic → (M.bivToF acc).natDegree = acc.length - 1 →
      (∀ j, ((M.bivToF acc).coeff j).natDegree < prec ∨ (M.bivToF acc).coeff j = 0) →
      M.PolyValid b →
      let res := prodLinearPS.mulLin E prec acc b
      M.BivValid res ∧
      res.length = acc.length + 1 ∧
      (M.bivToF res).Monic ∧
      (M.bivToF res).natDegree = acc.length ∧
      (∀ j, ((M.bivToF res).coeff j).natDegree < prec ∨ (M.bivToF res).coeff j = 0) ∧
      (∀ j, Polynomial.X ^ prec ∣
        (M.bivToF res - M.bivToF acc * (Polynomial.X - Polynomial.C (M.polyToF b))).coeff j) := by
    intro acc b hacc_v hacc_ne hacc_mon hacc_deg hacc_xDeg hb_v
    unfold prodLinearPS.mulLin
    dsimp only
    set zg := [] :: acc
    set bg := acc.map (fun c => polyNeg E (psMul E prec b c))
    have hzg_v : M.BivValid zg := fun c hc => by
      simp only [zg, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact M.polyValid_nil
      · exact hacc_v c hc
    have hbg_v : M.BivValid bg := fun c hc => by
      rw [List.mem_map] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      exact M.polyValid_neg (M.psMul_spec prec hb_v (hacc_v a ha)).1
    have hadd_spec := M.addBiv_spec (addBiv := prodLinearPS.mulLin.addBiv E)
      (fun p q => by cases p <;> cases q <;> rfl) hzg_v hbg_v
    have hlen_add : ∀ p q : Poly (Poly α),
        (prodLinearPS.mulLin.addBiv E p q).length = max p.length q.length := by
      intro p
      induction p with
      | nil => intro q; cases q <;> simp [prodLinearPS.mulLin.addBiv]
      | cons a x ih =>
          intro q; cases q with
          | nil => simp [prodLinearPS.mulLin.addBiv]
          | cons c y => simp only [prodLinearPS.mulLin.addBiv, List.length_cons, ih]; omega
    have hres_len : (prodLinearPS.mulLin.addBiv E zg bg).length = acc.length + 1 := by
      rw [hlen_add]; simp [zg, bg]
    have hzg_eq : M.bivToF zg = Polynomial.X * M.bivToF acc := by
      simp [zg, bivToF, polyToF]
    have hbg_coeff : ∀ j, Polynomial.X ^ prec ∣
        (M.bivToF bg + Polynomial.C (M.polyToF b) * M.bivToF acc).coeff j := by
      intro j
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, M.bivToF_coeff, M.bivToF_coeff]
      by_cases hj : j < acc.length
      · have h1 : bg[j]? = some (polyNeg E (psMul E prec b acc[j])) := by
          simp [bg, hj]
        have h2 : acc[j]? = some acc[j] := by simp [hj]
        rw [h1, h2]
        dsimp only
        have ha_v : M.PolyValid acc[j] := hacc_v acc[j] (List.getElem_mem hj)
        have ⟨hm_v, hm_dvd⟩ := M.psMul_spec prec hb_v ha_v
        rw [M.polyToF_neg hm_v]
        have : -M.polyToF (psMul E prec b acc[j]) + M.polyToF b * M.polyToF acc[j] =
            M.polyToF b * M.polyToF acc[j] - M.polyToF (psMul E prec b acc[j]) := by ring
        rw [this]; exact hm_dvd
      · have h1 : bg[j]? = none := List.getElem?_eq_none (by simp [bg]; omega)
        have h2 : acc[j]? = none := List.getElem?_eq_none (by omega)
        rw [h1, h2]; simp
    have hbg_xDeg : ∀ j, ((M.bivToF bg).coeff j).natDegree < prec ∨ (M.bivToF bg).coeff j = 0 := by
      intro j
      rw [M.bivToF_coeff]
      by_cases hj : j < acc.length
      · have h1 : bg[j]? = some (polyNeg E (psMul E prec b acc[j])) := by simp [bg, hj]
        rw [h1]
        dsimp only
        have ha_v : M.PolyValid acc[j] := hacc_v acc[j] (List.getElem_mem hj)
        have ⟨hm_v, _⟩ := M.psMul_spec prec hb_v ha_v
        rw [M.polyToF_neg hm_v, Polynomial.natDegree_neg, neg_eq_zero]
        exact (M.polyTrunc_spec prec (M.polyValid_mul hb_v ha_v)).2.2.2.symm
      · rw [List.getElem?_eq_none (by simp [bg]; omega)]; exact Or.inr rfl
    have hres_diff : ∀ j, Polynomial.X ^ prec ∣
        (M.bivToF (prodLinearPS.mulLin.addBiv E zg bg) -
          M.bivToF acc * (Polynomial.X - Polynomial.C (M.polyToF b))).coeff j := by
      intro j
      rw [hadd_spec.2, hzg_eq]
      have h : Polynomial.X * M.bivToF acc + M.bivToF bg -
          M.bivToF acc * (Polynomial.X - Polynomial.C (M.polyToF b)) =
          M.bivToF bg + Polynomial.C (M.polyToF b) * M.bivToF acc := by ring
      rw [h]; exact hbg_coeff j
    have hres_xDeg : ∀ j, ((M.bivToF (prodLinearPS.mulLin.addBiv E zg bg)).coeff j).natDegree < prec ∨
        (M.bivToF (prodLinearPS.mulLin.addBiv E zg bg)).coeff j = 0 := by
      intro j
      rw [hadd_spec.2, Polynomial.coeff_add, hzg_eq]
      have h1 : ((Polynomial.X * M.bivToF acc).coeff j).natDegree < prec ∨
          (Polynomial.X * M.bivToF acc).coeff j = 0 := by
        cases j with
        | zero => exact Or.inr (by simp)
        | succ k => rw [Polynomial.coeff_X_mul]; exact hacc_xDeg k
      have h2 := hbg_xDeg j
      by_cases hsum0 : (Polynomial.X * M.bivToF acc).coeff j + (M.bivToF bg).coeff j = 0
      · exact Or.inr hsum0
      · left
        rcases h1 with h1lt | h10 <;> rcases h2 with h2lt | h20
        · exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1lt h2lt)
        · rw [h20, add_zero]; exact h1lt
        · rw [h10, zero_add]; exact h2lt
        · exact absurd (by rw [h10, h20, add_zero]) hsum0
    have hbg_deg_lt : (M.bivToF bg).coeff acc.length = 0 := by
      rw [M.bivToF_coeff, List.getElem?_eq_none (by simp [bg])]
    have hbg_coeff_ge : ∀ j, acc.length ≤ j → (M.bivToF bg).coeff j = 0 := fun j hj => by
      rw [M.bivToF_coeff, List.getElem?_eq_none (by simp [bg]; omega)]
    have hres_coeff_ge : ∀ j, acc.length < j →
        (M.bivToF (prodLinearPS.mulLin.addBiv E zg bg)).coeff j = 0 := fun j hj => by
      rw [hadd_spec.2, Polynomial.coeff_add, hzg_eq, hbg_coeff_ge j (by omega), add_zero]
      cases j with
      | zero => omega
      | succ k =>
          rw [Polynomial.coeff_X_mul, M.bivToF_coeff, List.getElem?_eq_none (by omega)]
    have hres_coeff_top : (M.bivToF (prodLinearPS.mulLin.addBiv E zg bg)).coeff acc.length = 1 := by
      rw [hadd_spec.2, Polynomial.coeff_add, hzg_eq, hbg_deg_lt, add_zero]
      cases hlen : acc.length with
      | zero => exact absurd (List.eq_nil_of_length_eq_zero hlen) hacc_ne
      | succ k =>
          rw [Polynomial.coeff_X_mul]
          have hk : k = (M.bivToF acc).natDegree := by omega
          rw [hk, ← Polynomial.leadingCoeff, hacc_mon.leadingCoeff]
    have hres_deg : (M.bivToF (prodLinearPS.mulLin.addBiv E zg bg)).natDegree = acc.length := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hres_coeff_ge
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hres_coeff_top]; exact one_ne_zero)
    have hres_mon : (M.bivToF (prodLinearPS.mulLin.addBiv E zg bg)).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hres_deg, hres_coeff_top]
    exact ⟨hadd_spec.1, hres_len, hres_mon, hres_deg, hres_xDeg, hres_diff⟩
  -- Induct on `βs` using `hstep`!
  have hfold : ∀ (ls : List (Poly α)) (acc : Poly (Poly α)),
      (∀ b ∈ ls, M.PolyValid b) →
      M.BivValid acc → acc ≠ [] →
      (M.bivToF acc).Monic → (M.bivToF acc).natDegree = acc.length - 1 →
      (∀ j, ((M.bivToF acc).coeff j).natDegree < prec ∨ (M.bivToF acc).coeff j = 0) →
      let G := ls.foldl (prodLinearPS.mulLin E prec) acc
      M.BivValid G ∧
      G.length = acc.length + ls.length ∧
      (M.bivToF G).Monic ∧
      (M.bivToF G).natDegree = acc.length - 1 + ls.length ∧
      (∀ j, ((M.bivToF G).coeff j).natDegree < prec ∨ (M.bivToF G).coeff j = 0) ∧
      (∀ j, Polynomial.X ^ prec ∣
        (M.bivToF G - M.bivToF acc *
          (ls.map fun b => Polynomial.X - Polynomial.C (M.polyToF b)).prod).coeff j) := by
    intro ls
    induction ls with
    | nil =>
        intro acc _ hacc_v _ hacc_mon hacc_deg hacc_xDeg
        exact ⟨hacc_v, by simp, hacc_mon, by simp [hacc_deg], hacc_xDeg, by simp⟩
    | cons b rest ih =>
        intro acc hls hacc_v hacc_ne hacc_mon hacc_deg hacc_xDeg
        have hb_v : M.PolyValid b := hls b (by simp)
        have hrest_v : ∀ x ∈ rest, M.PolyValid x := fun x hx => hls x (by simp [hx])
        have ⟨h1_v, h1_len, h1_mon, h1_deg, h1_xDeg, h1_diff⟩ :=
          hstep acc b hacc_v hacc_ne hacc_mon hacc_deg hacc_xDeg hb_v
        have h1_ne : prodLinearPS.mulLin E prec acc b ≠ [] := by
          intro h0; rw [h0] at h1_len; simp at h1_len
        have hih := ih (prodLinearPS.mulLin E prec acc b) hrest_v h1_v h1_ne h1_mon
          (by rw [h1_len]; simpa using h1_deg) h1_xDeg
        refine ⟨hih.1, by simp only [List.foldl_cons, List.length_cons]; rw [hih.2.1, h1_len]; omega,
          hih.2.2.1, ?_, hih.2.2.2.2.1, ?_⟩
        · simp only [List.foldl_cons, List.length_cons]
          rw [hih.2.2.2.1, h1_len]
          have hacc_pos : 0 < acc.length := List.length_pos_iff.mpr hacc_ne
          omega
        · intro j
          simp only [List.foldl_cons, List.map_cons, List.prod_cons]
          set P_rest := (rest.map fun x => Polynomial.X - Polynomial.C (M.polyToF x)).prod
          set acc1 := prodLinearPS.mulLin E prec acc b
          have hsplit : M.bivToF (rest.foldl (prodLinearPS.mulLin E prec) acc1) -
              M.bivToF acc * ((Polynomial.X - Polynomial.C (M.polyToF b)) * P_rest) =
              (M.bivToF (rest.foldl (prodLinearPS.mulLin E prec) acc1) - M.bivToF acc1 * P_rest) +
              (M.bivToF acc1 - M.bivToF acc * (Polynomial.X - Polynomial.C (M.polyToF b))) * P_rest := by
            ring
          rw [hsplit, Polynomial.coeff_add]
          apply dvd_add (hih.2.2.2.2.2 j)
          rw [Polynomial.coeff_mul]
          exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left (h1_diff x.1) _
  -- Apply `hfold` to `acc = [polyOne E]`:
  have h1_v : M.BivValid [polyOne E] := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; exact M.polyValid_one
  have h1_eq : M.bivToF [polyOne E] = 1 := by simp [bivToF, M.polyToF_one]
  have h1_xDeg : ∀ j, ((M.bivToF [polyOne E]).coeff j).natDegree < prec ∨
      (M.bivToF [polyOne E]).coeff j = 0 := fun j => by
    rw [h1_eq]
    cases j with
    | zero => left; rw [AddMonoidAlgebra.coeff_one_zero, Polynomial.natDegree_one]; omega
    | succ k => right; rw [Polynomial.coeff_one, if_neg (Nat.succ_ne_zero k)]
  have hres := hfold βs [polyOne E] hβs h1_v (by simp) (by rw [h1_eq]; exact Polynomial.monic_one)
    (by rw [h1_eq]; simp) h1_xDeg
  simp only [prodLinearPS, List.length_singleton, Nat.sub_self, zero_add, h1_eq, one_mul,
    add_comm 1 βs.length] at hres ⊢
  exact hres

end CompFieldModel

end FODecide.FinFields
