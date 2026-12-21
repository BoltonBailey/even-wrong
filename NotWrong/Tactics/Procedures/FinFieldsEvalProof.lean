/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsEval
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic

/-!
# Correctness of the computable finite field evaluator

Proves that `FODecide.FinFields.checkFinField p k φ = true` holds iff `φ` is true in every
finite field `K` of cardinality `p ^ k`, and `checkAllFinFieldsUpTo bound φ = true` holds iff
`φ` is true in every finite field `K` of cardinality `≤ bound`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Semantics of `RingTerm` and `RingForm` in any `CommRing` -/

/-- Semantic evaluation of a `RingTerm` in any `CommRing K`. -/
def RingTerm.evalK {K : Type*} [CommRing K] (env : Nat → K) : RingTerm → K
  | .var i => env i
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.evalK env + t₂.evalK env
  | .mul t₁ t₂ => t₁.evalK env * t₂.evalK env
  | .neg t => -t.evalK env

/-- Prepend a value to a `Nat → K` environment. -/
def consEnv {K : Type*} (a : K) (env : Nat → K) : Nat → K
  | 0 => a
  | i + 1 => env i

/-- Semantic evaluation of a `RingForm` in any `CommRing K`. -/
def RingForm.eval {K : Type*} [CommRing K] (env : Nat → K) : RingForm → Prop
  | .bot => False
  | .top => True
  | .eq t₁ t₂ => t₁.evalK env = t₂.evalK env
  | .not φ => ¬ φ.eval env
  | .and φ ψ => φ.eval env ∧ ψ.eval env
  | .or φ ψ => φ.eval env ∨ ψ.eval env
  | .ex φ => ∃ a : K, φ.eval (consEnv a env)
  | .all φ => ∀ a : K, φ.eval (consEnv a env)

theorem RingTerm.evalK_map {K L : Type*} [CommRing K] [CommRing L]
    (e : K ≃+* L) (env : Nat → K) (t : RingTerm) :
    t.evalK (fun i => e (env i)) = e (t.evalK env) := by
  induction t with
  | var i => rfl
  | zero => simp [evalK]
  | one => simp [evalK]
  | add t₁ t₂ ih₁ ih₂ => simp [evalK, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [evalK, ih₁, ih₂]
  | neg t ih => simp [evalK, ih]

theorem RingForm.eval_map {K L : Type*} [CommRing K] [CommRing L]
    (e : K ≃+* L) (env : Nat → K) (φ : RingForm) :
    φ.eval (fun i => e (env i)) ↔ φ.eval env := by
  induction φ generalizing env with
  | bot => rfl
  | top => rfl
  | eq t₁ t₂ =>
      simp only [eval, RingTerm.evalK_map]
      exact e.injective.eq_iff
  | not φ ih => exact not_congr (ih env)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ env) (ih₂ env)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ env) (ih₂ env)
  | ex φ ih =>
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨e.symm b, ?_⟩
        have hfun : (fun i => e (consEnv (e.symm b) env i)) = consEnv b (fun i => e (env i)) := by
          funext i; cases i <;> simp [consEnv]
        exact (ih (consEnv (e.symm b) env)).mp (hfun ▸ hb)
      · rintro ⟨a, ha⟩
        refine ⟨e a, ?_⟩
        have hfun : (fun i => e (consEnv a env i)) = consEnv (e a) (fun i => e (env i)) := by
          funext i; cases i <;> simp [consEnv]
        exact hfun ▸ (ih (consEnv a env)).mpr ha
  | all φ ih =>
      constructor
      · intro h a
        have hfun : (fun i => e (consEnv a env i)) = consEnv (e a) (fun i => e (env i)) := by
          funext i; cases i <;> simp [consEnv]
        exact (ih (consEnv a env)).mp (hfun ▸ h (e a))
      · intro h b
        have hfun : (fun i => e (consEnv (e.symm b) env i)) = consEnv b (fun i => e (env i)) := by
          funext i; cases i <;> simp [consEnv]
        exact hfun ▸ (ih (consEnv (e.symm b) env)).mpr (h (e.symm b))

/-! ## Correctness of `powMod`, `fpInv`, `isPrimeBool`, `primePower?` -/

theorem powModFuel_eq (m : Nat) (hm : 1 < m) :
    ∀ fuel base exp acc, acc < m → exp < fuel →
      powModFuel m fuel base exp acc = (acc * base ^ exp) % m
  | 0, _, _, _, _, h => by omega
  | fuel + 1, base, exp, acc, hacc, h => by
      unfold powModFuel
      by_cases he : exp = 0
      · subst he
        simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
        exact (Nat.mod_eq_of_lt hacc).symm
      · have hne : (exp == 0) = false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hhalf : exp / 2 < fuel := by omega
        by_cases hodd : exp % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte]
          rw [powModFuel_eq m hm fuel ((base * base) % m) (exp / 2) ((acc * base) % m)
                (Nat.mod_lt _ (by omega)) hhalf]
          have hdiv : exp = 2 * (exp / 2) + 1 := by omega
          conv_rhs => rw [hdiv, pow_succ, pow_mul]
          rw [show base * base = base ^ 2 by ring]
          rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          congr 1; ring
        · have hodd' : (exp % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hodd', Bool.false_eq_true, ↓reduceIte]
          rw [powModFuel_eq m hm fuel ((base * base) % m) (exp / 2) acc hacc hhalf]
          have hdiv : exp = 2 * (exp / 2) := by omega
          conv_rhs => rw [hdiv, pow_mul]
          rw [show base * base = base ^ 2 by ring]
          rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem powMod_eq (a e m : Nat) (hm : 1 < m) :
    powMod a e m = (a ^ e) % m := by
  unfold powMod
  have hle : ¬ m ≤ 1 := by omega
  simp only [hle, ↓reduceIte]
  rw [powModFuel_eq m hm (e + 1) (a % m) e 1 hm (by omega)]
  rw [one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

theorem fpInv_cast (p a : Nat) [Fact p.Prime] :
    ((fpInv p a : Nat) : ZMod p) = ((a : Nat) : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  unfold fpInv
  by_cases h0 : a % p = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.cast_zero]
    have hza : ((a : Nat) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h0
    rw [hza, inv_zero]
  · have hne : (a % p == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [powMod_eq a (p - 2) p hp1]
    have hza : ((a : Nat) : ZMod p) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact h0 (Nat.mod_eq_zero_of_dvd h)
    have hmod : (((a ^ (p - 2)) % p : Nat) : ZMod p) = ((a : Nat) : ZMod p) ^ (p - 2) := by
      rw [ZMod.natCast_mod, Nat.cast_pow]
    rw [hmod]
    have hfermat : ((a : Nat) : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hza
    have hp2 : 2 ≤ p := hp.two_le
    have hmul : ((a : Nat) : ZMod p) ^ (p - 2) * ((a : Nat) : ZMod p) = 1 := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, hfermat]
    exact eq_inv_of_mul_eq_one_left hmul

theorem hasDivisorFrom_iff (n : Nat) :
    ∀ fuel d, n < d + fuel →
      (hasDivisorFrom n fuel d = true ↔ ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n)
  | 0, d, h => by
      simp only [hasDivisorFrom, Bool.false_eq_true, false_iff, not_exists]
      intro k ⟨hdk, hksq, _⟩
      have : k ≤ k * k := Nat.le_mul_self k
      omega
  | fuel + 1, d, h => by
      unfold hasDivisorFrom
      by_cases hsq : d * d > n
      · simp only [hsq, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
        intro k ⟨hdk, hksq, _⟩
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · simp only [hsq, ↓reduceIte]
        by_cases hdvd : n % d = 0
        · simp only [hdvd, beq_self_eq_true, ↓reduceIte, true_iff]
          exact ⟨d, le_refl d, by omega, Nat.dvd_of_mod_eq_zero hdvd⟩
        · have hne : (n % d == 0) = false := beq_false_of_ne hdvd
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [hasDivisorFrom_iff n fuel (d + 1) (by omega)]
          constructor
          · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, by omega, h2, h3⟩
          · rintro ⟨k, h1, h2, h3⟩
            have hkne : k ≠ d := by
              intro hkd; subst hkd; exact hdvd (Nat.mod_eq_zero_of_dvd h3)
            exact ⟨k, by omega, h2, h3⟩

theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ Nat.Prime n := by
  unfold isPrimeBool
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [h2, ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    rw [hasDivisorFrom_iff n n 2 (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro hno
      refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
      by_cases hmsq : m * m ≤ n
      · exact hno ⟨m, hm2, hmsq, hdvd⟩
      · rcases hdvd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by
          by_contra hqlt
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have hqsq : q * q ≤ n := by
          have : q < m := by nlinarith
          nlinarith
        exact hno ⟨q, hq2, hqsq, ⟨m, by rw [hq, mul_comm]⟩⟩
    · rintro ⟨_, hno⟩ ⟨k, hk2, hksq, hdvd⟩
      have hklt : k < n := by nlinarith
      exact hno k hk2 hklt hdvd

theorem divOut_spec (p : Nat) (hp : p.Prime) :
    ∀ fuel m k, m ≤ fuel → 1 ≤ m →
      (primePowerAux.divOut p fuel m k = some (p, k') ↔ m = p ^ (k' - k) ∧ k ≤ k') := by
  intro fuel
  induction fuel with
  | zero => intro m _ h1 h2; omega
  | succ f ih =>
      intro m k hmf hm1
      unfold primePowerAux.divOut
      by_cases hm : m = 1
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        constructor
        · rintro rfl; simp
        · rintro ⟨hpow, hle⟩
          have : k' - k = 0 := by
            by_contra hne
            have : 1 < p ^ (k' - k) := one_lt_pow₀ hp.one_lt hne
            omega
          omega
      · have hne : (m == 1) = false := beq_false_of_ne hm
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hdvd : m % p = 0
        · simp only [hdvd, beq_self_eq_true, ↓reduceIte]
          have hdiv_pos : 1 ≤ m / p := by
            have hle : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdvd)
            exact Nat.div_pos hle hp.pos
          have hdiv_lt : m / p ≤ f := by
            have : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
            omega
          rw [ih (m / p) (k + 1) hdiv_lt hdiv_pos]
          have hmul : p * (m / p) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
          constructor
          · rintro ⟨heq, hle⟩
            refine ⟨?_, by omega⟩
            rw [← hmul, heq, ← pow_succ']
            congr 1; omega
          · rintro ⟨heq, hle⟩
            have hpos : 0 < k' - k := by
              by_contra h0
              have : k' - k = 0 := by omega
              rw [this, pow_zero] at heq; exact hm heq
            refine ⟨?_, by omega⟩
            have : m = p * p ^ (k' - (k + 1)) := by
              rw [heq, ← pow_succ']
              congr 1; omega
            rw [this, Nat.mul_div_cancel_left _ hp.pos]
        · have hne' : (m % p == 0) = false := beq_false_of_ne hdvd
          simp only [hne', Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨heq, _⟩
          have hpos : 0 < k' - k := by
            by_contra h0
            have : k' - k = 0 := by omega
            rw [this, pow_zero] at heq; exact hm heq
          have : p ∣ m := by
            rw [heq]
            exact dvd_pow_self p (by omega)
          exact hdvd (Nat.mod_eq_zero_of_dvd this)

theorem primePowerAux_spec (n : Nat) (hn : 2 ≤ n) :
    ∀ fuel p, n < p + fuel → (∀ q, q < p → q.Prime → ¬ q ∣ n) →
      (primePowerAux n fuel p = some (p', k') ↔ p'.Prime ∧ 1 ≤ k' ∧ n = p' ^ k') := by
  intro fuel
  induction fuel with
  | zero =>
      intro p h hprev
      simp only [primePowerAux, reduceCtorEq, false_iff]
      rintro ⟨hp', hk', hpow⟩
      have hdvd : p' ∣ n := by rw [hpow]; exact dvd_pow_self p' (by omega)
      have hle : p' ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact hprev p' (by omega) hp' hdvd
  | succ f ih =>
      intro p hpf hprev
      unfold primePowerAux
      by_cases hgt : p > n
      · simp only [hgt, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hp', hk', hpow⟩
        have hdvd : p' ∣ n := by rw [hpow]; exact dvd_pow_self p' (by omega)
        have hle : p' ≤ n := Nat.le_of_dvd (by omega) hdvd
        exact hprev p' (by omega) hp' hdvd
      · simp only [hgt, ↓reduceIte]
        by_cases hpd : isPrimeBool p = true ∧ n % p = 0
        · rcases hpd with ⟨hpbool, hmod⟩
          have hp : p.Prime := (isPrimeBool_iff p).mp hpbool
          simp only [hpbool, hmod, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
          by_cases hpp : p = p'
          · subst hpp
            rw [divOut_spec p hp n n 0 (le_refl n) (by omega)]
            simp only [Nat.sub_zero, Nat.zero_le, and_true]
            constructor
            · intro hpow
              refine ⟨hp, ?_, hpow⟩
              by_contra h0
              have : k' = 0 := by omega
              rw [this, pow_zero] at hpow; omega
            · rintro ⟨_, _, hpow⟩; exact hpow
          · constructor
            · intro hres
              have hfst : ∀ fuel' m k r, primePowerAux.divOut p fuel' m k = some r → r.1 = p := by
                intro fuel'
                induction fuel' with
                | zero => intro _ _ _ h; cases h
                | succ f' ih' =>
                    intro m k r h
                    unfold primePowerAux.divOut at h
                    split at h
                    · injection h with h; subst h; rfl
                    · split at h
                      · exact ih' _ _ _ h
                      · cases h
              exact absurd (hfst n n 0 (p', k') hres).symm hpp
            · rintro ⟨hp', hk', hpow⟩
              have hdvd' : p ∣ p' ^ k' := hpow ▸ hdvd
              have : p ∣ p' := hp.dvd_of_dvd_pow hdvd'
              have : p = p' := (hp'.eq_one_or_self_of_dvd p this).resolve_left hp.ne_one
              exact absurd this hpp
        · have hcond : (isPrimeBool p && (n % p == 0)) = false := by
            cases hb : isPrimeBool p
            · rfl
            · simp only [Bool.true_and, beq_eq_false_iff_ne]
              intro heq; exact hpd ⟨hb, heq⟩
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          apply ih (p + 1) (by omega)
          intro q hq hqp hqdvd
          by_cases hqp' : q = p
          · subst hqp'
            exact hpd ⟨(isPrimeBool_iff q).mpr hqp, Nat.mod_eq_zero_of_dvd hqdvd⟩
          · exact hprev q (by omega) hqp hqdvd

theorem primePower?_spec (n p k : Nat) :
    primePower? n = some (p, k) ↔ p.Prime ∧ 1 ≤ k ∧ n = p ^ k := by
  unfold primePower?
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hp, hk, hpow⟩
    have : 2 ≤ p ^ k := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    omega
  · simp only [h2, ↓reduceIte]
    exact primePowerAux_spec n (by omega) n 2 (by omega) (fun q hq hqp _ => by have := hqp.two_le; omega)

/-! ## Polynomial bridge `FpPoly → (ZMod p)[X]` -/

noncomputable section

/-- Interpret an `FpPoly` as a polynomial in `(ZMod p)[X]`. -/
def toPoly (p : Nat) : FpPoly → (ZMod p)[X]
  | [] => 0
  | a :: as => C (a : ZMod p) + X * toPoly p as

/-- A list of coefficients is normalized mod `p` if every entry is `< p` and the last entry is nonzero. -/
def IsNorm (p : Nat) (f : FpPoly) : Prop :=
  (∀ a ∈ f, a < p) ∧ (f.getLast? ≠ some 0)

theorem toPoly_fpTrim (p : Nat) (f : FpPoly) : toPoly p (fpTrim f) = toPoly p f := by
  induction f with
  | nil => rfl
  | cons a as ih =>
      simp only [fpTrim]
      split
      · rename_i h
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
        rcases h with ⟨hempty, rfl⟩
        rw [hempty] at ih
        simp only [toPoly, Nat.cast_zero, map_zero, zero_add] at ih ⊢
        rw [← ih, mul_zero]
      · simp only [toPoly, ih]

theorem fpTrim_mem {f : FpPoly} {a : Nat} (h : a ∈ fpTrim f) : a ∈ f := by
  induction f with
  | nil => simp [fpTrim] at h
  | cons b bs ih =>
      simp only [fpTrim] at h
      split at h
      · simp at h
      · simp only [List.mem_cons] at h ⊢
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (ih h')

theorem fpTrim_getLast?_ne_zero (f : FpPoly) : (fpTrim f).getLast? ≠ some 0 := by
  induction f with
  | nil => simp [fpTrim]
  | cons a as ih =>
      simp only [fpTrim]
      split
      · simp
      · rename_i h
        cases htr : fpTrim as with
        | nil =>
            simp only [htr, List.isEmpty_nil, Bool.true_and, beq_iff_eq] at h
            simp [List.getLast?_singleton, h]
        | cons b bs =>
            rw [List.getLast?_cons_cons]
            rw [htr] at ih
            exact ih

theorem isNorm_fpTrim {p : Nat} {f : FpPoly} (hlt : ∀ a ∈ f, a < p) : IsNorm p (fpTrim f) :=
  ⟨fun a ha => hlt a (fpTrim_mem ha), fpTrim_getLast?_ne_zero f⟩

theorem isNorm_fpNorm {p : Nat} (hp : 0 < p) (f : FpPoly) : IsNorm p (fpNorm p f) := by
  apply isNorm_fpTrim
  intro a ha
  simp only [List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  exact Nat.mod_lt b hp

theorem toPoly_fpNorm (p : Nat) (f : FpPoly) : toPoly p (fpNorm p f) = toPoly p f := by
  unfold fpNorm
  rw [toPoly_fpTrim]
  induction f with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, toPoly, ZMod.natCast_mod, ih]

theorem toPoly_coeff (p : Nat) : ∀ (f : FpPoly) (i : Nat),
    (toPoly p f).coeff i = ((f.getD i 0 : Nat) : ZMod p)
  | [], i => by simp [toPoly]
  | a :: as, 0 => by simp [toPoly]
  | a :: as, i + 1 => by
      simp only [toPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, toPoly_coeff p as i]
      rfl

theorem isNorm_eq_of_toPoly_eq {p : Nat} [NeZero p] :
    ∀ {f g : FpPoly}, IsNorm p f → IsNorm p g → toPoly p f = toPoly p g → f = g
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, hg, heq => by
      exfalso
      have hlast : (b :: bs).getLast (List.cons_ne_nil b bs) < p :=
        hg.1 _ (List.getLast_mem _)
      have hlast_ne : (b :: bs).getLast (List.cons_ne_nil b bs) ≠ 0 := by
        intro h0
        apply hg.2
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs), h0]
      have hc := congr_arg (fun q => q.coeff bs.length) heq
      rw [toPoly_coeff, toPoly_coeff] at hc
      have hget : (b :: bs).getD bs.length 0 = (b :: bs).getLast (List.cons_ne_nil b bs) := by
        rw [List.getLast_eq_getElem]
        simp [List.getD_eq_getElem?_getD]
      simp only [List.getD_nil, Nat.cast_zero, hget] at hc
      have hdvd : p ∣ (b :: bs).getLast (List.cons_ne_nil b bs) :=
        (ZMod.natCast_eq_zero_iff _ _).mp hc.symm
      have : (b :: bs).getLast (List.cons_ne_nil b bs) = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd hlast
      exact hlast_ne this
  | a :: as, [], hf, _, heq => by
      exfalso
      have hlast : (a :: as).getLast (List.cons_ne_nil a as) < p :=
        hf.1 _ (List.getLast_mem _)
      have hlast_ne : (a :: as).getLast (List.cons_ne_nil a as) ≠ 0 := by
        intro h0
        apply hf.2
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a as), h0]
      have hc := congr_arg (fun q => q.coeff as.length) heq
      rw [toPoly_coeff, toPoly_coeff] at hc
      have hget : (a :: as).getD as.length 0 = (a :: as).getLast (List.cons_ne_nil a as) := by
        rw [List.getLast_eq_getElem]
        simp [List.getD_eq_getElem?_getD]
      simp only [List.getD_nil, Nat.cast_zero, hget] at hc
      have hdvd : p ∣ (a :: as).getLast (List.cons_ne_nil a as) :=
        (ZMod.natCast_eq_zero_iff _ _).mp hc
      have : (a :: as).getLast (List.cons_ne_nil a as) = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd hlast
      exact hlast_ne this
  | a :: as, b :: bs, hf, hg, heq => by
      have ha : a < p := hf.1 a (List.mem_cons_self ..)
      have hb : b < p := hg.1 b (List.mem_cons_self ..)
      have hc0 := congr_arg (fun q => q.coeff 0) heq
      simp only [toPoly, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero] at hc0
      have hab : a = b := by
        have h1 := congr_arg ZMod.val hc0
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
      subst hab
      have htail : toPoly p as = toPoly p bs := by
        ext i
        have hci := congr_arg (fun q => q.coeff (i + 1)) heq
        simpa [toPoly] using hci
      have has : IsNorm p as := by
        refine ⟨fun x hx => hf.1 x (List.mem_cons_of_mem _ hx), ?_⟩
        cases as with
        | nil => simp
        | cons c cs =>
            have h2 := hf.2
            rwa [List.getLast?_cons_cons] at h2
      have hbs : IsNorm p bs := by
        refine ⟨fun x hx => hg.1 x (List.mem_cons_of_mem _ hx), ?_⟩
        cases bs with
        | nil => simp
        | cons c cs =>
            have h2 := hg.2
            rwa [List.getLast?_cons_cons] at h2
      rw [isNorm_eq_of_toPoly_eq has hbs htail]

theorem isNorm_toPoly_ne_zero {p : Nat} [NeZero p] {f : FpPoly} (hf : IsNorm p f) (hne : f ≠ []) :
    toPoly p f ≠ 0 := by
  intro h0
  exact hne (isNorm_eq_of_toPoly_eq hf ⟨by simp, by simp⟩ h0)

theorem isNorm_natDegree {p : Nat} [NeZero p] {f : FpPoly} (hf : IsNorm p f) (hne : f ≠ []) :
    (toPoly p f).natDegree = f.length - 1 := by
  have hlen : 1 ≤ f.length := by cases f with | nil => exact absurd rfl hne | cons _ _ => simp
  have hlt : f.getLast hne < p := hf.1 _ (List.getLast_mem hne)
  have hne0 : f.getLast hne ≠ 0 := by
    intro h0; apply hf.2; rw [List.getLast?_eq_some_getLast hne, h0]
  have htop : (toPoly p f).coeff (f.length - 1) ≠ 0 := by
    rw [toPoly_coeff]
    have hget : f.getD (f.length - 1) 0 = f.getLast hne := by
      rw [List.getLast_eq_getElem]
      simp [List.getD_eq_getElem?_getD, show f.length - 1 < f.length by omega]
    rw [hget, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hne0 (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
  have hgt : ∀ i, f.length - 1 < i → (toPoly p f).coeff i = 0 := by
    intro i hi
    rw [toPoly_coeff]
    have hnone : f[i]? = none := List.getElem?_eq_none (by omega)
    have : f.getD i 0 = 0 := by rw [List.getD_eq_getElem?_getD, hnone]; rfl
    rw [this, Nat.cast_zero]
  exact le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hgt) (le_natDegree_of_ne_zero htop)

theorem fpLead_eq_getLast : ∀ {f : FpPoly} (hne : f ≠ []), fpLead f = f.getLast hne
  | [], h => absurd rfl h
  | [a], _ => rfl
  | _ :: b :: bs, _ => by
      simp only [fpLead, List.getLast_cons_cons]
      exact fpLead_eq_getLast (List.cons_ne_nil b bs)

theorem isNorm_leadingCoeff {p : Nat} [NeZero p] {f : FpPoly} (hf : IsNorm p f) (hne : f ≠ []) :
    (toPoly p f).leadingCoeff = ((fpLead f : Nat) : ZMod p) := by
  rw [leadingCoeff, isNorm_natDegree hf hne, toPoly_coeff, fpLead_eq_getLast hne]
  have hget : f.getD (f.length - 1) 0 = f.getLast hne := by
    have hpos : 0 < f.length := List.length_pos_of_ne_nil hne
    rw [List.getLast_eq_getElem]
    simp [List.getD_eq_getElem?_getD, show f.length - 1 < f.length by omega]
  rw [hget]

/-! ## Homomorphism properties of `fpAdd`, `fpNeg`, `fpSub`, `fpScale`, `fpShift`, `fpMul` -/

theorem toPoly_fpAddRaw (p : Nat) : ∀ f g, toPoly p (fpAddRaw p f g) = toPoly p f + toPoly p g
  | [], g => by simp [fpAddRaw, toPoly]
  | f, [] => by cases f <;> simp [fpAddRaw, toPoly]
  | a :: as, b :: bs => by
      simp only [fpAddRaw, toPoly, ZMod.natCast_mod, Nat.cast_add, toPoly_fpAddRaw p as bs, map_add]
      ring

theorem toPoly_fpAdd (p : Nat) (f g : FpPoly) :
    toPoly p (fpAdd p f g) = toPoly p f + toPoly p g := by
  unfold fpAdd; rw [toPoly_fpTrim, toPoly_fpAddRaw]

theorem isNorm_fpAdd {p : Nat} (hp : 0 < p) {f g : FpPoly} (hf : IsNorm p f) (hg : IsNorm p g) :
    IsNorm p (fpAdd p f g) := by
  apply isNorm_fpTrim
  have aux : ∀ x y : FpPoly, (∀ a ∈ x, a < p) → (∀ b ∈ y, b < p) →
      ∀ c ∈ fpAddRaw p x y, c < p := by
    intro x
    induction x with
    | nil => intro y _ hy c hc; exact hy c hc
    | cons a as ih =>
        intro y hx hy c hc
        cases y with
        | nil => exact hx c hc
        | cons b bs =>
            simp only [fpAddRaw, List.mem_cons] at hc
            rcases hc with rfl | hc'
            · exact Nat.mod_lt _ hp
            · exact ih bs (fun z hz => hx z (List.mem_cons_of_mem _ hz))
                (fun z hz => hy z (List.mem_cons_of_mem _ hz)) c hc'
  exact aux f g hf.1 hg.1

theorem toPoly_fpNeg (p : Nat) [NeZero p] (f : FpPoly) :
    toPoly p (fpNeg p f) = -toPoly p f := by
  unfold fpNeg
  rw [toPoly_fpTrim]
  induction f with
  | nil => simp [toPoly]
  | cons a as ih =>
      simp only [List.map_cons, toPoly, ih, ZMod.natCast_mod]
      have hle : a % p ≤ p := le_of_lt (Nat.mod_lt a (NeZero.pos p))
      have hcast : ((p - a % p : Nat) : ZMod p) = -((a : Nat) : ZMod p) := by
        rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      rw [hcast, map_neg]; ring

theorem isNorm_fpNeg {p : Nat} (hp : 0 < p) (f : FpPoly) : IsNorm p (fpNeg p f) := by
  apply isNorm_fpTrim
  intro a ha
  simp only [List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  exact Nat.mod_lt _ hp

theorem toPoly_fpSub (p : Nat) [NeZero p] (f g : FpPoly) :
    toPoly p (fpSub p f g) = toPoly p f - toPoly p g := by
  unfold fpSub; rw [toPoly_fpAdd, toPoly_fpNeg, sub_eq_add_neg]

theorem isNorm_fpSub {p : Nat} (hp : 0 < p) {f g : FpPoly} (hf : IsNorm p f) :
    IsNorm p (fpSub p f g) :=
  isNorm_fpAdd hp hf (isNorm_fpNeg hp g)

theorem toPoly_fpScale (p c : Nat) (f : FpPoly) :
    toPoly p (fpScale p c f) = C (c : ZMod p) * toPoly p f := by
  unfold fpScale
  by_cases hc : c % p = 0
  · simp only [hc, beq_self_eq_true, ↓reduceIte, toPoly]
    have : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).mpr (Nat.dvd_of_mod_eq_zero hc)
    simp [this]
  · have hne : (c % p == 0) = false := beq_false_of_ne hc
    simp only [hne, Bool.false_eq_true, ↓reduceIte, toPoly_fpTrim]
    induction f with
    | nil => simp [toPoly]
    | cons a as ih =>
        simp only [List.map_cons, toPoly, ZMod.natCast_mod, Nat.cast_mul, map_mul, ih]
        ring

theorem isNorm_fpScale {p : Nat} (hp : 0 < p) (c : Nat) (f : FpPoly) : IsNorm p (fpScale p c f) := by
  unfold fpScale
  split
  · exact ⟨by simp, by simp⟩
  · apply isNorm_fpTrim
    intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨b, _, rfl⟩
    exact Nat.mod_lt _ hp

theorem toPoly_fpShift (p k : Nat) (f : FpPoly) :
    toPoly p (fpShift k f) = X ^ k * toPoly p f := by
  unfold fpShift
  by_cases he : f.isEmpty = true
  · simp only [he, ↓reduceIte]
    have : f = [] := List.isEmpty_iff.mp he
    subst this; simp [toPoly]
  · have he' : f.isEmpty = false := by cases h : f.isEmpty <;> simp_all
    simp only [he', Bool.false_eq_true, ↓reduceIte]
    induction k with
    | zero => simp
    | succ k ih =>
        simp only [List.replicate_succ, List.cons_append, toPoly, Nat.cast_zero, map_zero,
          zero_add, ih, pow_succ']
        ring

theorem isNorm_fpShift {p : Nat} (hp : 0 < p) (k : Nat) {f : FpPoly} (hf : IsNorm p f) :
    IsNorm p (fpShift k f) := by
  unfold fpShift
  by_cases he : f.isEmpty = true
  · simp only [he, ↓reduceIte]; exact ⟨by simp, by simp⟩
  · have he' : f.isEmpty = false := by cases h : f.isEmpty <;> simp_all
    simp only [he', Bool.false_eq_true, ↓reduceIte]
    have hne : f ≠ [] := by intro h; subst h; simp at he
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · rw [List.mem_replicate] at h1; rw [h1.2]; exact hp
      · exact hf.1 a h2
    · rw [List.getLast?_append_of_ne_nil _ hne]; exact hf.2

theorem toPoly_fpMul (p : Nat) (f g : FpPoly) :
    toPoly p (fpMul p f g) = toPoly p f * toPoly p g := by
  unfold fpMul
  induction f with
  | nil => simp [fpMulAux, toPoly]
  | cons a as ih =>
      simp only [fpMulAux, toPoly_fpAdd, toPoly_fpScale, toPoly_fpShift, pow_one, ih, toPoly]
      ring

theorem isNorm_fpMul {p : Nat} (hp : 0 < p) (f g : FpPoly) : IsNorm p (fpMul p f g) := by
  unfold fpMul
  induction f with
  | nil => exact ⟨by simp [fpMulAux], by simp [fpMulAux]⟩
  | cons a as ih =>
      exact isNorm_fpAdd hp (isNorm_fpScale hp a g) (isNorm_fpShift hp 1 ih)

theorem toPoly_fpMonic (p : Nat) [Fact p.Prime] (f : FpPoly) :
    toPoly p (fpMonic p f) = C (toPoly p f).leadingCoeff⁻¹ * toPoly p f := by
  have hp : p.Prime := Fact.out
  unfold fpMonic
  cases h : fpNorm p f with
  | nil =>
      have h0 : toPoly p f = 0 := by rw [← toPoly_fpNorm p f, h]; rfl
      simp [h0, toPoly]
  | cons a as =>
      have hnorm : IsNorm p (a :: as) := h ▸ isNorm_fpNorm hp.pos f
      have heq : toPoly p (a :: as) = toPoly p f := by rw [← h, toPoly_fpNorm]
      rw [toPoly_fpScale, fpInv_cast, ← isNorm_leadingCoeff hnorm (List.cons_ne_nil a as), heq]

theorem isNorm_fpMonic {p : Nat} (hp : 0 < p) (f : FpPoly) : IsNorm p (fpMonic p f) := by
  unfold fpMonic
  cases fpNorm p f with
  | nil => exact ⟨by simp [fpMulAux], by simp [fpMulAux]⟩
  | cons _ _ => exact isNorm_fpScale hp _ _

/-! ## Modular polynomial arithmetic helpers -/

theorem poly_mod_eq_iff {K : Type*} [Field K] {a b m : K[X]} (hm : m ≠ 0) :
    a % m = b % m ↔ m ∣ a - b := by
  constructor
  · intro h
    have h1 := EuclideanDomain.div_add_mod a m
    have h2 := EuclideanDomain.div_add_mod b m
    exact ⟨a / m - b / m, by linear_combination -h1 + h2 + h⟩
  · rintro ⟨q, hq⟩
    have h1 := EuclideanDomain.div_add_mod a m
    have h2 := EuclideanDomain.div_add_mod b m
    have hdvd : m ∣ a % m - b % m := ⟨q - a / m + b / m, by linear_combination hq + h1 - h2⟩
    by_contra hne
    have hsub : a % m - b % m ≠ 0 := sub_ne_zero.mpr hne
    have hle := Polynomial.degree_le_of_dvd hdvd hsub
    have hlt1 := Polynomial.degree_mod_lt a hm
    have hlt2 := Polynomial.degree_mod_lt b hm
    have hlt : (a % m - b % m).degree < m.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt1 hlt2)
    exact not_lt_of_ge hle hlt

theorem poly_add_mul_mod_self {K : Type*} [Field K] (a q m : K[X]) (hm : m ≠ 0) :
    (a + q * m) % m = a % m :=
  (poly_mod_eq_iff hm).mpr ⟨q, by ring⟩

theorem poly_mod_mod {K : Type*} [Field K] (a m : K[X]) (hm : m ≠ 0) :
    (a % m) % m = a % m :=
  (poly_mod_eq_iff hm).mpr ⟨-(a / m), by linear_combination EuclideanDomain.div_add_mod a m⟩

theorem poly_sub_mod_congr {K : Type*} [Field K] {a₁ a₂ b₁ b₂ m : K[X]} (hm : m ≠ 0)
    (ha : a₁ % m = a₂ % m) (hb : b₁ % m = b₂ % m) :
    (a₁ - b₁) % m = (a₂ - b₂) % m := by
  rcases (poly_mod_eq_iff hm).mp ha with ⟨qa, hqa⟩
  rcases (poly_mod_eq_iff hm).mp hb with ⟨qb, hqb⟩
  exact (poly_mod_eq_iff hm).mpr ⟨qa - qb, by linear_combination hqa - hqb⟩

theorem poly_mul_mod_congr {K : Type*} [Field K] {a₁ a₂ b₁ b₂ m : K[X]} (hm : m ≠ 0)
    (ha : a₁ % m = a₂ % m) (hb : b₁ % m = b₂ % m) :
    (a₁ * b₁) % m = (a₂ * b₂) % m := by
  rcases (poly_mod_eq_iff hm).mp ha with ⟨qa, hqa⟩
  rcases (poly_mod_eq_iff hm).mp hb with ⟨qb, hqb⟩
  exact (poly_mod_eq_iff hm).mpr ⟨qa * b₁ + a₂ * qb, by linear_combination b₁ * hqa + a₂ * hqb⟩

theorem poly_pow_mod_congr {K : Type*} [Field K] {a₁ a₂ m : K[X]} (hm : m ≠ 0)
    (ha : a₁ % m = a₂ % m) (e : Nat) :
    (a₁ ^ e) % m = (a₂ ^ e) % m := by
  induction e with
  | zero => rfl
  | succ e ih =>
      rw [pow_succ, pow_succ]
      exact poly_mul_mod_congr hm ih ha

/-! ## Correctness of `fpMod`, `fpGcd`, `fpPowMod` -/

theorem fpModFuel_spec (p : Nat) [Fact p.Prime] (b : FpPoly) (hb : IsNorm p b) (hbne : b ≠ []) :
    ∀ fuel a, IsNorm p a → a.length ≤ fuel →
      IsNorm p (fpModFuel p b fuel a) ∧
      (fpModFuel p b fuel a).length < b.length ∧
      toPoly p (fpModFuel p b fuel a) = toPoly p a % toPoly p b
  | 0, a, ha, hlen => by
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ha0
      have hblen : 0 < b.length := List.length_pos_of_ne_nil hbne
      refine ⟨ha, hblen, ?_⟩
      simp [fpModFuel, toPoly]
  | fuel + 1, a, ha, hlen => by
      have hp : p.Prime := Fact.out
      by_cases hlt : a.length < b.length
      · simp only [fpModFuel, hlt, ↓reduceIte]
        refine ⟨ha, trivial, ?_⟩
        by_cases ha0 : a = []
        · subst ha0; simp [toPoly]
        · have hal : 1 ≤ a.length := List.length_pos_of_ne_nil ha0
          have hbl : 1 ≤ b.length := List.length_pos_of_ne_nil hbne
          have hdeg : (toPoly p a).degree < (toPoly p b).degree := by
            rw [degree_eq_natDegree (isNorm_toPoly_ne_zero ha ha0),
                degree_eq_natDegree (isNorm_toPoly_ne_zero hb hbne),
                isNorm_natDegree ha ha0, isNorm_natDegree hb hbne]
            exact_mod_cast (by omega : a.length - 1 < b.length - 1)
          exact (Polynomial.mod_eq_self_iff (isNorm_toPoly_ne_zero hb hbne)).mpr hdeg |>.symm
      · simp only [fpModFuel, hlt, ↓reduceIte]
        have hane : a ≠ [] := by
          intro h; subst h; have := List.length_pos_of_ne_nil hbne; exact hlt this
        have hal : 1 ≤ a.length := List.length_pos_of_ne_nil hane
        have hbl : 1 ≤ b.length := List.length_pos_of_ne_nil hbne
        set shift := a.length - b.length
        set factor := (fpLead a * fpInv p (fpLead b)) % p
        set sub := fpShift shift (fpScale p factor b)
        set a' := fpSub p a sub
        have ha'_norm : IsNorm p a' := isNorm_fpSub hp.pos ha
        have hsub_poly : toPoly p sub =
            C ((toPoly p a).leadingCoeff * (toPoly p b).leadingCoeff⁻¹) * X ^ shift * toPoly p b := by
          simp only [sub, toPoly_fpShift, toPoly_fpScale, factor, ZMod.natCast_mod, Nat.cast_mul,
            fpInv_cast, ← isNorm_leadingCoeff ha hane, ← isNorm_leadingCoeff hb hbne]
          ring
        have ha'_poly : toPoly p a' = toPoly p a - toPoly p sub := toPoly_fpSub p a sub
        have ha'_mod : toPoly p a' % toPoly p b = toPoly p a % toPoly p b := by
          rw [ha'_poly, hsub_poly]
          have : toPoly p a - C ((toPoly p a).leadingCoeff * (toPoly p b).leadingCoeff⁻¹) * X ^ shift * toPoly p b =
              toPoly p a + (-(C ((toPoly p a).leadingCoeff * (toPoly p b).leadingCoeff⁻¹) * X ^ shift)) * toPoly p b := by
            ring
          rw [this]
          exact poly_add_mul_mod_self _ _ _ (isNorm_toPoly_ne_zero hb hbne)
        have ha'_len : a'.length < a.length := by
          by_cases ha'0 : a' = []
          · rw [ha'0]; exact hal
          · have hdeg_lt : (toPoly p a').natDegree < (toPoly p a).natDegree := by
              have hda : (toPoly p a).natDegree = a.length - 1 := isNorm_natDegree ha hane
              have hdb : (toPoly p b).natDegree = b.length - 1 := isNorm_natDegree hb hbne
              have hda' : (toPoly p a').natDegree = a'.length - 1 := isNorm_natDegree ha'_norm ha'0
              have hle_deg : (toPoly p a').natDegree ≤ (toPoly p a).natDegree := by
                rw [ha'_poly]
                refine le_trans (natDegree_sub_le _ _) (max_le (le_refl _) ?_)
                rw [hsub_poly, mul_assoc]
                refine le_trans (natDegree_C_mul_le _ _) ?_
                rw [natDegree_mul (pow_ne_zero shift X_ne_zero) (isNorm_toPoly_ne_zero hb hbne),
                    natDegree_X_pow, hdb, hda]
                omega
              refine lt_of_le_of_ne hle_deg fun heq => ?_
              have hlc := leadingCoeff_ne_zero.mpr (isNorm_toPoly_ne_zero ha'_norm ha'0)
              rw [leadingCoeff, heq, ha'_poly, coeff_sub, hsub_poly, mul_assoc,
                  coeff_C_mul, coeff_X_pow_mul'] at hlc
              have hsh : shift ≤ (toPoly p a).natDegree := by rw [hda]; omega
              simp only [hsh, ↓reduceIte] at hlc
              have hdiff : (toPoly p a).natDegree - shift = (toPoly p b).natDegree := by
                rw [hda, hdb]; omega
              rw [hdiff, ← leadingCoeff, ← leadingCoeff] at hlc
              have hblc : (toPoly p b).leadingCoeff ≠ 0 :=
                leadingCoeff_ne_zero.mpr (isNorm_toPoly_ne_zero hb hbne)
              rw [mul_assoc, inv_mul_cancel₀ hblc, mul_one, sub_self] at hlc
              exact hlc rfl
            rw [isNorm_natDegree ha'_norm ha'0, isNorm_natDegree ha hane] at hdeg_lt
            have : 1 ≤ a'.length := List.length_pos_of_ne_nil ha'0
            omega
        have hrec := fpModFuel_spec p b hb hbne fuel a' ha'_norm (by omega)
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.trans ha'_mod⟩

theorem fpMod_spec (p : Nat) [Fact p.Prime] (a b : FpPoly) (hb : toPoly p b ≠ 0) :
    IsNorm p (fpMod p a b) ∧
    (fpMod p a b).length < (fpNorm p b).length ∧
    toPoly p (fpMod p a b) = toPoly p a % toPoly p b := by
  have hp : p.Prime := Fact.out
  unfold fpMod
  have hbne : fpNorm p b ≠ [] := by
    intro h; apply hb; rw [← toPoly_fpNorm p b, h]; rfl
  have hbe : (fpNorm p b).isEmpty = false := by
    cases h : fpNorm p b with
    | nil => exact absurd h hbne
    | cons _ _ => rfl
  simp only [hbe, Bool.false_eq_true, ↓reduceIte]
  have hspec := fpModFuel_spec p (fpNorm p b) (isNorm_fpNorm hp.pos b) hbne
    (fpNorm p a).length (fpNorm p a) (isNorm_fpNorm hp.pos a) (le_refl _)
  rw [toPoly_fpNorm, toPoly_fpNorm] at hspec
  exact hspec

theorem fpGcdFuel_spec (p : Nat) [Fact p.Prime] :
    ∀ fuel a b, IsNorm p a → IsNorm p b → b.length < fuel →
      IsNorm p (fpGcdFuel p fuel a b) ∧
      Associated (toPoly p (fpGcdFuel p fuel a b)) (EuclideanDomain.gcd (toPoly p a) (toPoly p b)) ∧
      (toPoly p (fpGcdFuel p fuel a b) ≠ 0 → (toPoly p (fpGcdFuel p fuel a b)).Monic)
  | 0, _, _, _, _, h => by omega
  | fuel + 1, a, b, ha, hb, hlen => by
      have hp : p.Prime := Fact.out
      unfold fpGcdFuel
      by_cases hb0 : b = []
      · subst hb0
        simp only [List.isEmpty_nil, ↓reduceIte]
        refine ⟨isNorm_fpMonic hp.pos a, ?_, ?_⟩
        · rw [toPoly_fpMonic]
          simp only [toPoly, EuclideanDomain.gcd_zero_right]
          by_cases ha0 : toPoly p a = 0
          · simp [ha0]
          · have hu : IsUnit (C (toPoly p a).leadingCoeff⁻¹) :=
              isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr ha0)).isUnit
            rw [mul_comm]
            exact (associated_mul_unit_right (toPoly p a) _ hu).symm
        · intro hne
          rw [toPoly_fpMonic] at hne ⊢
          have ha0 : toPoly p a ≠ 0 := by intro h0; simp [h0] at hne
          rw [Monic, leadingCoeff_mul, leadingCoeff_C,
              inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr ha0)]
      · have hbe : b.isEmpty = false := by cases b with | nil => exact absurd rfl hb0 | cons _ _ => rfl
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        have hbpoly : toPoly p b ≠ 0 := isNorm_toPoly_ne_zero hb hb0
        have hmod := fpMod_spec p a b hbpoly
        have hbnorm : fpNorm p b = b := isNorm_eq_of_toPoly_eq (isNorm_fpNorm hp.pos b) hb (toPoly_fpNorm p b)
        rw [hbnorm] at hmod
        have hrec := fpGcdFuel_spec p fuel b (fpMod p a b) hb hmod.1 (by omega)
        refine ⟨hrec.1, ?_, hrec.2.2⟩
        rw [hmod.2.2] at hrec
        have hgcd : Associated (EuclideanDomain.gcd (toPoly p b) (toPoly p a % toPoly p b))
            (EuclideanDomain.gcd (toPoly p a) (toPoly p b)) := by
          have hdiv := EuclideanDomain.div_add_mod (toPoly p a) (toPoly p b)
          have h1 : EuclideanDomain.gcd (toPoly p b) (toPoly p a % toPoly p b) ∣
              EuclideanDomain.gcd (toPoly p a) (toPoly p b) := by
            apply EuclideanDomain.dvd_gcd _ (EuclideanDomain.gcd_dvd_left _ _)
            conv_rhs => rw [← hdiv]
            exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
              (EuclideanDomain.gcd_dvd_right _ _)
          have h2 : EuclideanDomain.gcd (toPoly p a) (toPoly p b) ∣
              EuclideanDomain.gcd (toPoly p b) (toPoly p a % toPoly p b) := by
            apply EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _)
            have hrem : toPoly p a % toPoly p b = toPoly p a - toPoly p b * (toPoly p a / toPoly p b) := by
              linear_combination hdiv
            rw [hrem]
            exact dvd_sub (EuclideanDomain.gcd_dvd_left _ _)
              (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
          exact associated_of_dvd_dvd h1 h2
        exact hrec.2.1.trans hgcd

theorem fpGcd_spec (p : Nat) [Fact p.Prime] (a b : FpPoly) :
    IsNorm p (fpGcd p a b) ∧
    Associated (toPoly p (fpGcd p a b)) (EuclideanDomain.gcd (toPoly p a) (toPoly p b)) ∧
    (toPoly p (fpGcd p a b) ≠ 0 → (toPoly p (fpGcd p a b)).Monic) := by
  have hp : p.Prime := Fact.out
  unfold fpGcd
  have h := fpGcdFuel_spec p ((fpNorm p a).length + (fpNorm p b).length + 1)
    (fpNorm p a) (fpNorm p b) (isNorm_fpNorm hp.pos a) (isNorm_fpNorm hp.pos b) (by omega)
  rw [toPoly_fpNorm, toPoly_fpNorm] at h
  exact h

theorem fpPowModFuel_spec (p : Nat) [Fact p.Prime] (m : FpPoly) (hm : toPoly p m ≠ 0) :
    ∀ fuel base exp acc, exp < fuel →
      toPoly p (fpPowModFuel p m fuel base exp acc) % toPoly p m =
      (toPoly p acc * toPoly p base ^ exp) % toPoly p m
  | 0, _, _, _, h => by omega
  | fuel + 1, base, exp, acc, h => by
      unfold fpPowModFuel
      by_cases he : exp = 0
      · subst he; simp
      · have hne : (exp == 0) = false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hhalf : exp / 2 < fuel := by omega
        by_cases hodd : exp % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte]
          rw [fpPowModFuel_spec p m hm fuel _ (exp / 2) _ hhalf]
          rw [(fpMod_spec p (fpMul p acc base) m hm).2.2, toPoly_fpMul,
              (fpMod_spec p (fpMul p base base) m hm).2.2, toPoly_fpMul]
          have h1 : ((toPoly p acc * toPoly p base) % toPoly p m *
              ((toPoly p base * toPoly p base) % toPoly p m) ^ (exp / 2)) % toPoly p m =
              ((toPoly p acc * toPoly p base) *
              (toPoly p base * toPoly p base) ^ (exp / 2)) % toPoly p m :=
            poly_mul_mod_congr hm (poly_mod_mod _ _ hm)
              (poly_pow_mod_congr hm (poly_mod_mod _ _ hm) (exp / 2))
          rw [h1]
          have hdiv : exp = 2 * (exp / 2) + 1 := by omega
          congr 1
          conv_rhs => rw [hdiv, pow_succ, pow_mul]
          ring
        · have hodd' : (exp % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hodd', Bool.false_eq_true, ↓reduceIte]
          rw [fpPowModFuel_spec p m hm fuel _ (exp / 2) acc hhalf]
          rw [(fpMod_spec p (fpMul p base base) m hm).2.2, toPoly_fpMul]
          have h1 : (toPoly p acc * ((toPoly p base * toPoly p base) % toPoly p m) ^ (exp / 2)) % toPoly p m =
              (toPoly p acc * (toPoly p base * toPoly p base) ^ (exp / 2)) % toPoly p m :=
            poly_mul_mod_congr hm rfl (poly_pow_mod_congr hm (poly_mod_mod _ _ hm) (exp / 2))
          rw [h1]
          have hdiv : exp = 2 * (exp / 2) := by omega
          congr 1
          conv_rhs => rw [hdiv, pow_mul]
          ring

theorem fpPowMod_spec (p : Nat) [Fact p.Prime] (a : FpPoly) (e : Nat) (m : FpPoly)
    (hm : toPoly p m ≠ 0) :
    toPoly p (fpPowMod p a e m) % toPoly p m = (toPoly p a ^ e) % toPoly p m := by
  unfold fpPowMod
  rw [fpPowModFuel_spec p m hm (e + 1) _ e _ (by omega)]
  rw [(fpMod_spec p [1] m hm).2.2, (fpMod_spec p a m hm).2.2]
  have h1 : toPoly p [1] = 1 := by simp [toPoly]
  rw [h1]
  have h2 := poly_mul_mod_congr hm (poly_mod_mod 1 (toPoly p m) hm)
    (poly_pow_mod_congr hm (poly_mod_mod (toPoly p a) (toPoly p m) hm) e)
  rw [h2, one_mul]

/-! ## Correctness of `isIrredFp` and `findIrredFp` -/

theorem gcd_associated_of_mod_eq {K : Type*} [Field K] [DecidableEq K[X]]
    {f a b : K[X]} (hf : f ≠ 0) (h : a % f = b % f) :
    Associated (EuclideanDomain.gcd f a) (EuclideanDomain.gcd f b) := by
  have h1 : EuclideanDomain.gcd f a ∣ EuclideanDomain.gcd f b := by
    apply EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left f a)
    rcases (poly_mod_eq_iff hf).mp h with ⟨q, hq⟩
    have : b = a - f * q := by linear_combination -hq
    rw [this]
    exact dvd_sub (EuclideanDomain.gcd_dvd_right f a)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left f a) q)
  have h2 : EuclideanDomain.gcd f b ∣ EuclideanDomain.gcd f a := by
    apply EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left f b)
    rcases (poly_mod_eq_iff hf).mp h with ⟨q, hq⟩
    have : a = b + f * q := by linear_combination hq
    rw [this]
    exact dvd_add (EuclideanDomain.gcd_dvd_right f b)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left f b) q)
  exact associated_of_dvd_dvd h1 h2

theorem checkNoSmallFactor_iff (p : Nat) [Fact p.Prime] (f : FpPoly)
    (hf : IsNorm p f) (hfne : f ≠ []) :
    ∀ steps r cur,
      toPoly p cur % toPoly p f = X ^ (p ^ r) % toPoly p f →
      (checkNoSmallFactor p f steps 0 cur = true ↔
        ∀ j, r + 1 ≤ j → j ≤ r + steps →
          IsUnit (EuclideanDomain.gcd (toPoly p f) (X ^ (p ^ j) - X)))
  | 0, r, cur, _ => by
      simp only [checkNoSmallFactor, Nat.add_zero, true_iff]
      intro j h1 h2; omega
  | steps + 1, r, cur, hcur => by
      have hp : p.Prime := Fact.out
      have hfpoly : toPoly p f ≠ 0 := isNorm_toPoly_ne_zero hf hfne
      unfold checkNoSmallFactor
      dsimp only
      set next := fpPowMod p cur p f
      have hnext : toPoly p next % toPoly p f = X ^ (p ^ (r + 1)) % toPoly p f := by
        rw [fpPowMod_spec p cur p f hfpoly]
        rw [poly_pow_mod_congr hfpoly hcur p, ← pow_mul, ← pow_succ]
      set diff := fpSub p next (fpMod p [0, 1] f)
      have hdiff : toPoly p diff % toPoly p f = (X ^ (p ^ (r + 1)) - X) % toPoly p f := by
        rw [toPoly_fpSub, (fpMod_spec p [0, 1] f hfpoly).2.2]
        have hx : toPoly p [0, 1] = X := by simp [toPoly]
        rw [hx]
        exact poly_sub_mod_congr hfpoly hnext (poly_mod_mod X (toPoly p f) hfpoly)
      set g := fpGcd p f diff
      have hg := fpGcd_spec p f diff
      have hgcd_eq : Associated (EuclideanDomain.gcd (toPoly p f) (toPoly p diff))
          (EuclideanDomain.gcd (toPoly p f) (X ^ (p ^ (r + 1)) - X)) :=
        gcd_associated_of_mod_eq hfpoly hdiff
      have hg_one : g = [1] ↔ IsUnit (EuclideanDomain.gcd (toPoly p f) (X ^ (p ^ (r + 1)) - X)) := by
        constructor
        · intro heq
          have h1 : toPoly p g = 1 := by rw [heq]; simp [toPoly]
          have hass := hg.2.1.trans hgcd_eq
          rw [h1] at hass
          exact hass.isUnit_iff.mp isUnit_one
        · intro hu
          have hass := hg.2.1.trans hgcd_eq
          have hgu : IsUnit (toPoly p g) := hass.isUnit_iff.mpr hu
          have hgne : toPoly p g ≠ 0 := hgu.ne_zero
          have hgmon := hg.2.2 hgne
          have hgdeg : (toPoly p g).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgu
          have hg1 : toPoly p g = 1 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hgdeg]
            have : (toPoly p g).coeff 0 = 1 := by
              rw [← hgdeg]; exact hgmon
            rw [this, map_one]
          have h1norm : IsNorm p [1] := ⟨by intro a ha; simp at ha; subst ha; exact hp.one_lt, by simp⟩
          exact isNorm_eq_of_toPoly_eq hg.1 h1norm (by rw [hg1]; simp [toPoly])
      by_cases hbeq : (g == [1]) = true
      · simp only [hbeq, ↓reduceIte]
        have hg1 : g = [1] := beq_iff_eq.mp hbeq
        have hu1 := hg_one.mp hg1
        rw [checkNoSmallFactor_iff p f hf hfne steps (r + 1) next hnext]
        constructor
        · intro hrest j hj1 hj2
          by_cases hjeq : j = r + 1
          · subst hjeq; exact hu1
          · exact hrest j (by omega) (by omega)
        · intro hall j hj1 hj2
          exact hall j (by omega) (by omega)
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
        have hgne1 : g ≠ [1] := by intro h; exact hbeq (beq_iff_eq.mpr h)
        exact ⟨r + 1, le_refl _, by omega, fun hu => hgne1 (hg_one.mpr hu)⟩

/-- Cardinality of `AdjoinRoot q` over `ZMod p` for nonzero `q`. -/
theorem card_adjoinRoot_zmod (p : Nat) [Fact p.Prime] (q : (ZMod p)[X]) (hq : q ≠ 0) :
    ∃ (_ : Fintype (AdjoinRoot q)), @Fintype.card (AdjoinRoot q) ‹_› = p ^ q.natDegree := by
  let pb := AdjoinRoot.powerBasis hq
  let e : AdjoinRoot q ≃ (Fin q.natDegree → ZMod p) := pb.basis.equivFun.toEquiv
  letI : Fintype (AdjoinRoot q) := Fintype.ofEquiv (Fin q.natDegree → ZMod p) e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem isIrredFp_iff (p : Nat) [Fact p.Prime] (f : FpPoly) :
    isIrredFp p f = true ↔ (toPoly p f).Monic ∧ Irreducible (toPoly p f) := by
  have hp : p.Prime := Fact.out
  unfold isIrredFp
  set f' := fpNorm p f
  have hf'_norm : IsNorm p f' := isNorm_fpNorm hp.pos f
  have hf'_poly : toPoly p f' = toPoly p f := toPoly_fpNorm p f
  by_cases hlen : f'.length < 2
  · simp only [hlen, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro _ hirr
    have hdeg := hirr.natDegree_pos
    have hne : f' ≠ [] := by intro h; rw [← hf'_poly, h] at hdeg; simp [toPoly] at hdeg
    rw [← hf'_poly, isNorm_natDegree hf'_norm hne] at hdeg
    omega
  · simp only [hlen, ↓reduceIte]
    have hf'ne : f' ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hdeg_eq : (toPoly p f).natDegree = fpDeg f' := by
      rw [← hf'_poly, isNorm_natDegree hf'_norm hf'ne]
      cases hf'eq : f' with
      | nil => exact absurd hf'eq hf'ne
      | cons _ as => simp [fpDeg]
    have hmon_iff : fpLead f' = 1 ↔ (toPoly p f).Monic := by
      rw [Monic, ← hf'_poly, isNorm_leadingCoeff hf'_norm hf'ne]
      have hlt : fpLead f' < p := by rw [fpLead_eq_getLast hf'ne]; exact hf'_norm.1 _ (List.getLast_mem hf'ne)
      constructor
      · intro h; rw [h]; simp
      · intro h
        have h1 := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at h1
        exact h1
    by_cases hlead : fpLead f' = 1
    · have hne1 : (fpLead f' != 1) = false := by simp [hlead]
      simp only [hne1, Bool.false_eq_true, ↓reduceIte]
      have hmon : (toPoly p f).Monic := hmon_iff.mp hlead
      have hx0 : toPoly p (fpMod p [0, 1] f') % toPoly p f' = X ^ (p ^ 0) % toPoly p f' := by
        rw [(fpMod_spec p [0, 1] f' (isNorm_toPoly_ne_zero hf'_norm hf'ne)).2.2,
            poly_mod_mod _ _ (isNorm_toPoly_ne_zero hf'_norm hf'ne)]
        simp [toPoly]
      rw [checkNoSmallFactor_iff p f' hf'_norm hf'ne (fpDeg f' / 2) 0 _ hx0]
      simp only [Nat.zero_add, hf'_poly, hmon, true_and]
      constructor
      · intro hcop
        by_contra hnotirr
        have hdeg_pos : 0 < (toPoly p f).natDegree := by
          rw [hdeg_eq]; cases hf'eq : f' with
          | nil => exact absurd hf'eq hf'ne
          | cons _ as => simp only [fpDeg]; rw [hf'eq] at hlen; simp only [List.length_cons] at hlen; omega
        have hnotunit : ¬ IsUnit (toPoly p f) := fun hu => by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        have hex : ∃ q : (ZMod p)[X], Irreducible q ∧ q ∣ toPoly p f ∧ q.natDegree ≤ (toPoly p f).natDegree / 2 := by
          rw [irreducible_iff] at hnotirr
          push_neg at hnotirr
          rcases hnotirr hnotunit with ⟨a, b, hab, ha_nu, hb_nu⟩
          have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hmon.ne_zero hab
          have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hmon.ne_zero hab
          have hsum : (toPoly p f).natDegree = a.natDegree + b.natDegree := by
            rw [hab, natDegree_mul ha0 hb0]
          by_cases hle : a.natDegree ≤ b.natDegree
          · rcases WfDvdMonoid.exists_irreducible_factor ha_nu ha0 with ⟨q, hqirr, hqa⟩
            have hqdeg : q.natDegree ≤ a.natDegree := natDegree_le_of_dvd hqa ha0
            exact ⟨q, hqirr, hqa.trans (hab ▸ dvd_mul_right a b), by omega⟩
          · rcases WfDvdMonoid.exists_irreducible_factor hb_nu hb0 with ⟨q, hqirr, hqb⟩
            have hqdeg : q.natDegree ≤ b.natDegree := natDegree_le_of_dvd hqb hb0
            exact ⟨q, hqirr, hqb.trans (hab ▸ dvd_mul_left b a), by omega⟩
        rcases hex with ⟨q, hqirr, hqdvd, hqdeg⟩
        let r := q.natDegree
        have hr1 : 1 ≤ r := hqirr.natDegree_pos
        have hr2 : r ≤ fpDeg f' / 2 := by rw [← hdeg_eq]; exact hqdeg
        have : Fact (Irreducible q) := ⟨hqirr⟩
        rcases card_adjoinRoot_zmod p q hqirr.ne_zero with ⟨hft, hcard⟩
        letI : Fintype (AdjoinRoot q) := hft
        have hmk : AdjoinRoot.mk q (X ^ (p ^ r) - X : (ZMod p)[X]) = 0 := by
          simp only [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
          rw [← hcard]
          exact FiniteField.pow_card (AdjoinRoot.root q)
        have hqdvd2 : q ∣ (X ^ (p ^ r) - X : (ZMod p)[X]) := AdjoinRoot.mk_eq_zero.mp hmk
        have hqg : q ∣ EuclideanDomain.gcd (toPoly p f) (X ^ (p ^ r) - X) :=
          EuclideanDomain.dvd_gcd hqdvd hqdvd2
        exact hqirr.not_isUnit (isUnit_of_dvd_unit hqg (hcop r hr1 hr2))
      · intro hirr j hj1 hj2
        by_contra hnotu
        have hdvd_f : EuclideanDomain.gcd (toPoly p f) (X ^ (p ^ j) - X) ∣ toPoly p f :=
          EuclideanDomain.gcd_dvd_left _ _
        rcases hirr.dvd_iff.mp hdvd_f with hu | hass
        · exact hnotu hu
        · have hfdvd : toPoly p f ∣ X ^ (p ^ j) - X :=
            hass.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
          have : Fact (Irreducible (toPoly p f)) := ⟨hirr⟩
          let K := AdjoinRoot (toPoly p f)
          rcases card_adjoinRoot_zmod p (toPoly p f) hirr.ne_zero with ⟨hft, hcard⟩
          letI : Fintype K := hft
          have hα : (AdjoinRoot.root (toPoly p f)) ^ (p ^ j) = AdjoinRoot.root (toPoly p f) := by
            have := AdjoinRoot.mk_eq_zero.mpr hfdvd
            simpa [sub_eq_zero] using this
          have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
          have hall : ∀ x : K, x ^ (p ^ j) = x := by
            intro x
            rcases AdjoinRoot.mk_surjective x with ⟨g, rfl⟩
            induction g using Polynomial.induction_on' with
            | add y₁ y₂ ih₁ ih₂ =>
                rw [map_add, add_pow_char_pow (R := K) (p := p) _ _ j, ih₁, ih₂]
            | monomial n c =>
                rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow, ← pow_mul, mul_comm n, pow_mul,
                    AdjoinRoot.mk_X, hα, AdjoinRoot.mk_C, ← map_pow]
                have hc : ∀ m : ℕ, c ^ (p ^ m) = c := by
                  intro m; induction m with
                  | zero => simp
                  | succ m ihm => rw [pow_succ, pow_mul, ihm, ZMod.pow_card]
                rw [hc j]
          have hcard_le : Fintype.card K ≤ p ^ j := by
            have hpoly_ne : (X ^ (p ^ j) - X : K[X]) ≠ 0 := by
              intro h0
              have hc := congr_arg (fun q => q.coeff (p ^ j)) h0
              have hgt1 : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
              simp only [coeff_sub, coeff_X_pow, coeff_X, ite_true, show 1 ≠ p ^ j by omega,
                ite_false, sub_zero, coeff_zero] at hc
              exact one_ne_zero hc
            have hroots : ∀ x : K, x ∈ (X ^ (p ^ j) - X : K[X]).roots := fun x => by
              rw [mem_roots hpoly_ne, IsRoot, eval_sub, eval_pow, eval_X, hall x, sub_self]
            have hsub : (Finset.univ : Finset K).val ⊆ (X ^ (p ^ j) - X : K[X]).roots := fun x _ => hroots x
            have h1 : Fintype.card K ≤ (X ^ (p ^ j) - X : K[X]).roots.card := by
              have hnodup : (Finset.univ : Finset K).val.Nodup := Finset.univ.nodup
              exact Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub)
            have h2 : (X ^ (p ^ j) - X : K[X]).roots.card ≤ (X ^ (p ^ j) - X : K[X]).natDegree :=
              Polynomial.card_roots' _
            have h3 : (X ^ (p ^ j) - X : K[X]).natDegree ≤ p ^ j := by
              refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
              have : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
              simp [this]
            omega
          rw [hcard] at hcard_le
          have hd_le_j : (toPoly p f).natDegree ≤ j :=
            (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
          have hd_ge2 : 2 ≤ fpDeg f' := by
            cases hf'eq : f' with
            | nil => exact absurd hf'eq hf'ne
            | cons _ as => simp only [fpDeg]; rw [hf'eq] at hlen; simp only [List.length_cons] at hlen; omega
          omega
    · have hne1 : (fpLead f' != 1) = true := by simp [hlead]
      simp only [hne1, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
      intro hmon _; exact hlead (hmon_iff.mpr hmon)

theorem mem_allPolysBelow (p : Nat) (hp : 0 < p) :
    ∀ k f, f ∈ allPolysBelow p k ↔ IsNorm p f ∧ f.length ≤ k
  | 0, f => by
      simp only [allPolysBelow, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · rintro rfl; exact ⟨⟨by simp, by simp⟩, rfl⟩
      · rintro ⟨_, rfl⟩; rfl
  | k + 1, f => by
      simp only [allPolysBelow, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨c, hc, g, hg, rfl⟩
        have ⟨hgn, hgl⟩ := (mem_allPolysBelow p hp k g).mp hg
        refine ⟨isNorm_fpTrim (by intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | h'; exact hc; exact hgn.1 a h'), ?_⟩
        have htr : ∀ x : FpPoly, (fpTrim x).length ≤ x.length := by
          intro x; induction x with
          | nil => simp [fpTrim]
          | cons a as ih => simp only [fpTrim]; split <;> simp <;> omega
        exact le_trans (htr (c :: g)) (by simp; omega)
      · rintro ⟨hfn, hfl⟩
        cases f with
        | nil =>
            refine ⟨0, hp, [], (mem_allPolysBelow p hp k []).mpr ⟨⟨by simp, by simp⟩, by simp⟩, rfl⟩
        | cons c gs =>
            have hc : c < p := hfn.1 c (List.mem_cons_self ..)
            have hgn : IsNorm p gs := by
              refine ⟨fun a ha => hfn.1 a (List.mem_cons_of_mem _ ha), ?_⟩
              cases gs with
              | nil => simp
              | cons d ds => have h2 := hfn.2; rwa [List.getLast?_cons_cons] at h2
            refine ⟨c, hc, gs, (mem_allPolysBelow p hp k gs).mpr ⟨hgn, by simp at hfl; omega⟩, ?_⟩
            have htr_id : ∀ x : FpPoly, x.getLast? ≠ some 0 → fpTrim x = x := by
              intro x
              induction x with
              | nil => intro _; rfl
              | cons a as ih =>
                  intro hlast
                  cases as with
                  | nil =>
                      have ha0 : a ≠ 0 := by intro h; subst h; simp at hlast
                      simp [fpTrim, ha0]
                  | cons d ds =>
                      have hlast' : (d :: ds).getLast? ≠ some 0 := by rwa [List.getLast?_cons_cons] at hlast
                      change (if (fpTrim (d :: ds)).isEmpty && (a == 0) then [] else a :: fpTrim (d :: ds)) = a :: d :: ds
                      rw [ih hlast']; rfl
            exact htr_id (c :: gs) hfn.2

theorem mem_allMonicDeg (p k : Nat) (hp : 1 < p) (f : FpPoly) :
    f ∈ allMonicDeg p k ↔ IsNorm p f ∧ f.length = k + 1 ∧ fpLead f = 1 := by
  unfold allMonicDeg
  simp only [List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have ⟨hgn, hgl⟩ := (mem_allPolysBelow p (by omega) k g).mp hg
    have hlen : (g ++ List.replicate (k - g.length) 0 ++ [1]).length = k + 1 := by
      simp; omega
    have hlast : (g ++ List.replicate (k - g.length) 0 ++ [1]).getLast? = some 1 := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil 1 [])]; rfl
    refine ⟨⟨?_, by rw [hlast]; simp⟩, hlen, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · rcases List.mem_append.mp h1 with h3 | h4
        · exact hgn.1 a h3
        · rw [List.mem_replicate] at h4; rw [h4.2]; omega
      · simp only [List.mem_singleton] at h2; subst h2; exact hp
    · rw [fpLead_eq_getLast (by simp)]
      have := List.getLast?_eq_some_getLast (l := g ++ List.replicate (k - g.length) 0 ++ [1]) (by simp)
      rw [hlast] at this; injection this with h; exact h.symm
  · rintro ⟨hfn, hfl, hlead⟩
    let g := fpTrim (f.take k)
    have hgn : IsNorm p g := isNorm_fpTrim (fun a ha => hfn.1 a (List.mem_of_mem_take ha))
    have hgl : g.length ≤ k := by
      have htr : ∀ x : FpPoly, (fpTrim x).length ≤ x.length := by
        intro x; induction x with
        | nil => simp [fpTrim]
        | cons a as ih => simp only [fpTrim]; split <;> simp <;> omega
      exact le_trans (htr _) (List.length_take_le k f)
    refine ⟨g, (mem_allPolysBelow p (by omega) k g).mpr ⟨hgn, hgl⟩, ?_⟩
    have : NeZero p := ⟨by omega⟩
    have hnorm_lhs : IsNorm p (g ++ List.replicate (k - g.length) 0 ++ [1]) := by
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · rcases List.mem_append.mp h1 with h3 | h4
          · exact hgn.1 a h3
          · rw [List.mem_replicate] at h4; rw [h4.2]; omega
        · simp at h2; subst h2; exact hp
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil 1 [])]; simp
    apply isNorm_eq_of_toPoly_eq hnorm_lhs hfn
    ext i
    rw [toPoly_coeff, toPoly_coeff]
    have hpad_len : (g ++ List.replicate (k - g.length) 0).length = k := by simp; omega
    by_cases hik : i < k
    · have h1 : ((g ++ List.replicate (k - g.length) 0 ++ [1]).getD i 0 : Nat) = g.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
        by_cases hig : i < g.length
        · rw [List.getElem?_append_left hig, List.getD_eq_getElem?_getD]
        · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
          simp [show i - g.length < k - g.length by omega, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by omega : g.length ≤ i)]
      rw [h1, ← toPoly_coeff, show toPoly p g = toPoly p (f.take k) from toPoly_fpTrim p _, toPoly_coeff]
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik]
    · by_cases hieq : i = k
      · subst i
        have h1 : (g ++ List.replicate (k - g.length) 0 ++ [1]).getD k 0 = 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpad_len]), hpad_len, Nat.sub_self]
          rfl
        have h2 : f.getD k 0 = 1 := by
          have hfne : f ≠ [] := by intro h; rw [h] at hfl; simp at hfl
          rw [← hlead, fpLead_eq_getLast hfne, List.getLast_eq_getElem]
          simp [List.getD_eq_getElem?_getD, hfl]
        rw [h1, h2]
      · have h1 : (g ++ List.replicate (k - g.length) 0 ++ [1]).getD i 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
        have h2 : f.getD i 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [h1, h2]

/-- Over `𝔽_p`, there exists a monic irreducible polynomial of any degree `k ≥ 1`. -/
theorem exists_monic_irreducible_zmod (p k : Nat) [Fact p.Prime] (hk : 1 ≤ k) :
    ∃ q : (ZMod p)[X], q.Monic ∧ q.natDegree = k ∧ Irreducible q := by
  have hp : p.Prime := Fact.out
  let K := GaloisField p k
  rcases IsCyclic.exists_generator (α := Kˣ) with ⟨g, hg⟩
  let α : K := (g : K)
  have halg : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  let q := minpoly (ZMod p) α
  have hqmon : q.Monic := minpoly.monic halg
  have hqirr : Irreducible q := minpoly.irreducible halg
  have htop : Algebra.adjoin (ZMod p) {α} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · let ux : Kˣ := Units.mk0 x hx
      rcases Subgroup.mem_zpowers_iff.mp (hg ux) with ⟨m, hm⟩
      have hmem : (g : K) ∈ Algebra.adjoin (ZMod p) {α} := Algebra.subset_adjoin rfl
      have hpos : ∃ n : ℕ, g ^ n = ux := by
        have hord : 0 < orderOf g := orderOf_pos g
        refine ⟨(m % (orderOf g : ℤ)).toNat, ?_⟩
        have hmod : (m % (orderOf g : ℤ)) ≥ 0 := Int.emod_nonneg m (by omega)
        have : g ^ (m % (orderOf g : ℤ)).toNat = g ^ (m % (orderOf g : ℤ)) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hmod]
        rw [this, zpow_mod_orderOf, hm]
      rcases hpos with ⟨n, hn⟩
      have hxn : x = α ^ n := by
        have := congr_arg (fun u : Kˣ => (u : K)) hn
        simpa [ux, α] using this.symm
      rw [hxn]
      exact pow_mem hmem n
  have hdeg : q.natDegree = k := by
    -- `AdjoinRoot q ≃ₐ[ZMod p] K` via `liftHom`
    let f_alg : AdjoinRoot q →ₐ[ZMod p] K := AdjoinRoot.liftAlgHom q (Algebra.ofId (ZMod p) K) α (minpoly.aeval (ZMod p) α)
    have hsurj : Function.Surjective f_alg := by
      intro x
      have hx : x ∈ Algebra.adjoin (ZMod p) {α} := by rw [htop]; trivial
      rcases Algebra.adjoin_singleton_eq_range_aeval (ZMod p) α ▸ hx with ⟨r, rfl⟩
      refine ⟨AdjoinRoot.mk q r, ?_⟩
      change AdjoinRoot.liftAlgHom q (Algebra.ofId (ZMod p) K) α (minpoly.aeval (ZMod p) α) (AdjoinRoot.mk q r) = aeval α r
      exact AdjoinRoot.liftAlgHom_mk ..
    have : Fact (Irreducible q) := ⟨hqirr⟩
    have hinj : Function.Injective f_alg := RingHom.injective f_alg.toRingHom
    let e : AdjoinRoot q ≃ K := Equiv.ofBijective f_alg ⟨hinj, hsurj⟩
    rcases card_adjoinRoot_zmod p q hqirr.ne_zero with ⟨hft, hcard1⟩
    letI : Fintype (AdjoinRoot q) := hft
    letI : Fintype K := Fintype.ofFinite K
    have hcard2 : Fintype.card K = p ^ k := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k (by omega)
    have hcard_eq : p ^ q.natDegree = p ^ k := by
      rw [← hcard1, Fintype.card_congr e, hcard2]
    exact Nat.pow_right_injective hp.one_lt hcard_eq
  exact ⟨q, hqmon, hdeg, hqirr⟩

theorem findIrredFp_spec (p k : Nat) [Fact p.Prime] (hk : 1 ≤ k) :
    ∃ f, findIrredFp p k = some f ∧ IsNorm p f ∧ f.length = k + 1 ∧
      (toPoly p f).Monic ∧ (toPoly p f).natDegree = k ∧ Irreducible (toPoly p f) := by
  have hp : p.Prime := Fact.out
  rcases exists_monic_irreducible_zmod p k hk with ⟨q, hqmon, hqdeg, hqirr⟩
  let fq : FpPoly := (List.range (k + 1)).map fun i => (q.coeff i).val
  have hfq_poly : toPoly p fq = q := by
    ext i
    rw [toPoly_coeff]
    by_cases hi : i < k + 1
    · simp [fq, List.getD_eq_getElem?_getD, hi]
    · have hgt : q.natDegree < i := by omega
      have hnone : fq[i]? = none := List.getElem?_eq_none (by simp [fq]; omega)
      rw [List.getD_eq_getElem?_getD, hnone]
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  have hfq_norm : IsNorm p fq := by
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [fq, List.mem_map, List.mem_range] at ha
      rcases ha with ⟨i, _, rfl⟩
      exact ZMod.val_lt _
    · have hlast : fq.getLast? = some ((q.coeff k).val) := by
        have hne : fq ≠ [] := by simp [fq]
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
        simp [fq]
      rw [hlast]
      have hck : q.coeff k = 1 := by rw [← hqdeg]; exact hqmon
      rw [hck, ZMod.val_one]
      simp
  have hfq_lead : fpLead fq = 1 := by
    have hne : fq ≠ [] := by simp [fq]
    rw [fpLead_eq_getLast hne, List.getLast_eq_getElem]
    simp only [fq, List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem_map,
      List.getElem_range]
    have hck : q.coeff k = 1 := by rw [← hqdeg]; exact hqmon
    rw [hck, ZMod.val_one]
  have hfq_mem : fq ∈ allMonicDeg p k :=
    (mem_allMonicDeg p k hp.one_lt fq).mpr ⟨hfq_norm, by simp [fq], hfq_lead⟩
  have hfq_irred : isIrredFp p fq = true :=
    (isIrredFp_iff p fq).mpr ⟨hfq_poly ▸ hqmon, hfq_poly ▸ hqirr⟩
  cases hfind : findIrredFp p k with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind fq hfq_mem
      exact hnone hfq_irred
  | some f =>
      have hfmem := List.mem_of_find?_eq_some hfind
      have hfirr_b := List.find?_some hfind
      have ⟨hfn, hfl, _⟩ := (mem_allMonicDeg p k hp.one_lt f).mp hfmem
      have ⟨hfmon, hfirr⟩ := (isIrredFp_iff p f).mp hfirr_b
      have hfne : f ≠ [] := by intro h; rw [h] at hfl; simp at hfl
      have hfdeg : (toPoly p f).natDegree = k := by
        rw [isNorm_natDegree hfn hfne, hfl]; omega
      exact ⟨f, rfl, hfn, hfl, hfmon, hfdeg, hfirr⟩

/-! ## Correctness of `evalRingTerm`, `evalRingForm`, `checkFinField`, `checkAllFinFieldsUpTo` -/

theorem evalRingTerm_spec (p : Nat) [Fact p.Prime] (modPoly : FpPoly)
    (hmod : IsNorm p modPoly) (hmod_ne : modPoly ≠ [])
    (env : List FpPoly) (henv : ∀ a ∈ env, IsNorm p a ∧ a.length < modPoly.length)
    (t : RingTerm) :
    IsNorm p (evalRingTerm p modPoly env t) ∧
    (evalRingTerm p modPoly env t).length < modPoly.length ∧
    AdjoinRoot.mk (toPoly p modPoly) (toPoly p (evalRingTerm p modPoly env t)) =
      t.evalK (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p (env.getD i []))) := by
  have hp : p.Prime := Fact.out
  have hmne : toPoly p modPoly ≠ 0 := isNorm_toPoly_ne_zero hmod hmod_ne
  have hmnorm : fpNorm p modPoly = modPoly :=
    isNorm_eq_of_toPoly_eq (isNorm_fpNorm hp.pos modPoly) hmod (toPoly_fpNorm p modPoly)
  induction t with
  | var i =>
      simp only [evalRingTerm, RingTerm.evalK]
      by_cases hi : i < env.length
      · have hget : env.getD i [] ∈ env := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          exact List.getElem_mem hi
        exact ⟨(henv _ hget).1, (henv _ hget).2, trivial⟩
      · have hget : env.getD i [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hget]
        exact ⟨⟨by simp, by simp⟩, List.length_pos_of_ne_nil hmod_ne, trivial⟩
  | zero =>
      simp only [evalRingTerm, RingTerm.evalK, toPoly, map_zero]
      exact ⟨⟨by simp, by simp⟩, List.length_pos_of_ne_nil hmod_ne, trivial⟩
  | one =>
      simp only [evalRingTerm, RingTerm.evalK]
      have hspec := fpMod_spec p [1] modPoly hmne
      rw [hmnorm] at hspec
      refine ⟨hspec.1, hspec.2.1, ?_⟩
      rw [hspec.2.2]
      have h1 : toPoly p [1] = 1 := by simp [toPoly]
      rw [h1]
      have heq : AdjoinRoot.mk (toPoly p modPoly) (1 % toPoly p modPoly) = AdjoinRoot.mk (toPoly p modPoly) 1 := by
        rw [AdjoinRoot.mk_eq_mk]
        have hdiv := EuclideanDomain.div_add_mod (1 : (ZMod p)[X]) (toPoly p modPoly)
        exact ⟨-(1 / toPoly p modPoly), by linear_combination hdiv⟩
      rw [heq, map_one]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [evalRingTerm, RingTerm.evalK]
      have hlen : (fpAdd p (evalRingTerm p modPoly env t₁) (evalRingTerm p modPoly env t₂)).length < modPoly.length := by
        have hraw : ∀ x y : FpPoly, (fpAddRaw p x y).length ≤ max x.length y.length := by
          intro x; induction x with
          | nil => intro y; simp [fpAddRaw]
          | cons a as ih => intro y; cases y with | nil => simp [fpAddRaw] | cons b bs => simp [fpAddRaw]; have := ih bs; omega
        have htr : ∀ x : FpPoly, (fpTrim x).length ≤ x.length := by
          intro x; induction x with
          | nil => simp [fpTrim]
          | cons a as ih => simp only [fpTrim]; split <;> simp <;> omega
        have hle := le_trans (htr (fpAddRaw p (evalRingTerm p modPoly env t₁) (evalRingTerm p modPoly env t₂)))
          (hraw (evalRingTerm p modPoly env t₁) (evalRingTerm p modPoly env t₂))
        have h1 := ih₁.2.1; have h2 := ih₂.2.1
        change (fpTrim (fpAddRaw p (evalRingTerm p modPoly env t₁) (evalRingTerm p modPoly env t₂))).length < modPoly.length
        omega
      refine ⟨isNorm_fpAdd hp.pos ih₁.1 ih₂.1, hlen, ?_⟩
      rw [toPoly_fpAdd, map_add, ih₁.2.2, ih₂.2.2]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [evalRingTerm, RingTerm.evalK]
      have hspec := fpMod_spec p (fpMul p (evalRingTerm p modPoly env t₁) (evalRingTerm p modPoly env t₂)) modPoly hmne
      rw [hmnorm] at hspec
      refine ⟨hspec.1, hspec.2.1, ?_⟩
      rw [hspec.2.2, toPoly_fpMul]
      have heq : AdjoinRoot.mk (toPoly p modPoly)
          (toPoly p (evalRingTerm p modPoly env t₁) * toPoly p (evalRingTerm p modPoly env t₂) % toPoly p modPoly) =
          AdjoinRoot.mk (toPoly p modPoly)
          (toPoly p (evalRingTerm p modPoly env t₁) * toPoly p (evalRingTerm p modPoly env t₂)) := by
        rw [AdjoinRoot.mk_eq_mk]
        have hdiv := EuclideanDomain.div_add_mod
          (toPoly p (evalRingTerm p modPoly env t₁) * toPoly p (evalRingTerm p modPoly env t₂))
          (toPoly p modPoly)
        exact ⟨-(toPoly p (evalRingTerm p modPoly env t₁) * toPoly p (evalRingTerm p modPoly env t₂) / toPoly p modPoly),
          by linear_combination hdiv⟩
      rw [heq, map_mul, ih₁.2.2, ih₂.2.2]
  | neg t ih =>
      simp only [evalRingTerm, RingTerm.evalK]
      have hlen : (fpNeg p (evalRingTerm p modPoly env t)).length < modPoly.length := by
        have htr : ∀ x : FpPoly, (fpTrim x).length ≤ x.length := by
          intro x; induction x with
          | nil => simp [fpTrim]
          | cons a as ih => simp only [fpTrim]; split <;> simp <;> omega
        have hmap : (List.map (fun a => (p - a % p) % p) (evalRingTerm p modPoly env t)).length =
            (evalRingTerm p modPoly env t).length := List.length_map ..
        have hle := le_trans (htr _) (le_of_eq hmap)
        exact lt_of_le_of_lt hle ih.2.1
      refine ⟨isNorm_fpNeg hp.pos _, hlen, ?_⟩
      rw [toPoly_fpNeg, map_neg, ih.2.2]

theorem evalRingForm_iff (p k : Nat) [Fact p.Prime] (hk : 1 ≤ k)
    (modPoly : FpPoly) (hmod : IsNorm p modPoly) (hmod_len : modPoly.length = k + 1)
    (hirr : Irreducible (toPoly p modPoly)) :
    ∀ (φ : RingForm) (env : List FpPoly),
      (∀ a ∈ env, IsNorm p a ∧ a.length ≤ k) →
      (evalRingForm p modPoly (allPolysBelow p k) env φ = true ↔
        φ.eval (K := AdjoinRoot (toPoly p modPoly))
          (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p (env.getD i [])))) := by
  have hp : p.Prime := Fact.out
  have hmod_ne : modPoly ≠ [] := by intro h; rw [h] at hmod_len; simp at hmod_len
  have hmne : toPoly p modPoly ≠ 0 := isNorm_toPoly_ne_zero hmod hmod_ne
  have hmdeg : (toPoly p modPoly).natDegree = k := by rw [isNorm_natDegree hmod hmod_ne, hmod_len]; omega
  intro φ
  induction φ with
  | bot => intro _ _; simp [evalRingForm, RingForm.eval]
  | top => intro _ _; simp [evalRingForm, RingForm.eval]
  | eq t₁ t₂ =>
      intro env henv
      have henv' : ∀ a ∈ env, IsNorm p a ∧ a.length < modPoly.length := fun a ha =>
        ⟨(henv a ha).1, by have := (henv a ha).2; omega⟩
      have h1 := evalRingTerm_spec p modPoly hmod hmod_ne env henv' t₁
      have h2 := evalRingTerm_spec p modPoly hmod hmod_ne env henv' t₂
      simp only [evalRingForm, RingForm.eval, beq_iff_eq, ← h1.2.2, ← h2.2.2]
      constructor
      · intro h; rw [h]
      · intro hmk
        have hdvd : toPoly p modPoly ∣
            toPoly p (evalRingTerm p modPoly env t₁) - toPoly p (evalRingTerm p modPoly env t₂) := by
          rcases AdjoinRoot.mk_eq_mk.mp hmk with ⟨q, hq⟩
          exact ⟨q, hq⟩
        have hzero : toPoly p (evalRingTerm p modPoly env t₁) - toPoly p (evalRingTerm p modPoly env t₂) = 0 := by
          by_contra hne
          have hle := natDegree_le_of_dvd hdvd hne
          have hlt1 : (toPoly p (evalRingTerm p modPoly env t₁)).natDegree < k := by
            by_cases h0 : evalRingTerm p modPoly env t₁ = []
            · rw [h0]; simp [toPoly]; omega
            · rw [isNorm_natDegree h1.1 h0]; omega
          have hlt2 : (toPoly p (evalRingTerm p modPoly env t₂)).natDegree < k := by
            by_cases h0 : evalRingTerm p modPoly env t₂ = []
            · rw [h0]; simp [toPoly]; omega
            · rw [isNorm_natDegree h2.1 h0]; omega
          have hsub_lt : (toPoly p (evalRingTerm p modPoly env t₁) - toPoly p (evalRingTerm p modPoly env t₂)).natDegree < k :=
            lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hlt1 hlt2)
          omega
        exact isNorm_eq_of_toPoly_eq h1.1 h2.1 (sub_eq_zero.mp hzero)
  | not φ ih =>
      intro env henv
      simp only [evalRingForm, RingForm.eval, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      exact not_congr (ih env henv)
  | and φ ψ ih₁ ih₂ =>
      intro env henv
      simp only [evalRingForm, RingForm.eval, Bool.and_eq_true]
      exact and_congr (ih₁ env henv) (ih₂ env henv)
  | or φ ψ ih₁ ih₂ =>
      intro env henv
      simp only [evalRingForm, RingForm.eval, Bool.or_eq_true]
      exact or_congr (ih₁ env henv) (ih₂ env henv)
  | ex φ ih =>
      intro env henv
      simp only [evalRingForm, RingForm.eval, List.any_eq_true]
      constructor
      · rintro ⟨a, ha, hsat⟩
        have ⟨han, hal⟩ := (mem_allPolysBelow p hp.pos k a).mp ha
        have henv' : ∀ x ∈ a :: env, IsNorm p x ∧ x.length ≤ k := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ⟨han, hal⟩; exact henv x hx'
        have h := (ih (a :: env) henv').mp hsat
        refine ⟨AdjoinRoot.mk (toPoly p modPoly) (toPoly p a), ?_⟩
        have hfun : (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p ((a :: env).getD i []))) =
            consEnv (AdjoinRoot.mk (toPoly p modPoly) (toPoly p a))
              (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p (env.getD i []))) := by
          funext i; cases i <;> rfl
        exact hfun ▸ h
      · rintro ⟨x, hsat⟩
        rcases AdjoinRoot.mk_surjective x with ⟨g, rfl⟩
        let r := g % toPoly p modPoly
        let raw : FpPoly := (List.range k).map fun i => (r.coeff i).val
        let a : FpPoly := fpTrim raw
        have ha_poly : toPoly p a = r := by
          rw [toPoly_fpTrim]
          ext i
          rw [toPoly_coeff]
          by_cases hi : i < k
          · simp [raw, List.getD_eq_getElem?_getD, hi]
          · have hlt : r.degree < (toPoly p modPoly).degree := Polynomial.degree_mod_lt g hmne
            have hr0 : r.coeff i = 0 := by
              by_cases hr : r = 0
              · simp [hr]
              · rw [degree_eq_natDegree hr, degree_eq_natDegree hmne, hmdeg] at hlt
                have : r.natDegree < k := WithBot.coe_lt_coe.mp hlt
                exact coeff_eq_zero_of_natDegree_lt (by omega)
            have hnone : raw[i]? = none := List.getElem?_eq_none (by simp [raw]; omega)
            rw [List.getD_eq_getElem?_getD, hnone]
            simp [hr0]
        have ha_norm : IsNorm p a := isNorm_fpTrim (by
          intro c hc; simp only [raw, List.mem_map, List.mem_range] at hc
          rcases hc with ⟨i, _, rfl⟩; exact ZMod.val_lt _)
        have ha_len : a.length ≤ k := by
          have htr : ∀ x : FpPoly, (fpTrim x).length ≤ x.length := by
            intro x; induction x with
            | nil => simp [fpTrim]
            | cons b bs ih => simp only [fpTrim]; split <;> simp <;> omega
          exact le_trans (htr _) (by simp [raw])
        have ha_mem : a ∈ allPolysBelow p k := (mem_allPolysBelow p hp.pos k a).mpr ⟨ha_norm, ha_len⟩
        have hmk_eq : AdjoinRoot.mk (toPoly p modPoly) (toPoly p a) = AdjoinRoot.mk (toPoly p modPoly) g := by
          rw [ha_poly, AdjoinRoot.mk_eq_mk]
          have hdiv := EuclideanDomain.div_add_mod g (toPoly p modPoly)
          exact ⟨-(g / toPoly p modPoly), by linear_combination hdiv⟩
        have henv' : ∀ z ∈ a :: env, IsNorm p z ∧ z.length ≤ k := by
          intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact ⟨ha_norm, ha_len⟩; exact henv z hz'
        refine ⟨a, ha_mem, (ih (a :: env) henv').mpr ?_⟩
        have hfun : (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p ((a :: env).getD i []))) =
            consEnv (AdjoinRoot.mk (toPoly p modPoly) g)
              (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p (env.getD i []))) := by
          funext i; cases i <;> simp [consEnv, hmk_eq]
        exact hfun ▸ hsat
  | all φ ih =>
      intro env henv
      simp only [evalRingForm, RingForm.eval, List.all_eq_true]
      constructor
      · intro hall x
        rcases AdjoinRoot.mk_surjective x with ⟨g, rfl⟩
        let r := g % toPoly p modPoly
        let raw : FpPoly := (List.range k).map fun i => (r.coeff i).val
        let a : FpPoly := fpTrim raw
        have ha_poly : toPoly p a = r := by
          rw [toPoly_fpTrim]
          ext i
          rw [toPoly_coeff]
          by_cases hi : i < k
          · simp [raw, List.getD_eq_getElem?_getD, hi]
          · have hlt : r.degree < (toPoly p modPoly).degree := Polynomial.degree_mod_lt g hmne
            have hr0 : r.coeff i = 0 := by
              by_cases hr : r = 0
              · simp [hr]
              · rw [degree_eq_natDegree hr, degree_eq_natDegree hmne, hmdeg] at hlt
                have : r.natDegree < k := WithBot.coe_lt_coe.mp hlt
                exact coeff_eq_zero_of_natDegree_lt (by omega)
            have hnone : raw[i]? = none := List.getElem?_eq_none (by simp [raw]; omega)
            rw [List.getD_eq_getElem?_getD, hnone]
            simp [hr0]
        have ha_norm : IsNorm p a := isNorm_fpTrim (by
          intro c hc; simp only [raw, List.mem_map, List.mem_range] at hc
          rcases hc with ⟨i, _, rfl⟩; exact ZMod.val_lt _)
        have ha_len : a.length ≤ k := by
          have htr : ∀ x : FpPoly, (fpTrim x).length ≤ x.length := by
            intro x; induction x with
            | nil => simp [fpTrim]
            | cons b bs ih => simp only [fpTrim]; split <;> simp <;> omega
          exact le_trans (htr _) (by simp [raw])
        have ha_mem : a ∈ allPolysBelow p k := (mem_allPolysBelow p hp.pos k a).mpr ⟨ha_norm, ha_len⟩
        have hmk_eq : AdjoinRoot.mk (toPoly p modPoly) (toPoly p a) = AdjoinRoot.mk (toPoly p modPoly) g := by
          rw [ha_poly, AdjoinRoot.mk_eq_mk]
          have hdiv := EuclideanDomain.div_add_mod g (toPoly p modPoly)
          exact ⟨-(g / toPoly p modPoly), by linear_combination hdiv⟩
        have henv' : ∀ z ∈ a :: env, IsNorm p z ∧ z.length ≤ k := by
          intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact ⟨ha_norm, ha_len⟩; exact henv z hz'
        have h := (ih (a :: env) henv').mp (hall a ha_mem)
        have hfun : (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p ((a :: env).getD i []))) =
            consEnv (AdjoinRoot.mk (toPoly p modPoly) g)
              (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p (env.getD i []))) := by
          funext i; cases i <;> simp [consEnv, hmk_eq]
        exact hfun ▸ h
      · intro hall a ha
        have ⟨han, hal⟩ := (mem_allPolysBelow p hp.pos k a).mp ha
        have henv' : ∀ z ∈ a :: env, IsNorm p z ∧ z.length ≤ k := by
          intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact ⟨han, hal⟩; exact henv z hz'
        apply (ih (a :: env) henv').mpr
        have hfun : (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p ((a :: env).getD i []))) =
            consEnv (AdjoinRoot.mk (toPoly p modPoly) (toPoly p a))
              (fun i => AdjoinRoot.mk (toPoly p modPoly) (toPoly p (env.getD i []))) := by
          funext i; cases i <;> rfl
        exact hfun ▸ hall (AdjoinRoot.mk (toPoly p modPoly) (toPoly p a))

/-- `checkFinField p k φ = true` iff `φ` holds in every finite field of cardinality `p ^ k`. -/
theorem checkFinField_iff (p k : Nat) [Fact p.Prime] (hk : 1 ≤ k) (φ : RingForm) :
    checkFinField p k φ = true ↔
      ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ k → φ.eval (K := K) (fun _ => 0) := by
  rcases findIrredFp_spec p k hk with ⟨modPoly, hfind, hnorm, hlen, _, hdeg, hirr⟩
  unfold checkFinField
  rw [hfind]
  dsimp only
  rw [evalRingForm_iff p k hk modPoly hnorm hlen hirr φ [] (by simp)]
  have : Fact (Irreducible (toPoly p modPoly)) := ⟨hirr⟩
  let K₀ := AdjoinRoot (toPoly p modPoly)
  rcases card_adjoinRoot_zmod p (toPoly p modPoly) hirr.ne_zero with ⟨hft, hcard₀⟩
  letI : Fintype K₀ := hft
  rw [hdeg] at hcard₀
  have hzero : (fun i : Nat => AdjoinRoot.mk (toPoly p modPoly) (toPoly p (([] : List FpPoly).getD i []))) =
      (fun _ => (0 : K₀)) := by
    funext i; simp [toPoly]
  rw [hzero]
  constructor
  · intro h0 K _ _ hcard
    let e : K₀ ≃+* K := FiniteField.ringEquivOfCardEq (hcard₀.trans hcard.symm)
    have hfun : (fun _ : Nat => e (0 : K₀)) = (fun _ => (0 : K)) := by funext _; simp
    exact hfun ▸ (RingForm.eval_map e (fun _ => (0 : K₀)) φ).mpr h0
  · intro hall
    exact hall K₀ hcard₀

/-- `checkAllFinFieldsUpTo bound φ = true` iff `φ` holds in every finite field of cardinality `≤ bound`. -/
theorem checkAllFinFieldsUpTo_iff (bound : Nat) (φ : RingForm) :
    checkAllFinFieldsUpTo bound φ = true ↔
      ∀ (K : Type) [Field K] [Fintype K], Fintype.card K ≤ bound → φ.eval (K := K) (fun _ => 0) := by
  unfold checkAllFinFieldsUpTo
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro hall K _ _ hle
    rcases FiniteField.card K (ringChar K) with ⟨k, hp, hcard⟩
    have : Fact (ringChar K).Prime := ⟨hp⟩
    have hq : primePower? (Fintype.card K) = some (ringChar K, (k : Nat)) :=
      (primePower?_spec _ _ _).mpr ⟨hp, k.pos, hcard⟩
    have h := hall (Fintype.card K) (by omega)
    rw [hq] at h
    exact (checkFinField_iff (ringChar K) (k : Nat) k.pos φ).mp h K hcard
  · intro hall q hq
    cases hpp : primePower? q with
    | none => rfl
    | some pk =>
        rcases pk with ⟨p, k⟩
        have ⟨hp, hk, hqeq⟩ := (primePower?_spec q p k).mp hpp
        have : Fact p.Prime := ⟨hp⟩
        exact (checkFinField_iff p k hk φ).mpr fun K _ _ hcard =>
          hall K (by omega)

end

end FODecide.FinFields
