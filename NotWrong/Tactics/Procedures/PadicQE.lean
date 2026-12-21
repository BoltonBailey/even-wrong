/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.PadicBall

/-!
# `p`-adic Fields — Effective Field Quantifier Elimination (`elimExK`, `elimAllK`, `decidePas`)

Eliminates `∃ x_0 ∈ ℚ_[p]` from any quantifier-free `PasForm` by strong induction on
`d = max_{f ∈ φ} deg_{x_0}(f)` using Cohen's dichotomy (`cohen_dichotomy`), `uPrem` degree
reduction (`redFormModH`), `padic_const_ball`, and `padic_hensel_ball`.

Finally, `decidePas p φ := evalClosedQF p (elimAllZ (elimAllK p φ))` decides any closed
`PasForm` over `ℚ_[p]` as a 100% computable, structurally recursive Lean function.
-/

@[expose] public section

namespace FODecide.Padic

/-! ### Section 1: Plugging `x_0 := 0`, Constant-Polynomial Residue Pruning, and Modular Inverse -/

/-- Constant-folding boolean combinators for fast kernel reduction. -/
def simpNot : PasForm → PasForm
  | .falsum => PasForm.tru
  | .imp .falsum .falsum => .falsum
  | φ => PasForm.not φ

def simpAnd : PasForm → PasForm → PasForm
  | .falsum, _ => .falsum
  | _, .falsum => .falsum
  | .imp .falsum .falsum, ψ => ψ
  | φ, .imp .falsum .falsum => φ
  | φ, ψ => PasForm.and φ ψ

def simpOr : PasForm → PasForm → PasForm
  | .falsum, ψ => ψ
  | φ, .falsum => φ
  | .imp .falsum .falsum, _ => PasForm.tru
  | _, .imp .falsum .falsum => PasForm.tru
  | φ, ψ => PasForm.or φ ψ

def simpBigAnd : List PasForm → PasForm
  | [] => PasForm.tru
  | φ :: tl => simpAnd φ (simpBigAnd tl)

def simpBigOr : List PasForm → PasForm
  | [] => .falsum
  | φ :: tl => simpOr φ (simpBigOr tl)

section SimpCombProofs

variable {p : ℕ} [Fact p.Prime]

theorem eval_simpNot (φ : PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (simpNot φ).eval ρ ν ↔ ¬ φ.eval ρ ν := by
  unfold simpNot; split <;> simp [PasForm.eval]

theorem eval_simpAnd (φ ψ : PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (simpAnd φ ψ).eval ρ ν ↔ φ.eval ρ ν ∧ ψ.eval ρ ν := by
  unfold simpAnd; split <;> simp [PasForm.eval]

theorem eval_simpOr (φ ψ : PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (simpOr φ ψ).eval ρ ν ↔ φ.eval ρ ν ∨ ψ.eval ρ ν := by
  unfold simpOr; split <;> simp [PasForm.eval]

theorem eval_simpBigAnd (l : List PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (simpBigAnd l).eval ρ ν ↔ ∀ φ ∈ l, φ.eval ρ ν := by
  induction l with
  | nil => simp [simpBigAnd]
  | cons φ tl ih => simp [simpBigAnd, eval_simpAnd, ih]

theorem eval_simpBigOr (l : List PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (simpBigOr l).eval ρ ν ↔ ∃ φ ∈ l, φ.eval ρ ν := by
  induction l with
  | nil => simp [simpBigOr, PasForm.eval]
  | cons φ tl ih => simp [simpBigOr, eval_simpOr, ih]

end SimpCombProofs

theorem simpAnd_isQF {φ ψ : PasForm} (h1 : φ.isQF) (h2 : ψ.isQF) : (simpAnd φ ψ).isQF := by
  unfold simpAnd; split <;> simp [PasForm.and, PasForm.not, PasForm.isQF, h1, h2]

theorem simpOr_isQF {φ ψ : PasForm} (h1 : φ.isQF) (h2 : ψ.isQF) : (simpOr φ ψ).isQF := by
  unfold simpOr; split <;> simp [PasForm.or, PasForm.not, PasForm.tru, PasForm.isQF, h1, h2]

theorem simpBigAnd_isQF {l : List PasForm} (h : ∀ φ ∈ l, φ.isQF) : (simpBigAnd l).isQF := by
  induction l with
  | nil => simp [simpBigAnd, PasForm.tru, PasForm.isQF]
  | cons φ tl ih => exact simpAnd_isQF (h φ (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem simpBigOr_isQF {l : List PasForm} (h : ∀ φ ∈ l, φ.isQF) : (simpBigOr l).isQF := by
  induction l with
  | nil => simp [simpBigOr, PasForm.isQF]
  | cons φ tl ih => exact simpOr_isQF (h φ (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem simpAnd_isKFree {φ ψ : PasForm} (h1 : φ.isKFree) (h2 : ψ.isKFree) : (simpAnd φ ψ).isKFree := by
  unfold simpAnd; split <;> simp [PasForm.and, PasForm.not, PasForm.isKFree, h1, h2]

theorem simpOr_isKFree {φ ψ : PasForm} (h1 : φ.isKFree) (h2 : ψ.isKFree) : (simpOr φ ψ).isKFree := by
  unfold simpOr; split <;> simp [PasForm.or, PasForm.not, PasForm.tru, PasForm.isKFree, h1, h2]

theorem simpBigAnd_isKFree {l : List PasForm} (h : ∀ φ ∈ l, φ.isKFree) : (simpBigAnd l).isKFree := by
  induction l with
  | nil => simp [simpBigAnd, PasForm.tru, PasForm.isKFree]
  | cons φ tl ih => exact simpAnd_isKFree (h φ (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem simpBigOr_isKFree {l : List PasForm} (h : ∀ φ ∈ l, φ.isKFree) : (simpBigOr l).isKFree := by
  induction l with
  | nil => simp [simpBigOr, PasForm.isKFree]
  | cons φ tl ih => exact simpOr_isKFree (h φ (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- Substitute `x_0 := 0` into a `PPoly` (dropping variable `0`). -/
def ppolyAt0 (f : PPoly) : PPoly := (toUPoly f).getD 0 []

def vtermAt0 : VTerm → VTerm
  | .const c => .const c
  | .vvar i => .vvar i
  | .valOf f => .valOf (ppolyAt0 f)
  | .add t1 t2 => .add (vtermAt0 t1) (vtermAt0 t2)
  | .neg t => .neg (vtermAt0 t)
  | .smul c t => .smul c (vtermAt0 t)

def atomAt0 : PasAtom → PasAtom
  | .eq0 f => .eq0 (ppolyAt0 f)
  | .vle t1 t2 => .vle (vtermAt0 t1) (vtermAt0 t2)
  | .vdvd d t => .vdvd d (vtermAt0 t)
  | .acEq m f a => .acEq m (ppolyAt0 f) a

def formAt0 : PasForm → PasForm
  | .atom a => .atom (atomAt0 a)
  | .falsum => .falsum
  | .imp φ ψ => .imp (formAt0 φ) (formAt0 ψ)
  | .exK φ => .exK φ
  | .exZ φ => .exZ (formAt0 φ)

theorem formAt0_isQF {φ : PasForm} (hqf : φ.isQF) : (formAt0 φ).isQF := by
  induction φ with
  | atom _ | falsum => simp [formAt0, PasForm.isQF]
  | imp _ _ ih1 ih2 => exact ⟨ih1 hqf.1, ih2 hqf.2⟩
  | exK _ | exZ _ => simp [PasForm.isQF] at hqf

theorem formAt0_isKFree {φ : PasForm} (hk : φ.isKFree) : (formAt0 φ).isKFree := by
  induction φ with
  | atom _ | falsum => simp [formAt0, PasForm.isKFree]
  | imp _ _ ih1 ih2 => exact ⟨ih1 hk.1, ih2 hk.2⟩
  | exZ _ ih => exact ih hk
  | exK _ => simp [PasForm.isKFree] at hk

theorem evalPPoly_ppolyAt0 {R : Type*} [CommRing R] (f : PPoly) (ρ : ℕ → R) :
    evalPPoly (ppolyAt0 f) ρ = evalPPoly f (PasForm.consEnv 0 ρ) := by
  rw [← uEval_toUPoly]
  unfold ppolyAt0
  cases h : toUPoly f with
  | nil => simp [uEval, evalPPoly]
  | cons c tl => simp [uEval]

theorem evalPPoly_const_x0 {R : Type*} [CommRing R] (f : PPoly)
    (hlen : (toUPoly f).length ≤ 1) (x : R) (ρ : ℕ → R) :
    evalPPoly f (PasForm.consEnv x ρ) = evalPPoly (ppolyAt0 f) ρ := by
  rw [← uEval_toUPoly]
  unfold ppolyAt0
  cases h : toUPoly f with
  | nil => simp [uEval, evalPPoly]
  | cons c tl =>
    rw [h] at hlen
    have htl : tl = [] := List.eq_nil_of_length_eq_zero (by
      have h1 : (c :: tl).length = tl.length + 1 := rfl
      omega)
    subst htl; simp [uEval]

theorem eval_formAt0 {p : ℕ} [Fact p.Prime] (φ : PasForm) (hqf : φ.isQF)
    (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (formAt0 φ).eval ρ ν ↔ φ.eval (PasForm.consEnv 0 ρ) ν := by
  have hv : ∀ t : VTerm, evalVTerm (p := p) ρ ν (vtermAt0 t) =
      evalVTerm (p := p) (PasForm.consEnv 0 ρ) ν t := by
    intro t; induction t with
    | const _ | vvar _ => rfl
    | valOf f => simp [vtermAt0, evalVTerm, evalPPoly_ppolyAt0]
    | add _ _ ih1 ih2 => simp [vtermAt0, evalVTerm, ih1, ih2]
    | neg _ ih => simp [vtermAt0, evalVTerm, ih]
    | smul _ _ ih => simp [vtermAt0, evalVTerm, ih]
  induction φ with
  | falsum => rfl
  | imp _ _ ih1 ih2 => simp [formAt0, PasForm.eval, ih1 hqf.1, ih2 hqf.2]
  | exK _ | exZ _ => simp [PasForm.isQF] at hqf
  | atom a =>
    cases a <;> simp [formAt0, atomAt0, PasForm.eval, evalPasAtom, evalPPoly_ppolyAt0, hv]

theorem eval_formAt0_of_deg0 {p : ℕ} [Fact p.Prime] (φ : PasForm) (hqf : φ.isQF)
    (hdeg : ∀ f ∈ φ.polys, (toUPoly f).length ≤ 1) (x : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (formAt0 φ).eval ρ ν ↔ φ.eval (PasForm.consEnv x ρ) ν := by
  have hv : ∀ t : VTerm, (∀ f ∈ t.polys, (toUPoly f).length ≤ 1) →
      evalVTerm (p := p) ρ ν (vtermAt0 t) = evalVTerm (p := p) (PasForm.consEnv x ρ) ν t := by
    intro t ht; induction t with
    | const _ | vvar _ => rfl
    | valOf f =>
      simp [vtermAt0, evalVTerm, evalPPoly_const_x0 f (ht f (by simp [VTerm.polys]))]
    | add _ _ ih1 ih2 =>
      simp [vtermAt0, evalVTerm,
        ih1 (fun f hf => ht f (by simp [VTerm.polys, hf])),
        ih2 (fun f hf => ht f (by simp [VTerm.polys, hf]))]
    | neg _ ih => simp [vtermAt0, evalVTerm, ih ht]
    | smul _ _ ih => simp [vtermAt0, evalVTerm, ih ht]
  induction φ with
  | falsum => rfl
  | imp _ _ ih1 ih2 =>
    simp [formAt0, PasForm.eval,
      ih1 hqf.1 (fun f hf => hdeg f (by simp [PasForm.polys, hf])),
      ih2 hqf.2 (fun f hf => hdeg f (by simp [PasForm.polys, hf]))]
  | exK _ | exZ _ => simp [PasForm.isQF] at hqf
  | atom a =>
    cases a with
    | eq0 f =>
      simp [formAt0, atomAt0, PasForm.eval, evalPasAtom,
        evalPPoly_const_x0 f (hdeg f (by simp [PasForm.polys, PasAtom.polys]))]
    | vle t1 t2 =>
      simp [formAt0, atomAt0, PasForm.eval, evalPasAtom,
        hv t1 (fun f hf => hdeg f (by simp [PasForm.polys, PasAtom.polys, hf])),
        hv t2 (fun f hf => hdeg f (by simp [PasForm.polys, PasAtom.polys, hf]))]
    | vdvd d t =>
      simp [formAt0, atomAt0, PasForm.eval, evalPasAtom,
        hv t (fun f hf => hdeg f (by simp [PasForm.polys, PasAtom.polys, hf]))]
    | acEq m f a =>
      simp [formAt0, atomAt0, PasForm.eval, evalPasAtom,
        evalPPoly_const_x0 f (hdeg f (by simp [PasForm.polys, PasAtom.polys]))]

/-- Modular inverse of a unit `b` modulo `p ^ m` (computable search in `[0, p^m)`). -/
def modInv (p m b : ℕ) : ℕ :=
  let N := p ^ m
  match (List.range N).find? (fun x => (b * x) % N == 1 % N) with
  | some x => x
  | none => 0

theorem modInv_spec {p : ℕ} [Fact p.Prime] (m b : ℕ) (hb : b ∈ unitsMod p m) :
    (b : ZMod (p ^ m)) * (modInv p m b : ZMod (p ^ m)) = 1 := by
  have hp : p.Prime := Fact.out
  by_cases hm0 : m = 0
  · subst hm0
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  · have hb_mem : b < p ^ m ∧ b % p ≠ 0 := by
      simp [unitsMod, hm0, List.mem_filter, List.mem_range] at hb
      exact hb
    have hcop : Nat.Coprime b (p ^ m) :=
      Nat.Coprime.pow_right m (hp.coprime_iff_not_dvd.2 (fun h => hb_mem.2 (Nat.mod_eq_zero_of_dvd h))).symm
    have hunit : IsUnit (b : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime b (p ^ m)).2 hcop
    obtain ⟨u, hu⟩ := hunit
    set x := (u⁻¹ : (ZMod (p ^ m))ˣ).val.val
    have hx_lt : x < p ^ m := ZMod.val_lt _
    have hbx : (b : ZMod (p ^ m)) * (x : ZMod (p ^ m)) = 1 := by
      rw [← hu, ZMod.natCast_zmod_val]; exact Units.mul_inv u
    have hbx_mod : (b * x) % p ^ m = 1 % p ^ m := by
      have h1 : ((b * x : ℕ) : ZMod (p ^ m)) = ((1 : ℕ) : ZMod (p ^ m)) := by
        push_cast; exact hbx
      have hmod_eq : ∀ n : ℕ, ((n % p ^ m : ℕ) : ZMod (p ^ m)) = (n : ZMod (p ^ m)) := by
        intro n
        have hdiv := Nat.div_add_mod n (p ^ m)
        have hcast : (n : ZMod (p ^ m)) = ((p ^ m * (n / p ^ m) + n % p ^ m : ℕ) : ZMod (p ^ m)) := by
          rw [hdiv]
        rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [← hmod_eq (b * x), ← hmod_eq 1] at h1
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (pow_pos hp.pos m)),
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (pow_pos hp.pos m))] at hv
      exact hv
    unfold modInv
    cases hfind : (List.range (p ^ m)).find? (fun y => (b * y) % p ^ m == 1 % p ^ m) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.1 hfind x (List.mem_range.2 hx_lt)
      simp [hbx_mod] at hnone
    | some y =>
      have hy := List.find?_some hfind
      have hyeq : (b * y) % p ^ m = 1 % p ^ m := beq_iff_eq.1 hy
      have hmod_eq : ∀ n : ℕ, ((n % p ^ m : ℕ) : ZMod (p ^ m)) = (n : ZMod (p ^ m)) := by
        intro n
        have hdiv := Nat.div_add_mod n (p ^ m)
        have hcast : (n : ZMod (p ^ m)) = ((p ^ m * (n / p ^ m) + n % p ^ m : ℕ) : ZMod (p ^ m)) := by
          rw [hdiv]
        rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      have : ((b * y : ℕ) : ZMod (p ^ m)) = ((1 : ℕ) : ZMod (p ^ m)) := by
        rw [← hmod_eq (b * y), hyeq, hmod_eq 1]
      dsimp only
      rw [hfind]
      simpa using this

/-- Check whether a `PPoly` is syntactically constant (all monomials have all-zero exponents). -/
def isConstPPoly (f : PPoly) : Bool :=
  f.all fun m => m.2.all (· == 0)

theorem evalPPoly_of_isConstPPoly {R : Type*} [CommRing R] (f : PPoly)
    (hc : isConstPPoly f = true) (ρ : ℕ → R) :
    evalPPoly f ρ = (evalPPoly0 f : R) := by
  induction f with
  | nil => simp [evalPPoly, evalPPoly0]
  | cons m tl ih =>
    rcases m with ⟨c, es⟩
    simp only [isConstPPoly, List.all_cons, Bool.and_eq_true] at hc
    simp only [evalPPoly, evalPPoly0, hc.1, ↓reduceIte, Int.cast_add, ih hc.2]
    congr 1
    have hes : ∀ (ρ' : ℕ → R), evalExps es ρ' = 1 := by
      have h1 := hc.1
      clear hc
      induction es with
      | nil => intro _; simp [evalExps]
      | cons e es' ihe =>
        intro ρ'
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h1
        rw [evalExps, h1.1, pow_zero, one_mul]; exact ihe h1.2 _
    rw [hes ρ, mul_one]

/-- Candidate residues in `[0, p^R)` for `c_k = p^{-M} * a * p^{k * γ}` mod `p^R`.
    When `a` is syntactically constant, only the exact precomputed residues are emitted!
    When `isMin = true`, `c_k` is a unit so `δ = 0`! -/
def candResidues (p R : ℕ) (isMin : Bool) (a : PPoly) : List ℕ :=
  if isConstPPoly a then
    let c := evalPPoly0 a
    if c == 0 then if isMin then [] else [0]
    else if isMin then [padicACIntComp p R c]
    else 0 :: (List.range R).map fun δ => (p ^ δ * padicACIntComp p (R - δ) c) % p ^ R
  else
    if isMin then unitsMod p R
    else List.range (p ^ R)

theorem mem_candResidues {p : ℕ} [Fact p.Prime] (R : ℕ) (hR : 1 ≤ R) (isMin : Bool) (a : PPoly)
    (ρ : ℕ → ℚ_[p]) (γ M : ℤ)
    (hge : evalPPoly a ρ = 0 ∨ M ≤ (evalPPoly a ρ).valuation + (k : ℤ) * γ)
    (hmin : isMin = true → evalPPoly a ρ ≠ 0 ∧ (evalPPoly a ρ).valuation + (k : ℤ) * γ = M)
    (coeff : ℤ_[p])
    (hcoeff : ((coeff : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ (-M) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)) :
    ∃ r ∈ candResidues p R isMin a, PadicInt.toZModPow R coeff = (r : ZMod (p ^ R)) := by
  have hp : p.Prime := Fact.out
  set r0 := (PadicInt.toZModPow R coeff).val
  have hr0_lt : r0 < p ^ R := ZMod.val_lt _
  have hr0_eq : PadicInt.toZModPow R coeff = (r0 : ZMod (p ^ R)) := (ZMod.natCast_zmod_val _).symm
  unfold candResidues
  by_cases hc : isConstPPoly a = true
  · simp only [hc, ↓reduceIte]
    have ha_eq : evalPPoly a ρ = (evalPPoly0 a : ℚ_[p]) := evalPPoly_of_isConstPPoly a hc ρ
    by_cases hc0 : evalPPoly0 a = 0
    · simp only [hc0, beq_self_eq_true, ↓reduceIte]
      have ha0 : evalPPoly a ρ = 0 := by rw [ha_eq, hc0, Int.cast_zero]
      cases isMin
      · refine ⟨0, by simp, ?_⟩
        rw [Nat.cast_zero, padic_toZModPow_eq_zero_iff]; left; rw [hcoeff, ha0, mul_zero, zero_mul]
      · exact absurd ha0 (hmin rfl).1
    · have hcf : (evalPPoly0 a == 0) = false := by simp [hc0]
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have ha_ne : evalPPoly a ρ ≠ 0 := by rw [ha_eq]; exact Int.cast_ne_zero.2 hc0
      have hc_eq : ((coeff : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ ((k : ℤ) * γ - M) * evalPPoly a ρ := by
        rw [hcoeff]
        calc (p : ℚ_[p]) ^ (-M) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)
            = ((p : ℚ_[p]) ^ (-M) * (p : ℚ_[p]) ^ ((k : ℤ) * γ)) * evalPPoly a ρ := by ring
          _ = (p : ℚ_[p]) ^ (-M + (k : ℤ) * γ) * evalPPoly a ρ := by rw [← zpow_add₀ padic_p_ne_zero]
          _ = (p : ℚ_[p]) ^ ((k : ℤ) * γ - M) * evalPPoly a ρ := by congr 2; ring
      have hc_ne : ((coeff : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        rw [hc_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) ha_ne
      have hc_val : ((coeff : ℤ_[p]) : ℚ_[p]).valuation = (k : ℤ) * γ - M + (evalPPoly a ρ).valuation := by
        rw [hc_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) ha_ne, padic_valuation_p_zpow]
      cases isMin
      · by_cases hbig : (R : ℤ) ≤ ((coeff : ℤ_[p]) : ℚ_[p]).valuation
        · refine ⟨0, by simp, ?_⟩
          rw [Nat.cast_zero, padic_toZModPow_eq_zero_iff]; exact Or.inr hbig
        · have hge' := hge.resolve_left ha_ne
          have hnn : 0 ≤ ((coeff : ℤ_[p]) : ℚ_[p]).valuation := by omega
          set δ := ((coeff : ℤ_[p]) : ℚ_[p]).valuation.toNat
          have hδ_lt : δ < R := by omega
          have hδ_eq : (δ : ℤ) = ((coeff : ℤ_[p]) : ℚ_[p]).valuation := Int.toNat_of_nonneg hnn
          set r := (p ^ δ * padicACIntComp p (R - δ) (evalPPoly0 a)) % p ^ R
          refine ⟨r, List.mem_cons_of_mem _ (List.mem_map.2 ⟨δ, List.mem_range.2 hδ_lt, rfl⟩), ?_⟩
          have hmod_eq : (r : ZMod (p ^ R)) =
              ((p ^ δ * padicACIntComp p (R - δ) (evalPPoly0 a) : ℕ) : ZMod (p ^ R)) := by
            have hdiv := Nat.div_add_mod (p ^ δ * padicACIntComp p (R - δ) (evalPPoly0 a)) (p ^ R)
            have hcast : ((p ^ δ * padicACIntComp p (R - δ) (evalPPoly0 a) : ℕ) : ZMod (p ^ R)) =
                ((p ^ R * ((p ^ δ * padicACIntComp p (R - δ) (evalPPoly0 a)) / p ^ R) + r : ℕ) : ZMod (p ^ R)) := by
              rw [hdiv]
            rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
          rw [hmod_eq, ← sub_eq_zero, ← map_natCast (PadicInt.toZModPow R), ← map_sub,
            padic_toZModPow_eq_zero_iff]
          have htarget_ac : padicAC p (R - δ) ((coeff : ℤ_[p]) : ℚ_[p]) =
              (padicACIntComp p (R - δ) (evalPPoly0 a) : ZMod (p ^ (R - δ))) := by
            rw [hc_eq, padicAC_p_zpow_mul (R - δ) _ ha_ne, ha_eq, padicACIntComp_eq (R - δ) _ hc0]
          have hunit_ne : ((padicACIntComp p (R - δ) (evalPPoly0 a) : ℕ) : ℚ_[p]) ≠ 0 := by
            intro h0
            have hnat0 : padicACIntComp p (R - δ) (evalPPoly0 a) = 0 := Nat.cast_eq_zero.1 h0
            have hnot := padicAC_not_dvd_p (p := p) (m := R - δ) (by omega) (Int.cast_ne_zero.2 hc0)
            rw [← padicACIntComp_eq (R - δ) _ hc0, hnat0, Nat.cast_zero, ZMod.val_zero] at hnot
            exact hnot (dvd_zero p)
          have hunit_val : ((padicACIntComp p (R - δ) (evalPPoly0 a) : ℕ) : ℚ_[p]).valuation = 0 := by
            apply padic_valuation_natCast_of_not_dvd
            intro hdvd
            have hnot := padicAC_not_dvd_p (p := p) (m := R - δ) (by omega) (Int.cast_ne_zero.2 hc0)
            rw [← padicACIntComp_eq (R - δ) _ hc0] at hnot
            have hlt : padicACIntComp p (R - δ) (evalPPoly0 a) < p ^ (R - δ) := by
              unfold padicACIntComp; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
              have hpm_pos : (0 : ℤ) < ((p ^ (R - δ) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos _
              have := Int.emod_lt_of_pos (evalPPoly0 a / ((p ^ padicValNatAux p (evalPPoly0 a).natAbs
                (evalPPoly0 a).natAbs : ℕ) : ℤ)) hpm_pos
              omega
            rw [ZMod.val_natCast_of_lt hlt] at hnot; exact hnot hdvd
          set rhsQ : ℚ_[p] := ((p ^ δ * padicACIntComp p (R - δ) (evalPPoly0 a) : ℕ) : ℚ_[p])
          have hrhs_fac : rhsQ = (p : ℚ_[p]) ^ (δ : ℤ) * ((padicACIntComp p (R - δ) (evalPPoly0 a) : ℕ) : ℚ_[p]) := by
            simp only [rhsQ, Nat.cast_mul, Nat.cast_pow, zpow_natCast]
          have hrhs_ne : rhsQ ≠ 0 := by
            rw [hrhs_fac]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hunit_ne
          have hrhs_val : rhsQ.valuation = (δ : ℤ) := by
            rw [hrhs_fac, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hunit_ne,
              padic_valuation_p_zpow, hunit_val, add_zero]
          have hrhs_ac : padicAC p (R - δ) rhsQ = (padicACIntComp p (R - δ) (evalPPoly0 a) : ZMod (p ^ (R - δ))) := by
            rw [hrhs_fac, padicAC_p_zpow_mul (R - δ) δ hunit_ne]
            have hu : padicUnit ((padicACIntComp p (R - δ) (evalPPoly0 a) : ℕ) : ℚ_[p]) =
                ((padicACIntComp p (R - δ) (evalPPoly0 a) : ℕ) : ℤ_[p]) := by
              apply Subtype.ext
              simp only [padicUnit, hunit_ne, ↓reduceDIte, hunit_val, neg_zero, zpow_zero, mul_one]; rfl
            rw [padicAC, hu, map_natCast]
          have hdiff := (padicAC_eq_iff (p := p) (m := R - δ) hc_ne hrhs_ne (by omega)).1
            (htarget_ac.trans hrhs_ac.symm)
          rcases hdiff with h0 | hval
          · left; simpa [rhsQ] using h0
          · right
            change (R : ℤ) ≤ (((coeff : ℤ_[p]) : ℚ_[p]) - rhsQ).valuation
            omega
      · have hval0 : ((coeff : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
          have := (hmin rfl).2; omega
        refine ⟨padicACIntComp p R (evalPPoly0 a), by simp, ?_⟩
        have hu : padicUnit ((coeff : ℤ_[p]) : ℚ_[p]) = coeff := by
          apply Subtype.ext
          simp only [padicUnit, hc_ne, ↓reduceDIte, hval0, neg_zero, zpow_zero, mul_one]
        have hac : PadicInt.toZModPow R coeff = padicAC p R ((coeff : ℤ_[p]) : ℚ_[p]) := by
          rw [padicAC, hu]
        rw [hac, hc_eq, padicAC_p_zpow_mul R _ ha_ne, ha_eq, padicACIntComp_eq R _ hc0]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    cases isMin
    · exact ⟨r0, List.mem_range.2 hr0_lt, hr0_eq⟩
    · have ⟨ha_ne, hmeq⟩ := hmin rfl
      have hc_eq : ((coeff : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ ((k : ℤ) * γ - M) * evalPPoly a ρ := by
        rw [hcoeff]
        calc (p : ℚ_[p]) ^ (-M) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)
            = ((p : ℚ_[p]) ^ (-M) * (p : ℚ_[p]) ^ ((k : ℤ) * γ)) * evalPPoly a ρ := by ring
          _ = (p : ℚ_[p]) ^ (-M + (k : ℤ) * γ) * evalPPoly a ρ := by rw [← zpow_add₀ padic_p_ne_zero]
          _ = (p : ℚ_[p]) ^ ((k : ℤ) * γ - M) * evalPPoly a ρ := by congr 2; ring
      have hc_ne : ((coeff : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        rw [hc_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) ha_ne
      have hval0 : ((coeff : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
        rw [hc_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) ha_ne, padic_valuation_p_zpow]
        omega
      have hu : padicUnit ((coeff : ℤ_[p]) : ℚ_[p]) = coeff := by
        apply Subtype.ext
        simp only [padicUnit, hc_ne, ↓reduceDIte, hval0, neg_zero, zpow_zero, mul_one]
      have hac : PadicInt.toZModPow R coeff = padicAC p R ((coeff : ℤ_[p]) : ℚ_[p]) := by
        rw [padicAC, hu]
      obtain ⟨b, hb_mem, hb_eq⟩ := exists_mem_unitsMod R ((coeff : ℤ_[p]) : ℚ_[p]) hc_ne
      exact ⟨b, hb_mem, hac.trans hb_eq⟩

/-! ### Section 2: Rescaled-Polynomial Mode Assignment & Ball-Level Elimination -/

/-- For a polynomial `f` at `(c, γ)`: either identically `0` (`zero`),
    or nonzero with minimum-valuation Hasse index `k0` and concrete residues `cs` mod `p^R`. -/
inductive RescaleMode
  | zero
  | nonzero (k0 : ℕ) (cs : List ℕ)
  deriving Repr

/-- Enumerate all candidate `RescaleMode`s for a `PUPoly` `u` at precision `R`. -/
def listProduct {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss =>
    let rest := listProduct xss
    xs.flatMap fun x => rest.map fun r => x :: r

theorem mem_listProduct {α : Type*} :
    ∀ (ls : List (List α)) (xs : List α),
      xs ∈ listProduct ls ↔ List.Forall₂ (fun x l => x ∈ l) xs ls := by
  intro ls
  induction ls with
  | nil => intro xs; cases xs <;> simp [listProduct]
  | cons l tls ih =>
    intro xs
    simp only [listProduct, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, r, hr, rfl⟩
      exact List.Forall₂.cons hx ((ih r).1 hr)
    · intro h
      cases h with
      | cons hx htl => exact ⟨_, hx, _, (ih _).2 htl, rfl⟩

def candModesFor (p R : ℕ) (u : PUPoly) : List RescaleMode :=
  .zero :: (List.range u.length).flatMap fun k0 =>
    let coeffLists := (List.range u.length).map fun k =>
      candResidues p R (k == k0) (ofUPoly (uHasseDeriv k u))
    (listProduct coeffLists).map fun cs => .nonzero k0 cs

/-- `VTerm` for `M = v(f^{[k0]}(c)) + k0 * γ` (where `γ = vvar 0`). -/
def minValTerm (u : PUPoly) (k0 : ℕ) : VTerm :=
  VTerm.add (.valOf (ofUPoly (uHasseDeriv k0 u))) (.smul (k0 : ℤ) (.vvar 0))

/-- `PasForm` (in `c = x_0, γ = y_0`) asserting that `u` satisfies `RescaleMode` at precision `R`. -/
def modeCond (p R : ℕ) (u : PUPoly) : RescaleMode → PasForm
  | .zero =>
    simpBigAnd ((List.range u.length).map fun k => .atom (.eq0 (ofUPoly (uHasseDeriv k u))))
  | .nonzero k0 cs =>
    let M := minValTerm u k0
    simpAnd (PasForm.not (.atom (.eq0 (ofUPoly (uHasseDeriv k0 u)))))
      (simpBigAnd ((List.range u.length).map fun k =>
        coeffCondAt p R (ofUPoly (uHasseDeriv k u)) k M (cs.getD k 0)))

theorem modeCond_isQF (p R : ℕ) (u : PUPoly) (md : RescaleMode) : (modeCond p R u md).isQF := by
  cases md with
  | zero =>
    apply simpBigAnd_isQF
    intro φ hφ; rcases List.mem_map.1 hφ with ⟨k, _, rfl⟩; simp [PasForm.isQF]
  | nonzero k0 cs =>
    apply simpAnd_isQF
    · simp [PasForm.not, PasForm.isQF]
    · apply simpBigAnd_isQF
      intro φ hφ; rcases List.mem_map.1 hφ with ⟨k, _, rfl⟩; exact coeffCondAt_isQF _ _ _ _ _ _

/-- Check concretely whether `cs` (mod `p^R`) has a Hensel root in `B(u0, p^{-R0})`
    with derivative bound `C` and precision `m`. -/
def hasHenselRootInBall (p C m R0 R : ℕ) (cs : List ℕ) (u0 : ℕ) : Bool :=
  let dVal := valMod p R (modPolyDeriv (p ^ R) cs u0)
  let N1 := p ^ (2 * C + m)
  let N0 := p ^ R0
  decide (dVal ≤ C) &&
    (List.range N1).any fun u1 =>
      u1 % N0 == u0 % N0 && decide (2 * C + m ≤ valMod p R (modPolyEval (p ^ R) cs u1))

/-- Check concretely whether `cs` (mod `p^R`) has NO Hensel root in `B(u0, p^{-R0})`
    (every `u1 ≡ u0 (mod p^{R0})` has `valMod(g(u1)) < 2 * C + m`). -/
def isConstInBall (p C m R0 R : ℕ) (cs : List ℕ) (u0 : ℕ) : Bool :=
  let N1 := p ^ (2 * C + m)
  let N0 := p ^ R0
  (List.range N1).all fun u1 =>
    u1 % N0 != u0 % N0 || decide (valMod p R (modPolyEval (p ^ R) cs u1) < 2 * C + m)

/-- Sub-branch 2A: concrete unit `u3 ∈ unitsMod p R` where EVERY nonzero `f ∈ Fs` has
    `valMod p R (g_f(u3)) + m ≤ R`. -/
def concreteUnitBranch (p m R : ℕ) (φ : PasForm) (fModes : List (PPoly × RescaleMode))
    (u3 : ℕ) : PasForm :=
  let allOk := fModes.all fun (_, md) =>
    match md with
    | .zero => true
    | .nonzero _ cs => valMod p R (modPolyEval (p ^ R) cs u3) + m ≤ R
  if !allOk then .falsum
  else
    let specs : List (PPoly × PolySpec) := fModes.map fun (f, md) =>
      match md with
      | .zero => (f, .zero)
      | .nonzero k0 cs =>
        let ev := modPolyEval (p ^ R) cs u3
        let v := valMod p R ev
        let ac := acMod p R m ev
        (f, .valAc (.add (minValTerm (toUPoly f) k0) (.const (v : ℤ))) ac)
    substForm p 1 specs φ

/-- Sub-branch 2B: `u = α_j + t'` near the unique Hensel root `α_j ∈ B(u0, p^{-R0})` of `f_j`
    (with trimmed prefix `fj'` of `toUPoly f_j` having `lc(fj') ≠ 0`).
    For each `f_i ≠ f_j`, we supply the concrete `RescaleMode` of `r_{i,j} = (uPrem (toUPoly f_i) fj').2`
    at precision `R0` and the `ac_m` of `lc(fj')`! -/
def henselNearBranch (p C m R0 R1 R : ℕ) (φ : PasForm)
    (fModes : List (PPoly × RescaleMode))
    (u0 : ℕ) (fj : PPoly) (k0j : ℕ) (csj : List ℕ)
    (fj' : PUPoly) (bLc : ℕ)
    (remModes : List (PPoly × RescaleMode)) : PasForm :=
  let djEv := modPolyDeriv (p ^ R) csj u0
  let djV := valMod p R djEv
  let djAc := acMod p R m djEv
  let Mj := minValTerm (toUPoly fj) k0j
  let lcPoly := ppolyShift (uLeadCoeff fj')
  -- Helper: compute `(zero | valAc vt ac)` of `f_i(c + p^γ * α_j)` from `remModes` and `bLc`:
  let atRootSpec (fi : PPoly) (mdi : RescaleMode) : Option (VTerm × ℕ) :=
    if fi = fj then none
    else
      match mdi with
      | .zero => none
      | .nonzero _ _ =>
        let (kPrem, rU) := uPrem (toUPoly fi) fj'
        match remModes.find? (fun p => p.1 == fi) with
        | some (_, .nonzero k0r csr) =>
          let rEv := modPolyEval (p ^ R0) csr u0
          let rV := valMod p R0 rEv
          let rAc := acMod p R0 m rEv
          let vt := VTerm.add (.add (minValTerm rU k0r) (.const (rV : ℤ)))
            (.smul (-(kPrem : ℤ)) (.valOf lcPoly))
          let ac := (rAc * (modInv p m bLc) ^ kPrem) % p ^ m
          some (vt, ac)
        | _ => none
  -- Check that every non-`fj` nonzero `f_i` has its remainder `r_{i,j}` either zero or const on `B(u0, p^{-R0})`:
  let remOk := fModes.all fun (fi, mdi) =>
    if fi = fj then true
    else match mdi with
    | .zero => true
    | .nonzero _ _ =>
      match remModes.find? (fun p => p.1 == fi) with
      | some (_, .zero) => true
      | some (_, .nonzero _ csr) => valMod p R0 (modPolyEval (p ^ R0) csr u0) + m ≤ R0
      | none => false
  if !remOk then .falsum
  else
    -- Condition on `lc(fj')` and all `remModes`:
    let lcCond := PasForm.atom (.acEq m lcPoly bLc)
    let remConds := fModes.map fun (fi, mdi) =>
      if fi = fj then PasForm.tru
      else match mdi with
      | .zero => PasForm.tru
      | .nonzero _ _ =>
        let rU := (uPrem (toUPoly fi) fj').2
        match remModes.find? (fun p => p.1 == fi) with
        | some (_, rmd) => modeCond p R0 rU rmd
        | none => .falsum
    -- Part 1: `t' = 0` (i.e. `u = α_j`)!
    let specsAt0 : List (PPoly × PolySpec) := fModes.map fun (fi, mdi) =>
      match atRootSpec fi mdi with
      | none => (fi, .zero)
      | some (vt, ac) => (fi, .valAc vt ac)
    let part0 := substForm p 1 specsAt0 φ
    -- Part 2: `t' ≠ 0`, `γ' = v(t') ≥ R1` (new `vvar 0`, so old `γ` is `vvar 1`, old `ν i` is `vvar (i+2)`),
    -- `w = ac_m(t') ∈ unitsMod p m`!
    -- For each other Hensel root `f_i` with `α_i ≠ α_j`, choose how `γ'` compares to `v_ij = v(α_j - α_i)`:
    -- `0` means `v_ij + m ≤ γ'`, `δ ∈ [1, m)` means `γ' = v_ij + δ`, `m` means `γ' = v_ij` (with non-cancellation)!
    let otherHensels := fModes.filter fun (fi, mdi) =>
      fi != fj && match mdi with
      | .nonzero _ csi => hasHenselRootInBall p C m R0 R csi u0
      | .zero => false
    let partNonzero := simpBigOr ((unitsMod p m).map fun w =>
      let choiceLists := otherHensels.map fun _ => List.range (2 * m + 1)
      simpBigOr ((listProduct choiceLists).map fun choices =>
        -- Build conditions on `γ' = vvar 0` and `PolySpec`s for `t' ≠ 0`:
        let pairs := otherHensels.zip choices
        let gammaConds : List PasForm :=
          (.atom (.vle (.const (R1 : ℤ)) (.vvar 0))) ::
          pairs.map fun ((fi, mdi), ch) =>
            match mdi, atRootSpec fi mdi with
            | .nonzero k0i csi, some (vtRoot, acRoot) =>
              let diEv := modPolyDeriv (p ^ R) csi u0
              let diV := valMod p R diEv
              let diAc := acMod p R m diEv
              let Mi := (minValTerm (toUPoly fi) k0i).shiftZ 1
              let v_ij := VTerm.add (vtRoot.shiftZ 1) (.neg (.add Mi (.const (diV : ℤ))))
              let ac_ij := (acRoot * modInv p m diAc) % p ^ m
              if ch == 0 then
                .atom (.vle (.add v_ij (.const (m : ℤ))) (.vvar 0))
              else if ch < m then
                let rhs := VTerm.add v_ij (.const (ch : ℤ))
                simpAnd (.atom (.vle rhs (.vvar 0))) (.atom (.vle (.vvar 0) rhs))
              else if ch == m then
                if (ac_ij + w) % p == 0 then .falsum
                else simpAnd (.atom (.vle v_ij (.vvar 0))) (.atom (.vle (.vvar 0) v_ij))
              else if ch < 2 * m then
                let rhs := VTerm.add (.vvar 0) (.const ((ch - m : ℕ) : ℤ))
                simpAnd (.atom (.vle rhs v_ij)) (.atom (.vle v_ij rhs))
              else
                .atom (.vle (.add (.vvar 0) (.const (m : ℤ))) v_ij)
            | _, _ => PasForm.tru
        let specsT : List (PPoly × PolySpec) := fModes.map fun (fi, mdi) =>
          if fi = fj then
            (fi, .valAc (.add (.add (Mj.shiftZ 1) (.const (djV : ℤ))) (.vvar 0)) ((djAc * w) % p ^ m))
          else match mdi with
          | .zero => (fi, .zero)
          | .nonzero k0i csi =>
            if hasHenselRootInBall p C m R0 R csi u0 then
              let diEv := modPolyDeriv (p ^ R) csi u0
              let diV := valMod p R diEv
              let diAc := acMod p R m diEv
              let Mi := (minValTerm (toUPoly fi) k0i).shiftZ 1
              match atRootSpec fi mdi with
              | none =>
                -- `α_i = α_j`, so `u - α_i = t'`!
                (fi, .valAc (.add (.add Mi (.const (diV : ℤ))) (.vvar 0)) ((diAc * w) % p ^ m))
              | some (vtRoot, acRoot) =>
                let ch := match pairs.find? (fun p => p.1.1 == fi) with
                  | some (_, c) => c | none => 0
                let ac_ij := (acRoot * modInv p m diAc) % p ^ m
                let v_ij := VTerm.add (vtRoot.shiftZ 1) (.neg (.add Mi (.const (diV : ℤ))))
                let (vDiff, acDiff) :=
                  if ch == 0 then (v_ij, ac_ij)
                  else if ch < m then (v_ij, (ac_ij + p ^ ch * w) % p ^ m)
                  else if ch == m then (.vvar 0, (ac_ij + w) % p ^ m)
                  else if ch < 2 * m then (.vvar 0, (w + p ^ (ch - m) * ac_ij) % p ^ m)
                  else (.vvar 0, w)
                (fi, .valAc (.add (.add Mi (.const (diV : ℤ))) vDiff) ((diAc * acDiff) % p ^ m))
            else
              -- `f_i` is const on `B(α_j, p^{-R1})`, so same as at `α_j`!
              match atRootSpec fi mdi with
              | none => (fi, .zero)
              | some (vt, ac) => (fi, .valAc (vt.shiftZ 1) ac)
        elimExZ (simpAnd (simpBigAnd gammaConds) (substForm p 2 specsT φ))))
    -- Also require `f_j` and `fj'` agree (`∀ x, fj(x) = fj'(x)`), i.e., dropped coeffs of `toUPoly fj` are 0!
    let trimDropCond := simpBigAnd
      ((List.range ((toUPoly fj).length - fj'.length)).map fun idx =>
        .atom (.eq0 (ppolyShift ((toUPoly fj).getD (fj'.length + idx) []))))
    simpBigAnd ([lcCond, trimDropCond] ++ remConds ++ [simpOr part0 partNonzero])

theorem concreteUnitBranch_isQF (p m R : ℕ) (φ : PasForm)
    (fModes : List (PPoly × RescaleMode)) (u3 : ℕ) :
    (concreteUnitBranch p m R φ fModes u3).isQF := by
  unfold concreteUnitBranch
  dsimp only
  split_ifs
  · simp [PasForm.isQF]
  · exact substForm_isQF _ _ _ _

theorem henselNearBranch_isQF (p C m R0 R1 R : ℕ) (φ : PasForm)
    (fModes : List (PPoly × RescaleMode)) (u0 : ℕ) (fj : PPoly) (k0j : ℕ) (csj : List ℕ)
    (fj' : PUPoly) (bLc : ℕ) (remModes : List (PPoly × RescaleMode)) :
    (henselNearBranch p C m R0 R1 R φ fModes u0 fj k0j csj fj' bLc remModes).isQF := by
  unfold henselNearBranch
  dsimp only
  split_ifs
  · simp [PasForm.isQF]
  · apply simpBigAnd_isQF
    intro ψ hψ
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hψ
    rcases hψ with ((rfl | rfl) | ⟨⟨fi, mdi⟩, _, rfl⟩) | rfl
    · simp [PasForm.isQF]
    · apply simpBigAnd_isQF
      intro χ hχ; rcases List.mem_map.1 hχ with ⟨idx, _, rfl⟩; simp [PasForm.isQF]
    · split_ifs
      · simp [PasForm.tru, PasForm.isQF]
      · cases mdi with
        | zero => simp [PasForm.tru, PasForm.isQF]
        | nonzero _ _ =>
          cases remModes.find? (fun p => p.1 == fi) with
          | none => simp [PasForm.isQF]
          | some r => exact modeCond_isQF _ _ _ _
    · apply simpOr_isQF (substForm_isQF _ _ _ _)
      apply simpBigOr_isQF
      intro χ hχ; rcases List.mem_map.1 hχ with ⟨w, _, rfl⟩
      apply simpBigOr_isQF
      intro ξ hξ; rcases List.mem_map.1 hξ with ⟨ch, _, rfl⟩
      exact elimExZ_isQF _

/-! ### Section 3: `offCenterCond`, `elimExK`, `elimAllK`, and `decidePas` -/

/-- For a fixed center `c` (represented as `x_0`) and `γ` (represented as `y_0`),
    a quantifier-free `PasForm` equivalent to `∃ u ∈ ℤ_[p]^×, φ(c + p^γ * u)`
    (exact whenever `c` is at least as close to `x` as all roots of `lowPolys`). -/
def offCenterCond (p d : ℕ) (φ : PasForm) : PasForm :=
  let Fs := φ.polys.dedup
  let m := φ.maxAcMod
  let C := D_bound p (d + 1)
  let R0 := C + m
  let R1 := 2 * C + 2 * m
  let R := 3 * C + 3 * m
  let modeLists := Fs.map fun f => (candModesFor p R (toUPoly f)).map fun md => (f, md)
  simpBigOr ((listProduct modeLists).map fun fModes =>
    let conds := simpBigAnd (fModes.map fun (f, md) => modeCond p R (toUPoly f) md)
    -- Sub-branch 2A: concrete unit `u3 ∈ unitsMod p R`
    let branchA := simpBigOr ((unitsMod p R).map fun u3 =>
      concreteUnitBranch p m R φ fModes u3)
    -- Sub-branch 2B: near a Hensel root `α_j` in `B(u0, p^{-R0})`
    let branchB := simpBigOr ((unitsMod p R0).map fun u0 =>
      simpBigOr (fModes.map fun (fj, mdj) =>
        match mdj with
        | .zero => .falsum
        | .nonzero k0j csj =>
          if !hasHenselRootInBall p C m R0 R csj u0 then .falsum
          else
            -- Check every other nonzero `f_i` is either Hensel or const on `B(u0, p^{-R0})`:
            let allClassified := fModes.all fun (_, mdi) =>
              match mdi with
              | .zero => true
              | .nonzero _ csi =>
                hasHenselRootInBall p C m R0 R csi u0 || isConstInBall p C m R0 R csi u0
            if !allClassified then .falsum
            else
              let prefixes := (trimPrefixes (toUPoly fj)).filter (fun u => 2 ≤ u.length)
              simpBigOr (prefixes.map fun fj' =>
                let remLists := fModes.map fun (fi, mdi) =>
                  if fi = fj then [(fi, RescaleMode.zero)]
                  else match mdi with
                  | .zero => [(fi, RescaleMode.zero)]
                  | .nonzero _ _ =>
                    let rU := (uPrem (toUPoly fi) fj').2
                    (candModesFor p R0 rU).map fun rmd => (fi, rmd)
                simpBigOr ((unitsMod p m).map fun bLc =>
                  simpBigOr ((listProduct remLists).map fun remModes =>
                    henselNearBranch p C m R0 R1 R φ fModes u0 fj k0j csj fj' bLc remModes)))))
    simpAnd conds (simpOr branchA branchB))

theorem offCenterCond_isQF (p d : ℕ) (φ : PasForm) : (offCenterCond p d φ).isQF := by
  unfold offCenterCond
  apply simpBigOr_isQF
  intro ψ hψ; rcases List.mem_map.1 hψ with ⟨fModes, _, rfl⟩
  apply simpAnd_isQF
  · apply simpBigAnd_isQF
    intro χ hχ; rcases List.mem_map.1 hχ with ⟨⟨f, md⟩, _, rfl⟩; exact modeCond_isQF _ _ _ _
  · apply simpOr_isQF
    · apply simpBigOr_isQF
      intro χ hχ; rcases List.mem_map.1 hχ with ⟨u3, _, rfl⟩; exact concreteUnitBranch_isQF _ _ _ _ _ _
    · apply simpBigOr_isQF
      intro χ hχ; rcases List.mem_map.1 hχ with ⟨u0, _, rfl⟩
      apply simpBigOr_isQF
      intro ξ hξ; rcases List.mem_map.1 hξ with ⟨⟨fj, mdj⟩, _, rfl⟩
      cases mdj with
      | zero => simp [PasForm.isQF]
      | nonzero k0j csj =>
        dsimp only
        split_ifs
        · simp [PasForm.isQF]
        · simp [PasForm.isQF]
        · apply simpBigOr_isQF
          intro η hη; rcases List.mem_map.1 hη with ⟨fj', _, rfl⟩
          apply simpBigOr_isQF
          intro θ hθ; rcases List.mem_map.1 hθ with ⟨bLc, _, rfl⟩
          apply simpBigOr_isQF
          intro ζ hζ; rcases List.mem_map.1 hζ with ⟨remModes, _, rfl⟩
          exact henselNearBranch_isQF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- All low-degree polynomials (length `≤ d + 1`) whose roots serve as candidate centers:
    trimmed prefixes of length `≥ 2` of all iterated derivatives of `Fs`, plus all `uPrem` remainders
    `r_{i,j}` and their iterated derivatives. -/
def lowPolys (d : ℕ) (Fs : List PPoly) : List PUPoly :=
  let uFs := Fs.map toUPoly
  let derivs := uFs.flatMap fun u =>
    (List.range d).map fun k => uIterDeriv (k + 1) u
  let rems := uFs.flatMap fun ui =>
    uFs.flatMap fun uj =>
      ((trimPrefixes uj).filter (fun h => 2 ≤ h.length)).flatMap fun fj' =>
        let r := (uPrem ui fj').2
        (List.range (d + 1)).map fun k => uIterDeriv k r
  ((derivs ++ rems).flatMap trimPrefixes).filter fun h => 2 ≤ h.length && h.length ≤ d + 1

/-- Eliminate `∃ x_0 ∈ ℚ_[p]` from a quantifier-free `PasForm` `φ` whose polynomials all have
    `(toUPoly f).length ≤ d + 1`. Structurally recursive on `d : ℕ`! -/
def elimExK (p : ℕ) : ℕ → PasForm → PasForm
  | 0, φ => formAt0 φ
  | d + 1, φ =>
    let Fs := φ.polys.dedup
    let centers := lowPolys d Fs
    -- Branch 0: `x = 0`
    let b0 := formAt0 φ
    -- Branch 1: `x = c` is a root of some `h ∈ centers`
    let b1 := simpBigOr (centers.map fun h =>
      let ψh := simpBigAnd
        [ .atom (.eq0 (ofUPoly h))
        , PasForm.not (.atom (.eq0 (ppolyShift (uLeadCoeff h))))
        , redFormModH p h φ ]
      elimExK p d ψh)
    -- Branch 2: `x = c + p^γ * u`, `u ∈ ℤ_[p]^×`
    let offC := offCenterCond p d φ
    -- Sub-branch 2.0: `c = 0`
    let b20 := PasForm.exZ (formAt0 offC)
    -- Sub-branch 2.1: `c` is a root of some `h ∈ centers`
    let b21 := simpBigOr (centers.map fun h =>
      let ψh := simpBigAnd
        [ .atom (.eq0 (ofUPoly h))
        , PasForm.not (.atom (.eq0 (ppolyShift (uLeadCoeff h))))
        , redFormModH p h offC ]
      PasForm.exZ (elimExK p d ψh))
    simpBigOr [b0, b1, b20, b21]

theorem PasForm.isQF_imp_isKFree {φ : PasForm} (h : φ.isQF) : φ.isKFree := by
  induction φ with
  | atom _ | falsum => simp [PasForm.isKFree]
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | exK _ | exZ _ => simp [PasForm.isQF] at h

theorem elimExK_isKFree (p : ℕ) : ∀ (d : ℕ) (φ : PasForm), φ.isQF → (elimExK p d φ).isKFree := by
  intro d
  induction d with
  | zero =>
    intro φ hqf
    exact PasForm.isQF_imp_isKFree (formAt0_isQF hqf)
  | succ d ih =>
    intro φ hqf
    unfold elimExK
    apply simpBigOr_isKFree
    intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · exact PasForm.isQF_imp_isKFree (formAt0_isQF hqf)
    · apply simpBigOr_isKFree
      intro χ hχ; rcases List.mem_map.1 hχ with ⟨h, _, rfl⟩
      apply ih
      apply simpBigAnd_isQF
      intro ξ hξ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
      rcases hξ with rfl | rfl | rfl
      · simp [PasForm.isQF]
      · simp [PasForm.not, PasForm.isQF]
      · exact redFormModH_isQF _ _ _
    · change (formAt0 (offCenterCond p d φ)).isKFree
      exact PasForm.isQF_imp_isKFree (formAt0_isQF (offCenterCond_isQF p d φ))
    · apply simpBigOr_isKFree
      intro χ hχ; rcases List.mem_map.1 hχ with ⟨h, _, rfl⟩
      change (elimExK p d _).isKFree
      apply ih
      apply simpBigAnd_isQF
      intro ξ hξ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
      rcases hξ with rfl | rfl | rfl
      · simp [PasForm.isQF]
      · simp [PasForm.not, PasForm.isQF]
      · exact redFormModH_isQF _ _ _

/-- Eliminate ALL quantifiers (`exK` and `exZ`) bottom-up from any `PasForm`,
    producing a quantifier-free `PasForm`. -/
def elimAll (p : ℕ) : PasForm → PasForm
  | .atom a => .atom a
  | .falsum => .falsum
  | .imp φ ψ => .imp (elimAll p φ) (elimAll p ψ)
  | .exZ φ => elimExZ (elimAll p φ)
  | .exK φ =>
    let body := elimAll p φ
    let d := body.maxPolyLen - 1
    elimAllZ (elimExK p d body)

theorem elimAll_isQF (p : ℕ) (φ : PasForm) : (elimAll p φ).isQF := by
  induction φ with
  | atom _ | falsum => simp [elimAll, PasForm.isQF]
  | imp _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | exZ _ _ => exact elimExZ_isQF _
  | exK _ ih => exact elimAllZ_isQF _ (elimExK_isKFree p _ _ ih)

/-- Computable decision procedure for any closed `PasForm` over `ℚ_[p]`. -/
def decidePas (p : ℕ) (φ : PasForm) : Bool :=
  evalClosedQF p (elimAll p φ)

end FODecide.Padic
