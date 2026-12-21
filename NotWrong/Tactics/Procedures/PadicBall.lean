/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.PadicZQE

/-!
# `p`-adic Fields — Substitution, `uPrem` Degree Reduction, and Ball Elimination

Building blocks for `elimExK`:
1. Variable shifting (`shiftZ`, `shiftK`), polynomial collection (`collectPolys`), degree bound
   (`maxDegX`), and max `acEq` modulus (`maxAcMod`).
2. `PolySpec` and `substForm`: replace every polynomial `f(x_0)` in a QF `PasForm` given its
   zero/nonzero status, valuation `VTerm`, and angular component `ac_m`.
3. `trimPrefixes` and `substModH`: given `h(c) = 0 ∧ lc(h) ≠ 0`, reduce every polynomial in `φ`
   modulo `h` via `uPrem` so all polynomials have length `< h.length`.
4. `coeffCond` & `coeffCond_spec`: express that the rescaled polynomial `g_f` at `(c, γ, M_f)`
   has concrete coefficients `cs_f` modulo `p ^ R`.
-/

@[expose] public section

namespace FODecide.Padic

/-! ### Section 1: Shifting, Polynomial Collection, and Degree/Modulus Bounds -/

def VTerm.shiftZ (k : ℕ) : VTerm → VTerm
  | .const c => .const c
  | .vvar i => .vvar (i + k)
  | .valOf f => .valOf f
  | .add t1 t2 => .add (t1.shiftZ k) (t2.shiftZ k)
  | .neg t => .neg (t.shiftZ k)
  | .smul c t => .smul c (t.shiftZ k)

def PasAtom.shiftZ (k : ℕ) : PasAtom → PasAtom
  | .eq0 f => .eq0 f
  | .vle t1 t2 => .vle (t1.shiftZ k) (t2.shiftZ k)
  | .vdvd d t => .vdvd d (t.shiftZ k)
  | .acEq m f a => .acEq m f a

def PasForm.shiftZ (k : ℕ) : PasForm → PasForm
  | .atom a => .atom (a.shiftZ k)
  | .falsum => .falsum
  | .imp φ ψ => .imp (φ.shiftZ k) (ψ.shiftZ k)
  | .exK φ => .exK (φ.shiftZ k)
  | .exZ φ => .exZ φ

def VTerm.shiftK : VTerm → VTerm
  | .const c => .const c
  | .vvar i => .vvar i
  | .valOf f => .valOf (ppolyShift f)
  | .add t1 t2 => .add t1.shiftK t2.shiftK
  | .neg t => .neg t.shiftK
  | .smul c t => .smul c t.shiftK

def VTerm.polys : VTerm → List PPoly
  | .const _ | .vvar _ => []
  | .valOf f => [f]
  | .add t1 t2 => t1.polys ++ t2.polys
  | .neg t => t.polys
  | .smul _ t => t.polys

def PasAtom.polys : PasAtom → List PPoly
  | .eq0 f => [f]
  | .vle t1 t2 => t1.polys ++ t2.polys
  | .vdvd _ t => t.polys
  | .acEq _ f _ => [f]

def PasForm.polys : PasForm → List PPoly
  | .atom a => a.polys
  | .falsum => []
  | .imp φ ψ => φ.polys ++ ψ.polys
  | .exK _ | .exZ _ => []

def PasAtom.maxAcMod : PasAtom → ℕ
  | .acEq m _ _ => max 1 m
  | _ => 1

def PasForm.maxAcMod : PasForm → ℕ
  | .atom a => a.maxAcMod
  | .falsum => 1
  | .imp φ ψ => max φ.maxAcMod ψ.maxAcMod
  | .exK _ | .exZ _ => 1

/-- Maximum `PUPoly` length of any polynomial in `φ` (so degree ≤ `maxPolyLen φ - 1`). -/
def maxPolyLenList : List PPoly → ℕ
  | [] => 0
  | f :: tl => max (toUPoly f).length (maxPolyLenList tl)

def PasForm.maxPolyLen (φ : PasForm) : ℕ := maxPolyLenList φ.polys

theorem maxPolyLenList_mem {ps : List PPoly} {f : PPoly} (hf : f ∈ ps) :
    (toUPoly f).length ≤ maxPolyLenList ps := by
  induction ps with
  | nil => simp at hf
  | cons a tl ih =>
    rcases List.mem_cons.1 hf with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

theorem PasForm.maxAcMod_pos (φ : PasForm) : 1 ≤ φ.maxAcMod := by
  induction φ with
  | atom a => cases a <;> simp [PasForm.maxAcMod, PasAtom.maxAcMod]
  | falsum | exK _ | exZ _ => simp [PasForm.maxAcMod]
  | imp φ ψ ihφ _ => exact le_trans ihφ (le_max_left _ _)

section ShiftEval

variable {p : ℕ} [Fact p.Prime]

theorem evalVTerm_shiftZ1 (t : VTerm) (ρ : ℕ → ℚ_[p]) (y : ℤ) (ν : ℕ → ℤ) :
    evalVTerm ρ (PasForm.consEnv y ν) (t.shiftZ 1) = evalVTerm ρ ν t := by
  induction t with
  | const _ | valOf _ => rfl
  | vvar i => simp [VTerm.shiftZ, evalVTerm, PasForm.consEnv]
  | add _ _ ih1 ih2 => simp [VTerm.shiftZ, evalVTerm, ih1, ih2]
  | neg _ ih => simp [VTerm.shiftZ, evalVTerm, ih]
  | smul _ _ ih => simp [VTerm.shiftZ, evalVTerm, ih]

theorem evalPasAtom_shiftZ1 (a : PasAtom) (ρ : ℕ → ℚ_[p]) (y : ℤ) (ν : ℕ → ℤ) :
    evalPasAtom ρ (PasForm.consEnv y ν) (a.shiftZ 1) ↔ evalPasAtom ρ ν a := by
  cases a <;> simp [PasAtom.shiftZ, evalPasAtom, evalVTerm_shiftZ1]

theorem eval_shiftZ1 (φ : PasForm) (hqf : φ.isQF) (ρ : ℕ → ℚ_[p]) (y : ℤ) (ν : ℕ → ℤ) :
    (φ.shiftZ 1).eval ρ (PasForm.consEnv y ν) ↔ φ.eval ρ ν := by
  induction φ with
  | atom a => exact evalPasAtom_shiftZ1 a ρ y ν
  | falsum => rfl
  | imp _ _ ih1 ih2 => simp [PasForm.shiftZ, PasForm.eval, ih1 hqf.1, ih2 hqf.2]
  | exK _ | exZ _ => simp [PasForm.isQF] at hqf

theorem evalVTerm_shiftK (t : VTerm) (x : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    evalVTerm (PasForm.consEnv x ρ) ν t.shiftK = evalVTerm ρ ν t := by
  induction t with
  | const _ | vvar _ => rfl
  | valOf f =>
    simp only [VTerm.shiftK, evalVTerm]
    exact congrArg Padic.valuation (evalPPoly_shift f x ρ)
  | add _ _ ih1 ih2 => simp [VTerm.shiftK, evalVTerm, ih1, ih2]
  | neg _ ih => simp [VTerm.shiftK, evalVTerm, ih]
  | smul _ _ ih => simp [VTerm.shiftK, evalVTerm, ih]

end ShiftEval

/-! ### Section 2: `PolySpec` and Uniform Formula Substitution -/

/-- Specification of how a polynomial `f(x_0)` behaves on a branch:
    either identically `0`, or nonzero with valuation `vt` and angular component `ac (mod p^m)`. -/
inductive PolySpec
  | zero
  | valAc (vt : VTerm) (ac : ℕ)
  deriving Repr

/-- Lookup a `PPoly` in an association list. -/
def lookupSpec (specs : List (PPoly × PolySpec)) (f : PPoly) : PolySpec :=
  match specs with
  | [] => .zero
  | (g, s) :: tl => if f = g then s else lookupSpec tl f

def substVTerm (zShift : ℕ) (specs : List (PPoly × PolySpec)) : VTerm → VTerm
  | .const c => .const c
  | .vvar i => .vvar (i + zShift)
  | .valOf f =>
    match lookupSpec specs f with
    | .zero => .const 0
    | .valAc vt _ => vt
  | .add t1 t2 => .add (substVTerm zShift specs t1) (substVTerm zShift specs t2)
  | .neg t => .neg (substVTerm zShift specs t)
  | .smul c t => .smul c (substVTerm zShift specs t)

def substAtom (p zShift : ℕ) (specs : List (PPoly × PolySpec)) : PasAtom → PasForm
  | .eq0 f =>
    match lookupSpec specs f with
    | .zero => PasForm.tru
    | .valAc _ _ => .falsum
  | .vle t1 t2 => .atom (.vle (substVTerm zShift specs t1) (substVTerm zShift specs t2))
  | .vdvd d t => .atom (.vdvd d (substVTerm zShift specs t))
  | .acEq m f a =>
    match lookupSpec specs f with
    | .zero => .falsum
    | .valAc _ ac => if ac % p ^ m == a % p ^ m then PasForm.tru else .falsum

def substForm (p zShift : ℕ) (specs : List (PPoly × PolySpec)) : PasForm → PasForm
  | .atom a => substAtom p zShift specs a
  | .falsum => .falsum
  | .imp φ ψ => .imp (substForm p zShift specs φ) (substForm p zShift specs ψ)
  | .exK _ | .exZ _ => .falsum

theorem substForm_isQF (p zShift : ℕ) (specs : List (PPoly × PolySpec)) (φ : PasForm) :
    (substForm p zShift specs φ).isQF := by
  induction φ with
  | atom a =>
    cases a with
    | eq0 f =>
      simp only [substForm, substAtom]
      cases lookupSpec specs f <;> simp [PasForm.tru, PasForm.isQF]
    | vle _ _ | vdvd _ _ => simp [substForm, substAtom, PasForm.isQF]
    | acEq m f a =>
      simp only [substForm, substAtom]
      cases lookupSpec specs f with
      | zero => simp [PasForm.isQF]
      | valAc _ ac =>
        by_cases h : (ac % p ^ m == a % p ^ m) = true <;> simp [h, PasForm.tru, PasForm.isQF]
  | falsum | exK _ | exZ _ => simp [substForm, PasForm.isQF]
  | imp _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

section SubstProofs

variable {p : ℕ} [Fact p.Prime]

/-- `padicAC` projection from higher precision `M` to lower precision `m ≤ M`. -/
theorem padicAC_mod_of_le {m M : ℕ} (hle : m ≤ M) (z : ℚ_[p]) {a : ℕ}
    (h : padicAC p M z = (a : ZMod (p ^ M))) :
    padicAC p m z = (a : ZMod (p ^ m)) := by
  have hdvd : p ^ m ∣ p ^ M := pow_dvd_pow p hle
  have hcast := PadicInt.cast_toZModPow m M hle (padicUnit z)
  change ZMod.cast (padicAC p M z) = padicAC p m z at hcast
  rw [← hcast, h, ZMod.cast_natCast hdvd]

/-- Soundness of `substForm` when `specs` agrees with `evalPPoly f (consEnv x ρ)` on all `f ∈ φ.polys`. -/
theorem substForm_iff (zShift M : ℕ) (specs : List (PPoly × PolySpec)) (φ : PasForm)
    (hqf : φ.isQF) (hM : φ.maxAcMod ≤ M)
    (x : ℚ_[p]) (ρ ρ' : ℕ → ℚ_[p]) (ν ν' : ℕ → ℤ)
    (hν : ∀ i, ν' (i + zShift) = ν i)
    (hspec : ∀ f ∈ φ.polys,
      match lookupSpec specs f with
      | .zero => evalPPoly f (PasForm.consEnv x ρ) = 0
      | .valAc vt ac =>
          evalPPoly f (PasForm.consEnv x ρ) ≠ 0 ∧
          (evalPPoly f (PasForm.consEnv x ρ)).valuation = evalVTerm ρ' ν' vt ∧
          padicAC p M (evalPPoly f (PasForm.consEnv x ρ)) = (ac : ZMod (p ^ M))) :
    (substForm p zShift specs φ).eval ρ' ν' ↔ φ.eval (PasForm.consEnv x ρ) ν := by
  have hvterm : ∀ t : VTerm, (∀ f ∈ t.polys,
      match lookupSpec specs f with
      | .zero => evalPPoly f (PasForm.consEnv x ρ) = 0
      | .valAc vt ac =>
          evalPPoly f (PasForm.consEnv x ρ) ≠ 0 ∧
          (evalPPoly f (PasForm.consEnv x ρ)).valuation = evalVTerm ρ' ν' vt ∧
          padicAC p M (evalPPoly f (PasForm.consEnv x ρ)) = (ac : ZMod (p ^ M))) →
      evalVTerm ρ' ν' (substVTerm zShift specs t) = evalVTerm (PasForm.consEnv x ρ) ν t := by
    intro t ht
    induction t with
    | const c => rfl
    | vvar i => simp [substVTerm, evalVTerm, hν i]
    | valOf f =>
      have hf := ht f (by simp [VTerm.polys])
      simp only [substVTerm]
      cases h : lookupSpec specs f with
      | zero =>
        rw [h] at hf; simp [evalVTerm, hf]
      | valAc vt ac =>
        rw [h] at hf; simp [evalVTerm, hf.2.1]
    | add t1 t2 ih1 ih2 =>
      simp [substVTerm, evalVTerm,
        ih1 (fun f hf => ht f (by simp [VTerm.polys, hf])),
        ih2 (fun f hf => ht f (by simp [VTerm.polys, hf]))]
    | neg t ih => simp [substVTerm, evalVTerm, ih ht]
    | smul c t ih => simp [substVTerm, evalVTerm, ih ht]
  induction φ with
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
    simp only [PasForm.maxAcMod] at hM
    simp only [substForm, PasForm.eval,
      ihφ hqf.1 (le_trans (le_max_left _ _) hM) (fun f hf => hspec f (by simp [PasForm.polys, hf])),
      ihψ hqf.2 (le_trans (le_max_right _ _) hM) (fun f hf => hspec f (by simp [PasForm.polys, hf]))]
  | exK _ | exZ _ => simp [PasForm.isQF] at hqf
  | atom a =>
    cases a with
    | eq0 f =>
      have hf := hspec f (by simp [PasForm.polys, PasAtom.polys])
      simp only [substForm, substAtom]
      cases h : lookupSpec specs f with
      | zero => rw [h] at hf; simp [PasForm.eval, evalPasAtom, hf]
      | valAc vt ac => rw [h] at hf; simp [PasForm.eval, evalPasAtom, hf.1]
    | vle t1 t2 =>
      have h1 := hvterm t1 (fun f hf => hspec f (by simp [PasForm.polys, PasAtom.polys, hf]))
      have h2 := hvterm t2 (fun f hf => hspec f (by simp [PasForm.polys, PasAtom.polys, hf]))
      simp [substForm, substAtom, PasForm.eval, evalPasAtom, h1, h2]
    | vdvd d t =>
      have h1 := hvterm t (fun f hf => hspec f (by simp [PasForm.polys, PasAtom.polys, hf]))
      simp [substForm, substAtom, PasForm.eval, evalPasAtom, h1]
    | acEq m f a =>
      have hp : p.Prime := Fact.out
      have hm_le : m ≤ M := le_trans (le_max_right 1 m) (by simpa [PasForm.maxAcMod, PasAtom.maxAcMod] using hM)
      have hf := hspec f (by simp [PasForm.polys, PasAtom.polys])
      simp only [substForm, substAtom]
      cases h : lookupSpec specs f with
      | zero => rw [h] at hf; simp [PasForm.eval, evalPasAtom, hf]
      | valAc vt ac =>
        rw [h] at hf
        have hac_m : padicAC p m (evalPPoly f (PasForm.consEnv x ρ)) = (ac : ZMod (p ^ m)) :=
          padicAC_mod_of_le hm_le _ hf.2.2
        have hmod_eq : ∀ n : ℕ, ((n % p ^ m : ℕ) : ZMod (p ^ m)) = (n : ZMod (p ^ m)) := by
          intro n
          have hdiv := Nat.div_add_mod n (p ^ m)
          have hcast : (n : ZMod (p ^ m)) = ((p ^ m * (n / p ^ m) + n % p ^ m : ℕ) : ZMod (p ^ m)) := by
            rw [hdiv]
          rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        by_cases hbeq : (ac % p ^ m == a % p ^ m) = true
        · simp only [hbeq, ↓reduceIte, PasForm.eval_tru, PasForm.eval, evalPasAtom, true_iff]
          have heq : ac % p ^ m = a % p ^ m := beq_iff_eq.1 hbeq
          refine ⟨hf.1, ?_⟩
          rw [hac_m, ← hmod_eq ac, heq, hmod_eq a]
        · simp only [hbeq, Bool.false_eq_true, ↓reduceIte, PasForm.eval, evalPasAtom, false_iff]
          have hne : ac % p ^ m ≠ a % p ^ m := fun heq => hbeq (beq_iff_eq.2 heq)
          rintro ⟨_, heqZ⟩
          rw [hac_m, ← hmod_eq ac, ← hmod_eq a] at heqZ
          have hval := congrArg ZMod.val heqZ
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt ac (pow_pos hp.pos m)),
              ZMod.val_natCast_of_lt (Nat.mod_lt a (pow_pos hp.pos m))] at hval
          exact hne hval

end SubstProofs

/-! ### Section 3: `trimPrefixes` and Degree Reduction Modulo `h(c) = 0` -/

/-- All nonempty prefixes of a `PUPoly` obtained by dropping trailing entries. -/
def trimPrefixesAux : ℕ → PUPoly → List PUPoly
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, h => h :: trimPrefixesAux fuel (uDropLast h)

def trimPrefixes (h : PUPoly) : List PUPoly :=
  trimPrefixesAux h.length h

theorem trimPrefixesAux_len_le (fuel : ℕ) (h : PUPoly) :
    ∀ h' ∈ trimPrefixesAux fuel h, h' ≠ [] ∧ h'.length ≤ h.length := by
  induction fuel generalizing h with
  | zero => intro h' hh'; simp [trimPrefixesAux] at hh'
  | succ fuel ih =>
    cases h with
    | nil => intro h' hh'; simp [trimPrefixesAux] at hh'
    | cons a tl =>
      intro h' hh'
      rcases List.mem_cons.1 hh' with rfl | htl
      · exact ⟨List.cons_ne_nil _ _, le_refl _⟩
      · have h1 := ih (uDropLast (a :: tl)) h' htl
        rw [uDropLast_length] at h1
        exact ⟨h1.1, le_trans h1.2 (Nat.sub_le _ _)⟩

/-- Every nonzero `PUPoly` (under `ρ`) has a prefix `h' ∈ trimPrefixes h` with nonzero leading coeff
    and the same evaluation at all `x`. -/
theorem exists_trimPrefix_lc_ne_zero {R : Type*} [CommRing R] (h : PUPoly) (ρ : ℕ → R)
    (hnz : ∃ x : R, uEval h x ρ ≠ 0) :
    ∃ h' ∈ trimPrefixes h, h' ≠ [] ∧ evalPPoly (uLeadCoeff h') ρ ≠ 0 ∧
      ∀ x : R, uEval h' x ρ = uEval h x ρ := by
  have haux : ∀ (fuel : ℕ) (u : PUPoly), u.length ≤ fuel → (∃ x : R, uEval u x ρ ≠ 0) →
      ∃ h' ∈ trimPrefixesAux fuel u, h' ≠ [] ∧ evalPPoly (uLeadCoeff h') ρ ≠ 0 ∧
        ∀ x : R, uEval h' x ρ = uEval u x ρ := by
    intro fuel
    induction fuel with
    | zero =>
      intro u hlen ⟨x, hx⟩
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu; simp [uEval] at hx
    | succ fuel ih =>
      intro u hlen ⟨x, hx⟩
      cases u with
      | nil => simp [uEval] at hx
      | cons a tl =>
        by_cases hlc : evalPPoly (uLeadCoeff (a :: tl)) ρ = 0
        · have heq : ∀ y : R, uEval (uDropLast (a :: tl)) y ρ = uEval (a :: tl) y ρ := by
            intro y; have := uEval_dropLast (a :: tl) y ρ; rw [hlc, zero_mul, add_zero] at this; exact this.symm
          have hlen' : (uDropLast (a :: tl)).length ≤ fuel := by
            rw [uDropLast_length]
            have hcons : (a :: tl).length = tl.length + 1 := rfl
            omega
          obtain ⟨h', hh'm, hh'ne, hh'lc, hh'ev⟩ := ih (uDropLast (a :: tl)) hlen' ⟨x, by rw [heq x]; exact hx⟩
          exact ⟨h', List.mem_cons_of_mem _ hh'm, hh'ne, hh'lc, fun y => (hh'ev y).trans (heq y)⟩
        · exact ⟨a :: tl, List.mem_cons_self, List.cons_ne_nil _ _, hlc, fun _ => rfl⟩
  exact haux h.length h (le_refl _) hnz

/-- Units modulo `p ^ m`: `{b ∈ [1, p^m) | b % p ≠ 0}` (for `m = 0`, `[0]`). -/
def unitsMod (p m : ℕ) : List ℕ :=
  if m == 0 then [0]
  else (List.range (p ^ m)).filter (fun b => b % p != 0)

/-- Reduce a `VTerm` modulo `h(x_0) = 0` (assuming `lc(h) ≠ 0`), given the list `zeroFs` of
    polynomials known to vanish at `x_0`. -/
def redVTermModH (h : PUPoly) (zeroFs : List PPoly) : VTerm → VTerm
  | .const c => .const c
  | .vvar i => .vvar i
  | .valOf f =>
    let u := toUPoly f
    if u.length < h.length then .valOf f
    else if f ∈ zeroFs then .const 0
    else
      let (k, r) := uPrem u h
      .add (.valOf (ofUPoly r)) (.smul (-(k : ℤ)) (.valOf (ppolyShift (uLeadCoeff h))))
  | .add t1 t2 => .add (redVTermModH h zeroFs t1) (redVTermModH h zeroFs t2)
  | .neg t => .neg (redVTermModH h zeroFs t)
  | .smul c t => .smul c (redVTermModH h zeroFs t)

/-- Split an atom over whether each high-degree polynomial `f` in `fs` has `uPrem f h = 0`. -/
def guardValPolys (h : PUPoly) : List PPoly → List PPoly → PasAtom → PasForm
  | [], zeroFs, .vle t1 t2 => .atom (.vle (redVTermModH h zeroFs t1) (redVTermModH h zeroFs t2))
  | [], zeroFs, .vdvd d t => .atom (.vdvd d (redVTermModH h zeroFs t))
  | [], _, a => .atom a
  | f :: tl, zeroFs, a =>
    let u := toUPoly f
    if u.length < h.length then guardValPolys h tl zeroFs a
    else
      let rPoly := ofUPoly (uPrem u h).2
      PasForm.or
        (PasForm.and (.atom (.eq0 rPoly)) (guardValPolys h tl (f :: zeroFs) a))
        (PasForm.and (PasForm.not (.atom (.eq0 rPoly))) (guardValPolys h tl zeroFs a))

def redAtomModH (p : ℕ) (h : PUPoly) : PasAtom → PasForm
  | .eq0 f =>
    let u := toUPoly f
    if u.length < h.length then .atom (.eq0 f)
    else .atom (.eq0 (ofUPoly (uPrem u h).2))
  | .vle t1 t2 => guardValPolys h (t1.polys ++ t2.polys) [] (.vle t1 t2)
  | .vdvd d t => guardValPolys h t.polys [] (.vdvd d t)
  | .acEq m f a =>
    let u := toUPoly f
    if u.length < h.length then .atom (.acEq m f a)
    else
      let (k, r) := uPrem u h
      let lc := ppolyShift (uLeadCoeff h)
      let rPoly := ofUPoly r
      PasForm.bigOr ((unitsMod p m).map fun b =>
        PasForm.and (.atom (.acEq m lc b))
          (.atom (.acEq m rPoly ((a * b ^ k) % p ^ m))))

def redFormModH (p : ℕ) (h : PUPoly) : PasForm → PasForm
  | .atom a => redAtomModH p h a
  | .falsum => .falsum
  | .imp φ ψ => .imp (redFormModH p h φ) (redFormModH p h ψ)
  | .exK _ | .exZ _ => .falsum

theorem ofUPoly_toUPoly_length_le (u : PUPoly) : (toUPoly (ofUPoly u)).length ≤ u.length := by
  -- Helper: `(toUPoly (ppolyShift c)).length ≤ 1` and `(toUPoly (ppolyMul (ppolyVar 0) g)).length ≤ ...`
  have hshift_len : ∀ c : PPoly, (toUPoly (ppolyShift c)).length ≤ 1 := by
    intro c
    induction c with
    | nil => simp [ppolyShift, toUPoly]
    | cons m tl ih =>
      simp only [ppolyShift, List.map_cons, toUPoly, uAdd_length]
      change max (monToUPoly (m.1, 0 :: m.2)).length (toUPoly (ppolyShift tl)).length ≤ 1
      have hm : (monToUPoly (m.1, 0 :: m.2)).length = 1 := by simp [monToUPoly, uShift]
      omega
  have hmulX_len : ∀ g : PPoly, (toUPoly (ppolyMul (ppolyVar 0) g)).length ≤ (toUPoly g).length + 1 := by
    intro g
    have hmulMon : ∀ g' : PPoly,
        (toUPoly (ppolyMulMon (1, [1]) g')).length ≤ (toUPoly g').length + 1 := by
      intro g'
      induction g' with
      | nil => simp [ppolyMulMon, toUPoly]
      | cons m tl ih =>
        rcases m with ⟨c, es⟩
        simp only [ppolyMulMon, List.map_cons, toUPoly, uAdd_length]
        change max (monToUPoly (1 * c, addExps [1] es)).length
            (toUPoly (ppolyMulMon (1, [1]) tl)).length ≤
          max (monToUPoly (c, es)).length (toUPoly tl).length + 1
        cases es with
        | nil =>
          have h1 : (monToUPoly (1 * c, addExps [1] [])).length = 2 := by
            simp [addExps, monToUPoly, uShift]
          have h2 : (monToUPoly (c, [])).length = 1 := by simp [monToUPoly]
          omega
        | cons k es' =>
          have h1 : (monToUPoly (1 * c, addExps [1] (k :: es'))).length = (1 + k) + 1 := by
            simp [addExps, monToUPoly, uShift]
          have h2 : (monToUPoly (c, k :: es')).length = k + 1 := by
            simp [monToUPoly, uShift]
          omega
    simp only [ppolyVar, ppolyMul, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hmulMon g
  induction u with
  | nil => simp [ofUPoly, toUPoly]
  | cons c tl ih =>
    simp only [ofUPoly]
    have hadd : ∀ a b : PPoly, (toUPoly (ppolyAdd a b)).length ≤ max (toUPoly a).length (toUPoly b).length := by
      intro a b
      induction a with
      | nil => simp [ppolyAdd, toUPoly]
      | cons m tlm ihm =>
        simp only [ppolyAdd, List.cons_append, toUPoly, uAdd_length] at ihm ⊢
        omega
    have h1 := hadd (ppolyShift c) (ppolyMul (ppolyVar 0) (ofUPoly tl))
    have h2 := hshift_len c
    have h3 := hmulX_len (ofUPoly tl)
    simp only [List.length_cons]
    omega

theorem guardValPolys_isQF (h : PUPoly) (fs zeroFs : List PPoly) (a : PasAtom) :
    (guardValPolys h fs zeroFs a).isQF := by
  induction fs generalizing zeroFs with
  | nil => cases a <;> simp [guardValPolys, PasForm.isQF]
  | cons f tl ih =>
    simp only [guardValPolys]
    split_ifs
    · exact ih zeroFs
    · simp only [PasForm.or, PasForm.and, PasForm.not, PasForm.isQF, ih (f :: zeroFs),
        ih zeroFs, and_self]

theorem redFormModH_isQF (p : ℕ) (h : PUPoly) (φ : PasForm) : (redFormModH p h φ).isQF := by
  induction φ with
  | falsum | exK _ | exZ _ => simp [redFormModH, PasForm.isQF]
  | imp _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | atom a =>
    cases a with
    | eq0 _ => simp only [redFormModH, redAtomModH]; split_ifs <;> simp [PasForm.isQF]
    | vle _ _ | vdvd _ _ => exact guardValPolys_isQF _ _ _ _
    | acEq _ _ _ =>
      simp only [redFormModH, redAtomModH]
      split_ifs
      · simp [PasForm.isQF]
      · exact PasForm.isQF_bigOr (fun _ hm => by
          rcases List.mem_map.1 hm with ⟨b, _, rfl⟩
          simp [PasForm.and, PasForm.not, PasForm.isQF])

theorem redFormModH_maxPolyLen_lt (p : ℕ) (h : PUPoly) (hh : 2 ≤ h.length) (φ : PasForm) :
    ∀ f ∈ (redFormModH p h φ).polys, (toUPoly f).length < h.length := by
  have hne : h ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hshift_len : ∀ c : PPoly, (toUPoly (ppolyShift c)).length ≤ 1 := by
    intro c; induction c with
    | nil => simp [ppolyShift, toUPoly]
    | cons m tl ih =>
      simp only [ppolyShift, List.map_cons, toUPoly, uAdd_length]
      change max (monToUPoly (m.1, 0 :: m.2)).length (toUPoly (ppolyShift tl)).length ≤ 1
      have hm : (monToUPoly (m.1, 0 :: m.2)).length = 1 := by simp [monToUPoly, uShift]
      omega
  have hprem_len : ∀ u : PUPoly, (uPrem u h).2.length < h.length := fun u =>
    (uPrem_spec (R := ℤ) u h hne 0 (fun _ => 0)).1
  have hvterm : ∀ (zeroFs : List PPoly) (t : VTerm),
      ∀ f ∈ (redVTermModH h zeroFs t).polys, (toUPoly f).length < h.length := by
    intro zeroFs t
    induction t with
    | const _ | vvar _ => intro f hf; simp [redVTermModH, VTerm.polys] at hf
    | add _ _ ih1 ih2 =>
      intro f hf; simp only [redVTermModH, VTerm.polys, List.mem_append] at hf
      rcases hf with hf | hf
      · exact ih1 f hf
      · exact ih2 f hf
    | neg _ ih | smul _ _ ih => intro f hf; exact ih f hf
    | valOf g =>
      intro f hf
      simp only [redVTermModH] at hf
      split_ifs at hf with hlt hmem
      · simp only [VTerm.polys, List.mem_singleton] at hf; subst hf; exact hlt
      · simp [VTerm.polys] at hf
      · simp only [VTerm.polys, List.mem_append, List.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact lt_of_le_of_lt (ofUPoly_toUPoly_length_le _) (hprem_len (toUPoly g))
        · exact lt_of_le_of_lt (hshift_len (uLeadCoeff h)) (by omega)
  have hguard : ∀ (fs zeroFs : List PPoly) (a : PasAtom),
      (match a with | .vle _ _ | .vdvd _ _ => True | _ => False) →
      ∀ f ∈ (guardValPolys h fs zeroFs a).polys, (toUPoly f).length < h.length := by
    intro fs
    induction fs with
    | nil =>
      intro zeroFs a ha f hf
      cases a with
      | eq0 _ | acEq _ _ _ => cases ha
      | vle t1 t2 =>
        simp only [guardValPolys, PasForm.polys, PasAtom.polys, List.mem_append] at hf
        rcases hf with hf | hf
        · exact hvterm zeroFs t1 f hf
        · exact hvterm zeroFs t2 f hf
      | vdvd _ t =>
        simp only [guardValPolys, PasForm.polys, PasAtom.polys] at hf
        exact hvterm zeroFs t f hf
    | cons g tl ih =>
      intro zeroFs a ha f hf
      simp only [guardValPolys] at hf
      split_ifs at hf with hlt
      · exact ih zeroFs a ha f hf
      · simp only [PasForm.or, PasForm.and, PasForm.not, PasForm.polys, PasAtom.polys,
          List.append_nil, List.mem_append, List.mem_singleton] at hf
        rcases hf with (rfl | hf) | (rfl | hf)
        · exact lt_of_le_of_lt (ofUPoly_toUPoly_length_le _) (hprem_len (toUPoly g))
        · exact ih (g :: zeroFs) a ha f hf
        · exact lt_of_le_of_lt (ofUPoly_toUPoly_length_le _) (hprem_len (toUPoly g))
        · exact ih zeroFs a ha f hf
  have hbigOr : ∀ (l : List PasForm), (∀ ψ ∈ l, ∀ f ∈ ψ.polys, (toUPoly f).length < h.length) →
      ∀ f ∈ (PasForm.bigOr l).polys, (toUPoly f).length < h.length := by
    intro l hl
    induction l with
    | nil => intro f hf; simp [PasForm.bigOr, PasForm.polys] at hf
    | cons ψ tl ih =>
      intro f hf
      simp only [PasForm.bigOr, PasForm.or, PasForm.not, PasForm.polys, List.append_nil,
        List.mem_append] at hf
      rcases hf with hf | hf
      · exact hl ψ (by simp) f hf
      · exact ih (fun x hx => hl x (by simp [hx])) f hf
  induction φ with
  | falsum | exK _ | exZ _ => intro f hf; simp [redFormModH, PasForm.polys] at hf
  | imp _ _ ih1 ih2 =>
    intro f hf; simp only [redFormModH, PasForm.polys, List.mem_append] at hf
    rcases hf with hf | hf
    · exact ih1 f hf
    · exact ih2 f hf
  | atom a =>
    cases a with
    | eq0 g =>
      intro f hf; simp only [redFormModH, redAtomModH] at hf
      split_ifs at hf with hlt
      · simp only [PasForm.polys, PasAtom.polys, List.mem_singleton] at hf; subst hf; exact hlt
      · simp only [PasForm.polys, PasAtom.polys, List.mem_singleton] at hf; subst hf
        exact lt_of_le_of_lt (ofUPoly_toUPoly_length_le _) (hprem_len (toUPoly g))
    | vle t1 t2 => exact hguard _ [] (.vle t1 t2) trivial
    | vdvd d t => exact hguard _ [] (.vdvd d t) trivial
    | acEq m g a =>
      intro f hf; simp only [redFormModH, redAtomModH] at hf
      split_ifs at hf with hlt
      · simp only [PasForm.polys, PasAtom.polys, List.mem_singleton] at hf; subst hf; exact hlt
      · apply hbigOr _ _ f hf
        intro ψ hψ
        rcases List.mem_map.1 hψ with ⟨b, _, rfl⟩
        intro f' hf'
        simp only [PasForm.and, PasForm.not, PasForm.polys, PasAtom.polys, List.append_nil,
          List.mem_append, List.mem_singleton] at hf'
        rcases hf' with rfl | rfl
        · exact lt_of_le_of_lt (hshift_len (uLeadCoeff h)) (by omega)
        · exact lt_of_le_of_lt (ofUPoly_toUPoly_length_le _) (hprem_len (toUPoly g))

section RedModHProofs

variable {p : ℕ} [Fact p.Prime]

theorem exists_mem_unitsMod (m : ℕ) (z : ℚ_[p]) (hz : z ≠ 0) :
    ∃ b ∈ unitsMod p m, padicAC p m z = (b : ZMod (p ^ m)) := by
  have hp : p.Prime := Fact.out
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, by simp [unitsMod], ?_⟩
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  · set b := (padicAC p m z).val
    have hb_lt : b < p ^ m := ZMod.val_lt _
    have hb_cast : (b : ZMod (p ^ m)) = padicAC p m z := ZMod.natCast_zmod_val _
    have hb_ndvd : ¬ p ∣ b := padicAC_not_dvd_p (p := p) (m := m) (by omega) hz
    have hmod : b % p ≠ 0 := fun h0 => hb_ndvd (Nat.dvd_of_mod_eq_zero h0)
    refine ⟨b, ?_, hb_cast.symm⟩
    simp [unitsMod, hm0, List.mem_filter, List.mem_range, hb_lt, hmod]

theorem redFormModH_iff (h : PUPoly) (hh : h ≠ []) (φ : PasForm) (hqf : φ.isQF)
    (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ)
    (hroot : uEval h c ρ = 0) (hlc : evalPPoly (uLeadCoeff h) ρ ≠ 0) :
    (redFormModH p h φ).eval (PasForm.consEnv c ρ) ν ↔ φ.eval (PasForm.consEnv c ρ) ν := by
  have hshift_lc : evalPPoly (ppolyShift (uLeadCoeff h)) (PasForm.consEnv c ρ) =
      evalPPoly (uLeadCoeff h) ρ := by
    have hfun : PasForm.consEnv c ρ = (fun i => match i with | 0 => c | j + 1 => ρ j) := by
      funext i; cases i <;> rfl
    rw [hfun]; exact evalPPoly_shift (uLeadCoeff h) c ρ
  have hprem_eq : ∀ f : PPoly,
      evalPPoly (uLeadCoeff h) ρ ^ (uPrem (toUPoly f) h).1 * evalPPoly f (PasForm.consEnv c ρ) =
        evalPPoly (ofUPoly (uPrem (toUPoly f) h).2) (PasForm.consEnv c ρ) := by
    intro f
    obtain ⟨_, q, hq⟩ := uPrem_spec (toUPoly f) h hh c ρ
    rw [uEval_toUPoly, hroot, mul_zero, zero_add, ← evalPPoly_ofUPoly] at hq
    exact hq
  have hvterm : ∀ (zeroFs : List PPoly) (t : VTerm),
      (∀ f ∈ t.polys, (toUPoly f).length ≥ h.length →
        (f ∈ zeroFs ↔ evalPPoly f (PasForm.consEnv c ρ) = 0)) →
      evalVTerm (PasForm.consEnv c ρ) ν (redVTermModH h zeroFs t) =
        evalVTerm (PasForm.consEnv c ρ) ν t := by
    intro zeroFs t hz
    induction t with
    | const _ | vvar _ => rfl
    | add _ _ ih1 ih2 =>
      simp [redVTermModH, evalVTerm,
        ih1 (fun f hf => hz f (by simp [VTerm.polys, hf])),
        ih2 (fun f hf => hz f (by simp [VTerm.polys, hf]))]
    | neg _ ih => simp [redVTermModH, evalVTerm, ih hz]
    | smul _ _ ih => simp [redVTermModH, evalVTerm, ih hz]
    | valOf f =>
      simp only [redVTermModH]
      split_ifs with hlt hmem
      · rfl
      · have hf0 : evalPPoly f (PasForm.consEnv c ρ) = 0 :=
          (hz f (by simp [VTerm.polys]) (by omega)).1 hmem
        simp [evalVTerm, hf0]
      · have hf0 : evalPPoly f (PasForm.consEnv c ρ) ≠ 0 :=
          fun h0 => hmem ((hz f (by simp [VTerm.polys]) (by omega)).2 h0)
        simp only [evalVTerm, hshift_lc]
        have heq := hprem_eq f
        set k := (uPrem (toUPoly f) h).1
        have hlc_pow : evalPPoly (uLeadCoeff h) ρ ^ k ≠ 0 := pow_ne_zero k hlc
        have hpow_val : (evalPPoly (uLeadCoeff h) ρ ^ k).valuation =
            (k : ℤ) * (evalPPoly (uLeadCoeff h) ρ).valuation := by
          induction k with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ, Padic.valuation_mul (pow_ne_zero n hlc) hlc, ihn]; push_cast; ring
        rw [← heq, Padic.valuation_mul hlc_pow hf0, hpow_val]; ring
  have hguard : ∀ (fs zeroFs : List PPoly) (a : PasAtom),
      (match a with | .vle _ _ | .vdvd _ _ => True | _ => False) →
      (∀ f ∈ a.polys, (toUPoly f).length ≥ h.length → f ∈ fs ∨
        (f ∈ zeroFs ↔ evalPPoly f (PasForm.consEnv c ρ) = 0)) →
      (∀ f ∈ zeroFs, evalPPoly f (PasForm.consEnv c ρ) = 0) →
      ((guardValPolys h fs zeroFs a).eval (PasForm.consEnv c ρ) ν ↔
        evalPasAtom (PasForm.consEnv c ρ) ν a) := by
    intro fs
    induction fs with
    | nil =>
      intro zeroFs a ha hcov hzero
      have hok : ∀ f ∈ a.polys, (toUPoly f).length ≥ h.length →
          (f ∈ zeroFs ↔ evalPPoly f (PasForm.consEnv c ρ) = 0) := fun f hf hge =>
        (hcov f hf hge).resolve_left (by simp)
      cases a with
      | eq0 _ | acEq _ _ _ => cases ha
      | vle t1 t2 =>
        simp only [guardValPolys, PasForm.eval, evalPasAtom,
          hvterm zeroFs t1 (fun f hf => hok f (by simp [PasAtom.polys, hf])),
          hvterm zeroFs t2 (fun f hf => hok f (by simp [PasAtom.polys, hf]))]
      | vdvd d t =>
        simp only [guardValPolys, PasForm.eval, evalPasAtom,
          hvterm zeroFs t (fun f hf => hok f (by simp [PasAtom.polys, hf]))]
    | cons g tl ih =>
      intro zeroFs a ha hcov hzero
      simp only [guardValPolys]
      split_ifs with hlt
      · apply ih zeroFs a ha _ hzero
        intro f hf hge
        rcases hcov f hf hge with hmem | hiff
        · rcases List.mem_cons.1 hmem with rfl | htl
          · omega
          · exact Or.inl htl
        · exact Or.inr hiff
      · have hr_zero : evalPPoly (ofUPoly (uPrem (toUPoly g) h).2) (PasForm.consEnv c ρ) = 0 ↔
            evalPPoly g (PasForm.consEnv c ρ) = 0 := by
          rw [← hprem_eq g, mul_eq_zero]
          simp [pow_ne_zero _ hlc]
        simp only [PasForm.eval_or, PasForm.eval_and, PasForm.eval_not, PasForm.eval, evalPasAtom,
          hr_zero]
        by_cases hg0 : evalPPoly g (PasForm.consEnv c ρ) = 0
        · simp only [hg0, true_and, not_true_eq_false, false_and, or_false]
          apply ih (g :: zeroFs) a ha
          · intro f hf hge
            rcases hcov f hf hge with hmem | hiff
            · rcases List.mem_cons.1 hmem with rfl | htl
              · exact Or.inr ⟨fun _ => hg0, fun _ => List.mem_cons_self⟩
              · exact Or.inl htl
            · exact Or.inr ⟨fun hm => by
                rcases List.mem_cons.1 hm with rfl | htl
                · exact hg0
                · exact hiff.1 htl, fun h0 => List.mem_cons_of_mem _ (hiff.2 h0)⟩
          · intro f hf
            rcases List.mem_cons.1 hf with rfl | htl
            · exact hg0
            · exact hzero f htl
        · simp only [hg0, false_and, not_false_eq_true, true_and, false_or]
          apply ih zeroFs a ha _ hzero
          intro f hf hge
          rcases hcov f hf hge with hmem | hiff
          · rcases List.mem_cons.1 hmem with rfl | htl
            · exact Or.inr ⟨fun hm => absurd (hzero f hm) hg0, fun h0 => absurd h0 hg0⟩
            · exact Or.inl htl
          · exact Or.inr hiff
  induction φ with
  | falsum => rfl
  | imp _ _ ih1 ih2 => simp [redFormModH, PasForm.eval, ih1 hqf.1, ih2 hqf.2]
  | exK _ | exZ _ => simp [PasForm.isQF] at hqf
  | atom a =>
    cases a with
    | eq0 f =>
      simp only [redFormModH, redAtomModH]
      split_ifs
      · rfl
      · simp only [PasForm.eval, evalPasAtom, ← hprem_eq f, mul_eq_zero]
        simp [pow_ne_zero _ hlc]
    | vle t1 t2 =>
      exact hguard (t1.polys ++ t2.polys) [] (.vle t1 t2) trivial
        (fun f hf _ => Or.inl hf) (by simp)
    | vdvd d t =>
      exact hguard t.polys [] (.vdvd d t) trivial
        (fun f hf _ => Or.inl hf) (by simp)
    | acEq m f a =>
      simp only [redFormModH, redAtomModH]
      split_ifs
      · rfl
      · simp only [PasForm.eval_bigOr, List.mem_map, PasForm.eval, evalPasAtom]
        set k := (uPrem (toUPoly f) h).1
        set rPoly := ofUPoly (uPrem (toUPoly f) h).2
        have hlc_pow : evalPPoly (uLeadCoeff h) ρ ^ k ≠ 0 := pow_ne_zero k hlc
        have hpow_ac : ∀ n : ℕ, padicAC p m (evalPPoly (uLeadCoeff h) ρ ^ n) =
            padicAC p m (evalPPoly (uLeadCoeff h) ρ) ^ n := by
          intro n; induction n with
          | zero =>
            simp only [pow_zero, padicAC]
            have h1 : padicUnit (1 : ℚ_[p]) = 1 := by
              apply Subtype.ext; simp [padicUnit]
            rw [h1, map_one]
          | succ n ihn =>
            rw [pow_succ, padicAC_mul m (pow_ne_zero n hlc) hlc, ihn, pow_succ]
        have hmod_eq : ∀ n : ℕ, ((n % p ^ m : ℕ) : ZMod (p ^ m)) = (n : ZMod (p ^ m)) := by
          intro n
          have hdiv := Nat.div_add_mod n (p ^ m)
          have hcast : (n : ZMod (p ^ m)) = ((p ^ m * (n / p ^ m) + n % p ^ m : ℕ) : ZMod (p ^ m)) := by
            rw [hdiv]
          rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        constructor
        · rintro ⟨_, ⟨b, _, rfl⟩, hpair⟩
          simp only [PasForm.eval_and, PasForm.eval, evalPasAtom, hshift_lc] at hpair
          obtain ⟨⟨_, hlc_ac⟩, ⟨hr_ne, hr_ac⟩⟩ := hpair
          have hf_ne : evalPPoly f (PasForm.consEnv c ρ) ≠ 0 := by
            intro h0; rw [← hprem_eq f, h0, mul_zero] at hr_ne; exact hr_ne rfl
          refine ⟨hf_ne, ?_⟩
          rw [← hprem_eq f, padicAC_mul m hlc_pow hf_ne, hpow_ac k, hlc_ac, hmod_eq] at hr_ac
          have hb_unit : IsUnit ((b : ZMod (p ^ m))) := by
            rw [← hlc_ac]
            by_cases hm0 : m = 0
            · subst hm0
              have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
              exact isUnit_of_subsingleton _
            · rw [← ZMod.natCast_zmod_val (padicAC p m (evalPPoly (uLeadCoeff h) ρ)),
                ZMod.isUnit_iff_coprime]
              have hnot := padicAC_not_dvd_p (p := p) (m := m) (by omega) hlc
              have hp : p.Prime := Fact.out
              apply Nat.Coprime.pow_right
              exact (hp.coprime_iff_not_dvd.2 hnot).symm
          have hbk_unit : IsUnit ((b : ZMod (p ^ m)) ^ k) := hb_unit.pow k
          push_cast at hr_ac
          rw [mul_comm (a : ZMod (p ^ m))] at hr_ac
          exact hbk_unit.mul_left_cancel hr_ac
        · rintro ⟨hf_ne, hf_ac⟩
          obtain ⟨b, hb_mem, hlc_ac⟩ := exists_mem_unitsMod m (evalPPoly (uLeadCoeff h) ρ) hlc
          refine ⟨_, ⟨b, hb_mem, rfl⟩, ?_⟩
          simp only [PasForm.eval_and, PasForm.eval, evalPasAtom, hshift_lc]
          refine ⟨⟨hlc, hlc_ac⟩, ?_⟩
          have hr_ne : evalPPoly rPoly (PasForm.consEnv c ρ) ≠ 0 := by
            rw [← hprem_eq f]; exact mul_ne_zero hlc_pow hf_ne
          refine ⟨hr_ne, ?_⟩
          rw [← hprem_eq f, padicAC_mul m hlc_pow hf_ne, hpow_ac k, hlc_ac, hf_ac, hmod_eq]
          push_cast; ring

end RedModHProofs

/-! ### Section 4: Rescaled Polynomial Coefficient Condition `coeffCond` -/

/-- Condition asserting that the `k`-th coefficient `p^{-M} * a * p^{k * γ}` of a rescaled
    polynomial (where `M` is given as a `VTerm` in `(c, γ)`) has valuation `≥ 0` and reduces to
    `r mod p ^ R` under `PadicInt.toZModPow R`. -/
def coeffCondAt (p R : ℕ) (a : PPoly) (k : ℕ) (M : VTerm) (r : ℕ) : PasForm :=
  let t := VTerm.add (.valOf a) (.smul (k : ℤ) (.vvar 0))
  if r % p ^ R == 0 then
    PasForm.or (.atom (.eq0 a)) (.atom (.vle (.add M (.const (R : ℤ))) t))
  else
    let δ := valMod p R r
    let b := acMod p R (R - δ) r
    let Mδ := VTerm.add M (.const (δ : ℤ))
    PasForm.bigAnd
      [ PasForm.not (.atom (.eq0 a))
      , .atom (.vle Mδ t)
      , .atom (.vle t Mδ)
      , .atom (.acEq (R - δ) a b) ]

theorem coeffCondAt_isQF (p R : ℕ) (a : PPoly) (k : ℕ) (M : VTerm) (r : ℕ) :
    (coeffCondAt p R a k M r).isQF := by
  unfold coeffCondAt
  split_ifs
  · simp [PasForm.or, PasForm.not, PasForm.isQF]
  · exact PasForm.isQF_bigAnd (by
      intro φ hφ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl <;> simp [PasForm.not, PasForm.isQF])

section CoeffCondProofs

variable {p : ℕ} [Fact p.Prime]

theorem coeffCondAt_spec (R : ℕ) (a : PPoly) (k : ℕ) (M : VTerm) (r : ℕ)
    (ρ : ℕ → ℚ_[p]) (γ : ℤ) (ν : ℕ → ℤ) :
    let valM := evalVTerm ρ (PasForm.consEnv γ ν) M
    (coeffCondAt p R a k M r).eval ρ (PasForm.consEnv γ ν) ↔
      ∃ hge : evalPPoly a ρ = 0 ∨ valM ≤ (evalPPoly a ρ).valuation + (k : ℤ) * γ,
        let coeff : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ), by
          change ‖(p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)‖ ≤ 1
          by_cases h0 : evalPPoly a ρ = 0
          · simp [h0]
          · have hk := hge.resolve_left h0
            have hne : (p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) h0)
                (zpow_ne_zero _ padic_p_ne_zero)
            rw [Padic.norm_eq_zpow_neg_valuation hne,
              Padic.valuation_mul (mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) h0)
                (zpow_ne_zero _ padic_p_ne_zero),
              Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) h0,
              padic_valuation_p_zpow, padic_valuation_p_zpow]
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
            have hle0 : (p : ℝ) ^ (-(-valM + (evalPPoly a ρ).valuation + (k : ℤ) * γ)) ≤
                (p : ℝ) ^ (0 : ℤ) := by
              rw [zpow_le_zpow_iff_right₀ hp1]; omega
            simpa using hle0⟩
        PadicInt.toZModPow R coeff = (r : ZMod (p ^ R)) := by
  have hp : p.Prime := Fact.out
  intro valM
  unfold coeffCondAt
  by_cases hr0 : r % p ^ R = 0
  · have hrcast : (r : ZMod (p ^ R)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hr0
    simp only [hr0, beq_self_eq_true, ↓reduceIte, PasForm.eval_or, PasForm.eval, evalPasAtom,
      evalVTerm, PasForm.consEnv, hrcast]
    constructor
    · intro h
      have hge : evalPPoly a ρ = 0 ∨ valM ≤ (evalPPoly a ρ).valuation + (k : ℤ) * γ := by
        rcases h with h0 | hle
        · exact Or.inl h0
        · exact Or.inr (by omega)
      refine ⟨hge, ?_⟩
      set coeff : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ), _⟩
      rw [padic_toZModPow_eq_zero_iff]
      rcases h with h0 | hle
      · left; change (p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ) = 0
        rw [h0, mul_zero, zero_mul]
      · by_cases h0 : evalPPoly a ρ = 0
        · left; change (p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ) = 0
          rw [h0, mul_zero, zero_mul]
        · right
          change (R : ℤ) ≤ ((p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)).valuation
          rw [Padic.valuation_mul (mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) h0)
                (zpow_ne_zero _ padic_p_ne_zero),
              Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) h0,
              padic_valuation_p_zpow, padic_valuation_p_zpow]
          omega
    · rintro ⟨hge, hmod⟩
      set coeff : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ), _⟩
      change PadicInt.toZModPow R coeff = 0 at hmod
      rw [padic_toZModPow_eq_zero_iff] at hmod
      by_cases h0 : evalPPoly a ρ = 0
      · exact Or.inl h0
      · right
        rcases hmod with hz | hval
        · exfalso
          have hne : (p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) h0)
              (zpow_ne_zero _ padic_p_ne_zero)
          exact hne hz
        · change (R : ℤ) ≤ ((p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)).valuation at hval
          rw [Padic.valuation_mul (mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) h0)
                (zpow_ne_zero _ padic_p_ne_zero),
              Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) h0,
              padic_valuation_p_zpow, padic_valuation_p_zpow] at hval
          omega
  · have hrf : (r % p ^ R == 0) = false := by simp [hr0]
    simp only [hrf, Bool.false_eq_true, ↓reduceIte, PasForm.eval_bigAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, PasForm.eval_not, PasForm.eval,
      evalPasAtom, evalVTerm, PasForm.consEnv]
    set δ := valMod p R r
    set b := acMod p R (R - δ) r
    have hδ_lt : δ < R := by
      have hr_pos : 0 < r % p ^ R := Nat.pos_of_ne_zero hr0
      have hr_lt : r % p ^ R < p ^ R := Nat.mod_lt r (pow_pos hp.pos R)
      have haux_lt : ∀ (fuel n : ℕ), 0 < n → n < p ^ fuel → padicValNatAux p fuel n < fuel := by
        intro fuel; induction fuel with
        | zero => intro n hn hlt; simp at hlt; omega
        | succ fuel ihf =>
          intro n hn hlt; unfold padicValNatAux
          have hp1 : ¬ (p ≤ 1) := by have := hp.two_le; omega
          have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn]
          simp only [hp1, hn0, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
          split_ifs with hrem
          · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hrem
            have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
            have hdiv_lt : n / p < p ^ fuel := by
              rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hlt
            have := ihf (n / p) hdiv_pos hdiv_lt; omega
          · omega
      simp only [δ, valMod, hrf, Bool.false_eq_true, ↓reduceIte]
      exact haux_lt R (r % p ^ R) hr_pos hr_lt
    have hRδ_pos : 1 ≤ R - δ := by omega
    -- Relate `(r : ℚ_[p])` to `δ` and `b`:
    have hr_spec := padic_val_ac_of_toZModPow (p := p) R (R - δ) r hRδ_pos (r : ℤ_[p]) (by simp)
    have ⟨hr_ne, hr_val, hr_ac⟩ := hr_spec.2 hr0
    have hr_ac' : padicAC p (R - δ) (r : ℚ_[p]) = (b : ZMod (p ^ (R - δ))) := hr_ac (by omega)
    constructor
    · rintro ⟨ha_ne, hle1, hle2, _, ha_ac⟩
      have hge : evalPPoly a ρ = 0 ∨ valM ≤ (evalPPoly a ρ).valuation + (k : ℤ) * γ :=
        Or.inr (by omega)
      refine ⟨hge, ?_⟩
      set coeff : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ), _⟩
      -- Show `PadicInt.toZModPow R (coeff - (r : ℤ_[p])) = 0` via `padicAC_eq_iff`!
      rw [← sub_eq_zero, ← map_natCast (PadicInt.toZModPow R) r, ← map_sub,
        padic_toZModPow_eq_zero_iff]
      have hc_eq : ((coeff : ℤ_[p]) : ℚ_[p]) =
          (p : ℚ_[p]) ^ ((k : ℤ) * γ - valM) * evalPPoly a ρ := by
        change (p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ) = _
        calc (p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)
            = ((p : ℚ_[p]) ^ (-valM) * (p : ℚ_[p]) ^ ((k : ℤ) * γ)) * evalPPoly a ρ := by ring
          _ = (p : ℚ_[p]) ^ (-valM + (k : ℤ) * γ) * evalPPoly a ρ := by rw [← zpow_add₀ padic_p_ne_zero]
          _ = (p : ℚ_[p]) ^ ((k : ℤ) * γ - valM) * evalPPoly a ρ := by congr 2; ring
      have hc_ne : ((coeff : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        rw [hc_eq]; exact mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) ha_ne
      have hc_val : ((coeff : ℤ_[p]) : ℚ_[p]).valuation = (δ : ℤ) := by
        rw [hc_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) ha_ne,
          padic_valuation_p_zpow]; omega
      have hc_ac : padicAC p (R - δ) ((coeff : ℤ_[p]) : ℚ_[p]) = (b : ZMod (p ^ (R - δ))) := by
        rw [hc_eq, padicAC_p_zpow_mul (R - δ) _ ha_ne, ha_ac]
      have hdiff := (padicAC_eq_iff (p := p) (m := R - δ) hc_ne hr_ne (hc_val.trans hr_val.symm)).1
        (hc_ac.trans hr_ac'.symm)
      rcases hdiff with h0 | hval
      · left; simpa using h0
      · right; change (R : ℤ) ≤ (((coeff : ℤ_[p]) : ℚ_[p]) - ((r : ℤ_[p]) : ℚ_[p])).valuation
        rw [hc_val] at hval; omega
    · rintro ⟨hge, hmod⟩
      have hspec := (padic_val_ac_of_toZModPow (p := p) R (R - δ) r hRδ_pos _ hmod).2 hr0
      obtain ⟨hc_ne, hc_val, hc_ac⟩ := hspec
      have hc_ac' := hc_ac (by omega)
      have ha_ne : evalPPoly a ρ ≠ 0 := by
        intro h0; exact hc_ne (by change (p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ) = 0; simp [h0])
      have hc_eq : ((p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)) =
          (p : ℚ_[p]) ^ ((k : ℤ) * γ - valM) * evalPPoly a ρ := by
        calc (p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)
            = ((p : ℚ_[p]) ^ (-valM) * (p : ℚ_[p]) ^ ((k : ℤ) * γ)) * evalPPoly a ρ := by ring
          _ = (p : ℚ_[p]) ^ (-valM + (k : ℤ) * γ) * evalPPoly a ρ := by rw [← zpow_add₀ padic_p_ne_zero]
          _ = (p : ℚ_[p]) ^ ((k : ℤ) * γ - valM) * evalPPoly a ρ := by congr 2; ring
      change ((p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)).valuation = (δ : ℤ) at hc_val
      rw [hc_eq, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) ha_ne,
        padic_valuation_p_zpow] at hc_val
      change padicAC p (R - δ) ((p : ℚ_[p]) ^ (-valM) * evalPPoly a ρ * (p : ℚ_[p]) ^ ((k : ℤ) * γ)) = _ at hc_ac'
      rw [hc_eq, padicAC_p_zpow_mul (R - δ) _ ha_ne] at hc_ac'
      exact ⟨ha_ne, by omega, by omega, ha_ne, hc_ac'⟩

end CoeffCondProofs

end FODecide.Padic

