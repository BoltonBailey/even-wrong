/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.PadicCell
public import NotWrong.Tactics.Procedures.Presburger

/-!
# `p`-adic Fields — Value-Group QE (`elimAllZ`) and Closed QF Evaluation (`evalClosedQF`)

1. `PasForm.isQF` / `PasForm.isKFree` predicates.
2. `elimExZ` / `elimAllZ`: eliminates `exZ` quantifiers from any `exK`-free `PasForm` by
   converting to DNF, pulling out field-only literals (`eq0`, `acEq`), and delegating the
   value-group conjunction to `FODecide.Presburger.PF.elimEx`.
3. `evalClosedQF`: computable evaluator for closed quantifier-free `PasForm`s over `ℚ_[p]`.
-/

@[expose] public section

namespace FODecide.Padic

open FODecide.LinearQE FODecide.Presburger

/-! ### Section 1: `PasForm` Quantifier-Free Predicates -/

/-- Formula has no quantifiers (`exK` or `exZ`). -/
def PasForm.isQF : PasForm → Prop
  | .atom _ => True
  | .falsum => True
  | .imp φ ψ => φ.isQF ∧ ψ.isQF
  | .exK _ => False
  | .exZ _ => False

/-- Formula has no field quantifiers (`exK`). -/
def PasForm.isKFree : PasForm → Prop
  | .atom _ => True
  | .falsum => True
  | .imp φ ψ => φ.isKFree ∧ ψ.isKFree
  | .exK _ => False
  | .exZ φ => φ.isKFree

theorem PasForm.isQF_bigAnd {l : List PasForm} (h : ∀ φ ∈ l, φ.isQF) : (PasForm.bigAnd l).isQF := by
  induction l with
  | nil => simp [PasForm.bigAnd, PasForm.tru, isQF]
  | cons φ tl ih =>
    simp only [PasForm.bigAnd, PasForm.and, PasForm.not, isQF]
    refine ⟨⟨h φ (by simp), ⟨ih (fun x hx => h x (by simp [hx])), trivial⟩⟩, trivial⟩

theorem PasForm.isQF_bigOr {l : List PasForm} (h : ∀ φ ∈ l, φ.isQF) : (PasForm.bigOr l).isQF := by
  induction l with
  | nil => simp [PasForm.bigOr, isQF]
  | cons φ tl ih =>
    simp only [PasForm.bigOr, PasForm.or, PasForm.not, isQF]
    exact ⟨⟨h φ (by simp), trivial⟩, ih (fun x hx => h x (by simp [hx]))⟩

/-! ### Section 2: Value-Group Quantifier Elimination via `Presburger.PF.elimEx` -/

/-- Maximum `ℤ`-variable index occurring in a `VTerm`, plus 1 (or 0 if none). -/
def VTerm.maxZVar : VTerm → ℕ
  | .vvar i => i + 1
  | .const _ => 0
  | .valOf _ => 0
  | .add t1 t2 => max t1.maxZVar t2.maxZVar
  | .neg t => t.maxZVar
  | .smul _ t => t.maxZVar

def PasAtom.maxZVar : PasAtom → ℕ
  | .eq0 _ => 0
  | .vle t1 t2 => max t1.maxZVar t2.maxZVar
  | .vdvd _ t => t.maxZVar
  | .acEq _ _ _ => 0

/-- Collect all `PPoly`s occurring under `VTerm.valOf` in a `VTerm`. -/
def VTerm.valPolys : VTerm → List PPoly
  | .vvar _ | .const _ => []
  | .valOf f => [f]
  | .add t1 t2 => t1.valPolys ++ t2.valPolys
  | .neg t => t.valPolys
  | .smul _ t => t.valPolys

def PasAtom.valPolys : PasAtom → List PPoly
  | .eq0 _ | .acEq _ _ _ => []
  | .vle t1 t2 => t1.valPolys ++ t2.valPolys
  | .vdvd _ t => t.valPolys

/-- Position of `a` in `l` (0-indexed; returns `l.length` if absent). -/
def listIdxOf [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: tl => if a = x then 0 else listIdxOf a tl + 1

theorem listIdxOf_getD [DecidableEq α] (a : α) (l : List α) (d : α) (h : a ∈ l) :
    l.getD (listIdxOf a l) d = a := by
  induction l with
  | nil => simp at h
  | cons x tl ih =>
    unfold listIdxOf
    by_cases hax : a = x
    · subst hax; simp
    · simp only [hax, ↓reduceIte, List.getD_cons_succ]
      rcases List.mem_cons.1 h with rfl | htl
      · exact absurd rfl hax
      · exact ih htl

/-- Translate a `VTerm` to a `LinearQE.Lin`, mapping `VTerm.vvar i` to variable `i`
    and `VTerm.valOf f` to variable `base + listIdxOf f ps`. -/
def vtermToLin (base : ℕ) (ps : List PPoly) : VTerm → Lin
  | .vvar i => Lin.var i
  | .const c => Lin.const c
  | .valOf f => Lin.var (base + listIdxOf f ps)
  | .add t1 t2 => (vtermToLin base ps t1).add (vtermToLin base ps t2)
  | .neg t => (vtermToLin base ps t).smul (-1)
  | .smul c t => (vtermToLin base ps t).smul c

/-- Translate a `LinearQE.Lin` back to a `VTerm`, assuming variable `0` has been eliminated
    (so `i < base'` maps to `VTerm.vvar i` and `i ≥ base'` maps to `VTerm.valOf ps[i - base']`). -/
def linCoeffsToVTerm (base' : ℕ) (ps : List PPoly) : ℕ → List ℤ → VTerm
  | _, [] => .const 0
  | i, c :: tl =>
    let headTerm : VTerm :=
      if c = 0 then .const 0
      else
        let v : VTerm := if i < base' then .vvar i else .valOf (ps.getD (i - base') [])
        if c = 1 then v else .smul c v
    let tailTerm := linCoeffsToVTerm base' ps (i + 1) tl
    if c = 0 then tailTerm else .add headTerm tailTerm

def linToVTerm (base' : ℕ) (ps : List PPoly) (l : Lin) : VTerm :=
  .add (.const l.c) (linCoeffsToVTerm base' ps 0 l.v)

/-- Translate a `Presburger.PF` back to a `PasForm`. -/
def pfToPas (base' : ℕ) (ps : List PPoly) : PF → PasForm
  | .tt => PasForm.tru
  | .ff => .falsum
  | .lt l => .atom (.vle (.add (linToVTerm base' ps l) (.const 1)) (.const 0))
  | .eq l =>
    let t := linToVTerm base' ps l
    PasForm.and (.atom (.vle t (.const 0))) (.atom (.vle (.const 0) t))
  | .dvd d l => .atom (.vdvd d (linToVTerm base' ps l))
  | .and p q => PasForm.and (pfToPas base' ps p) (pfToPas base' ps q)
  | .or p q => PasForm.or (pfToPas base' ps p) (pfToPas base' ps q)
  | .not p => PasForm.not (pfToPas base' ps p)

theorem pfToPas_isQF (base' : ℕ) (ps : List PPoly) (φ : PF) : (pfToPas base' ps φ).isQF := by
  induction φ with
  | tt => simp [pfToPas, PasForm.tru, PasForm.isQF]
  | ff => simp [pfToPas, PasForm.isQF]
  | lt _ | dvd _ _ => simp [pfToPas, PasForm.isQF]
  | eq _ => simp [pfToPas, PasForm.and, PasForm.not, PasForm.isQF]
  | and _ _ ihp ihq => simp [pfToPas, PasForm.and, PasForm.not, PasForm.isQF, ihp, ihq]
  | or _ _ ihp ihq => simp [pfToPas, PasForm.or, PasForm.not, PasForm.isQF, ihp, ihq]
  | not _ ih => simp [pfToPas, PasForm.not, PasForm.isQF, ih]

/-- Convert a QF `PasForm` to DNF: a list of conjunctions of signed literals `(pos, atom)`. -/
def toDNF (pol : Bool) : PasForm → List (List (Bool × PasAtom))
  | .atom a => [[(pol, a)]]
  | .falsum => if pol then [] else [[]]
  | .imp φ ψ =>
    if pol then toDNF false φ ++ toDNF true ψ
    else (toDNF true φ).flatMap fun c1 => (toDNF false ψ).map fun c2 => c1 ++ c2
  | .exK _ | .exZ _ => []

def evalLit {p : ℕ} [Fact p.Prime] (lit : Bool × PasAtom) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) : Prop :=
  if lit.1 then evalPasAtom ρ ν lit.2 else ¬ evalPasAtom ρ ν lit.2

theorem toDNF_iff {p : ℕ} [Fact p.Prime] (φ : PasForm) (hqf : φ.isQF) (pol : Bool)
    (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (∃ c ∈ toDNF pol φ, ∀ lit ∈ c, evalLit lit ρ ν) ↔
      (if pol then φ.eval ρ ν else ¬ φ.eval ρ ν) := by
  induction φ generalizing pol with
  | atom a =>
    cases pol <;> simp [toDNF, evalLit, PasForm.eval]
  | falsum =>
    cases pol <;> simp [toDNF, PasForm.eval]
  | imp φ ψ ihφ ihψ =>
    cases pol
    · simp only [toDNF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map,
        PasForm.eval]
      constructor
      · rintro ⟨_, ⟨c1, hc1, c2, hc2, rfl⟩, hall⟩
        have h1 : φ.eval ρ ν := by
          simpa using (ihφ hqf.1 true).1 ⟨c1, hc1, fun l hl => hall l (List.mem_append_left _ hl)⟩
        have h2 : ¬ ψ.eval ρ ν := by
          simpa using (ihψ hqf.2 false).1 ⟨c2, hc2, fun l hl => hall l (List.mem_append_right _ hl)⟩
        exact fun himp => h2 (himp h1)
      · intro hnot
        have h1 : φ.eval ρ ν := by by_contra h; exact hnot (fun h' => absurd h' h)
        have h2 : ¬ ψ.eval ρ ν := fun h => hnot (fun _ => h)
        obtain ⟨c1, hc1, hall1⟩ := (ihφ hqf.1 true).2 (by simpa using h1)
        obtain ⟨c2, hc2, hall2⟩ := (ihψ hqf.2 false).2 (by simpa using h2)
        refine ⟨c1 ++ c2, ⟨c1, hc1, c2, hc2, rfl⟩, fun l hl => ?_⟩
        rcases List.mem_append.1 hl with h | h
        · exact hall1 l h
        · exact hall2 l h
    · simp only [toDNF, ↓reduceIte, List.mem_append, PasForm.eval]
      constructor
      · rintro ⟨c, hc | hc, hall⟩
        · have hnot : ¬ φ.eval ρ ν := by simpa using (ihφ hqf.1 false).1 ⟨c, hc, hall⟩
          exact fun h => absurd h hnot
        · have hψ : ψ.eval ρ ν := by simpa using (ihψ hqf.2 true).1 ⟨c, hc, hall⟩
          exact fun _ => hψ
      · intro himp
        by_cases hφ : φ.eval ρ ν
        · obtain ⟨c, hc, hall⟩ := (ihψ hqf.2 true).2 (by simpa using himp hφ)
          exact ⟨c, Or.inr hc, hall⟩
        · obtain ⟨c, hc, hall⟩ := (ihφ hqf.1 false).2 (by simpa using hφ)
          exact ⟨c, Or.inl hc, hall⟩
  | exK _ | exZ _ => simp [PasForm.isQF] at hqf

def isFieldAtom : PasAtom → Bool
  | .eq0 _ | .acEq _ _ _ => true
  | .vle _ _ | .vdvd _ _ => false

def litToPas (lit : Bool × PasAtom) : PasForm :=
  if lit.1 then .atom lit.2 else PasForm.not (.atom lit.2)

def zLitToPF (base : ℕ) (ps : List PPoly) (lit : Bool × PasAtom) : PF :=
  let basePF : PF :=
    match lit.2 with
    | .vle t1 t2 =>
      .lt (((vtermToLin base ps t1).sub (vtermToLin base ps t2)).add (Lin.const (-1)))
    | .vdvd d t => .dvd d (vtermToLin base ps t)
    | .eq0 _ | .acEq _ _ _ => .tt
  if lit.1 then basePF else .not basePF

def zConjToPF (base : ℕ) (ps : List PPoly) : List (Bool × PasAtom) → PF
  | [] => .tt
  | lit :: tl => .and (zLitToPF base ps lit) (zConjToPF base ps tl)

/-- Eliminate `∃ y_0 : ℤ` from a single conjunction of literals. -/
def elimExZConj (lits : List (Bool × PasAtom)) : PasForm :=
  let fieldLits := lits.filter (fun l => isFieldAtom l.2)
  let zLits := lits.filter (fun l => !isFieldAtom l.2)
  let base := max 1 (zLits.foldl (fun acc l => max acc l.2.maxZVar) 0)
  let ps := zLits.flatMap (fun l => l.2.valPolys)
  let pf := zConjToPF base ps zLits
  let elimPF := elimEx pf
  let zRes := pfToPas (base - 1) ps elimPF
  PasForm.and (PasForm.bigAnd (fieldLits.map litToPas)) zRes

/-- Eliminate `∃ y_0 : ℤ` from a quantifier-free `PasForm`. -/
def elimExZ (φ : PasForm) : PasForm :=
  PasForm.bigOr ((toDNF true φ).map elimExZConj)

/-- Eliminate all `exZ` quantifiers from an `exK`-free `PasForm`. -/
def elimAllZ : PasForm → PasForm
  | .atom a => .atom a
  | .falsum => .falsum
  | .imp φ ψ => .imp (elimAllZ φ) (elimAllZ ψ)
  | .exZ φ => elimExZ (elimAllZ φ)
  | .exK φ => .exK φ

section ZQEProofs

variable {p : ℕ} [Fact p.Prime]

/-- Environment for `Presburger.PF`: `i < base` uses `ν i`,
    `i ≥ base` uses `(evalPPoly ps[i - base] ρ).valuation`. -/
noncomputable def mkZEnv (base : ℕ) (ps : List PPoly) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < base then ν i else (evalPPoly (ps.getD (i - base) []) ρ).valuation

theorem eval_vtermToLin (base : ℕ) (ps : List PPoly) (t : VTerm)
    (hz : t.maxZVar ≤ base) (hp : ∀ f ∈ t.valPolys, f ∈ ps)
    (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (vtermToLin base ps t).eval (mkZEnv base ps ρ ν) = evalVTerm ρ ν t := by
  induction t with
  | vvar i =>
    simp only [VTerm.maxZVar] at hz
    simp [vtermToLin, Lin.eval_var, mkZEnv, evalVTerm, show i < base by omega]
  | const c => simp [vtermToLin, Lin.eval_const, evalVTerm]
  | valOf f =>
    have hf : f ∈ ps := hp f (by simp [VTerm.valPolys])
    have hge : ¬ (base + listIdxOf f ps < base) := by omega
    simp only [vtermToLin, Lin.eval_var, mkZEnv, hge, ↓reduceIte, Nat.add_sub_cancel_left,
      listIdxOf_getD f ps [] hf, evalVTerm]
  | add t1 t2 ih1 ih2 =>
    simp only [VTerm.maxZVar] at hz
    simp only [vtermToLin, Lin.eval_add, evalVTerm,
      ih1 (le_trans (le_max_left _ _) hz) (fun f hf => hp f (by simp [VTerm.valPolys, hf])),
      ih2 (le_trans (le_max_right _ _) hz) (fun f hf => hp f (by simp [VTerm.valPolys, hf]))]
  | neg t ih =>
    simp only [VTerm.maxZVar] at hz
    simp [vtermToLin, Lin.eval_smul, evalVTerm, ih hz hp]
  | smul c t ih =>
    simp only [VTerm.maxZVar] at hz
    simp [vtermToLin, Lin.eval_smul, evalVTerm, ih hz hp]

theorem eval_linCoeffsToVTerm (base' : ℕ) (ps : List PPoly) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    ∀ (i : ℕ) (vs : List ℤ),
      evalVTerm ρ ν (linCoeffsToVTerm base' ps i vs) =
        evalV vs (fun j => mkZEnv base' ps ρ ν (i + j)) := by
  intro i vs
  induction vs generalizing i with
  | nil => simp [linCoeffsToVTerm, evalVTerm, evalV]
  | cons c tl ih =>
    unfold linCoeffsToVTerm
    simp only [evalV, Nat.add_zero]
    have hshift : (fun j => mkZEnv base' ps ρ ν (i + (j + 1))) =
        (fun j => mkZEnv base' ps ρ ν (i + 1 + j)) := by
      funext j; congr 1; omega
    rw [hshift, ← ih (i + 1)]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · simp only [hc0, ↓reduceIte, evalVTerm]
      by_cases hc1 : c = 1
      · subst hc1
        by_cases hi : i < base' <;> simp [hi, evalVTerm, mkZEnv]
      · simp only [hc1, ↓reduceIte]
        by_cases hi : i < base' <;> simp [hi, evalVTerm, mkZEnv]

theorem eval_linToVTerm (base' : ℕ) (ps : List PPoly) (l : Lin) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    evalVTerm ρ ν (linToVTerm base' ps l) = l.eval (mkZEnv base' ps ρ ν) := by
  simp only [linToVTerm, evalVTerm, Lin.eval, Int.cast_id]
  rw [eval_linCoeffsToVTerm]
  simp

theorem eval_pfToPas (base' : ℕ) (ps : List PPoly) (φ : PF) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (pfToPas base' ps φ).eval ρ ν ↔ φ.eval (mkZEnv base' ps ρ ν) := by
  induction φ with
  | tt => simp [pfToPas, PF.eval]
  | ff => simp [pfToPas, PF.eval, PasForm.eval]
  | lt l =>
    simp only [pfToPas, PasForm.eval, evalPasAtom, evalVTerm, eval_linToVTerm, PF.eval]
    omega
  | eq l =>
    simp only [pfToPas, PasForm.eval_and, PasForm.eval, evalPasAtom, evalVTerm, eval_linToVTerm,
      PF.eval]
    omega
  | dvd d l =>
    simp only [pfToPas, PasForm.eval, evalPasAtom, eval_linToVTerm, PF.eval]
  | and p q ihp ihq => simp [pfToPas, PF.eval, ihp, ihq]
  | or p q ihp ihq => simp [pfToPas, PF.eval, ihp, ihq]
  | not p ih => simp [pfToPas, PF.eval, ih]

theorem mkZEnv_cons (base : ℕ) (hbase : 1 ≤ base) (ps : List PPoly)
    (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) (y : ℤ) :
    cons y (mkZEnv (base - 1) ps ρ ν) = mkZEnv base ps ρ (PasForm.consEnv y ν) := by
  funext i
  cases i with
  | zero =>
    simp [cons, mkZEnv, PasForm.consEnv, show 0 < base by omega]
  | succ i =>
    simp only [cons, mkZEnv, PasForm.consEnv]
    by_cases hi : i < base - 1
    · have hi' : i + 1 < base := by omega
      simp [hi, hi']
    · have hi' : ¬ (i + 1 < base) := by omega
      have hsub : i + 1 - base = i - (base - 1) := by omega
      simp [hi, hi', hsub]

theorem eval_zLitToPF (base : ℕ) (ps : List PPoly) (lit : Bool × PasAtom)
    (hnotf : isFieldAtom lit.2 = false) (hz : lit.2.maxZVar ≤ base)
    (hp : ∀ f ∈ lit.2.valPolys, f ∈ ps) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (zLitToPF base ps lit).eval (mkZEnv base ps ρ ν) ↔ evalLit lit ρ ν := by
  rcases lit with ⟨pol, a⟩
  cases a with
  | eq0 _ | acEq _ _ _ => simp [isFieldAtom] at hnotf
  | vle t1 t2 =>
    simp only [PasAtom.maxZVar] at hz
    have h1 := eval_vtermToLin base ps t1 (le_trans (le_max_left _ _) hz)
      (fun f hf => hp f (by simp [PasAtom.valPolys, hf])) ρ ν
    have h2 := eval_vtermToLin base ps t2 (le_trans (le_max_right _ _) hz)
      (fun f hf => hp f (by simp [PasAtom.valPolys, hf])) ρ ν
    cases pol <;>
      simp only [zLitToPF, PF.eval, Lin.eval_add, Lin.eval_sub, Lin.eval_const, Int.cast_id,
        h1, h2, evalLit, evalPasAtom, ↓reduceIte, Bool.false_eq_true] <;> omega
  | vdvd d t =>
    simp only [PasAtom.maxZVar] at hz
    have h1 := eval_vtermToLin base ps t hz hp ρ ν
    cases pol <;> simp [zLitToPF, PF.eval, h1, evalLit, evalPasAtom]

theorem eval_elimExZConj (lits : List (Bool × PasAtom)) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (elimExZConj lits).eval ρ ν ↔ ∃ y : ℤ, ∀ lit ∈ lits, evalLit lit ρ (PasForm.consEnv y ν) := by
  unfold elimExZConj
  set fieldLits := lits.filter (fun l => isFieldAtom l.2)
  set zLits := lits.filter (fun l => !isFieldAtom l.2)
  set base := max 1 (zLits.foldl (fun acc l => max acc l.2.maxZVar) 0)
  set ps := zLits.flatMap (fun l => l.2.valPolys)
  have hbase : 1 ≤ base := le_max_left _ _
  have hfold : ∀ (l : List (Bool × PasAtom)) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc x.2.maxZVar) init ∧
      ∀ x ∈ l, x.2.maxZVar ≤ l.foldl (fun acc x => max acc x.2.maxZVar) init := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons]
      have h1 := ih (max init a.2.maxZVar)
      refine ⟨le_trans (le_max_left _ _) h1.1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | htl
      · exact le_trans (le_max_right _ _) h1.1
      · exact h1.2 x htl
  have hfield_indep : ∀ (lit : Bool × PasAtom), isFieldAtom lit.2 = true →
      ∀ y : ℤ, evalLit lit ρ (PasForm.consEnv y ν) ↔ evalLit lit ρ ν := by
    intro lit hf y
    rcases lit with ⟨pol, a⟩
    cases a <;> simp [isFieldAtom] at hf <;> cases pol <;> simp [evalLit, evalPasAtom]
  have hzconj : ∀ (zs : List (Bool × PasAtom)),
      (∀ l ∈ zs, isFieldAtom l.2 = false ∧ l.2.maxZVar ≤ base ∧ ∀ f ∈ l.2.valPolys, f ∈ ps) →
      ∀ (ν' : ℕ → ℤ),
        (zConjToPF base ps zs).eval (mkZEnv base ps ρ ν') ↔ ∀ l ∈ zs, evalLit l ρ ν' := by
    intro zs hzs ν'
    induction zs with
    | nil => simp [zConjToPF, PF.eval]
    | cons l tl ih =>
      have hl := hzs l (by simp)
      simp only [zConjToPF, PF.eval, eval_zLitToPF base ps l hl.1 hl.2.1 hl.2.2,
        ih (fun x hx => hzs x (by simp [hx])), List.mem_cons, forall_eq_or_imp]
  have hzLits_ok : ∀ l ∈ zLits,
      isFieldAtom l.2 = false ∧ l.2.maxZVar ≤ base ∧ ∀ f ∈ l.2.valPolys, f ∈ ps := by
    intro l hl
    have hf : isFieldAtom l.2 = false := by
      have := (List.mem_filter.1 hl).2; simpa using this
    refine ⟨hf, le_trans ((hfold zLits 0).2 l hl) (le_max_right _ _), fun f hfp => ?_⟩
    exact List.mem_flatMap.2 ⟨l, hl, hfp⟩
  simp only [PasForm.eval_and, PasForm.eval_bigAnd, List.mem_map, eval_pfToPas, elimEx_iff]
  constructor
  · rintro ⟨hF, y, hy⟩
    rw [mkZEnv_cons base hbase ps ρ ν y, hzconj zLits hzLits_ok] at hy
    refine ⟨y, fun lit hlit => ?_⟩
    by_cases hf : isFieldAtom lit.2 = true
    · rw [hfield_indep lit hf y]
      have hmem : lit ∈ fieldLits := List.mem_filter.2 ⟨hlit, hf⟩
      have hlit_eval := hF (litToPas lit) ⟨lit, hmem, rfl⟩
      cases hpol : lit.1 <;> simp [litToPas, hpol, evalLit, PasForm.eval] at hlit_eval ⊢ <;> exact hlit_eval
    · have hmem : lit ∈ zLits := List.mem_filter.2 ⟨hlit, by simp [hf]⟩
      exact hy lit hmem
  · rintro ⟨y, hy⟩
    constructor
    · rintro _ ⟨lit, hmem, rfl⟩
      have hlit := (List.mem_filter.1 hmem).1
      have hf := (List.mem_filter.1 hmem).2
      have h1 := (hfield_indep lit hf y).1 (hy lit hlit)
      cases hpol : lit.1 <;> simp [litToPas, hpol, evalLit, PasForm.eval] at h1 ⊢ <;> exact h1
    · refine ⟨y, ?_⟩
      rw [mkZEnv_cons base hbase ps ρ ν y, hzconj zLits hzLits_ok]
      intro lit hmem
      exact hy lit (List.mem_filter.1 hmem).1

theorem elimExZConj_isQF (lits : List (Bool × PasAtom)) : (elimExZConj lits).isQF := by
  unfold elimExZConj
  simp only [PasForm.and, PasForm.not, PasForm.isQF]
  refine ⟨⟨PasForm.isQF_bigAnd ?_, ⟨pfToPas_isQF _ _ _, trivial⟩⟩, trivial⟩
  intro φ hmem
  rcases List.mem_map.1 hmem with ⟨⟨pol, a⟩, _, rfl⟩
  cases pol <;> simp [litToPas, PasForm.not, PasForm.isQF]

theorem elimExZ_isQF (φ : PasForm) : (elimExZ φ).isQF :=
  PasForm.isQF_bigOr (fun _ hmem => by
    rcases List.mem_map.1 hmem with ⟨c, _, rfl⟩
    exact elimExZConj_isQF c)

theorem elimExZ_iff (φ : PasForm) (hqf : φ.isQF) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (elimExZ φ).eval ρ ν ↔ ∃ y : ℤ, φ.eval ρ (PasForm.consEnv y ν) := by
  simp only [elimExZ, PasForm.eval_bigOr, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    obtain ⟨y, hy⟩ := (eval_elimExZConj c ρ ν).1 h
    exact ⟨y, by simpa using (toDNF_iff φ hqf true ρ (PasForm.consEnv y ν)).1 ⟨c, hc, hy⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc, hall⟩ := (toDNF_iff φ hqf true ρ (PasForm.consEnv y ν)).2 (by simpa using hy)
    exact ⟨elimExZConj c, ⟨c, hc, rfl⟩, (eval_elimExZConj c ρ ν).2 ⟨y, hall⟩⟩

theorem elimAllZ_isQF (φ : PasForm) (hk : φ.isKFree) : (elimAllZ φ).isQF := by
  induction φ with
  | atom _ | falsum => simp [elimAllZ, PasForm.isQF]
  | imp φ ψ ihφ ihψ => exact ⟨ihφ hk.1, ihψ hk.2⟩
  | exZ φ _ => exact elimExZ_isQF (elimAllZ φ)
  | exK _ => simp [PasForm.isKFree] at hk

theorem elimAllZ_iff (φ : PasForm) (hk : φ.isKFree) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    (elimAllZ φ).eval ρ ν ↔ φ.eval ρ ν := by
  induction φ generalizing ν with
  | atom _ | falsum => simp [elimAllZ, PasForm.eval]
  | imp φ ψ ihφ ihψ =>
    simp only [elimAllZ, PasForm.eval, ihφ hk.1, ihψ hk.2]
  | exZ φ ih =>
    simp only [elimAllZ, PasForm.eval, elimExZ_iff _ (elimAllZ_isQF φ hk)]
    exact exists_congr fun y => ih hk (PasForm.consEnv y ν)
  | exK _ => simp [PasForm.isKFree] at hk

end ZQEProofs

/-! ### Section 3: Computable Evaluation of Closed Quantifier-Free `PasForm` -/

/-- Evaluate a `PPoly` at the zero environment `fun _ => 0`. -/
def evalPPoly0 : PPoly → ℤ
  | [] => 0
  | (c, es) :: tl => (if es.all (· == 0) then c else 0) + evalPPoly0 tl

/-- Computable `p`-adic valuation of an integer `c : ℤ` (`0` if `c = 0`). -/
def padicValIntComp (p : ℕ) (c : ℤ) : ℤ :=
  if c == 0 then 0 else (padicValNatAux p c.natAbs c.natAbs : ℤ)

/-- Computable `padicAC p m (c : ℚ_[p])` as a natural number in `[0, p^m)`. -/
def padicACIntComp (p m : ℕ) (c : ℤ) : ℕ :=
  if c == 0 then 0
  else
    let v := padicValNatAux p c.natAbs c.natAbs
    let q : ℤ := c / ((p ^ v : ℕ) : ℤ)
    (q % ((p ^ m : ℕ) : ℤ)).toNat

/-- Evaluate a `VTerm` at `(fun _ => 0, fun _ => 0)`. -/
def evalVTerm0 (p : ℕ) : VTerm → ℤ
  | .vvar _ => 0
  | .const c => c
  | .valOf f => padicValIntComp p (evalPPoly0 f)
  | .add t1 t2 => evalVTerm0 p t1 + evalVTerm0 p t2
  | .neg t => -(evalVTerm0 p t)
  | .smul c t => c * evalVTerm0 p t

def evalPasAtom0 (p : ℕ) : PasAtom → Bool
  | .eq0 f => evalPPoly0 f == 0
  | .vle t1 t2 => decide (evalVTerm0 p t1 ≤ evalVTerm0 p t2)
  | .vdvd d t => if d == 0 then evalVTerm0 p t == 0 else evalVTerm0 p t % (d : ℤ) == 0
  | .acEq m f a =>
    let c := evalPPoly0 f
    c != 0 && padicACIntComp p m c == a % p ^ m

/-- Computable evaluator for closed quantifier-free `PasForm`s. -/
def evalClosedQF (p : ℕ) : PasForm → Bool
  | .atom a => evalPasAtom0 p a
  | .falsum => false
  | .imp φ ψ => !evalClosedQF p φ || evalClosedQF p ψ
  | .exK _ | .exZ _ => false

section EvalClosedQFProofs

variable {p : ℕ} [Fact p.Prime]

theorem evalPPoly0_eq (f : PPoly) :
    ((evalPPoly0 f : ℤ) : ℚ_[p]) = evalPPoly f (fun _ => 0) := by
  induction f with
  | nil => simp [evalPPoly0, evalPPoly]
  | cons m tl ih =>
    rcases m with ⟨c, es⟩
    simp only [evalPPoly0, evalPPoly, Int.cast_add, ih]
    congr 1
    have hes : evalExps es (fun _ : ℕ => (0 : ℚ_[p])) = if es.all (· == 0) then 1 else 0 := by
      induction es with
      | nil => simp [evalExps]
      | cons e tl' ihe =>
        simp only [evalExps, List.all_cons, Bool.and_eq_true, beq_iff_eq]
        cases e with
        | zero => simp [ihe]
        | succ e => simp [zero_pow (Nat.succ_ne_zero e)]
    rw [hes]
    split_ifs <;> simp

theorem padicValIntComp_eq (c : ℤ) :
    padicValIntComp p c = ((c : ℚ_[p])).valuation := by
  unfold padicValIntComp
  by_cases hc : c = 0
  · subst hc; simp
  · have hcf : (c == 0) = false := by simp [hc]
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
    have hnat := padicValNatAux_eq (p := p) c.natAbs c.natAbs hpos (le_refl _)
    rcases Int.natAbs_eq c with h | h
    · have hcast : (c : ℚ_[p]) = (c.natAbs : ℚ_[p]) := by
        rw [← Int.cast_natCast, ← h]
      rw [hcast, hnat]
    · have hcast : (c : ℚ_[p]) = -((c.natAbs : ℚ_[p])) := by
        have h1 : -c = (c.natAbs : ℤ) := by omega
        have h2 : ((-c : ℤ) : ℚ_[p]) = (c.natAbs : ℚ_[p]) := by
          rw [← Int.cast_natCast, ← h1]
        rw [← h2, Int.cast_neg, neg_neg]
      rw [hcast, padic_valuation_neg, hnat]

theorem padicACIntComp_eq (m : ℕ) (c : ℤ) (hc : c ≠ 0) :
    ((padicACIntComp p m c : ℕ) : ZMod (p ^ m)) = padicAC p m (c : ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  unfold padicACIntComp
  have hcf : (c == 0) = false := by simp [hc]
  simp only [hcf, Bool.false_eq_true, ↓reduceIte]
  set v := padicValNatAux p c.natAbs c.natAbs
  have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
  have hval : ((c : ℚ_[p])).valuation = (v : ℤ) := by
    rw [← padicValIntComp_eq c]; simp [padicValIntComp, hc, v]
  have hpv_dvd_nat : p ^ v ∣ c.natAbs := by
    have haux : ∀ (fuel n : ℕ), 0 < n → n ≤ fuel → p ^ padicValNatAux p fuel n ∣ n := by
      intro fuel; induction fuel with
      | zero => intro n hn hle; omega
      | succ fuel ihf =>
        intro n hn hle
        unfold padicValNatAux
        have hp1 : ¬ (p ≤ 1) := by have := hp.two_le; omega
        have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn]
        simp only [hp1, hn0, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
        split_ifs with hrem
        · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hrem
          have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
          have hdiv_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
          have h1 := ihf (n / p) hdiv_pos (by omega)
          rw [add_comm, pow_succ']
          calc p * p ^ padicValNatAux p fuel (n / p) ∣ p * (n / p) := Nat.mul_dvd_mul_left p h1
            _ = n := Nat.mul_div_cancel' hdvd
        · simp
    exact haux c.natAbs c.natAbs hpos (le_refl _)
  have hpv_dvd : ((p ^ v : ℕ) : ℤ) ∣ c := Int.natCast_dvd.2 hpv_dvd_nat
  set q : ℤ := c / ((p ^ v : ℕ) : ℤ)
  have hcq : c = ((p ^ v : ℕ) : ℤ) * q := (Int.mul_ediv_cancel' hpv_dvd).symm
  have hcqQ : (c : ℚ_[p]) = (p : ℚ_[p]) ^ (v : ℤ) * (q : ℚ_[p]) := by
    rw [zpow_natCast]; exact_mod_cast hcq
  have hq_ne : (q : ℚ_[p]) ≠ 0 := by
    intro h0; have : (c : ℚ_[p]) = 0 := by rw [hcqQ, h0, mul_zero]
    exact Int.cast_ne_zero.2 hc this
  have hq_val : (q : ℚ_[p]).valuation = 0 := by
    have h1 := hval
    rw [hcqQ, Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hq_ne, padic_valuation_p_zpow] at h1
    omega
  rw [hcqQ, padicAC_p_zpow_mul m v hq_ne]
  have hu_eq : padicUnit (q : ℚ_[p]) = (q : ℤ_[p]) := by
    apply Subtype.ext
    simp only [padicUnit, hq_ne, ↓reduceDIte, hq_val, neg_zero, zpow_zero, mul_one]
    rfl
  rw [padicAC, hu_eq, map_intCast]
  have hpm_pos : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
  have hnn : 0 ≤ q % ((p ^ m : ℕ) : ℤ) := Int.emod_nonneg q hpm_pos.ne'
  have hdiv : ((p ^ m : ℕ) : ℤ) * (q / ((p ^ m : ℕ) : ℤ)) + q % ((p ^ m : ℕ) : ℤ) = q :=
    Int.mul_ediv_add_emod q ((p ^ m : ℕ) : ℤ)
  have hcast : (q : ZMod (p ^ m)) =
      (((p ^ m : ℕ) : ℤ) * (q / ((p ^ m : ℕ) : ℤ)) + q % ((p ^ m : ℕ) : ℤ) : ℤ) := by
    rw [hdiv]
  rw [hcast, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]

theorem evalVTerm0_eq (t : VTerm) :
    evalVTerm0 p t = evalVTerm (p := p) (fun _ => 0) (fun _ => 0) t := by
  induction t with
  | vvar _ | const _ => rfl
  | valOf f => simp [evalVTerm0, evalVTerm, padicValIntComp_eq, evalPPoly0_eq]
  | add _ _ ih1 ih2 => simp [evalVTerm0, evalVTerm, ih1, ih2]
  | neg _ ih => simp [evalVTerm0, evalVTerm, ih]
  | smul _ _ ih => simp [evalVTerm0, evalVTerm, ih]

theorem evalPasAtom0_iff (a : PasAtom) :
    evalPasAtom0 p a = true ↔ evalPasAtom (p := p) (fun _ => 0) (fun _ => 0) a := by
  have hp : p.Prime := Fact.out
  cases a with
  | eq0 f =>
    simp only [evalPasAtom0, beq_iff_eq, evalPasAtom, ← evalPPoly0_eq (p := p), Int.cast_eq_zero]
  | vle t1 t2 =>
    simp only [evalPasAtom0, decide_eq_true_eq, evalPasAtom, evalVTerm0_eq (p := p)]
  | vdvd d t =>
    simp only [evalPasAtom0, evalPasAtom, evalVTerm0_eq (p := p)]
    by_cases hd : d = 0
    · subst hd; simp
    · have hdf : (d == 0) = false := by simp [hd]
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      exact Int.dvd_iff_emod_eq_zero.symm
  | acEq m f a =>
    simp only [evalPasAtom0, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, evalPasAtom,
      ← evalPPoly0_eq (p := p), Int.cast_ne_zero]
    constructor
    · rintro ⟨hc, hmod⟩
      refine ⟨hc, ?_⟩
      rw [← padicACIntComp_eq m (evalPPoly0 f) hc, hmod]
      have hdiv := Nat.div_add_mod a (p ^ m)
      have hcast : (a : ZMod (p ^ m)) = ((p ^ m * (a / p ^ m) + a % p ^ m : ℕ) : ZMod (p ^ m)) := by
        rw [hdiv]
      rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    · rintro ⟨hc, hac⟩
      refine ⟨hc, ?_⟩
      rw [← padicACIntComp_eq m (evalPPoly0 f) hc] at hac
      have h1 : padicACIntComp p m (evalPPoly0 f) < p ^ m := by
        unfold padicACIntComp
        have hcf : (evalPPoly0 f == 0) = false := by simp [hc]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have hpm_pos : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
        have hlt := Int.emod_lt_of_pos (evalPPoly0 f / ((p ^ padicValNatAux p (evalPPoly0 f).natAbs
          (evalPPoly0 f).natAbs : ℕ) : ℤ)) hpm_pos
        omega
      have h2 : a % p ^ m < p ^ m := Nat.mod_lt a (pow_pos hp.pos m)
      have h3 : ((a % p ^ m : ℕ) : ZMod (p ^ m)) = (a : ZMod (p ^ m)) := by
        have hdiv := Nat.div_add_mod a (p ^ m)
        have hcast : (a : ZMod (p ^ m)) = ((p ^ m * (a / p ^ m) + a % p ^ m : ℕ) : ZMod (p ^ m)) := by
          rw [hdiv]
        rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [← h3] at hac
      have hval := congrArg ZMod.val hac
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      exact hval

theorem evalClosedQF_iff (φ : PasForm) (hqf : φ.isQF) :
    evalClosedQF p φ = true ↔ φ.eval (p := p) (fun _ => 0) (fun _ => 0) := by
  induction φ with
  | atom a => exact evalPasAtom0_iff a
  | falsum => simp [evalClosedQF, PasForm.eval]
  | imp φ ψ ihφ ihψ =>
    simp only [evalClosedQF, Bool.or_eq_true, Bool.not_eq_true', PasForm.eval]
    rw [← Bool.not_eq_true, ihφ hqf.1, ihψ hqf.2]
    tauto
  | exK _ | exZ _ => simp [PasForm.isQF] at hqf

end EvalClosedQFProofs

end FODecide.Padic
