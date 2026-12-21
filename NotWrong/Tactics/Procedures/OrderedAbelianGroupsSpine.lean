/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsQE6
public import NotWrong.Tactics.Procedures.ColoredOrders
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Ordered Abelian Groups — Spine Colored Linear Order & Formula Translation

Translates group-quantifier-free closed `OAGForm 0 m` formulas to colored linear order formulas
`COForm c m` over the spine `OAGSpine G P E D`:
- `allValidColors kP E D`: compact computable list of valid `(isJump, isDisc, δ)` color tuples,
  automatically enforcing Axioms 3, 4, and 5a.
- `spineAxioms P E D`: computable `COForm` encoding Axioms 1, 2, 5b, and 6.
- `spineAxioms_sound`: every nontrivial OAG `G` satisfies `spineAxioms P E D`.
- `transOAG`: computable translation of group-QF `OAGForm 0 m` to `COForm c m` with
  `realize_transOAG`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

open FODecide.ColoredOrders

/-! ### `COForm` Boolean combinators -/

namespace COFormExt

def not {c n : ℕ} (φ : COForm c n) : COForm c n := .imp φ .falsum
def tru {c n : ℕ} : COForm c n := .imp .falsum .falsum
def or {c n : ℕ} (φ ψ : COForm c n) : COForm c n := .imp (not φ) ψ
def and {c n : ℕ} (φ ψ : COForm c n) : COForm c n := not (.imp φ (not ψ))
def all {c n : ℕ} (φ : COForm c (n + 1)) : COForm c n := not (.ex (not φ))

def bigOr {c n : ℕ} : List (COForm c n) → COForm c n
  | [] => .falsum
  | [φ] => φ
  | φ :: tl => or φ (bigOr tl)

def bigAnd {c n : ℕ} : List (COForm c n) → COForm c n
  | [] => tru
  | [φ] => φ
  | φ :: tl => and φ (bigAnd tl)

def colIn {c n : ℕ} (i : Fin n) (rs : List (Fin c)) : COForm c n :=
  bigOr (rs.map (.col i))

@[simp] theorem realize_not {c n : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c)
    (xs : Fin n → L) (φ : COForm c n) :
    (not φ).Realize col xs ↔ ¬ φ.Realize col xs := Iff.rfl

@[simp] theorem realize_tru {c n : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c)
    (xs : Fin n → L) :
    (tru (c := c) (n := n)).Realize col xs ↔ True := by simp [tru, COForm.Realize]

@[simp] theorem realize_or {c n : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c)
    (xs : Fin n → L) (φ ψ : COForm c n) :
    (or φ ψ).Realize col xs ↔ φ.Realize col xs ∨ ψ.Realize col xs := by
  simp only [or, not, COForm.Realize]; tauto

@[simp] theorem realize_and {c n : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c)
    (xs : Fin n → L) (φ ψ : COForm c n) :
    (and φ ψ).Realize col xs ↔ φ.Realize col xs ∧ ψ.Realize col xs := by
  simp only [and, not, COForm.Realize]; tauto

@[simp] theorem realize_all {c n : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c)
    (xs : Fin n → L) (φ : COForm c (n + 1)) :
    (all φ).Realize col xs ↔ ∀ a : L, φ.Realize col (Fin.snoc xs a) := by
  simp only [all, not, COForm.Realize]
  constructor
  · intro h a; by_contra ha; exact h ⟨a, ha⟩
  · rintro h ⟨a, ha⟩; exact ha (h a)

theorem realize_bigOr {c n : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c)
    (xs : Fin n → L) : ∀ (l : List (COForm c n)),
      (bigOr l).Realize col xs ↔ ∃ φ ∈ l, φ.Realize col xs
  | [] => by simp [bigOr, COForm.Realize]
  | [φ] => by simp [bigOr]
  | φ :: ψ :: tl => by
    simp only [bigOr, realize_or, realize_bigOr col xs (ψ :: tl), List.mem_cons]
    constructor
    · rintro (h | ⟨η, hη, hreal⟩)
      · exact ⟨φ, Or.inl rfl, h⟩
      · exact ⟨η, Or.inr hη, hreal⟩
    · rintro ⟨η, rfl | hη, hreal⟩
      · exact Or.inl hreal
      · exact Or.inr ⟨η, hη, hreal⟩

theorem realize_bigAnd {c n : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c)
    (xs : Fin n → L) : ∀ (l : List (COForm c n)),
      (bigAnd l).Realize col xs ↔ ∀ φ ∈ l, φ.Realize col xs
  | [] => by simp [bigAnd]
  | [φ] => by simp [bigAnd]
  | φ :: ψ :: tl => by
    simp only [bigAnd, realize_and, realize_bigAnd col xs (ψ :: tl), List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ η (rfl | hη)
      · exact h1
      · exact h2 η hη
    · intro h
      exact ⟨h φ (Or.inl rfl), fun η hη => h η (Or.inr hη)⟩

theorem realize_colIn {c n : ℕ} {L : Type*} [LinearOrder L] (col : L → Fin c)
    (xs : Fin n → L) (i : Fin n) (rs : List (Fin c)) :
    (colIn i rs).Realize col xs ↔ col (xs i) ∈ rs := by
  rw [colIn, realize_bigOr]
  constructor
  · rintro ⟨φ, hφ, hreal⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hφ
    rw [show col (xs i) = r from hreal]; exact hr
  · intro hmem
    exact ⟨.col i (col (xs i)), List.mem_map.2 ⟨_, hmem, rfl⟩, rfl⟩

end COFormExt

/-! ### Compact Color Representation for `(P, E, D)` -/

/-- A spine color specification: `(isJump, isDisc, δ)` where `δ` has `kP` rows of length `E`
    with entries in `{0, ..., D}`. -/
structure OAGColorSpec where
  isJump : Bool
  isDisc : Bool
  delta : List (List ℕ)
  deriving DecidableEq

/-- Cartesian product of `n` copies of `xs`. -/
def listPow {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => xs.flatMap fun a => (listPow xs n).map fun tl => a :: tl

theorem mem_listPow_iff {α : Type} (xs : List α) :
    ∀ {n : ℕ} (l : List α), l ∈ listPow xs n ↔ l.length = n ∧ ∀ a ∈ l, a ∈ xs
  | 0, [] => by simp [listPow]
  | 0, a :: tl => by simp [listPow]
  | n + 1, [] => by simp [listPow]
  | n + 1, a :: tl => by
    simp only [listPow, List.mem_flatMap, List.mem_map, List.length_cons, List.mem_cons]
    constructor
    · rintro ⟨a', ha', tl', htl', hcons⟩
      injection hcons with h1 h2; subst h1; subst h2
      have ⟨hlen, hmem⟩ := (mem_listPow_iff xs tl').1 htl'
      exact ⟨by omega, fun x hx => hx.elim (fun h => h ▸ ha') (hmem x)⟩
    · rintro ⟨hlen, hmem⟩
      refine ⟨a, hmem a (Or.inl rfl), tl,
        (mem_listPow_iff xs tl).2 ⟨by omega, fun x hx => hmem x (Or.inr hx)⟩, rfl⟩

/-- All valid `OAGColorSpec`s for `kP` primes, max exponent `E ≥ 1`, max dim `D ≥ 1`. -/
def allValidColors (kP E D : ℕ) : List OAGColorSpec :=
  let zeroRow (d : ℕ) : List ℕ := List.replicate (E - 1) 0 ++ [d]
  let discCol : OAGColorSpec :=
    { isJump := true, isDisc := true, delta := List.replicate kP (zeroRow 1) }
  let denseJumpCols : List OAGColorSpec :=
    (listPow (List.range (D + 1)) kP).map fun ds =>
      { isJump := true, isDisc := false, delta := ds.map zeroRow }
  let limitCols : List OAGColorSpec :=
    let rows := listPow (List.range (D + 1)) E
    (listPow rows kP).filterMap fun mat =>
      if mat.any (fun row => row.any (fun v => v ≥ 1)) then
        some { isJump := false, isDisc := false, delta := mat }
      else none
  discCol :: (denseJumpCols ++ limitCols)

def numColors (kP E D : ℕ) : ℕ := (allValidColors kP E D).length

theorem numColors_pos (kP E D : ℕ) : 0 < numColors kP E D := by
  simp [numColors, allValidColors]

def colorSpecAt (kP E D : ℕ) (r : Fin (numColors kP E D)) : OAGColorSpec :=
  (allValidColors kP E D)[r.val]'r.isLt

/-- Extract `δ(pIdx, k)` from an `OAGColorSpec`. -/
def OAGColorSpec.getDelta (cs : OAGColorSpec) (pIdx k : ℕ) : ℕ :=
  (cs.delta.getD pIdx []).getD k 0

/-- Sum of `δ(pIdx, j)` for `j ∈ [k1, k2)` (0-indexed). -/
def OAGColorSpec.sumDelta (cs : OAGColorSpec) (pIdx k1 k2 : ℕ) : ℕ :=
  ((List.range (k2 - k1)).map fun i => cs.getDelta pIdx (k1 + i)).sum

/-- Filter `Fin (numColors kP E D)` by a decidable predicate on `OAGColorSpec`. -/
def colorsWhere (kP E D : ℕ) (P : OAGColorSpec → Bool) : List (Fin (numColors kP E D)) :=
  (List.finRange (numColors kP E D)).filter fun r => P (colorSpecAt kP E D r)

theorem mem_colorsWhere_iff (kP E D : ℕ) (P : OAGColorSpec → Bool)
    (r : Fin (numColors kP E D)) :
    r ∈ colorsWhere kP E D P ↔ P (colorSpecAt kP E D r) = true := by
  simp [colorsWhere]

/-- Find the `Fin (numColors kP E D)` index of a valid `OAGColorSpec`. -/
def findColorIdx (kP E D : ℕ) (cs : OAGColorSpec) : Fin (numColors kP E D) :=
  match (List.finRange (numColors kP E D)).find? (fun r => decide (colorSpecAt kP E D r = cs)) with
  | some r => r
  | none => ⟨0, numColors_pos kP E D⟩

theorem colorSpecAt_findColorIdx {kP E D : ℕ} {cs : OAGColorSpec}
    (hmem : cs ∈ allValidColors kP E D) :
    colorSpecAt kP E D (findColorIdx kP E D cs) = cs := by
  unfold findColorIdx
  have hex : ∃ r ∈ List.finRange (numColors kP E D),
      decide (colorSpecAt kP E D r = cs) = true := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨i, hi⟩, List.mem_finRange _, decide_eq_true rfl⟩
  cases hfind : (List.finRange (numColors kP E D)).find? (fun r => decide (colorSpecAt kP E D r = cs)) with
  | none =>
    obtain ⟨r, hr, hdec⟩ := hex
    exact absurd hdec (by simp [List.find?_eq_none.1 hfind r hr])
  | some r =>
    have hspec := (List.find?_eq_some_iff_append.1 hfind).1
    exact of_decide_eq_true hspec

/-! ### Spine Axioms `Θ_{kP, E, D}` -/

/-- Computable `COForm` encoding Axioms 1, 2, 5b, and 6 over `Fin (numColors kP E D)`. -/
def spineAxioms (kP E D : ℕ) : COForm (numColors kP E D) 0 :=
  let c := numColors kP E D
  let jumpCols := colorsWhere kP E D (fun cs => cs.isJump)
  let nonJumpCols := colorsWhere kP E D (fun cs => !cs.isJump)
  -- Axiom 1: ∃ x, isJump x
  let ax1 : COForm c 0 := .ex (COFormExt.colIn (0 : Fin 1) jumpCols)
  -- Axiom 2: ∀ x y, x < y → ∃ z, isJump z ∧ (x = z ∨ x < z) ∧ z < y
  let ax2 : COForm c 0 :=
    if nonJumpCols.isEmpty then COFormExt.tru
    else COFormExt.all (COFormExt.all (.imp (.lt (0 : Fin 2) (1 : Fin 2))
      (.ex (COFormExt.and (COFormExt.colIn (2 : Fin 3) jumpCols)
        (COFormExt.and (COFormExt.or (.eq (0 : Fin 3) (2 : Fin 3)) (.lt (0 : Fin 3) (2 : Fin 3)))
          (.lt (2 : Fin 3) (1 : Fin 3)))))))
  -- Axiom 5b: ∀ x, ¬ isJump x → ∃ y, x < y
  let ax5b : COForm c 0 :=
    if nonJumpCols.isEmpty then COFormExt.tru
    else COFormExt.all (.imp (COFormExt.colIn (0 : Fin 1) nonJumpCols)
      (.ex (.lt (0 : Fin 2) (1 : Fin 2))))
  -- Axiom 6: for each p < kP, ∀ x, (¬ isJump x ∧ ∃ k < E - 1, δ p k x ≥ 1) →
  --   ∀ y, x < y → ∃ z, x < z ∧ z < y ∧ ∃ k < E, δ p k z ≥ 1
  let ax6List : List (COForm c 0) :=
    if E ≤ 1 then []
    else (List.range kP).map fun pIdx =>
      let srcCols := colorsWhere kP E D (fun cs =>
        !cs.isJump && (List.range (E - 1)).any (fun k => decide (1 ≤ cs.getDelta pIdx k)))
      let dstCols := colorsWhere kP E D (fun cs =>
        (List.range E).any (fun k => decide (1 ≤ cs.getDelta pIdx k)))
      COFormExt.all (.imp (COFormExt.colIn (0 : Fin 1) srcCols)
        (COFormExt.all (.imp (.lt (0 : Fin 2) (1 : Fin 2))
          (.ex (COFormExt.and (.lt (0 : Fin 3) (2 : Fin 3))
            (COFormExt.and (.lt (2 : Fin 3) (1 : Fin 3))
              (COFormExt.colIn (2 : Fin 3) dstCols)))))))
  COFormExt.bigAnd ([ax1, ax2, ax5b] ++ ax6List)

/-! ### Spine of an Ordered Abelian Group `G` and Soundness of `spineAxioms` -/

section OAGSpineSection

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The spine `L_P(G)` of an ordered abelian group `G` for a list of primes `P`. -/
def OAGSpine (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (P : List ℕ) : Type _ :=
  { H : CSub G // IsJump H ∨ ∃ p ∈ P, HasJumpDimAtLeast p H 1 }

noncomputable instance instLinearOrderOAGSpine (P : List ℕ) : LinearOrder (OAGSpine G P) :=
  Subtype.instLinearOrder _

/-- Exact `HasQuotDimAtLeast` capped at `D`: largest `r ≤ D` such that `HasQuotDimAtLeast p H k1 k2 r`. -/
noncomputable def quotDimCap (p : ℕ) (H : CSub G) (k1 k2 D : ℕ) : ℕ :=
  open Classical in
  match ((List.range (D + 1)).reverse).find? (fun r => decide (HasQuotDimAtLeast p H k1 k2 r)) with
  | some r => r
  | none => 0

/-- `HasQuotDimAtLeast p H k1 k2 0` always holds. -/
theorem hasQuotDimAtLeast_zero (p : ℕ) (H : CSub G) (k1 k2 : ℕ) :
    HasQuotDimAtLeast p H k1 k2 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩

/-- Monotonicity of `HasQuotDimAtLeast` in `r`. -/
theorem hasQuotDimAtLeast_mono {p : ℕ} {H : CSub G} {k1 k2 r1 r2 : ℕ}
    (hle : r1 ≤ r2) (h : HasQuotDimAtLeast p H k1 k2 r2) :
    HasQuotDimAtLeast p H k1 k2 r1 := by
  obtain ⟨u, hu, hind⟩ := h
  let emb : Fin r1 → Fin r2 := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  refine ⟨fun i => u (emb i), fun i => hu (emb i), fun c hcp ⟨i0, hi0⟩ => ?_⟩
  let c' : Fin r2 → ℕ := fun j => if hlt : j.val < r1 then c ⟨j.val, hlt⟩ else 0
  have hc'p : ∀ j, c' j < p := fun j => by
    dsimp only [c']; split_ifs with hlt
    · exact hcp ⟨j.val, hlt⟩
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hcp i0)
  have hc'ne : ∃ j, c' j ≠ 0 := ⟨emb i0, by simp [c', emb, i0.isLt, hi0]⟩
  have hsum : (Finset.univ.sum fun j : Fin r2 => c' j • u j) =
      Finset.univ.sum fun i : Fin r1 => c i • u (emb i) := by
    classical
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [emb] using congrArg Fin.val h))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [c', emb, i.isLt]
    · intro j _ hj
      have hge : ¬ j.val < r1 := fun hlt => hj (Finset.mem_image.2 ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [c', hge]
  rw [← hsum]
  exact hind c' hc'p hc'ne

theorem quotDimCap_le (p : ℕ) (H : CSub G) (k1 k2 D : ℕ) :
    quotDimCap (G := G) p H k1 k2 D ≤ D := by
  classical
  unfold quotDimCap
  cases hfind : ((List.range (D + 1)).reverse).find? (fun r => decide (HasQuotDimAtLeast p H k1 k2 r)) with
  | none => exact Nat.zero_le D
  | some r =>
    have hmem : r ∈ (List.range (D + 1)).reverse := List.mem_of_find?_eq_some hfind
    rw [List.mem_reverse, List.mem_range] at hmem
    exact Nat.lt_succ_iff.1 hmem

theorem hasQuotDimAtLeast_iff_le_quotDimCap (p : ℕ) (H : CSub G) (k1 k2 D r : ℕ) (hr : r ≤ D) :
    HasQuotDimAtLeast p H k1 k2 r ↔ r ≤ quotDimCap (G := G) p H k1 k2 D := by
  classical
  unfold quotDimCap
  cases hfind : ((List.range (D + 1)).reverse).find? (fun r => decide (HasQuotDimAtLeast p H k1 k2 r)) with
  | none =>
    have h0 := List.find?_eq_none.1 hfind 0 (by rw [List.mem_reverse, List.mem_range]; omega)
    exact absurd (decide_eq_true (hasQuotDimAtLeast_zero p H k1 k2)) (by simpa using h0)
  | some m =>
    have hm_holds : HasQuotDimAtLeast p H k1 k2 m :=
      of_decide_eq_true (List.find?_eq_some_iff_append.1 hfind).1
    constructor
    · intro hhr
      by_contra hgt; push Not at hgt
      have hbefore : ∀ a, a ∈ ((List.range (D + 1)).reverse) →
          m < a → decide (HasQuotDimAtLeast p H k1 k2 a) = false := by
        intro a _ hma
        -- `a` appears before `m` in `(List.range (D + 1)).reverse`
        have ha_mem := List.mem_of_find?_eq_some hfind
        rw [List.mem_reverse, List.mem_range] at ha_mem
        by_contra hne
        have htrue : decide (HasQuotDimAtLeast p H k1 k2 a) = true := by
          cases h : decide (HasQuotDimAtLeast p H k1 k2 a) <;> simp_all
        -- Since `find?` returned `some m`, no earlier element satisfies the predicate.
        have hidx := List.find?_eq_some_iff_getElem.1 hfind
        obtain ⟨_, i, hi, hget, hprev⟩ := hidx
        have hrev : ∀ (j : ℕ) (hj : j < (List.range (D + 1)).reverse.length),
            ((List.range (D + 1)).reverse)[j]'hj = D - j := by
          intro j hj
          rw [List.getElem_reverse, List.getElem_range]
          simp only [List.length_reverse, List.length_range] at hj ⊢; omega
        have hm_eq : m = D - i := by rw [← hget, hrev i hi]
        have ha_le : a ≤ D := by
          have : a ∈ (List.range (D + 1)).reverse := by assumption
          rw [List.mem_reverse, List.mem_range] at this; omega
        have hj_lt : D - a < i := by omega
        have hDa_lt : D - a < (List.range (D + 1)).reverse.length := by
          simp only [List.length_reverse, List.length_range]; omega
        have hfa := hprev (D - a) hj_lt
        rw [hrev (D - a) hDa_lt, show D - (D - a) = a by omega] at hfa
        simp [htrue] at hfa
      have hr_mem : r ∈ (List.range (D + 1)).reverse := by rw [List.mem_reverse, List.mem_range]; omega
      exact absurd (decide_eq_true hhr) (by rw [hbefore r hr_mem hgt]; decide)
    · intro hle
      exact hasQuotDimAtLeast_mono hle hm_holds

/-- Equivalence `HasJumpDimAtLeast p H r ↔ HasQuotDimAtLeast p H 1 0 r` for `p.Prime`. -/
theorem hasJumpDimAtLeast_iff_hasQuotDimAtLeast {p : ℕ} (hp : p.Prime) (H : CSub G) (r : ℕ) :
    HasJumpDimAtLeast p H r ↔ HasQuotDimAtLeast p H 1 0 r := by
  constructor
  · rintro ⟨u, hu, hind⟩
    refine ⟨u, fun i H' hH' => ?_, fun c hcp hcne => by simp only [↓reduceIte]; exact hind c hcp hcne⟩
    have hmem := (mem_add_nsmul_iff_H_n_lt hp.two_le (hu i).1 H').2 (by rw [(hu i).2]; exact hH')
    simpa [pow_one] using hmem
  · rintro ⟨u, hu, hind⟩
    have hind' : ∀ c : Fin r → ℕ, (∀ i, c i < p) → (∃ i, c i ≠ 0) →
        ¬ ∃ h ∈ H, ∃ g : G, (Finset.univ.sum fun i => c i • u i) = h + p • g := by
      intro c hcp hcne; have := hind c hcp hcne; simpa only [↓reduceIte] using this
    refine ⟨u, fun i => ?_, hind'⟩
    have hui_not : ¬ ∃ h ∈ H, ∃ g : G, u i = h + p • g := by
      let c : Fin r → ℕ := fun j => if j = i then 1 else 0
      have hcp : ∀ j, c j < p := fun j => by dsimp [c]; split_ifs; exact hp.one_lt; exact hp.pos
      have hcne : ∃ j, c j ≠ 0 := ⟨i, by simp [c]⟩
      have hsum : (Finset.univ.sum fun j => c j • u j) = u i := by
        simp [c]
      rw [← hsum]; exact hind' c hcp hcne
    have hndiv : ¬ ∃ g : G, u i = p • g := fun ⟨g, hg⟩ => hui_not ⟨0, H.zero_mem, g, by simpa using hg⟩
    refine ⟨hndiv, ?_⟩
    have h1 : ∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, u i = h + p • g := fun H' hH' => by
      simpa [pow_one] using hu i H' hH'
    have hH_iff : ∀ H' : CSub G, (∃ h ∈ H', ∃ g : G, u i = h + p • g) ↔ H_n p (u i) < H' :=
      fun H' => mem_add_nsmul_iff_H_n_lt hp.two_le hndiv H'
    apply le_antisymm
    · by_contra hgt; exact lt_irrefl _ ((hH_iff _).1 (h1 _ (lt_of_not_ge hgt)))
    · by_contra hlt; exact hui_not ((hH_iff H).2 (lt_of_not_ge hlt))

/-- For a jump `H = archLower d`, `PlusSub p k H + p • G = archUpper d + p • G` is independent of `k ≥ 1`,
    so `HasQuotDimAtLeast p H k (k + 1) r` is false for `r ≥ 1`. -/
theorem not_hasQuotDimAtLeast_of_isJump {p : ℕ} (hp : p.Prime) {H : CSub G} (hJ : IsJump H)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ¬ HasQuotDimAtLeast p H k (k + 1) r := by
  obtain ⟨d, hd, rfl⟩ := hJ
  rintro ⟨u, hu, hind⟩
  let i0 : Fin r := ⟨0, hr⟩
  let c : Fin r → ℕ := fun j => if j = i0 then 1 else 0
  have hcp : ∀ j, c j < p := fun j => by dsimp [c]; split_ifs; exact hp.one_lt; exact hp.pos
  have hcne : ∃ j, c j ≠ 0 := ⟨i0, by simp [c]⟩
  have hnot := hind c hcp hcne
  simp only [Nat.succ_ne_zero, ↓reduceIte, c, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ] at hnot
  apply hnot
  have hlt : archLower d < archUpper d := archLower_lt_archUpper hd
  obtain ⟨h, hh, g, heq⟩ := hu i0 (archUpper d) hlt
  refine ⟨h, fun H' hH' => ?_, (p ^ (k - 1)) • g, ?_⟩
  · have hU_le : archUpper d ≤ H' := archUpper_le_of_mem ((mem_csub_iff_archLower_lt hd H').2 hH')
    exact ⟨h, hU_le _ hh, 0, by simp⟩
  · rw [heq, ← mul_smul, ← pow_succ', Nat.sub_add_cancel hk]

/-- For a discrete jump `H` with `IsStep H step0`, `HasQuotDimAtLeast p H k 0 1` holds and
    `HasQuotDimAtLeast p H k 0 2` fails for any prime `p` and `k ≥ 1`. -/
theorem hasQuotDimAtLeast_of_isDiscreteAt {p : ℕ} (hp : p.Prime) {H : CSub G}
    (hdisc : IsDiscreteAt H) {k : ℕ} (hk : 1 ≤ k) :
    HasQuotDimAtLeast p H k 0 1 ∧ ¬ HasQuotDimAtLeast p H k 0 2 := by
  obtain ⟨step0, hstep0⟩ := hdisc
  have hH_eq : H = archLower step0 := (archLower_eq_of_isStep hstep0).symm
  constructor
  · refine ⟨fun _ => step0, fun _ H' hH' => ⟨step0, step_mem_of_lt hstep0 hH', 0, by simp⟩,
      fun c hcp ⟨i, hi⟩ => ?_⟩
    simp only [↓reduceIte, Fin.sum_univ_one]
    have hci_pos : 0 < c 0 := by
      have : i = 0 := Subsingleton.elim i 0; subst this; omega
    have hci_lt : c 0 < p := hcp 0
    rintro ⟨h, hh, g, heq⟩
    have hpg : p • g ∈ archUpper step0 := by
      have h1 : p • g = c 0 • step0 - h := by rw [heq]; abel
      rw [h1]
      have hH_le_U : H ≤ archUpper step0 := le_of_lt (hH_eq ▸ archLower_lt_archUpper (ne_of_gt hstep0.1))
      exact (archUpper step0).sub_mem ((archUpper step0).nsmul_mem (mem_archUpper step0) (c 0))
        (hH_le_U _ hh)
    have hgU : g ∈ archUpper step0 := (archUpper step0).mem_of_nsmul_mem' hp.pos hpg
    have hg_plus : ∀ H' : CSub G, H < H' → g ∈ H' := fun H' hH' =>
      archUpper_le_of_mem ((mem_csub_iff_archLower_lt (ne_of_gt hstep0.1) H').2 (hH_eq ▸ hH')) _ hgU
    obtain ⟨m, hm⟩ := exists_zsmul_step_sub_mem hstep0 hg_plus
    have hdiff : ((c 0 : ℤ) - (p : ℤ) * m) • step0 ∈ H := by
      have h1 : ((c 0 : ℤ) - (p : ℤ) * m) • step0 = h + p • (g - m • step0) := by
        rw [sub_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, heq, smul_sub]
        abel
      rw [h1]; exact H.add_mem hh (H.nsmul_mem hm p)
    have hzero := (zsmul_step_mem_iff hstep0 _).1 hdiff
    have hdvd : (p : ℤ) ∣ (c 0 : ℤ) := ⟨m, by omega⟩
    have hdvd' : p ∣ c 0 := Int.natCast_dvd_natCast.1 hdvd
    exact absurd (Nat.le_of_dvd hci_pos hdvd') (by omega)
  · rintro ⟨u, hu, hind⟩
    -- Directly: for each `i`, `u i ∈ archUpper step0 + p^k • G`, so `u i = m_i • step0 + h_i + p • g_i`
    have hex_m : ∀ i : Fin 2, ∃ m : ℕ, m < p ∧ ∃ h ∈ H, ∃ g : G, u i = m • step0 + h + p • g := by
      intro i
      obtain ⟨h1, hh1, g1, heq1⟩ := hu i (archUpper step0) (hH_eq ▸ archLower_lt_archUpper (ne_of_gt hstep0.1))
      have hh1_plus : ∀ H' : CSub G, H < H' → h1 ∈ H' := fun H' hH' =>
        archUpper_le_of_mem ((mem_csub_iff_archLower_lt (ne_of_gt hstep0.1) H').2 (hH_eq ▸ hH')) _ hh1
      obtain ⟨r, hr⟩ := exists_zsmul_step_sub_mem hstep0 hh1_plus
      let m : ℕ := (r % (p : ℤ)).toNat
      have hm_lt : m < p := by
        have h1' : 0 ≤ r % (p : ℤ) := Int.emod_nonneg r (by exact_mod_cast hp.ne_zero)
        have h2' : r % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos r (by exact_mod_cast hp.pos)
        omega
      let q : ℤ := r / (p : ℤ)
      have hr_eq : r = (m : ℤ) + (p : ℤ) * q := by
        have h1' : 0 ≤ r % (p : ℤ) := Int.emod_nonneg r (by exact_mod_cast hp.ne_zero)
        have hdiv : r % (p : ℤ) + (p : ℤ) * (r / (p : ℤ)) = r := Int.emod_add_mul_ediv r (p : ℤ)
        have hm_eq : (m : ℤ) = r % (p : ℤ) := Int.toNat_of_nonneg h1'
        dsimp only [q]; linarith
      refine ⟨m, hm_lt, h1 - r • step0, hr, q • step0 + (p ^ (k - 1)) • g1, ?_⟩
      have hpk : (p ^ k) • g1 = p • ((p ^ (k - 1)) • g1) := by
        rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hk]
      have h3 : (m : ℤ) • step0 + ((p : ℤ) * q) • step0 = r • step0 := by
        rw [← add_zsmul, ← hr_eq]
      have h4 : p • (q • step0) = ((p : ℤ) * q) • step0 := by
        rw [← natCast_zsmul, mul_zsmul]
      rw [heq1, hpk, smul_add, h4]
      have h5 : m • step0 + ((p : ℤ) * q) • step0 = r • step0 := by
        rw [← natCast_zsmul]; exact h3
      have h6 : r • step0 + (h1 - r • step0) = h1 := by abel
      calc h1 + p • ((p ^ (k - 1)) • g1)
          = (r • step0 + (h1 - r • step0)) + p • ((p ^ (k - 1)) • g1) := by rw [h6]
        _ = ((m • step0 + ((p : ℤ) * q) • step0) + (h1 - r • step0)) + p • ((p ^ (k - 1)) • g1) := by rw [h5]
        _ = m • step0 + (h1 - r • step0) + (((p : ℤ) * q) • step0 + p • ((p ^ (k - 1)) • g1)) := by abel
    obtain ⟨m0, hm0, h0, hh0, g0, heq0⟩ := hex_m 0
    obtain ⟨m1, hm1, h1, hh1, g1, heq1⟩ := hex_m 1
    -- Pick nonzero `(c0, c1) ∈ (Fin p)^2` with `p ∣ c0 * m0 + c1 * m1`
    have hex_c : ∃ c0 c1 : ℕ, c0 < p ∧ c1 < p ∧ (c0 ≠ 0 ∨ c1 ≠ 0) ∧ p ∣ c0 * m0 + c1 * m1 := by
      by_cases hm0_0 : m0 = 0
      · exact ⟨1, 0, hp.one_lt, hp.pos, Or.inl (by omega), by simp [hm0_0]⟩
      · by_cases hm1_0 : m1 = 0
        · exact ⟨0, 1, hp.pos, hp.one_lt, Or.inr (by omega), by simp [hm1_0]⟩
        · exact ⟨m1, p - m0, hm1, by omega, Or.inl hm1_0, by
            refine ⟨m1, ?_⟩
            have hle : m0 ≤ p := le_of_lt hm0
            zify [hle]; ring⟩
    obtain ⟨c0, c1, hc0, hc1, hne, ⟨q, hq⟩⟩ := hex_c
    let c : Fin 2 → ℕ := ![c0, c1]
    have hcp : ∀ j, c j < p := fun j => by
      match j with
      | ⟨0, _⟩ => exact hc0
      | ⟨1, _⟩ => exact hc1
    have hcne : ∃ j, c j ≠ 0 := hne.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
    apply (by simpa only [↓reduceIte] using hind c hcp hcne)
    refine ⟨c0 • h0 + c1 • h1, H.add_mem (H.nsmul_mem hh0 c0) (H.nsmul_mem hh1 c1),
      q • step0 + c0 • g0 + c1 • g1, ?_⟩
    simp only [Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      heq0, heq1, smul_add, ← mul_smul]
    have hstep_eq : (c0 * m0) • step0 + (c1 * m1) • step0 = p • (q • step0) := by
      rw [← add_smul, hq, mul_smul]
    calc ((c0 * m0) • step0 + c0 • h0 + (c0 * p) • g0) +
            ((c1 * m1) • step0 + c1 • h1 + (c1 * p) • g1)
        = ((c0 * m0) • step0 + (c1 * m1) • step0) + (c0 • h0 + c1 • h1) +
            ((p * c0) • g0 + (p * c1) • g1) := by rw [mul_comm c0 p, mul_comm c1 p]; abel
      _ = p • (q • step0) + (c0 • h0 + c1 • h1) + (p • (c0 • g0) + p • (c1 • g1)) := by
            rw [hstep_eq, mul_smul, mul_smul]
      _ = (c0 • h0 + c1 • h1) + ((p * q) • step0 + (p * c0) • g0 + (p * c1) • g1) := by
            rw [mul_smul, mul_smul, mul_smul]; abel

/-- **Filtration Dimension Additivity** for `V_k(p, H) = (PlusSub p k H + p • G) / (H + p • G)`:
    For `1 ≤ k1 < k2` and `p.Prime`, `HasQuotDimAtLeast p H k1 k2 r1` and
    `HasQuotDimAtLeast p H k2 k3 r2` combine to `HasQuotDimAtLeast p H k1 k3 (r1 + r2)`! -/
theorem hasQuotDimAtLeast_add {p : ℕ} (hp : p.Prime) (H : CSub G)
    {k1 k2 k3 r1 r2 : ℕ} (hk1 : 1 ≤ k1) (hk12 : k1 ≤ k2) (hk23 : k3 = 0 ∨ k2 ≤ k3)
    (h1 : HasQuotDimAtLeast p H k1 k2 r1) (h2 : HasQuotDimAtLeast p H k2 k3 r2) :
    HasQuotDimAtLeast p H k1 k3 (r1 + r2) := by
  obtain ⟨u1, hu1, hind1⟩ := h1
  obtain ⟨u2, hu2, hind2⟩ := h2
  have hk2_pos : 1 ≤ k2 := le_trans hk1 hk12
  let u : Fin (r1 + r2) → G := Fin.append u1 u2
  refine ⟨u, fun i H' hH' => ?_, fun c hcp hcne => ?_⟩
  · refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
    · simpa [u, Fin.append_left] using hu1 i1 H' hH'
    · obtain ⟨h, hh, g, heq⟩ := hu2 i2 H' hH'
      refine ⟨h, hh, (p ^ (k2 - k1)) • g, ?_⟩
      simpa [u, Fin.append_right, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hk12] using heq
  · let c1 : Fin r1 → ℕ := fun i => c (Fin.castAdd r2 i)
    let c2 : Fin r2 → ℕ := fun j => c (Fin.natAdd r1 j)
    have hsum : (Finset.univ.sum fun i => c i • u i) =
        (Finset.univ.sum fun i => c1 i • u1 i) + (Finset.univ.sum fun j => c2 j • u2 j) := by
      rw [Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by simp [u, c1, Fin.append_left]
      · exact Finset.sum_congr rfl fun j _ => by simp [u, c2, Fin.append_right]
    -- Helper: `∑ c2 j • u2 j ∈ PlusSub p k2 H`
    have hsum2_plus : ∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G,
        (Finset.univ.sum fun j => c2 j • u2 j) = h + (p ^ k2) • g := by
      intro H' hH'
      have hterm : ∀ j : Fin r2, ∃ h ∈ H', ∃ g : G, c2 j • u2 j = h + (p ^ k2) • g := fun j => by
        obtain ⟨h, hh, g, heq⟩ := hu2 j H' hH'
        exact ⟨c2 j • h, H'.nsmul_mem hh _, c2 j • g, by rw [heq, smul_add, smul_comm]⟩
      choose h hh g hg using hterm
      refine ⟨Finset.univ.sum h, H'.sum_mem _ (fun j _ => hh j), Finset.univ.sum g, ?_⟩
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hg j
    by_cases hc1_ne : ∃ i, c1 i ≠ 0
    · have hind1' := hind1 c1 (fun i => hcp _) hc1_ne
      simp only [show k2 ≠ 0 by omega, ↓reduceIte] at hind1'
      split_ifs with hk3
      · rintro ⟨h, hh, g, heq⟩
        apply hind1'
        refine ⟨h - Finset.univ.sum (fun j => c2 j • u2 j), fun H' hH' => ?_, g, ?_⟩
        · obtain ⟨h2', hh2', g2', heq2'⟩ := hsum2_plus H' hH'
          refine ⟨h - h2', H'.sub_mem (le_of_lt hH' _ hh) hh2', -g2', ?_⟩
          rw [heq2', smul_neg]; abel
        · rw [hsum] at heq; rw [← sub_eq_iff_eq_add.2 heq]; abel
      · rintro ⟨w, hw, g, heq⟩
        have hk23' : k2 ≤ k3 := hk23.resolve_left hk3
        apply hind1'
        refine ⟨w - Finset.univ.sum (fun j => c2 j • u2 j), fun H' hH' => ?_, g, ?_⟩
        · obtain ⟨h2', hh2', g2', heq2'⟩ := hsum2_plus H' hH'
          obtain ⟨hw', hhw', gw', heqw'⟩ := hw H' hH'
          refine ⟨hw' - h2', H'.sub_mem hhw' hh2', (p ^ (k3 - k2)) • gw' - g2', ?_⟩
          rw [heqw', heq2', smul_sub, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hk23']; abel
        · rw [hsum] at heq; rw [← sub_eq_iff_eq_add.2 heq]; abel
    · push Not at hc1_ne
      have hc2_ne : ∃ j, c2 j ≠ 0 := by
        obtain ⟨i, hi⟩ := hcne
        refine Fin.addCases (fun i1 h => absurd h (not_not.2 (hc1_ne i1))) (fun i2 h => ⟨i2, h⟩) i hi
      have hsum1_0 : (Finset.univ.sum fun i => c1 i • u1 i) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hc1_ne i]
      rw [hsum, hsum1_0, zero_add]
      exact hind2 c2 (fun j => hcp _) hc2_ne

/-- **Filtration Dimension Subadditivity** (reverse direction): if `HasQuotDimAtLeast p H k1 k3 r`,
    then there exist `r1, r2` with `r1 + r2 = r`, `HasQuotDimAtLeast p H k1 k2 r1`, and
    `HasQuotDimAtLeast p H k2 k3 r2`! -/
theorem hasQuotDimAtLeast_split {p : ℕ} (hp : p.Prime) (H : CSub G)
    {k1 k2 k3 : ℕ} (hk1 : 1 ≤ k1) (hk12 : k1 ≤ k2) (hk23 : k3 = 0 ∨ k2 ≤ k3) :
    ∀ (r : ℕ), HasQuotDimAtLeast p H k1 k3 r →
      ∃ r1 r2 : ℕ, r1 + r2 = r ∧
        HasQuotDimAtLeast p H k1 k2 r1 ∧ HasQuotDimAtLeast p H k2 k3 r2 := by
  intro r hr
  -- Induction on `r`: if `u : Fin r → G` witnesses `HasQuotDimAtLeast p H k1 k3 r`,
  -- take a maximal subset of `span_{𝔽_p}(u)` independent mod `V_{k2}` (size `r1`),
  -- then Gaussian elimination over `𝔽_p` gives `r2 = r - r1` independent vectors in `V_{k2}`!
  classical
  have hk2_pos : 1 ≤ k2 := le_trans hk1 hk12
  -- Represent `r`-dimensional `𝔽_p`-subspace `W ⊆ V_{k1} / V_{k3}` and its intersection with `V_{k2} / V_{k3}`:
  obtain ⟨u, hu, hind⟩ := hr
  let K : Submodule (ZMod p) (Fin r → ZMod p) :=
    { carrier := { c | ∃ w : G, (∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k2) • g) ∧
        ∃ g : G, (Finset.univ.sum fun i => (c i).val • u i) = w + p • g }
      zero_mem' := ⟨0, fun H' _ => ⟨0, H'.zero_mem, 0, by simp⟩, 0, by simp⟩
      add_mem' := by
        rintro a b ⟨wa, hwa, ga, hea⟩ ⟨wb, hwb, gb, heb⟩
        -- `(a i + b i).val = a i.val + b i.val - q_i * p`
        have hval : ∀ i : Fin r, ∃ q : ℕ, (a i).val + (b i).val = (a i + b i).val + p * q := by
          intro i
          have h1 : ((a i + b i).val : ℕ) = ((a i).val + (b i).val) % p := by
            haveI : NeZero p := ⟨hp.ne_zero⟩
            exact ZMod.val_add (a i) (b i)
          exact ⟨((a i).val + (b i).val) / p, by rw [h1, Nat.mod_add_div]⟩
        choose q hq using hval
        refine ⟨wa + wb, fun H' hH' => ?_, ga + gb - Finset.univ.sum (fun i => q i • u i), ?_⟩
        · obtain ⟨ha, hha, ga', hwa'⟩ := hwa H' hH'
          obtain ⟨hb, hhb, gb', hwb'⟩ := hwb H' hH'
          exact ⟨ha + hb, H'.add_mem hha hhb, ga' + gb', by rw [hwa', hwb', smul_add]; abel⟩
        · have hsum_ab : (Finset.univ.sum fun i => (a i).val • u i) +
              (Finset.univ.sum fun i => (b i).val • u i) =
              (Finset.univ.sum fun i => (a i + b i).val • u i) +
              p • (Finset.univ.sum fun i => q i • u i) := by
            rw [← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← add_smul, hq i, add_smul, mul_smul]
          rw [hea, heb] at hsum_ab
          rw [smul_sub, smul_add]
          have h2 : (wa + p • ga) + (wb + p • gb) = (wa + wb) + (p • ga + p • gb) := by abel
          rw [h2] at hsum_ab
          exact eq_sub_of_add_eq hsum_ab.symm |>.trans (by abel)
      smul_mem' := by
        rintro s a ⟨wa, hwa, ga, hea⟩
        have hval : ∀ i : Fin r, ∃ q : ℕ, s.val * (a i).val = (s * a i).val + p * q := by
          intro i
          have h1 : ((s * a i).val : ℕ) = (s.val * (a i).val) % p := by
            haveI : NeZero p := ⟨hp.ne_zero⟩
            exact ZMod.val_mul s (a i)
          exact ⟨(s.val * (a i).val) / p, by rw [h1, Nat.mod_add_div]⟩
        choose q hq using hval
        refine ⟨s.val • wa, fun H' hH' => ?_, s.val • ga - Finset.univ.sum (fun i => q i • u i), ?_⟩
        · obtain ⟨ha, hha, ga', hwa'⟩ := hwa H' hH'
          exact ⟨s.val • ha, H'.nsmul_mem hha _, s.val • ga', by rw [hwa', smul_add, smul_comm]⟩
        · have hsum_sa : s.val • (Finset.univ.sum fun i => (a i).val • u i) =
              (Finset.univ.sum fun i => (s * a i).val • u i) +
              p • (Finset.univ.sum fun i => q i • u i) := by
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_smul, hq i, add_smul, mul_smul]
          rw [hea, smul_add, smul_comm s.val p ga] at hsum_sa
          rw [smul_sub]
          exact eq_sub_of_add_eq hsum_sa.symm |>.trans (by abel) }
  haveI : Fact p.Prime := ⟨hp⟩
  -- Pick a `ZMod p`-basis of `K` (size `r2`) and a `ZMod p`-basis of `(Fin r → ZMod p) ⧸ K` (size `r1`)!
  let r2 := Module.finrank (ZMod p) K
  let r1 := Module.finrank (ZMod p) ((Fin r → ZMod p) ⧸ K)
  have hr_eq : r1 + r2 = r := by
    have h := Submodule.finrank_quotient_add_finrank K
    simpa [r1, r2, Module.finrank_fin_fun] using h
  let b2 : Module.Basis (Fin r2) (ZMod p) K := Module.finBasis (ZMod p) K
  let b1 : Module.Basis (Fin r1) (ZMod p) ((Fin r → ZMod p) ⧸ K) := Module.finBasis (ZMod p) _
  -- Lift `b1` to vectors `v1 : Fin r1 → (Fin r → ZMod p)`
  have hlift : ∀ i : Fin r1, ∃ v : Fin r → ZMod p, Submodule.Quotient.mk v = b1 i :=
    fun i => Submodule.Quotient.mk_surjective K (b1 i)
  choose v1 hv1 using hlift
  let evalVec (v : Fin r → ZMod p) : G := Finset.univ.sum fun j => (v j).val • u j
  -- Helper: `evalVec (∑ d i • w i) ≡ ∑ d i • evalVec (w i) (mod p • G)`
  have heval_lin : ∀ {t : ℕ} (d : Fin t → ℕ) (w : Fin t → (Fin r → ZMod p)),
      ∃ g : G, (Finset.univ.sum fun i => d i • evalVec (w i)) =
        evalVec (Finset.univ.sum fun i => (d i : ZMod p) • w i) + p • g := by
    intro t d w
    have hcoeff : ∀ j : Fin r, ∃ q : ℕ,
        (Finset.univ.sum fun i : Fin t => d i * (w i j).val) =
        ((Finset.univ.sum fun i : Fin t => (d i : ZMod p) * w i j).val) + p * q := by
      intro j
      have hmod : ((Finset.univ.sum fun i : Fin t => (d i : ZMod p) * w i j).val) =
          (Finset.univ.sum fun i : Fin t => d i * (w i j).val) % p := by
        rw [← ZMod.val_natCast]
        congr 1
        simp [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact ⟨(Finset.univ.sum fun i : Fin t => d i * (w i j).val) / p, by rw [hmod, Nat.mod_add_div]⟩
    choose q hq using hcoeff
    refine ⟨Finset.univ.sum fun j => q j • u j, ?_⟩
    dsimp only [evalVec]
    simp_rw [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, hq j, add_smul, mul_smul]
    congr 2; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨r1, r2, hr_eq, ?_, ?_⟩
  · -- `HasQuotDimAtLeast p H k1 k2 r1` via `evalVec (v1 i)`
    refine ⟨fun i => evalVec (v1 i), fun i H' hH' => ?_, fun d hdp hdne => ?_⟩
    · have hterm : ∀ j : Fin r, ∃ h ∈ H', ∃ g : G, (v1 i j).val • u j = h + (p ^ k1) • g := fun j => by
        obtain ⟨h, hh, g, heq⟩ := hu j H' hH'
        exact ⟨(v1 i j).val • h, H'.nsmul_mem hh _, (v1 i j).val • g, by rw [heq, smul_add, smul_comm]⟩
      choose h hh g hg using hterm
      refine ⟨Finset.univ.sum h, H'.sum_mem _ (fun j _ => hh j), Finset.univ.sum g, ?_⟩
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hg j
    · simp only [show k2 ≠ 0 by omega, ↓reduceIte]
      rintro ⟨w, hw, g, heq⟩
      obtain ⟨g0, hg0⟩ := heval_lin d v1
      have hmemK : (Finset.univ.sum fun i => (d i : ZMod p) • v1 i) ∈ K :=
        ⟨w, hw, g - g0, by
          rw [hg0] at heq
          have h1 : evalVec (Finset.univ.sum fun i => (d i : ZMod p) • v1 i) =
              w + p • (g - g0) := by
            rw [smul_sub]
            exact (eq_sub_of_add_eq (by rw [heq])).trans (by abel)
          exact h1⟩
      have hq0 : (Finset.univ.sum fun i => (d i : ZMod p) • b1 i) = 0 := by
        have h1 : K.mkQ (Finset.univ.sum fun i => (d i : ZMod p) • v1 i) = 0 :=
          (Submodule.Quotient.mk_eq_zero K).2 hmemK
        rw [map_sum] at h1
        simpa [map_smul, hv1] using h1
      have hlin := Fintype.linearIndependent_iff.1 b1.linearIndependent (fun i => (d i : ZMod p)) hq0
      obtain ⟨i0, hi0⟩ := hdne
      have hd0 : (d i0 : ZMod p) = 0 := hlin i0
      have hdvd : p ∣ d i0 := (ZMod.natCast_eq_zero_iff (d i0) p).1 hd0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd) (not_le_of_gt (hdp i0))
  · -- `HasQuotDimAtLeast p H k2 k3 r2` via `w2 i` (from `b2 i ∈ K`)
    have hKmem : ∀ i : Fin r2, ∃ w : G,
        (∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k2) • g) ∧
        ∃ g : G, evalVec (b2 i).1 = w + p • g :=
      fun i => (b2 i).2
    choose w2 hw2 g2 hg2 using hKmem
    refine ⟨w2, hw2, fun d hdp hdne => ?_⟩
    obtain ⟨g0, hg0⟩ := heval_lin d (fun i => (b2 i).1)
    let cvec : Fin r → ZMod p := Finset.univ.sum fun i => (d i : ZMod p) • (b2 i).1
    have hcvec_ne : cvec ≠ 0 := by
      intro h0
      have h1 : (Finset.univ.sum fun i => (d i : ZMod p) • b2 i) = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum] using h0
      have hlin := Fintype.linearIndependent_iff.1 b2.linearIndependent (fun i => (d i : ZMod p)) h1
      obtain ⟨i0, hi0⟩ := hdne
      have hdvd : p ∣ d i0 := (ZMod.natCast_eq_zero_iff (d i0) p).1 (hlin i0)
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd) (not_le_of_gt (hdp i0))
    have hcvec_ex : ∃ j : Fin r, (cvec j).val ≠ 0 := by
      by_contra hall; push Not at hall
      apply hcvec_ne; ext j
      have h1 := hall j
      haveI : NeZero p := ⟨hp.ne_zero⟩
      rw [← ZMod.natCast_zmod_val (cvec j), h1]; simp
    have hrel : (Finset.univ.sum fun i => d i • w2 i) + p • (Finset.univ.sum fun i => d i • g2 i) =
        evalVec cvec + p • g0 := by
      rw [← hg0, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg2 i, smul_add, smul_comm (d i) p (g2 i)]
    have hind_c := hind (fun j => (cvec j).val) (fun j => ZMod.val_lt (cvec j)) hcvec_ex
    split_ifs at hind_c ⊢ with hk3
    · rintro ⟨h, hh, g, heq⟩
      apply hind_c
      refine ⟨h, hh, g + Finset.univ.sum (fun i => d i • g2 i) - g0, ?_⟩
      rw [heq] at hrel
      rw [smul_sub, smul_add]
      have h1 : evalVec cvec + p • g0 = (h + p • g + p • Finset.univ.sum fun i => d i • g2 i) := hrel.symm
      exact eq_sub_of_add_eq h1 |>.trans (by abel)
    · rintro ⟨w, hw, g, heq⟩
      apply hind_c
      refine ⟨w, hw, g + Finset.univ.sum (fun i => d i • g2 i) - g0, ?_⟩
      rw [heq] at hrel
      rw [smul_sub, smul_add]
      have h1 : evalVec cvec + p • g0 = (w + p • g + p • Finset.univ.sum fun i => d i • g2 i) := hrel.symm
      exact eq_sub_of_add_eq h1 |>.trans (by abel)

/-- **Filtration Sum Theorem**: for `1 ≤ k1 ≤ E` and `r ≤ D`,
    `HasQuotDimAtLeast p H k1 0 r` iff `r ≤ ∑_{j = k1..E-1} δ_j + δ_E`! -/
theorem hasQuotDimAtLeast_iff_sum {p : ℕ} (hp : p.Prime) (H : CSub G) {E D : ℕ} (hE : 1 ≤ E)
    (k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk1E : k1 ≤ E) (hk2 : k2 = 0 ∨ (k1 < k2 ∧ k2 ≤ E)) (r : ℕ) (hr : r ≤ D) :
    let deltaAt (j : ℕ) : ℕ :=
      if j + 1 < E then quotDimCap (G := G) p H (j + 1) (j + 2) D
      else quotDimCap (G := G) p H E 0 D
    let hi := if k2 = 0 then E else k2 - 1
    HasQuotDimAtLeast p H k1 k2 r ↔
      r ≤ ((List.range (hi - (k1 - 1))).map fun i => deltaAt (k1 - 1 + i)).sum := by
  intro deltaAt hi
  -- Prove by induction on `len = hi - (k1 - 1)`!
  have hmain : ∀ (len a : ℕ), 1 ≤ a → a ≤ E → a + len ≤ E + 1 →
      ∀ (k2' : ℕ), (k2' = 0 ∧ a + len = E + 1) ∨ (k2' = a + len ∧ a + len ≤ E) →
      ∀ r' ≤ D,
        HasQuotDimAtLeast p H a k2' r' ↔
        r' ≤ ((List.range len).map fun i => deltaAt (a - 1 + i)).sum := by
    intro len
    induction len with
    | zero =>
      intro a ha haE _ k2' hk2' r' hr'
      rcases hk2' with ⟨rfl, hE'⟩ | ⟨hk2_eq, _⟩
      · omega
      · have hk2_a : k2' = a := by omega
        subst hk2_a
        simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.le_zero]
        constructor
        · intro h
          by_contra hr0
          obtain ⟨u, hu, hind⟩ := h
          let i0 : Fin r' := ⟨0, Nat.pos_of_ne_zero hr0⟩
          let c : Fin r' → ℕ := fun j => if j = i0 then 1 else 0
          have hnot := hind c (fun j => by dsimp [c]; split_ifs; exact hp.one_lt; exact hp.pos)
            ⟨i0, by simp [c]⟩
          simp only [show k2' ≠ 0 by omega, ↓reduceIte, c, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ] at hnot
          exact hnot ⟨u i0, hu i0, 0, by simp⟩
        · rintro rfl; exact hasQuotDimAtLeast_zero p H k2' k2'
    | succ len ih =>
      intro a ha haE hle k2' hk2' r' hr'
      have hrange : ((List.range (len + 1)).map fun i => deltaAt (a - 1 + i)).sum =
          deltaAt (a - 1) + ((List.range len).map fun i => deltaAt (a + i)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [add_zero]
        congr 1; congr 1; apply List.map_congr_left; intro i _; dsimp only [Function.comp]; congr 1; omega
      rw [hrange]
      by_cases hlen0 : len = 0
      · subst hlen0
        simp only [List.range_zero, List.map_nil, List.sum_nil, add_zero]
        rcases hk2' with ⟨rfl, hEa⟩ | ⟨rfl, hEa⟩
        · have haE' : a = E := by omega
          rw [haE']
          have hd : deltaAt (E - 1) = quotDimCap (G := G) p H E 0 D := by
            dsimp only [deltaAt]; rw [if_neg (by omega)]
          rw [hd]; exact hasQuotDimAtLeast_iff_le_quotDimCap p H E 0 D r' hr'
        · have hd : deltaAt (a - 1) = quotDimCap (G := G) p H a (a + 1) D := by
            dsimp only [deltaAt]; rw [if_pos (by omega), show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega]
          rw [hd]; exact hasQuotDimAtLeast_iff_le_quotDimCap p H a (a + 1) D r' hr'
      · have haE_lt : a < E := by omega
        have hd : deltaAt (a - 1) = quotDimCap (G := G) p H a (a + 1) D := by
          dsimp only [deltaAt]; rw [if_pos (by omega), show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega]
        rw [hd]
        have hk2'_step : (k2' = 0 ∧ (a + 1) + len = E + 1) ∨ (k2' = (a + 1) + len ∧ (a + 1) + len ≤ E) := by
          rcases hk2' with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · left; exact ⟨rfl, by omega⟩
          · right; exact ⟨by omega, by omega⟩
        have hk23 : k2' = 0 ∨ a + 1 ≤ k2' := by
          rcases hk2' with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr (by omega)
        constructor
        · intro h
          obtain ⟨r1, r2, hsum, h1, h2⟩ := hasQuotDimAtLeast_split hp H ha (by omega : a ≤ a + 1) hk23 r' h
          have hr1_le : r1 ≤ quotDimCap (G := G) p H a (a + 1) D :=
            (hasQuotDimAtLeast_iff_le_quotDimCap p H a (a + 1) D r1 (by omega)).1 h1
          have hr2_le : r2 ≤ ((List.range len).map fun i => deltaAt (a + i)).sum :=
            (ih (a + 1) (by omega) (by omega) (by omega) k2' hk2'_step r2 (by omega)).1 h2
          omega
        · intro hle_sum
          let r1 := min r' (quotDimCap (G := G) p H a (a + 1) D)
          let r2 := r' - r1
          have h1 : HasQuotDimAtLeast p H a (a + 1) r1 :=
            (hasQuotDimAtLeast_iff_le_quotDimCap p H a (a + 1) D r1 (le_trans (Nat.min_le_left _ _) hr')).2 (Nat.min_le_right _ _)
          have h2 : HasQuotDimAtLeast p H (a + 1) k2' r2 :=
            (ih (a + 1) (by omega) (by omega) (by omega) k2' hk2'_step r2 (le_trans (Nat.sub_le _ _) hr')).2 (by
              simp only [Nat.add_sub_cancel]
              have : r1 ≤ quotDimCap (G := G) p H a (a + 1) D := Nat.min_le_right _ _
              dsimp only [r1, r2]; omega)
          have hadd := hasQuotDimAtLeast_add hp H ha (by omega : a ≤ a + 1) hk23 h1 h2
          rwa [show r1 + r2 = r' by dsimp only [r1, r2]; omega] at hadd
  rcases hk2 with rfl | ⟨h12, h2E⟩
  · have hhi : hi = E := rfl
    exact hmain (E - (k1 - 1)) k1 hk1 hk1E (by omega) 0 (Or.inl ⟨rfl, by omega⟩) r hr
  · have hhi : hi = k2 - 1 := by simp [hi, show k2 ≠ 0 by omega]
    rw [hhi]
    exact hmain (k2 - 1 - (k1 - 1)) k1 hk1 hk1E (by omega) k2 (Or.inr ⟨by omega, by omega⟩) r hr

/-- The color specification of `H ∈ OAGSpine G P` for `(P, E, D)`. -/
noncomputable def oagSpineColorSpec (P : List ℕ) (E D : ℕ) (H : OAGSpine G P) : OAGColorSpec :=
  open Classical in
  { isJump := decide (IsJump H.val)
    isDisc := decide (IsDiscreteAt H.val)
    delta := P.map fun p =>
      (List.range E).map fun k =>
        if k + 1 < E then quotDimCap (G := G) p H.val (k + 1) (k + 2) D
        else quotDimCap (G := G) p H.val E 0 D }

theorem oagSpineColorSpec_mem_allValidColors {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D) (H : OAGSpine G P) :
    oagSpineColorSpec P E D H ∈ allValidColors P.length E D := by
  classical
  unfold oagSpineColorSpec allValidColors
  dsimp only
  by_cases hdisc : IsDiscreteAt H.val
  · have hJ : IsJump H.val := by
      obtain ⟨st, hst⟩ := hdisc
      exact ⟨st, ne_of_gt hst.1, (archLower_eq_of_isStep hst).symm⟩
    rw [List.mem_cons]; left
    simp only [hJ, hdisc, decide_true]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < P.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_replicate]
      have hp : P[i].Prime := hP _ (List.getElem_mem hi)
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range]
        by_cases hlt : k + 1 < E
        · rw [if_pos hlt]
          have h0 : quotDimCap (G := G) P[i] H.val (k + 1) (k + 2) D = 0 := by
            have hle := quotDimCap_le (G := G) P[i] H.val (k + 1) (k + 2) D
            by_contra hne
            have h1 := (hasQuotDimAtLeast_iff_le_quotDimCap P[i] H.val (k + 1) (k + 2) D 1 hD).2 (by omega)
            exact not_hasQuotDimAtLeast_of_isJump hp hJ (by omega) (le_refl 1) h1
          rw [h0, List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · rw [if_neg hlt]
          have h1 : quotDimCap (G := G) P[i] H.val E 0 D = 1 := by
            have ⟨hd1, hd2⟩ := hasQuotDimAtLeast_of_isDiscreteAt hp hdisc hE
            have hge1 : 1 ≤ quotDimCap (G := G) P[i] H.val E 0 D :=
              (hasQuotDimAtLeast_iff_le_quotDimCap P[i] H.val E 0 D 1 hD).1 hd1
            have hle1 : quotDimCap (G := G) P[i] H.val E 0 D ≤ 1 := by
              by_contra hgt; push Not at hgt
              have h2 := (hasQuotDimAtLeast_iff_le_quotDimCap P[i] H.val E 0 D 2 (by
                have := quotDimCap_le (G := G) P[i] H.val E 0 D; omega)).2 hgt
              exact hd2 h2
            omega
          rw [h1, List.getElem_append_right (by simp; omega)]
          simp [show k - (E - 1) = 0 by simp at hk1; omega]
  · right
    by_cases hJ : IsJump H.val
    · apply List.mem_append_left
      rw [List.mem_map]
      refine ⟨P.map (fun p => quotDimCap (G := G) p H.val E 0 D), ?_, ?_⟩
      · rw [mem_listPow_iff]
        refine ⟨by simp, fun d hd => ?_⟩
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hd
        rw [List.mem_range]
        exact Nat.lt_succ_of_le (quotDimCap_le (G := G) p H.val E 0 D)
      · simp only [hJ, hdisc, decide_true, decide_false, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p hp_mem
        have hp : p.Prime := hP p hp_mem
        dsimp only [Function.comp]
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 hk2
          simp only [List.getElem_map, List.getElem_range]
          by_cases hlt : k + 1 < E
          · rw [if_pos hlt]
            have h0 : quotDimCap (G := G) p H.val (k + 1) (k + 2) D = 0 := by
              by_contra hne
              have h1 := (hasQuotDimAtLeast_iff_le_quotDimCap p H.val (k + 1) (k + 2) D 1 hD).2 (by omega)
              exact not_hasQuotDimAtLeast_of_isJump hp hJ (by omega) (le_refl 1) h1
            rw [h0, List.getElem_append_left (by simp; omega), List.getElem_replicate]
          · rw [if_neg hlt, List.getElem_append_right (by simp; omega)]
            simp [show k - (E - 1) = 0 by simp at hk1; omega]
    · apply List.mem_append_right
      rw [List.mem_filterMap]
      let mat := P.map fun p => (List.range E).map fun k =>
        if k + 1 < E then quotDimCap (G := G) p H.val (k + 1) (k + 2) D
        else quotDimCap (G := G) p H.val E 0 D
      refine ⟨mat, ?_, ?_⟩
      · rw [mem_listPow_iff]
        refine ⟨by simp [mat], fun row hrow => ?_⟩
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hrow
        rw [mem_listPow_iff]
        refine ⟨by simp, fun v hv => ?_⟩
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv
        rw [List.mem_range]
        split_ifs <;> exact Nat.lt_succ_of_le (quotDimCap_le (G := G) _ _ _ _ D)
      · have hany : mat.any (fun row => row.any (fun v => decide (v ≥ 1))) = true := by
          obtain ⟨p, hp_mem, hdim1⟩ := H.property.resolve_left hJ
          have hp : p.Prime := hP p hp_mem
          have hq1 : HasQuotDimAtLeast p H.val 1 0 1 := (hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp H.val 1).1 hdim1
          have hsum := (hasQuotDimAtLeast_iff_sum hp H.val hE 1 0 (le_refl 1) hE (Or.inl rfl) 1 hD).1 hq1
          simp only [↓reduceIte, Nat.sub_self, Nat.sub_zero, zero_add] at hsum
          have hex_k : ∃ k ∈ List.range E,
              1 ≤ (if k + 1 < E then quotDimCap (G := G) p H.val (k + 1) (k + 2) D
                   else quotDimCap (G := G) p H.val E 0 D) := by
            by_contra hall; push Not at hall
            have h0 : ((List.range E).map fun k =>
                if k + 1 < E then quotDimCap (G := G) p H.val (k + 1) (k + 2) D
                else quotDimCap (G := G) p H.val E 0 D).sum = 0 :=
              List.sum_eq_zero fun x hx => by
                obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx; have := hall k hk; omega
            omega
          obtain ⟨k, hk, hge1⟩ := hex_k
          rw [List.any_eq_true]
          refine ⟨_, List.mem_map.2 ⟨p, hp_mem, rfl⟩, List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, decide_eq_true hge1⟩⟩
        simp [hany, hJ, hdisc, mat]

/-- The coloring of `OAGSpine G P` into `Fin (numColors P.length E D)`. -/
noncomputable def oagSpineCol (P : List ℕ) (E D : ℕ) (H : OAGSpine G P) :
    Fin (numColors P.length E D) :=
  findColorIdx P.length E D (oagSpineColorSpec P E D H)

theorem colorSpecAt_oagSpineCol {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D) (H : OAGSpine G P) :
    colorSpecAt P.length E D (oagSpineCol P E D H) = oagSpineColorSpec P E D H :=
  colorSpecAt_findColorIdx (oagSpineColorSpec_mem_allValidColors hP hE hD H)

/-- **Soundness of `spineAxioms`**: every nontrivial OAG `G` satisfies `spineAxioms P.length E D`. -/
theorem spineAxioms_sound [Nontrivial G] {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D) :
    (spineAxioms P.length E D).Realize (oagSpineCol (G := G) P E D) Fin.elim0 := by
  classical
  have hcol := fun H : OAGSpine G P => colorSpecAt_oagSpineCol (G := G) hP hE hD H
  unfold spineAxioms
  rw [COFormExt.realize_bigAnd]
  intro φ hφ
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (rfl | rfl | rfl) | hax6
  · -- Axiom 1: `∃ x, isJump x`
    obtain ⟨d, hd⟩ := exists_ne (0 : G)
    let x : OAGSpine G P := ⟨archLower d, Or.inl ⟨d, hd, rfl⟩⟩
    refine ⟨x, ?_⟩
    rw [COFormExt.realize_colIn, mem_colorsWhere_iff]
    simp only [Fin.snoc, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, cast_eq, hcol x]
    exact decide_eq_true ⟨d, hd, rfl⟩
  · -- Axiom 2: `∀ x < y, ∃ z, isJump z ∧ x ≤ z ∧ z < y`
    split_ifs
    · simp
    · simp only [COFormExt.realize_all, COForm.Realize, COFormExt.realize_and, COFormExt.realize_or,
        COFormExt.realize_colIn, mem_colorsWhere_iff]
      intro x y hxy
      simp only [Fin.snoc, Fin.val_zero, Fin.val_one, Fin.val_castLT, lt_self_iff_false,
        ↓reduceDIte, cast_eq, show (0 : ℕ) < 1 by omega] at hxy ⊢
      have hlt : x.val < y.val := hxy
      have hnot_le : ¬ y.val ≤ x.val := not_le_of_gt hlt
      have hex_d : ∃ d ∈ y.val, d ∉ x.val := by
        by_contra hall; push Not at hall; exact hnot_le (fun d hd => hall d hd)
      obtain ⟨d, hdy, hdx⟩ := hex_d
      have hd0 : d ≠ 0 := fun h0 => hdx (h0 ▸ x.val.zero_mem)
      let z : OAGSpine G P := ⟨archLower d, Or.inl ⟨d, hd0, rfl⟩⟩
      refine ⟨z, ?_, ?_, ?_⟩
      · simp only [Fin.snoc, Fin.val_two, lt_self_iff_false, ↓reduceDIte, cast_eq, hcol z]
        exact decide_eq_true ⟨d, hd0, rfl⟩
      · simp only [Fin.snoc, Fin.val_zero, Fin.val_two, Fin.val_castLT, lt_self_iff_false,
          ↓reduceDIte, cast_eq, show (0 : ℕ) < 2 by omega, show (0 : ℕ) < 1 by omega]
        have hle : x.val ≤ z.val := le_archLower_of_not_mem hdx
        rcases eq_or_lt_of_le hle with heq | hlt'
        · left; exact Subtype.ext heq
        · right; exact hlt'
      · simp only [Fin.snoc, Fin.val_one, Fin.val_two, Fin.val_castLT, lt_self_iff_false,
          ↓reduceDIte, cast_eq, show (1 : ℕ) < 2 by omega]
        exact (mem_csub_iff_archLower_lt hd0 y.val).1 hdy
  · -- Axiom 5b: `∀ x, ¬ isJump x → ∃ y, x < y`
    split_ifs
    · simp
    · simp only [COFormExt.realize_all, COForm.Realize, COFormExt.realize_colIn, mem_colorsWhere_iff]
      intro x hnx
      simp only [Fin.snoc, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, cast_eq, hcol x] at hnx
      have hnotJ : ¬ IsJump x.val := by simpa [oagSpineColorSpec] using hnx
      obtain ⟨p, hp_mem, hdim1⟩ := x.property.resolve_left hnotJ
      obtain ⟨u, hu, _⟩ := hdim1
      have hux : u 0 ∉ x.val := fun hum => (hu 0).1 (by
        have hlt : H_n p (u 0) < x.val := (mem_add_nsmul_iff_H_n_lt (hP p hp_mem).two_le (hu 0).1 x.val).1
          ⟨u 0, hum, 0, by simp⟩
        rw [(hu 0).2] at hlt; exact absurd hlt (lt_irrefl _))
      have hu0 : u 0 ≠ 0 := fun h0 => hux (h0 ▸ x.val.zero_mem)
      let y : OAGSpine G P := ⟨archLower (u 0), Or.inl ⟨u 0, hu0, rfl⟩⟩
      refine ⟨y, ?_⟩
      simp only [Fin.snoc, Fin.val_zero, Fin.val_one, Fin.val_castLT, lt_self_iff_false,
        ↓reduceDIte, cast_eq, show (0 : ℕ) < 1 by omega]
      have hle : x.val ≤ y.val := le_archLower_of_not_mem hux
      exact lt_of_le_of_ne hle (fun heq => hnotJ ⟨u 0, hu0, congrArg Subtype.val heq⟩)
  · -- Axiom 6
    split_ifs at hax6 with hE1
    · simp at hax6
    · obtain ⟨pIdx, hpIdx, rfl⟩ := List.mem_map.1 hax6
      have hpIdx_lt : pIdx < P.length := List.mem_range.1 hpIdx
      let p := P[pIdx]
      have hp : p.Prime := hP p (List.getElem_mem hpIdx_lt)
      simp only [COFormExt.realize_all, COForm.Realize, COFormExt.realize_and,
        COFormExt.realize_colIn, mem_colorsWhere_iff]
      intro x hx y hxy
      simp only [Fin.snoc, Fin.val_zero, Fin.val_one, Fin.val_castLT, lt_self_iff_false,
        ↓reduceDIte, cast_eq, show (0 : ℕ) < 1 by omega, hcol x] at hx hxy
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range,
        decide_eq_true_eq] at hx
      obtain ⟨hnotJ_b, k, hk_lt, hge1⟩ := hx
      have hdelta : (oagSpineColorSpec P E D x).getDelta pIdx k =
          quotDimCap (G := G) p x.val (k + 1) (k + 2) D := by
        simp [OAGColorSpec.getDelta, oagSpineColorSpec, hpIdx_lt, show k < E by omega,
          show k + 1 < E by omega, p]
      rw [hdelta] at hge1
      have hq1 : HasQuotDimAtLeast p x.val (k + 1) (k + 2) 1 :=
        (hasQuotDimAtLeast_iff_le_quotDimCap p x.val (k + 1) (k + 2) D 1 hD).2 hge1
      obtain ⟨u, hu, hind⟩ := hq1
      have hu_not : ¬ ∃ w : G, (∀ H' : CSub G, x.val < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ (k + 2)) • g) ∧
          ∃ g : G, u 0 = w + p • g := by
        have h1 := hind (fun _ => 1) (fun _ => hp.one_lt) ⟨0, by omega⟩
        simpa [Nat.succ_ne_zero] using h1
      -- Shift `u 0` into `y.val`: `u 0 = u_y + p^(k+1) • g_y` with `u_y ∈ y.val`
      obtain ⟨u_y, huy_mem, g_y, huy_eq⟩ := hu 0 y.val hxy
      have huy_plus : ∀ H' : CSub G, x.val < H' → ∃ h ∈ H', ∃ g : G, u_y = h + (p ^ (k + 1)) • g := by
        intro H' hH'
        obtain ⟨h, hh, g, heq⟩ := hu 0 H' hH'
        refine ⟨h, hh, g - g_y, ?_⟩
        rw [smul_sub]
        have h1 : h + ((p ^ (k + 1)) • g - (p ^ (k + 1)) • g_y) = (h + (p ^ (k + 1)) • g) - (p ^ (k + 1)) • g_y := by abel
        rw [h1, ← heq, huy_eq]; abel
      have huy_not_k2 : ¬ ∀ H' : CSub G, x.val < H' → ∃ h ∈ H', ∃ g : G, u_y = h + (p ^ (k + 2)) • g := by
        intro hall
        apply hu_not
        refine ⟨u_y, hall, (p ^ k) • g_y, ?_⟩
        rw [huy_eq, ← mul_smul, ← pow_succ']
      push Not at huy_not_k2
      obtain ⟨H1, hxH1, huy_notH1⟩ := huy_not_k2
      let H_t : CSub G := min H1 y.val
      have hxHt : x.val < H_t := lt_min hxH1 hxy
      have hHt_le_H1 : H_t ≤ H1 := min_le_left _ _
      have hHt_y : H_t ≤ y.val := min_le_right _ _
      obtain ⟨h, hh_Ht, g, hdecomp⟩ := huy_plus H_t hxHt
      have hg_not_Ht : ¬ ∃ h' ∈ H_t, ∃ g' : G, g = h' + p • g' := by
        rintro ⟨h', hh', g', rfl⟩
        exact huy_notH1 (h + (p ^ (k + 1)) • h')
          (H1.add_mem (hHt_le_H1 _ hh_Ht) (H1.nsmul_mem (hHt_le_H1 _ hh') _)) g'
          (by rw [hdecomp, smul_add, ← mul_smul, ← pow_succ]; abel)
      have hg_ndiv : ¬ ∃ g' : G, g = p • g' := fun ⟨g', hg'⟩ => hg_not_Ht ⟨0, H_t.zero_mem, g', by simpa using hg'⟩
      have hg_in_y : g ∈ y.val := by
        have hpg : (p ^ (k + 1)) • g ∈ y.val := by
          have : (p ^ (k + 1)) • g = u_y - h := by rw [hdecomp]; abel
          rw [this]; exact y.val.sub_mem huy_mem (hHt_y _ hh_Ht)
        exact y.val.mem_of_nsmul_mem' (pow_pos hp.pos _) hpg
      have hHt_le : H_t ≤ H_n p g := by
        by_contra hlt; push Not at hlt
        exact hg_not_Ht ((mem_add_nsmul_iff_H_n_lt hp.two_le hg_ndiv H_t).2 hlt)
      have hz_lt_y : H_n p g < y.val :=
        (mem_add_nsmul_iff_H_n_lt hp.two_le hg_ndiv y.val).1 ⟨g, hg_in_y, 0, by simp⟩
      have hz_dim1 : HasJumpDimAtLeast p (H_n p g) 1 := by
        refine ⟨fun _ => g, fun _ => ⟨hg_ndiv, rfl⟩, fun c hcp ⟨i, hi⟩ => ?_⟩
        have hci : 0 < c 0 := by rw [show (0 : Fin 1) = i from Subsingleton.elim _ _]; omega
        simp only [Fin.sum_univ_one]
        rintro ⟨h', hh', g', heq'⟩
        have hcop : Nat.Coprime (c 0) p := ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hci (hcp 0))).symm
        let a : ℤ := Nat.gcdA (c 0) p
        let b : ℤ := Nat.gcdB (c 0) p
        have hab : (Nat.gcd (c 0) p : ℤ) = (c 0 : ℤ) * a + (p : ℤ) * b := Nat.gcd_eq_gcd_ab (c 0) p
        have hg_mem : ∃ h'' ∈ H_n p g, ∃ g'' : G, g = h'' + p • g'' := by
          refine ⟨a • h', (H_n p g).zsmul_mem hh' a, a • g' + b • g, ?_⟩
          have h1 : (a * (c 0 : ℤ) + (p : ℤ) * b) • g = g := by
            rw [mul_comm a (c 0 : ℤ), ← hab, hcop.gcd_eq_one]; simp
          calc g = (a * (c 0 : ℤ) + (p : ℤ) * b) • g := h1.symm
            _ = a • (c 0 • g) + p • (b • g) := by
                rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
            _ = a • (h' + p • g') + p • (b • g) := by rw [heq']
            _ = a • h' + p • (a • g' + b • g) := by
                rw [zsmul_add, smul_add, smul_comm a p g']; abel
        exact lt_irrefl _ ((mem_add_nsmul_iff_H_n_lt hp.two_le hg_ndiv (H_n p g)).1 hg_mem)
      let z : OAGSpine G P := ⟨H_n p g, Or.inr ⟨p, List.getElem_mem hpIdx_lt, hz_dim1⟩⟩
      refine ⟨z, ?_, ?_, ?_⟩
      · simp [Fin.snoc]; exact show x.val < z.val from lt_of_lt_of_le hxHt hHt_le
      · simp [Fin.snoc]; exact show z.val < y.val from hz_lt_y
      · simp only [Fin.snoc, Fin.val_two, lt_self_iff_false, ↓reduceDIte, cast_eq, hcol z]
        simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
        have hq1_z : HasQuotDimAtLeast p z.val 1 0 1 := (hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp z.val 1).1 hz_dim1
        have hsum_z := (hasQuotDimAtLeast_iff_sum hp z.val hE 1 0 (le_refl 1) hE (Or.inl rfl) 1 hD).1 hq1_z
        simp only [↓reduceIte, Nat.sub_self, Nat.sub_zero, zero_add] at hsum_z
        by_contra hall; push Not at hall
        have h0 : ((List.range E).map fun k' =>
            if k' + 1 < E then quotDimCap (G := G) p z.val (k' + 1) (k' + 2) D
            else quotDimCap (G := G) p z.val E 0 D).sum = 0 :=
          List.sum_eq_zero fun v hv => by
            obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hv
            have hk'_lt : k' < E := List.mem_range.1 hk'
            have hlt1 := hall k' hk'_lt
            have hgd : (oagSpineColorSpec P E D z).getDelta pIdx k' =
                if k' + 1 < E then quotDimCap (G := G) p z.val (k' + 1) (k' + 2) D
                else quotDimCap (G := G) p z.val E 0 D := by
              simp [OAGColorSpec.getDelta, oagSpineColorSpec, hpIdx_lt, hk'_lt, p]
            rw [hgd] at hlt1; omega
        omega

end OAGSpineSection

/-! ### Translation of Group-QF `OAGForm 0 m` to `COForm c m` -/

/-- Collect all primes, max exponent `E ≥ 1`, and max dimension `D ≥ 1` from a group-QF `OAGForm 0 m`. -/
def OAGAtom.spinePrimes {n m : ℕ} : OAGAtom n m → List ℕ
  | .hasDim p _ _ _ => [p]
  | .hasJumpDim p _ _ => [p]
  | .hasQuotDim p _ _ _ _ => [p]
  | _ => []

def OAGForm.spinePrimes : ∀ {n m : ℕ}, OAGForm n m → List ℕ
  | _, _, .atom a => a.spinePrimes
  | _, _, .falsum => []
  | _, _, .imp φ ψ => φ.spinePrimes ++ ψ.spinePrimes
  | _, _, .exG _ => []
  | _, _, .exS p φ => p :: φ.spinePrimes
  | _, _, .exJ φ => φ.spinePrimes

def OAGAtom.spineMaxE {n m : ℕ} : OAGAtom n m → ℕ
  | .hasQuotDim _ _ k1 k2 _ => max k1 k2
  | _ => 1

def OAGForm.spineMaxE : ∀ {n m : ℕ}, OAGForm n m → ℕ
  | _, _, .atom a => a.spineMaxE
  | _, _, .falsum => 1
  | _, _, .imp φ ψ => max φ.spineMaxE ψ.spineMaxE
  | _, _, .exG _ => 1
  | _, _, .exS _ φ => φ.spineMaxE
  | _, _, .exJ φ => φ.spineMaxE

def OAGAtom.spineMaxD {n m : ℕ} : OAGAtom n m → ℕ
  | .hasDim _ _ _ r => r
  | .hasJumpDim _ _ r => r
  | .hasQuotDim _ _ _ _ r => r
  | _ => 1

def OAGForm.spineMaxD : ∀ {n m : ℕ}, OAGForm n m → ℕ
  | _, _, .atom a => a.spineMaxD
  | _, _, .falsum => 1
  | _, _, .imp φ ψ => max φ.spineMaxD ψ.spineMaxD
  | _, _, .exG _ => 1
  | _, _, .exS _ φ => φ.spineMaxD
  | _, _, .exJ φ => φ.spineMaxD

/-- Integer partitions of `r` into positive parts `d_i ≥ 1` (for `hasDim` chain encoding). -/
def posPartitions : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 =>
    (List.range (r + 1)).flatMap fun i =>
      let part := i + 1
      (posPartitions (r + 1 - part)).map fun rest => part :: rest

theorem mem_posPartitions_iff : ∀ (r : ℕ) (ds : List ℕ),
    ds ∈ posPartitions r ↔ ds.sum = r ∧ ∀ d ∈ ds, 1 ≤ d := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero =>
      intro ds
      simp only [posPartitions, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hsum, hpos⟩
        cases ds with
        | nil => rfl
        | cons d tl => have := hpos d List.mem_cons_self; simp at hsum; omega
    | succ r =>
      intro ds
      simp only [posPartitions, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, rest, hrest, rfl⟩
        have ⟨hsum, hpos⟩ := (ih (r + 1 - (i + 1)) (by omega) rest).1 hrest
        refine ⟨by simp [hsum]; omega, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hmem
        · omega
        · exact hpos d hmem
      · rintro ⟨hsum, hpos⟩
        cases ds with
        | nil => simp at hsum
        | cons d tl =>
          have hd1 : 1 ≤ d := hpos d List.mem_cons_self
          simp only [List.sum_cons] at hsum
          refine ⟨d - 1, by omega, tl, ?_, by simp; omega⟩
          rw [show r + 1 - (d - 1 + 1) = r + 1 - d by omega]
          exact (ih (r + 1 - d) (by omega) tl).2
            ⟨by omega, fun x hx => hpos x (List.mem_cons_of_mem _ hx)⟩

/-- Translate a `SubTerm m` comparison `s1 < s2` into `COForm c m` (mapping `var i ↦ i.rev`). -/
def transSubLt {c m : ℕ} : SubTerm m → SubTerm m → COForm c m
  | .bot, .bot => .falsum
  | .bot, .top => COFormExt.tru
  | .bot, .var j => .ex (.lt (Fin.last m) j.rev.castSucc)
  | .top, _ => .falsum
  | .var _, .bot => .falsum
  | .var _, .top => COFormExt.tru
  | .var i, .var j => .lt i.rev j.rev

/-- Translate `s1 = s2` into `COForm c m`. -/
def transSubEq {c m : ℕ} : SubTerm m → SubTerm m → COForm c m
  | .bot, .bot => COFormExt.tru
  | .bot, .top => .falsum
  | .bot, .var j => COFormExt.not (.ex (.lt (Fin.last m) j.rev.castSucc))
  | .top, .top => COFormExt.tru
  | .top, _ => .falsum
  | .var i, .bot => COFormExt.not (.ex (.lt (Fin.last m) i.rev.castSucc))
  | .var _, .top => .falsum
  | .var i, .var j => .eq i.rev j.rev

/-- Translate a predicate `P : OAGColorSpec → Bool` applied to `s : SubTerm m`
    (assuming `P` is False on `⊤`, and on `⊥` holds iff `⊥` is the min element of `L_P(G)` satisfying `P`). -/
def transSubPred {kP E D m : ℕ} (P : OAGColorSpec → Bool) : SubTerm m → COForm (numColors kP E D) m
  | .top => .falsum
  | .var i => COFormExt.colIn i.rev (colorsWhere kP E D P)
  | .bot =>
    .ex (COFormExt.and
      (COFormExt.not (.ex (.lt (Fin.last (m + 1)) (Fin.last m).castSucc)))
      (COFormExt.colIn (Fin.last m) (colorsWhere kP E D P)))

/-- Translate `∃ H_0 < ... < H_{t-1}` with `s1 ≤ H_0`, `H_{t-1} < s2`, and `HasJumpDimAtLeast p H_i d_i`. -/
def transDimChain {kP E D : ℕ} (pIdx : ℕ) :
    ∀ {m : ℕ}, List ℕ → SubTerm m → SubTerm m → COForm (numColors kP E D) m
  | _, [], s1, s2 => COFormExt.or (transSubLt s1 s2) (transSubEq s1 s2)
  | m, d :: tl, s1, s2 =>
    let cols := colorsWhere kP E D (fun cs => decide (d ≤ cs.sumDelta pIdx 0 E))
    -- Bind `H_0` as variable `Fin.last m` (which corresponds to `SubTerm.var 0` under `s.shift`!)
    .ex (COFormExt.and
      (COFormExt.and
        (COFormExt.or (transSubLt s1.shift (.var 0)) (transSubEq s1.shift (.var 0)))
        (COFormExt.and (transSubLt (.var 0) s2.shift) (COFormExt.colIn (Fin.last m) cols)))
      (transDimChain pIdx tl (.var 0) s2.shift))

/-- Wait: in `transDimChain`, the tail requires `H_0 < H_1` (STRICT!), not `H_0 ≤ H_1`!
    Use a separate strict-lower-bound version for the tail. -/
def transDimChainStrict {kP E D : ℕ} (pIdx : ℕ) :
    ∀ {m : ℕ}, List ℕ → SubTerm m → SubTerm m → COForm (numColors kP E D) m
  | _, [], _, _ => COFormExt.tru
  | m, d :: tl, s1, s2 =>
    let cols := colorsWhere kP E D (fun cs => decide (d ≤ cs.sumDelta pIdx 0 E))
    .ex (COFormExt.and
      (COFormExt.and (transSubLt s1.shift (.var 0))
        (COFormExt.and (transSubLt (.var 0) s2.shift) (COFormExt.colIn (Fin.last m) cols)))
      (transDimChainStrict pIdx tl (.var 0) s2.shift))

def transDimChainInit {kP E D : ℕ} (pIdx : ℕ) :
    ∀ {m : ℕ}, List ℕ → SubTerm m → SubTerm m → COForm (numColors kP E D) m
  | _, [], _, _ => COFormExt.tru
  | m, d :: tl, s1, s2 =>
    let cols := colorsWhere kP E D (fun cs => decide (d ≤ cs.sumDelta pIdx 0 E))
    .ex (COFormExt.and
      (COFormExt.and
        (COFormExt.or (transSubLt s1.shift (.var 0)) (transSubEq s1.shift (.var 0)))
        (COFormExt.and (transSubLt (.var 0) s2.shift) (COFormExt.colIn (Fin.last m) cols)))
      (transDimChainStrict pIdx tl (.var 0) s2.shift))

/-- Translate a group-QF `OAGAtom n m` to `COForm (numColors P.length E D) m`. -/
def transAtom (P : List ℕ) (E D : ℕ) {n m : ℕ} : OAGAtom n m → COForm (numColors P.length E D) m
  | .eq0 _ => COFormExt.tru
  | .lt0 _ => .falsum
  | .congr _ s k p e =>
    if k = 0 then COFormExt.tru
    else if e = 0 then .falsum
    else if (p ^ e : ℤ) ∣ k then transSubPred (fun cs => cs.isDisc) s
    else .falsum
  | .congrPlus _ _ _ _ => COFormExt.tru
  | .congrPlusMod _ _ _ _ _ => COFormExt.tru
  | .discPos _ s k =>
    if k < 0 then transSubPred (fun cs => cs.isDisc) s else .falsum
  | .subLt s1 s2 => transSubLt s1 s2
  | .subEq s1 s2 => transSubEq s1 s2
  | .isDisc s => transSubPred (fun cs => cs.isDisc) s
  | .hasDim p s1 s2 r =>
    if r = 0 then COFormExt.tru
    else match P.idxOf? p with
      | none => .falsum
      | some pIdx =>
        COFormExt.bigOr ((posPartitions r).map fun ds => transDimChainInit pIdx ds s1 s2)
  | .hasJumpDim p s r =>
    if r = 0 then COFormExt.tru
    else match P.idxOf? p with
      | none => .falsum
      | some pIdx => transSubPred (fun cs => decide (r ≤ cs.sumDelta pIdx 0 E)) s
  | .hasQuotDim p s k1 k2 r =>
    if r = 0 then COFormExt.tru
    else if k2 ≠ 0 ∧ k2 ≤ k1 then .falsum
    else match P.idxOf? p with
      | none => .falsum
      | some pIdx =>
        let hi := if k2 = 0 then E else k2 - 1
        transSubPred (fun cs => decide (r ≤ cs.sumDelta pIdx (k1 - 1) hi)) s

/-- Translate a group-QF `OAGForm n m` to `COForm (numColors P.length E D) m`. -/
def transOAG (P : List ℕ) (E D : ℕ) :
    ∀ {n m : ℕ}, OAGForm n m → COForm (numColors P.length E D) m
  | _, _, .atom a => transAtom P E D a
  | _, _, .falsum => .falsum
  | _, _, .imp φ ψ => .imp (transOAG P E D φ) (transOAG P E D ψ)
  | _, _, .exG _ => .falsum
  | _, m, .exS p φ =>
    match P.idxOf? p with
    | none => .falsum
    | some pIdx =>
      let cols := colorsWhere P.length E D (fun cs => decide (1 ≤ cs.sumDelta pIdx 0 E))
      .ex (COFormExt.and (COFormExt.colIn (Fin.last m) cols) (transOAG P E D φ))
  | _, m, .exJ φ =>
    let cols := colorsWhere P.length E D (fun cs => cs.isJump)
    .ex (COFormExt.and (COFormExt.colIn (Fin.last m) cols) (transOAG P E D φ))

end FODecide.OrderedAbelianGroups
