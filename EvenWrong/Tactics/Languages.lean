/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Languages for the decision procedures

The first-order languages of the theories in `EvenWrong.Tactics.DecidableTheories`, each with the
structures it is used on.
-/

@[expose] public section

namespace FODecide.Theories

open FirstOrder FirstOrder.Language Structure

/-! ## Languages

Mathlib provides `Language.empty`, `Language.order`, `Language.graph` and `Language.ring`. The
other languages are defined here, each with the structures it is used on. -/

attribute [local instance] Language.orderStructure Language.emptyStructure
  Ring.compatibleRingOfRing

/-! `fo_decide` finds the structure on a type by instance search, so the structures used with it
are global instances. -/

instance : Language.empty.Structure ℕ := Language.emptyStructure
instance : Language.order.Structure ℚ := Language.orderStructure ℚ
instance : Language.order.Structure ℕ := Language.orderStructure ℕ
instance : Language.order.Structure ℤ := Language.orderStructure ℤ

/-! ### Successor: `0`, `S` -/

/-- Function symbols `0` and `S`. -/
inductive SuccFunc : ℕ → Type
  | zero : SuccFunc 0
  | succ : SuccFunc 1

/-- The language of successor. -/
def succLang : Language := ⟨SuccFunc, fun _ => Empty⟩

instance : succLang.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, x => x 0 + 1
  RelMap r := Empty.elim r

/-! ### Boolean algebras: `⊥`, `⊤`, `ᶜ`, `⊔`, `⊓` -/

/-- Function symbols of Boolean algebras. -/
inductive BAFunc : ℕ → Type
  | bot : BAFunc 0
  | top : BAFunc 0
  | compl : BAFunc 1
  | sup : BAFunc 2
  | inf : BAFunc 2

/-- The language of Boolean algebras. -/
def boolAlgLang : Language := ⟨BAFunc, fun _ => Empty⟩

instance {B : Type*} [BooleanAlgebra B] : boolAlgLang.Structure B where
  funMap
    | .bot, _ => ⊥
    | .top, _ => ⊤
    | .compl, x => (x 0)ᶜ
    | .sup, x => x 0 ⊔ x 1
    | .inf, x => x 0 ⊓ x 1
  RelMap r := Empty.elim r

/-! ### Ordered additive structures: `0`, `1`, `+`, `≤` (and an integer predicate) -/

/-- Function symbols `0`, `1`, `+`. -/
inductive AddFunc : ℕ → Type
  | zero : AddFunc 0
  | one : AddFunc 0
  | add : AddFunc 2

/-- Relation symbol `≤`. -/
inductive LERel : ℕ → Type
  | le : LERel 2

/-- The language `0, 1, +, ≤`. Mathlib's `Language.presburger` is the same language without `≤`. -/
def orderedAddLang : Language := ⟨AddFunc, LERel⟩

instance {M : Type*} [Zero M] [One M] [Add M] [LE M] : orderedAddLang.Structure M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
  RelMap
    | .le, x => x 0 ≤ x 1

/-- Relation symbols `≤` and "is an integer". -/
inductive MixedRel : ℕ → Type
  | le : MixedRel 2
  | isInt : MixedRel 1

/-- The language `0, 1, +, ≤, ℤ` of mixed integer-real arithmetic. -/
def mixedLang : Language := ⟨AddFunc, MixedRel⟩

instance : mixedLang.Structure ℝ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
  RelMap
    | .le, x => x 0 ≤ x 1
    | .isInt, x => ∃ k : ℤ, x 0 = k

/-! ### `0`, `1`, `+` and one unary function -/

/-- Function symbols `0`, `1`, `+`, `f`. -/
inductive AddUnaryFunc : ℕ → Type
  | zero : AddUnaryFunc 0
  | one : AddUnaryFunc 0
  | add : AddUnaryFunc 2
  | f : AddUnaryFunc 1

/-- The language `0, 1, +, f` with `f` unary. -/
def addUnaryLang : Language := ⟨AddUnaryFunc, fun _ => Empty⟩

/-- `(ℕ, 0, 1, +, f)`. -/
@[instance_reducible]
def addUnaryStructure (f : ℕ → ℕ) : addUnaryLang.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .f, x => f (x 0)
  RelMap r := Empty.elim r

/-! ### Multiplication only -/

/-- The function symbol `×`. -/
inductive MulFunc : ℕ → Type
  | mul : MulFunc 2

/-- The language with a single binary function `×`. -/
def mulLang : Language := ⟨MulFunc, fun _ => Empty⟩

instance {M : Type*} [Mul M] : mulLang.Structure M where
  funMap
    | .mul, x => x 0 * x 1
  RelMap r := Empty.elim r

/-! ### Semirings: `0`, `1`, `+`, `×` -/

/-- Function symbols `0`, `1`, `+`, `×`. -/
inductive SemiringFunc : ℕ → Type
  | zero : SemiringFunc 0
  | one : SemiringFunc 0
  | add : SemiringFunc 2
  | mul : SemiringFunc 2

/-- The language of semirings (no negation, so that it applies to `ℕ`). -/
def semiringLang : Language := ⟨SemiringFunc, fun _ => Empty⟩

instance {M : Type*} [Zero M] [One M] [Add M] [Mul M] : semiringLang.Structure M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap r := Empty.elim r

/-! ### Rings with one unary function: `0`, `1`, `+`, `×`, `-`, `f` -/

/-- Function symbols of rings, plus a unary `f`. -/
inductive RingUnaryFunc : ℕ → Type
  | zero : RingUnaryFunc 0
  | one : RingUnaryFunc 0
  | add : RingUnaryFunc 2
  | mul : RingUnaryFunc 2
  | neg : RingUnaryFunc 1
  | f : RingUnaryFunc 1

/-- The language of rings with one extra unary function. -/
def ringUnaryLang : Language := ⟨RingUnaryFunc, fun _ => Empty⟩

/-- A ring `R` with the unary function `f`. -/
@[instance_reducible]
def ringUnaryStructure (R : Type*) [Ring R] (f : R → R) : ringUnaryLang.Structure R where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .neg, x => -x 0
    | .f, x => f (x 0)
  RelMap r := Empty.elim r

/-! ### Valued fields: ring symbols and a divisibility relation -/

/-- Function symbols of rings. -/
inductive RingFunc : ℕ → Type
  | zero : RingFunc 0
  | one : RingFunc 0
  | add : RingFunc 2
  | mul : RingFunc 2
  | neg : RingFunc 1

/-- The relation symbol `x ∣ y`, meaning `v(x) ≤ v(y)` for a valuation `v`. -/
inductive DvdRel : ℕ → Type
  | dvd : DvdRel 2

/-- The language of valued fields. -/
def valuedFieldLang : Language := ⟨RingFunc, DvdRel⟩

/-- `ℚ_[p]` with `x ∣ y ↔ ‖y‖ ≤ ‖x‖`. -/
noncomputable instance (p : ℕ) [Fact p.Prime] : valuedFieldLang.Structure ℚ_[p] where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .neg, x => -x 0
  RelMap
    | .dvd, x => ‖x 1‖ ≤ ‖x 0‖

/-! ### Tarski's geometry: betweenness and equidistance -/

/-- Betweenness (ternary) and equidistance (quaternary). -/
inductive TarskiRel : ℕ → Type
  | betw : TarskiRel 3
  | cong : TarskiRel 4

/-- The language of Tarski's axioms for Euclidean geometry. -/
def tarskiLang : Language := ⟨fun _ => Empty, TarskiRel⟩

/-- The Euclidean plane: `betw x y z` says `y` lies on the segment `[x, z]`, and `cong a b c d`
says `dist a b = dist c d`. -/
instance : tarskiLang.Structure (EuclideanSpace ℝ (Fin 2)) where
  funMap f := Empty.elim f
  RelMap
    | .betw, x => Wbtw ℝ (x 0) (x 1) (x 2)
    | .cong, x => dist (x 0) (x 1) = dist (x 2) (x 3)

/-! ### Groups -/

/-- Function symbols `0`, `+`, `-` of additive groups. -/
inductive AddGroupFunc : ℕ → Type
  | zero : AddGroupFunc 0
  | add : AddGroupFunc 2
  | neg : AddGroupFunc 1

/-- The language of additive groups. -/
def addGroupLang : Language := ⟨AddGroupFunc, fun _ => Empty⟩

instance {A : Type*} [Zero A] [Add A] [Neg A] : addGroupLang.Structure A where
  funMap
    | .zero, _ => 0
    | .add, x => x 0 + x 1
    | .neg, x => -x 0
  RelMap r := Empty.elim r

/-- The language of ordered additive groups. -/
def orderedAddGroupLang : Language := ⟨AddGroupFunc, LERel⟩

instance {A : Type*} [Zero A] [Add A] [Neg A] [LE A] : orderedAddGroupLang.Structure A where
  funMap
    | .zero, _ => 0
    | .add, x => x 0 + x 1
    | .neg, x => -x 0
  RelMap
    | .le, x => x 0 ≤ x 1

/-- Function symbols `1`, `×`, `⁻¹` of groups. -/
inductive GroupFunc : ℕ → Type
  | one : GroupFunc 0
  | mul : GroupFunc 2
  | inv : GroupFunc 1

/-- The language of groups. -/
def groupLang : Language := ⟨GroupFunc, fun _ => Empty⟩

instance {G : Type*} [One G] [Mul G] [Inv G] : groupLang.Structure G where
  funMap
    | .one, _ => 1
    | .mul, x => x 0 * x 1
    | .inv, x => (x 0)⁻¹
  RelMap r := Empty.elim r

/-! ### Modules over `ZMod n`: `0`, `+`, `-` and scalar multiplication by each `r : ZMod n` -/

/-- The function symbols of `ZMod n`-modules. -/
inductive ModuleFunc (n : ℕ) : ℕ → Type
  | zero : ModuleFunc n 0
  | add : ModuleFunc n 2
  | neg : ModuleFunc n 1
  | smul (r : ZMod n) : ModuleFunc n 1

/-- The language of `ZMod n`-modules. -/
def moduleLang (n : ℕ) : Language := ⟨ModuleFunc n, fun _ => Empty⟩

instance {n : ℕ} {A : Type*} [AddCommGroup A] [Module (ZMod n) A] : (moduleLang n).Structure A where
  funMap
    | .zero, _ => 0
    | .add, x => x 0 + x 1
    | .neg, x => -x 0
    | .smul r, x => r • x 0
  RelMap r := Empty.elim r

/-! ### Power sets with successor, for S1S and S2S -/

/-- `⊆` and the successor relation between singletons. -/
inductive S1SRel : ℕ → Type
  | subset : S1SRel 2
  | succ : S1SRel 2

/-- The language of S1S recast in first-order logic. -/
def s1sLang : Language := ⟨fun _ => Empty, S1SRel⟩

/-- Subsets of `ℕ`, with `⊆` and `succ X Y ↔ ∃ n, X = {n} ∧ Y = {n + 1}`. -/
instance : s1sLang.Structure (Set ℕ) where
  funMap f := Empty.elim f
  RelMap
    | .subset, x => x 0 ⊆ x 1
    | .succ, x => ∃ n, x 0 = {n} ∧ x 1 = {n + 1}

/-- `⊆` and the two successor relations between singletons. -/
inductive S2SRel : ℕ → Type
  | subset : S2SRel 2
  | succ (b : Bool) : S2SRel 2

/-- The language of S2S recast in first-order logic. -/
def s2sLang : Language := ⟨fun _ => Empty, S2SRel⟩

/-- Sets of nodes of the infinite binary tree (nodes are `List Bool`), with `⊆` and
`succ b X Y ↔ ∃ w, X = {w} ∧ Y = {w ++ [b]}`. -/
instance : s2sLang.Structure (Set (List Bool)) where
  funMap f := Empty.elim f
  RelMap
    | .subset, x => x 0 ⊆ x 1
    | .succ b, x => ∃ w, x 0 = {w} ∧ x 1 = {w ++ [b]}

end FODecide.Theories
