/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Decidable (and some undecidable) first-order theories

Targets for the `fo_decide` framework: well-known first-order theories with a decision procedure,
each stated as a `sorry`d theorem. For contrast the file ends with some classical undecidable
theories, and with two monadic second-order theories (S1S, S2S) recast as first-order theories of
power sets.

## Statement of decidability

"There is a complete `FODecide.DecisionProcedure`" would be the wrong statement: it is trivially
true classically, via the noncomputable function `φ ↦ decide (M ⊨ φ)`. Instead, a set `S` of
sentences is `IsDecidable` when some computable predicate on Gödel numbers agrees with `S`.
Sentences are numbered by Mathlib's `BoundedFormula.listEncode`, after numbering the symbols of
the language. All languages here have finitely many symbols, and then the choice of numbering of
the symbols does not matter (two numberings differ by a finite table), so it is made with
`Encodable.ofCountable`.

A computable complete `DecisionProcedure` proves the corresponding `IsDecidable` statement, so
these theorems are a necessary condition for (and a precise version of) "`fo_decide` can be made
to work on this structure".
-/

@[expose] public section

namespace FODecide.Theories

open FirstOrder FirstOrder.Language Structure

universe u v

/-! ## Decidability of a set of sentences -/

/-- A sigma type over `ℕ` is finite if a list contains all of its elements. -/
theorem finite_sigma_of_mem {F : ℕ → Type*} (l : List (Σ n, F n)) (h : ∀ x, x ∈ l) :
    Finite (Σ n, F n) :=
  Finite.of_surjective (fun i : Fin l.length => l.get i) fun x => List.mem_iff_get.1 (h x)

instance (priority := low) {L : FirstOrder.Language.{u, v}} [Finite L.Symbols] :
    Finite (Σ n, L.Functions n) :=
  Finite.of_injective (Sum.inl : (Σ n, L.Functions n) → L.Symbols) Sum.inl_injective

instance (priority := low) {L : FirstOrder.Language.{u, v}} [Finite L.Symbols] :
    Finite (Σ n, L.Relations n) :=
  Finite.of_injective (Sum.inr : (Σ n, L.Relations n) → L.Symbols) Sum.inr_injective

section Decidability

variable {L : FirstOrder.Language.{u, v}} [Finite (Σ n, L.Functions n)]
  [Finite (Σ n, L.Relations n)]

/-- The Gödel number of a sentence of a language with finitely many symbols. -/
noncomputable def sentenceCode (φ : L.Sentence) : ℕ :=
  letI : Encodable (Σ n, L.Functions n) := Encodable.ofCountable _
  letI : Encodable (Σ n, L.Relations n) := Encodable.ofCountable _
  Encodable.encode (BoundedFormula.listEncode φ)

/-- A set of sentences is decidable if a computable predicate on Gödel numbers agrees with it. -/
def IsDecidable (S : Set L.Sentence) : Prop :=
  ∃ p : ℕ → Prop, ComputablePred p ∧ ∀ φ : L.Sentence, p (sentenceCode φ) ↔ φ ∈ S

/-- `S` is decidable on the sentences in `T`: some computable predicate agrees with `S` on `T`. -/
def IsDecidableOn (T S : Set L.Sentence) : Prop :=
  ∃ p : ℕ → Prop, ComputablePred p ∧ ∀ φ ∈ T, (p (sentenceCode φ) ↔ φ ∈ S)

end Decidability

/-! ## Languages

Mathlib provides `Language.empty`, `Language.order`, `Language.graph` and `Language.ring`. The
other languages are defined here, each with the structures it is used on. -/

attribute [local instance] Language.orderStructure Language.emptyStructure
  Ring.compatibleRingOfRing

instance : Finite (Σ n, Language.empty.Functions n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)
instance : Finite (Σ n, Language.empty.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)
instance : Finite (Σ n, Language.order.Functions n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)
instance : Finite (Σ n, Language.graph.Functions n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)
instance : Finite (Σ n, Language.graph.Relations n) :=
  finite_sigma_of_mem [⟨2, .adj⟩] (by rintro ⟨_, ⟨⟩⟩; simp)

/-! ### Successor: `0`, `S` -/

/-- Function symbols `0` and `S`. -/
inductive SuccFunc : ℕ → Type
  | zero : SuccFunc 0
  | succ : SuccFunc 1

/-- The language of successor. -/
def succLang : Language := ⟨SuccFunc, fun _ => Empty⟩

instance : Finite (Σ n, succLang.Functions n) :=
  finite_sigma_of_mem [⟨_, SuccFunc.zero⟩, ⟨_, SuccFunc.succ⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, succLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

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

instance : Finite (Σ n, boolAlgLang.Functions n) :=
  finite_sigma_of_mem [⟨_, BAFunc.bot⟩, ⟨_, BAFunc.top⟩, ⟨_, BAFunc.compl⟩, ⟨_, BAFunc.sup⟩,
    ⟨_, BAFunc.inf⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, boolAlgLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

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

/-- The language `0, 1, +, ≤`. -/
def orderedAddLang : Language := ⟨AddFunc, LERel⟩

instance : Finite (Σ n, orderedAddLang.Functions n) :=
  finite_sigma_of_mem [⟨_, AddFunc.zero⟩, ⟨_, AddFunc.one⟩, ⟨_, AddFunc.add⟩]
    (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, orderedAddLang.Relations n) :=
  finite_sigma_of_mem [⟨_, LERel.le⟩] (by rintro ⟨_, ⟨⟩⟩; simp)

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

instance : Finite (Σ n, mixedLang.Functions n) :=
  finite_sigma_of_mem [⟨_, AddFunc.zero⟩, ⟨_, AddFunc.one⟩, ⟨_, AddFunc.add⟩]
    (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, mixedLang.Relations n) :=
  finite_sigma_of_mem [⟨_, MixedRel.le⟩, ⟨_, MixedRel.isInt⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)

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

instance : Finite (Σ n, addUnaryLang.Functions n) :=
  finite_sigma_of_mem [⟨_, AddUnaryFunc.zero⟩, ⟨_, AddUnaryFunc.one⟩, ⟨_, AddUnaryFunc.add⟩,
    ⟨_, AddUnaryFunc.f⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, addUnaryLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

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

instance : Finite (Σ n, mulLang.Functions n) :=
  finite_sigma_of_mem [⟨_, MulFunc.mul⟩] (by rintro ⟨_, ⟨⟩⟩; simp)
instance : Finite (Σ n, mulLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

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

instance : Finite (Σ n, semiringLang.Functions n) :=
  finite_sigma_of_mem [⟨_, SemiringFunc.zero⟩, ⟨_, SemiringFunc.one⟩, ⟨_, SemiringFunc.add⟩,
    ⟨_, SemiringFunc.mul⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, semiringLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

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

instance : Finite (Σ n, ringUnaryLang.Functions n) :=
  finite_sigma_of_mem [⟨_, RingUnaryFunc.zero⟩, ⟨_, RingUnaryFunc.one⟩, ⟨_, RingUnaryFunc.add⟩,
    ⟨_, RingUnaryFunc.mul⟩, ⟨_, RingUnaryFunc.neg⟩, ⟨_, RingUnaryFunc.f⟩]
    (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, ringUnaryLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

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

instance : Finite (Σ n, valuedFieldLang.Functions n) :=
  finite_sigma_of_mem [⟨_, RingFunc.zero⟩, ⟨_, RingFunc.one⟩, ⟨_, RingFunc.add⟩,
    ⟨_, RingFunc.mul⟩, ⟨_, RingFunc.neg⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, valuedFieldLang.Relations n) :=
  finite_sigma_of_mem [⟨_, DvdRel.dvd⟩] (by rintro ⟨_, ⟨⟩⟩; simp)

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

instance : Finite (Σ n, tarskiLang.Functions n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)
instance : Finite (Σ n, tarskiLang.Relations n) :=
  finite_sigma_of_mem [⟨_, TarskiRel.betw⟩, ⟨_, TarskiRel.cong⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)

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

instance : Finite (Σ n, addGroupLang.Functions n) :=
  finite_sigma_of_mem [⟨_, AddGroupFunc.zero⟩, ⟨_, AddGroupFunc.add⟩, ⟨_, AddGroupFunc.neg⟩]
    (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, addGroupLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

instance {A : Type*} [Zero A] [Add A] [Neg A] : addGroupLang.Structure A where
  funMap
    | .zero, _ => 0
    | .add, x => x 0 + x 1
    | .neg, x => -x 0
  RelMap r := Empty.elim r

/-- The language of ordered additive groups. -/
def orderedAddGroupLang : Language := ⟨AddGroupFunc, LERel⟩

instance : Finite (Σ n, orderedAddGroupLang.Functions n) :=
  finite_sigma_of_mem [⟨_, AddGroupFunc.zero⟩, ⟨_, AddGroupFunc.add⟩, ⟨_, AddGroupFunc.neg⟩]
    (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, orderedAddGroupLang.Relations n) :=
  finite_sigma_of_mem [⟨_, LERel.le⟩] (by rintro ⟨_, ⟨⟩⟩; simp)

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

instance : Finite (Σ n, groupLang.Functions n) :=
  finite_sigma_of_mem [⟨_, GroupFunc.one⟩, ⟨_, GroupFunc.mul⟩, ⟨_, GroupFunc.inv⟩]
    (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, groupLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

instance {G : Type*} [One G] [Mul G] [Inv G] : groupLang.Structure G where
  funMap
    | .one, _ => 1
    | .mul, x => x 0 * x 1
    | .inv, x => (x 0)⁻¹
  RelMap r := Empty.elim r

/-! ### Modules over `ZMod n`: `0`, `+`, `-` and scalar multiplication by each `r : ZMod n` -/

/-- Function symbols of `ZMod n`-modules. -/
inductive ModuleFunc (n : ℕ) : ℕ → Type
  | zero : ModuleFunc n 0
  | add : ModuleFunc n 2
  | neg : ModuleFunc n 1
  | smul (r : ZMod n) : ModuleFunc n 1

/-- The language of `ZMod n`-modules. -/
def moduleLang (n : ℕ) : Language := ⟨ModuleFunc n, fun _ => Empty⟩

/-- Name the symbols of `moduleLang n` by `Fin 3 ⊕ ZMod n`. -/
def ModuleFunc.toSum {n : ℕ} : (Σ k, ModuleFunc n k) → Fin 3 ⊕ ZMod n
  | ⟨_, .zero⟩ => .inl 0
  | ⟨_, .add⟩ => .inl 1
  | ⟨_, .neg⟩ => .inl 2
  | ⟨_, .smul r⟩ => .inr r

instance (n : ℕ) [NeZero n] : Finite (Σ k, (moduleLang n).Functions k) :=
  Finite.of_injective (ModuleFunc.toSum (n := n)) (by
    rintro ⟨_, a⟩ ⟨_, b⟩ h
    cases a <;> cases b <;> simp_all [ModuleFunc.toSum])
instance (n : ℕ) : Finite (Σ k, (moduleLang n).Relations k) :=
  finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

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

instance : Finite (Σ n, s1sLang.Functions n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)
instance : Finite (Σ n, s1sLang.Relations n) :=
  finite_sigma_of_mem [⟨_, S1SRel.subset⟩, ⟨_, S1SRel.succ⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)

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

instance : Finite (Σ n, s2sLang.Functions n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)
instance : Finite (Σ n, s2sLang.Relations n) :=
  finite_sigma_of_mem [⟨_, S2SRel.subset⟩, ⟨_, S2SRel.succ false⟩, ⟨_, S2SRel.succ true⟩]
    (by rintro ⟨_, _ | ⟨_ | _⟩⟩ <;> simp)

/-- Sets of nodes of the infinite binary tree (nodes are `List Bool`), with `⊆` and
`succ b X Y ↔ ∃ w, X = {w} ∧ Y = {w ++ [b]}`. -/
instance : s2sLang.Structure (Set (List Bool)) where
  funMap f := Empty.elim f
  RelMap
    | .subset, x => x 0 ⊆ x 1
    | .succ b, x => ∃ w, x 0 = {w} ∧ x 1 = {w ++ [b]}

/-! ## Orders and pure logic -/

/-- **Pure equality.** The theory of an infinite set in the empty language is decidable
(quantifier elimination after adding "there are at least `n` elements"). -/
theorem pureEquality_decidable : IsDecidable (Language.empty.completeTheory ℕ) := by
  sorry

/-- **Dense linear orders without endpoints.** `Th(ℚ, ≤)` is decidable (Langford; quantifier
elimination; it is the theory of every countable model, by Cantor's back-and-forth). -/
theorem dlo_decidable : IsDecidable (Language.order.completeTheory ℚ) := by
  sorry

/-- **Discrete orders.** `Th(ℕ, ≤)` is decidable (quantifier elimination after adding successor). -/
theorem natOrder_decidable : IsDecidable (Language.order.completeTheory ℕ) := by
  sorry

/-- **Discrete orders.** `Th(ℤ, ≤)` is decidable. -/
theorem intOrder_decidable : IsDecidable (Language.order.completeTheory ℤ) := by
  sorry

/-- **Successor.** `Th(ℕ, S, 0)` is decidable (quantifier elimination). -/
theorem succ_decidable : IsDecidable (succLang.completeTheory ℕ) := by
  sorry

/-- A graph on `ℕ` has the extension property if for all disjoint finite `U, V` some vertex
outside `U ∪ V` is adjacent to everything in `U` and nothing in `V`. Such graphs are exactly the
copies of the random (Rado) graph. -/
def ExtensionProperty (G : SimpleGraph ℕ) : Prop :=
  ∀ U V : Finset ℕ, Disjoint U V →
    ∃ z, z ∉ U ∧ z ∉ V ∧ (∀ u ∈ U, G.Adj z u) ∧ ∀ v ∈ V, ¬G.Adj z v

/-- **The random graph.** Its theory, axiomatised by the extension axioms, is complete and
decidable. -/
theorem randomGraph_decidable :
    IsDecidable {φ : Language.graph.Sentence |
      ∀ G : SimpleGraph ℕ, ExtensionProperty G → letI := G.structure; ℕ ⊨ φ} := by
  sorry

/-- **Boolean algebras.** The theory of Boolean algebras is decidable (Tarski). -/
theorem booleanAlgebra_decidable :
    IsDecidable {φ : boolAlgLang.Sentence | ∀ (B : Type) [BooleanAlgebra B], B ⊨ φ} := by
  sorry

/-! ## Linear arithmetic -/

/-- **Presburger arithmetic.** `Th(ℕ, 0, 1, +, ≤)` is decidable (Presburger 1929; Cooper's
algorithm). Mathlib's `Language.presburger` is the same language without `≤`. -/
theorem presburgerNat_decidable : IsDecidable (orderedAddLang.completeTheory ℕ) := by
  sorry

/-- **Presburger arithmetic over `ℤ`.** `Th(ℤ, 0, 1, +, ≤)` is decidable. -/
theorem presburgerInt_decidable : IsDecidable (orderedAddLang.completeTheory ℤ) := by
  sorry

/-- **Linear real arithmetic.** `Th(ℝ, 0, 1, +, ≤)` is decidable (Fourier–Motzkin,
Ferrante–Rackoff, Loos–Weispfenning). -/
theorem linearReal_decidable : IsDecidable (orderedAddLang.completeTheory ℝ) := by
  sorry

/-- **Mixed integer-real arithmetic.** `Th(ℝ, 0, 1, +, ≤, ℤ)` is decidable (Weispfenning). -/
theorem mixedIntReal_decidable : IsDecidable (mixedLang.completeTheory ℝ) := by
  sorry

/-- **Semenov arithmetic.** `Th(ℕ, 0, 1, +, x ↦ 2ˣ)` is decidable (Semenov). -/
theorem semenov_decidable :
    IsDecidable (letI := addUnaryStructure (2 ^ ·); addUnaryLang.completeTheory ℕ) := by
  sorry

/-- **Büchi arithmetic.** For `k ≥ 2`, `Th(ℕ, 0, 1, +, V_k)` is decidable, where `V_k x` is the
largest power of `k` dividing `x` (and `V_k 0 = 1`); proved with automata. -/
theorem buchi_decidable (k : ℕ) (hk : 2 ≤ k) :
    IsDecidable (letI := addUnaryStructure (k ^ padicValNat k ·);
      addUnaryLang.completeTheory ℕ) := by
  sorry

/-- **Skolem arithmetic.** `Th(ℕ, ×)` is decidable (Skolem 1930, Mostowski). -/
theorem skolem_decidable : IsDecidable (mulLang.completeTheory ℕ) := by
  sorry

/-! ## Fields -/

/-- **Real closed fields.** `Th(ℝ, 0, 1, +, ×, -)` is decidable (Tarski; cylindrical algebraic
decomposition). The order is definable: `x ≤ y ↔ ∃ z, y = x + z * z`. -/
theorem realClosedField_decidable : IsDecidable (Language.ring.completeTheory ℝ) := by
  sorry

/-- **Euclidean geometry.** The theory of the Euclidean plane with betweenness and equidistance is
decidable (Tarski, by interpreting it in real closed fields). -/
theorem euclideanGeometry_decidable :
    IsDecidable (tarskiLang.completeTheory (EuclideanSpace ℝ (Fin 2))) := by
  sorry

/-- **Algebraically closed fields of fixed characteristic.** For `p` prime or `0`, the
consequences of `ACF_p` form a decidable set (Tarski, Chevalley; quantifier elimination). -/
theorem acf_decidable (p : ℕ) (hp : p.Prime ∨ p = 0) :
    IsDecidable {φ : Language.ring.Sentence | Theory.ACF p ⊨ᵇ φ} := by
  sorry

/-- **The complex field.** `Th(ℂ, 0, 1, +, ×, -)` is decidable, being `ACF_0`. -/
theorem complex_decidable : IsDecidable (Language.ring.completeTheory ℂ) := by
  sorry

/-- **p-adic fields.** `Th(ℚ_p)` as a valued field is decidable (Ax–Kochen, Ershov; Macintyre's
quantifier elimination). -/
theorem padic_decidable (p : ℕ) [Fact p.Prime] :
    IsDecidable (valuedFieldLang.completeTheory ℚ_[p]) := by
  sorry

/-- **Finite fields.** The set of sentences true in every finite field is decidable (Ax 1968). -/
theorem finiteFields_decidable :
    IsDecidable {φ : Language.ring.Sentence | ∀ (K : Type) [Field K] [Finite K], K ⊨ φ} := by
  sorry

/-- **Real Schanuel's conjecture.** If `x₁, …, xₙ` are real numbers linearly independent over
`ℚ`, then some `n` of the numbers `x₁, …, xₙ, exp x₁, …, exp xₙ` are algebraically independent
over `ℚ`. -/
def RealSchanuel : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), LinearIndependent ℚ x →
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n ∧
      AlgebraicIndependent ℚ fun i : s => Sum.elim x (Real.exp ∘ x) i.1

/-- **The real exponential field.** Assuming real Schanuel's conjecture, `Th(ℝ, +, ×, -, exp)` is
decidable (Macintyre–Wilkie 1996). -/
theorem realExp_decidable_of_schanuel (h : RealSchanuel) :
    IsDecidable (letI := ringUnaryStructure ℝ Real.exp; ringUnaryLang.completeTheory ℝ) := by
  sorry

/-! ## Algebra -/

/-- **Abelian groups.** The theory of abelian groups is decidable (Szmielew). -/
theorem abelianGroups_decidable :
    IsDecidable {φ : addGroupLang.Sentence | ∀ (A : Type) [AddCommGroup A], A ⊨ φ} := by
  sorry

/-- **`(ℚ, +)`.** The theory of torsion-free divisible abelian groups is decidable (quantifier
elimination). -/
theorem ratAdd_decidable : IsDecidable (addGroupLang.completeTheory ℚ) := by
  sorry

/-- **`(ℤ, +)`.** `Th(ℤ, 0, +, -)` is decidable (Presburger). -/
theorem intAdd_decidable : IsDecidable (addGroupLang.completeTheory ℤ) := by
  sorry

/-- **Ordered abelian groups.** The theory of ordered abelian groups is decidable (Gurevich). -/
theorem orderedAbelianGroups_decidable :
    IsDecidable {φ : orderedAddGroupLang.Sentence |
      ∀ (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A], A ⊨ φ} := by
  sorry

/-- **Modules.** The theory of `ZMod n`-modules is decidable (Baur–Monk's pp-elimination;
Szmielew for abelian groups of exponent `n`). -/
theorem modules_decidable (n : ℕ) [NeZero n] :
    IsDecidable {φ : (moduleLang n).Sentence |
      ∀ (A : Type) [AddCommGroup A] [Module (ZMod n) A], A ⊨ φ} := by
  sorry

/-- **Free groups.** The theory of the free group of rank 2 (equivalently, of any nonabelian free
group) is decidable (Kharlampovich–Myasnikov; Sela). -/
theorem freeGroup_decidable : IsDecidable (groupLang.completeTheory (FreeGroup (Fin 2))) := by
  sorry

/-! ## Undecidable theories, for contrast -/

/-- `Th(ℕ, 0, 1, +, ×)` is undecidable (Gödel, Church, Turing). -/
theorem natArith_undecidable : ¬IsDecidable (semiringLang.completeTheory ℕ) := by
  sorry

/-- `Th(ℤ, 0, 1, +, ×, -)` is undecidable. -/
theorem intRing_undecidable : ¬IsDecidable (Language.ring.completeTheory ℤ) := by
  sorry

/-- Even the existential sentences true in `ℤ` are undecidable (Hilbert's tenth problem:
Matiyasevich, Robinson, Davis, Putnam). -/
theorem intRing_existential_undecidable :
    ¬IsDecidableOn {φ : Language.ring.Sentence | BoundedFormula.IsExistential φ}
      (Language.ring.completeTheory ℤ) := by
  sorry

/-- `Th(ℚ, 0, 1, +, ×, -)` is undecidable (Julia Robinson). -/
theorem ratField_undecidable : ¬IsDecidable (Language.ring.completeTheory ℚ) := by
  sorry

/-- `Th(ℂ, +, ×, -, exp)` is undecidable: `ℤ` is definable as
`{z | ∀ w, exp w = 1 → exp (z * w) = 1}`. -/
theorem complexExp_undecidable :
    ¬IsDecidable (letI := ringUnaryStructure ℂ Complex.exp; ringUnaryLang.completeTheory ℂ) := by
  sorry

/-- `Th(ℝ, +, ×, -, sin)` is undecidable: `ℤ` is definable via the zeros of `sin`. -/
theorem realSin_undecidable :
    ¬IsDecidable (letI := ringUnaryStructure ℝ Real.sin; ringUnaryLang.completeTheory ℝ) := by
  sorry

/-! ## Beyond first order

Monadic second-order logic over a structure can be recast as first-order logic over its power set:
first-order variables become singletons. -/

/-- **S1S.** The monadic second-order theory of `(ℕ, S)` is decidable (Büchi, via automata on
infinite words). Here it is the first-order theory of `(Set ℕ, ⊆, succ)`. -/
theorem s1s_decidable : IsDecidable (s1sLang.completeTheory (Set ℕ)) := by
  sorry

/-- **S2S.** The monadic second-order theory of the infinite binary tree is decidable (Rabin, via
automata on infinite trees). Here it is the first-order theory of
`(Set (List Bool), ⊆, succ₀, succ₁)`. -/
theorem s2s_decidable : IsDecidable (s2sLang.completeTheory (Set (List Bool))) := by
  sorry

end FODecide.Theories
