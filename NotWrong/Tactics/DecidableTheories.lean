/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.Tactics.SetDecisionProcedure
public import EvenWrong.Tactics.Languages
public import EvenWrong.Tactics.Attr
public import NotWrong.Tactics.Procedures.PureEquality
public import NotWrong.Tactics.Procedures.DLO
public import NotWrong.Tactics.Procedures.RandomGraph
public import NotWrong.Tactics.Procedures.DiscreteOrder
public import NotWrong.Tactics.Procedures.Succ
public import NotWrong.Tactics.Procedures.LinearReal
public import NotWrong.Tactics.Procedures.IntArith
public import NotWrong.Tactics.Procedures.ACF
public import NotWrong.Tactics.Procedures.MixedIntReal
public import NotWrong.Tactics.Procedures.RCF
public import NotWrong.Tactics.Procedures.Tarski
public import NotWrong.Tactics.Procedures.Modules
public import NotWrong.Tactics.Procedures.Buchi
public import NotWrong.Tactics.Procedures.S1S
public import NotWrong.Tactics.Procedures.S2S
public import NotWrong.Tactics.Procedures.BooleanAlgebra
public import NotWrong.Tactics.Procedures.Skolem
public import NotWrong.Tactics.Procedures.AbelianGroups
public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsDecide
public import NotWrong.Tactics.Procedures.PadicDecide
public import NotWrong.Tactics.Procedures.SemenovDecide
public import NotWrong.Tactics.Procedures.RealExpDecide
public import NotWrong.Tactics.Procedures.FinFieldsDecide
public import NotWrong.Tactics.Procedures.FreeGroup

/-!
# Solutions to `EvenWrong.Tactics.DecidableTheories`

`sorry`-free computable, structurally recursive decision procedures and completeness proofs
answering the challenges posed in `EvenWrong.Tactics.DecidableTheories`.

This module does **not** import `EvenWrong.Tactics.DecidableTheories`. All 27 procedures are
implemented and proven sound here, and 25 of 27 completeness theorems are proven; the two open
completeness challenges (`realExpDP_isComplete` and `freeGroupDP_isComplete`) remain in
`EvenWrong.Tactics.DecidableTheories`.
-/

@[expose] public section

namespace FODecide.Theories

open FirstOrder FirstOrder.Language Structure

universe u v w

attribute [local instance] Language.orderStructure Language.emptyStructure
  Ring.compatibleRingOfRing

/-! ## Orders and pure logic -/

/-- **Pure equality.** The theory of an infinite set in the empty language (quantifier elimination
after adding "there are at least `n` elements"). -/
@[fo_decision_procedure]
def pureEqualityDP : DecisionProcedure Language.empty ℕ := PureEquality.dp

theorem pureEqualityDP_isComplete : pureEqualityDP.IsComplete := PureEquality.dp_isComplete

/-- **Dense linear orders without endpoints.** `Th(ℚ, ≤)` (Langford; quantifier elimination). -/
@[fo_decision_procedure]
def dloDP : DecisionProcedure Language.order ℚ := DLO.dp

theorem dloDP_isComplete : dloDP.IsComplete := DLO.dp_isComplete

@[fo_interp] theorem relMap_le_rat (a b : ℚ) :
    Structure.RelMap (L := Language.order) Language.orderRel.le ![a, b] ↔ a ≤ b := Iff.rfl

/-- **Discrete orders.** `Th(ℕ, ≤)` (quantifier elimination after adding successor). -/
@[fo_decision_procedure]
def natOrderDP : DecisionProcedure Language.order ℕ := DiscreteOrder.Nat.dp

@[fo_interp] theorem relMap_le_nat (a b : ℕ) :
    Structure.RelMap (L := Language.order) Language.orderRel.le ![a, b] ↔ a ≤ b := Iff.rfl

theorem natOrderDP_isComplete : natOrderDP.IsComplete := DiscreteOrder.Nat.dp_isComplete

/-- **Discrete orders.** `Th(ℤ, ≤)`. -/
@[fo_decision_procedure]
def intOrderDP : DecisionProcedure Language.order ℤ := DiscreteOrder.Int.dp

@[fo_interp] theorem relMap_le_int (a b : ℤ) :
    Structure.RelMap (L := Language.order) Language.orderRel.le ![a, b] ↔ a ≤ b := Iff.rfl

theorem intOrderDP_isComplete : intOrderDP.IsComplete := DiscreteOrder.Int.dp_isComplete

/-- **Successor.** `Th(ℕ, S, 0)` (quantifier elimination). -/
@[fo_decision_procedure]
def succDP : DecisionProcedure succLang ℕ := Succ.dp

@[fo_interp] theorem funMap_succ_zero :
    Structure.funMap (L := succLang) SuccFunc.zero ![] = (0 : ℕ) := rfl

@[fo_interp] theorem funMap_succ_succ (a : ℕ) :
    Structure.funMap (L := succLang) SuccFunc.succ ![a] = a + 1 := rfl

theorem succDP_isComplete : succDP.IsComplete := Succ.dp_isComplete

/-- A graph on `ℕ` has the extension property if for all disjoint finite `U, V` some vertex
outside `U ∪ V` is adjacent to everything in `U` and nothing in `V`. Such graphs are exactly the
copies of the random (Rado) graph. -/
def ExtensionProperty (G : SimpleGraph ℕ) : Prop :=
  ∀ U V : Finset ℕ, Disjoint U V →
    ∃ z, z ∉ U ∧ z ∉ V ∧ (∀ u ∈ U, G.Adj z u) ∧ ∀ v ∈ V, ¬G.Adj z v

/-- **The random graph.** Its theory, axiomatised by the extension axioms, is complete. -/
def randomGraphDP : SetDecisionProcedure {φ : Language.graph.Sentence |
    ∀ G : SimpleGraph ℕ, ExtensionProperty G → letI := G.structure; ℕ ⊨ φ} :=
  RandomGraph.setDP

theorem randomGraphDP_isComplete : randomGraphDP.IsComplete := RandomGraph.setDP_isComplete

/-- **Boolean algebras.** The sentences true in every Boolean algebra (Tarski). -/
def booleanAlgebraDP :
    SetDecisionProcedure {φ : boolAlgLang.Sentence | ∀ (B : Type) [BooleanAlgebra B], B ⊨ φ} :=
  BooleanAlgebraDP.dp

theorem booleanAlgebraDP_isComplete : booleanAlgebraDP.IsComplete :=
  BooleanAlgebraDP.dp_isComplete

/-! ## Linear arithmetic -/

/-- **Presburger arithmetic.** `Th(ℕ, 0, 1, +, ≤)` (Presburger 1929; Cooper's algorithm). -/
@[fo_decision_procedure]
def presburgerNatDP : DecisionProcedure orderedAddLang ℕ := Presburger.natDP

theorem presburgerNatDP_isComplete : presburgerNatDP.IsComplete := Presburger.natDP_isComplete

@[fo_interp] theorem funMap_zero_presburgerNat :
    Structure.funMap (L := orderedAddLang) AddFunc.zero ![] = (0 : ℕ) := rfl

@[fo_interp] theorem funMap_one_presburgerNat :
    Structure.funMap (L := orderedAddLang) AddFunc.one ![] = (1 : ℕ) := rfl

@[fo_interp] theorem funMap_add_presburgerNat (a b : ℕ) :
    Structure.funMap (L := orderedAddLang) AddFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem relMap_le_presburgerNat (a b : ℕ) :
    Structure.RelMap (L := orderedAddLang) LERel.le ![a, b] ↔ a ≤ b := Iff.rfl

/-- **Presburger arithmetic over `ℤ`.** `Th(ℤ, 0, 1, +, ≤)` (Cooper's algorithm). -/
@[fo_decision_procedure]
def presburgerIntDP : DecisionProcedure orderedAddLang ℤ := Presburger.intDP

theorem presburgerIntDP_isComplete : presburgerIntDP.IsComplete := Presburger.intDP_isComplete

@[fo_interp] theorem funMap_zero_presburgerInt :
    Structure.funMap (L := orderedAddLang) AddFunc.zero ![] = (0 : ℤ) := rfl

@[fo_interp] theorem funMap_one_presburgerInt :
    Structure.funMap (L := orderedAddLang) AddFunc.one ![] = (1 : ℤ) := rfl

@[fo_interp] theorem funMap_add_presburgerInt (a b : ℤ) :
    Structure.funMap (L := orderedAddLang) AddFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem relMap_le_presburgerInt (a b : ℤ) :
    Structure.RelMap (L := orderedAddLang) LERel.le ![a, b] ↔ a ≤ b := Iff.rfl

/-- **Linear real arithmetic.** `Th(ℝ, 0, 1, +, ≤)` (Fourier–Motzkin, Ferrante–Rackoff,
Loos–Weispfenning). -/
@[fo_decision_procedure]
def linearRealDP : DecisionProcedure orderedAddLang ℝ where
  -- spelled out rather than `LinearQE.orderedAddDP ℝ`, whose code would take the noncomputable
  -- field structure of `ℝ` as an argument (`run` itself never uses it)
  run φ := some (LinearQE.qe LinearQE.linOA LinearQE.atomOA φ).evalZ
  sound := (LinearQE.orderedAddDP ℝ).sound

theorem linearRealDP_isComplete : linearRealDP.IsComplete :=
  LinearQE.orderedAddDP_isComplete (K := ℝ)

@[fo_interp] theorem funMap_zero_real :
    Structure.funMap (L := orderedAddLang) AddFunc.zero ![] = (0 : ℝ) := rfl

@[fo_interp] theorem funMap_one_real :
    Structure.funMap (L := orderedAddLang) AddFunc.one ![] = (1 : ℝ) := rfl

@[fo_interp] theorem funMap_add_real (a b : ℝ) :
    Structure.funMap (L := orderedAddLang) AddFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem relMap_le_real (a b : ℝ) :
    Structure.RelMap (L := orderedAddLang) LERel.le ![a, b] ↔ a ≤ b := Iff.rfl

/-- **Mixed integer-real arithmetic.** `Th(ℝ, 0, 1, +, ≤, ℤ)` (Weispfenning). -/
@[fo_decision_procedure]
def mixedIntRealDP : DecisionProcedure mixedLang ℝ := MixedIntReal.dp

theorem mixedIntRealDP_isComplete : mixedIntRealDP.IsComplete := MixedIntReal.dp_isComplete

@[fo_interp] theorem funMap_zero_mixed :
    Structure.funMap (L := mixedLang) AddFunc.zero ![] = (0 : ℝ) := rfl

@[fo_interp] theorem funMap_one_mixed :
    Structure.funMap (L := mixedLang) AddFunc.one ![] = (1 : ℝ) := rfl

@[fo_interp] theorem funMap_add_mixed (a b : ℝ) :
    Structure.funMap (L := mixedLang) AddFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem relMap_le_mixed (a b : ℝ) :
    Structure.RelMap (L := mixedLang) MixedRel.le ![a, b] ↔ a ≤ b := Iff.rfl

@[fo_interp] theorem relMap_isInt_mixed (a : ℝ) :
    Structure.RelMap (L := mixedLang) MixedRel.isInt ![a] ↔ ∃ k : ℤ, a = k := Iff.rfl

/-- **Semenov arithmetic.** `Th(ℕ, 0, 1, +, x ↦ 2ˣ)` (Semenov). -/
def semenovDP : letI := addUnaryStructure (2 ^ ·); DecisionProcedure addUnaryLang ℕ :=
  Semenov.dp

theorem semenovDP_isComplete :
    letI := addUnaryStructure (2 ^ ·); semenovDP.IsComplete :=
  Semenov.dp_isComplete

/-- **Büchi arithmetic.** `Th(ℕ, 0, 1, +, V_k)`, where `V_k x` is the largest power of `k` dividing
`x` (and `V_k 0 = 1`); decided with automata. Complete for `k ≥ 2`. Not tagged for plain
`fo_decide`, since it depends on `k`: use `fo_decide using buchiDP 2`. -/
def buchiDP (k : ℕ) :
    letI := addUnaryStructure (k ^ padicValNat k ·); DecisionProcedure addUnaryLang ℕ :=
  Buchi.dp k

theorem buchiDP_isComplete (k : ℕ) (hk : 2 ≤ k) :
    letI := addUnaryStructure (k ^ padicValNat k ·); (buchiDP k).IsComplete :=
  Buchi.dp_isComplete k hk

@[fo_interp] theorem funMap_zero_buchi2 :
    @Structure.funMap addUnaryLang ℕ (addUnaryStructure (2 ^ padicValNat 2 ·)) _
      AddUnaryFunc.zero ![] = 0 := rfl

@[fo_interp] theorem funMap_one_buchi2 :
    @Structure.funMap addUnaryLang ℕ (addUnaryStructure (2 ^ padicValNat 2 ·)) _
      AddUnaryFunc.one ![] = 1 := rfl

@[fo_interp] theorem funMap_add_buchi2 (a b : ℕ) :
    @Structure.funMap addUnaryLang ℕ (addUnaryStructure (2 ^ padicValNat 2 ·)) _
      AddUnaryFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem funMap_f_buchi2 (a : ℕ) :
    @Structure.funMap addUnaryLang ℕ (addUnaryStructure (2 ^ padicValNat 2 ·)) _
      AddUnaryFunc.f ![a] = 2 ^ padicValNat 2 a := rfl

/-- **Skolem arithmetic.** `Th(ℕ, ×)` (Skolem 1930, Mostowski). -/
@[fo_decision_procedure]
def skolemDP : DecisionProcedure mulLang ℕ := Skolem.dp

theorem skolemDP_isComplete : skolemDP.IsComplete := Skolem.dp_isComplete

@[fo_interp] theorem funMap_mul_skolem (a b : ℕ) :
    Structure.funMap (L := mulLang) MulFunc.mul ![a, b] = a * b := rfl

/-! ## Fields -/

/-- **Real closed fields.** `Th(ℝ, 0, 1, +, ×, -)` (Tarski; cylindrical algebraic decomposition).
The order is definable: `x ≤ y ↔ ∃ z, y = x + z * z`. -/
@[fo_decision_procedure]
def realClosedFieldDP : DecisionProcedure Language.ring ℝ := RCF.dp

theorem realClosedFieldDP_isComplete : realClosedFieldDP.IsComplete := RCF.dp_isComplete

@[fo_interp] theorem funMap_add_ring_real (a b : ℝ) :
    Structure.funMap (L := Language.ring) ringFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem funMap_mul_ring_real (a b : ℝ) :
    Structure.funMap (L := Language.ring) ringFunc.mul ![a, b] = a * b := rfl

@[fo_interp] theorem funMap_neg_ring_real (a : ℝ) :
    Structure.funMap (L := Language.ring) ringFunc.neg ![a] = -a := rfl

@[fo_interp] theorem funMap_zero_ring_real :
    Structure.funMap (L := Language.ring) ringFunc.zero ![] = (0 : ℝ) := rfl

@[fo_interp] theorem funMap_one_ring_real :
    Structure.funMap (L := Language.ring) ringFunc.one ![] = (1 : ℝ) := rfl

/-- **Euclidean geometry.** The Euclidean plane with betweenness and equidistance (Tarski, by
interpreting it in real closed fields). -/
@[fo_decision_procedure]
def euclideanGeometryDP : DecisionProcedure tarskiLang (EuclideanSpace ℝ (Fin 2)) := Tarski.dp

theorem euclideanGeometryDP_isComplete : euclideanGeometryDP.IsComplete := Tarski.dp_isComplete

@[fo_interp] theorem relMap_betw (x y z : EuclideanSpace ℝ (Fin 2)) :
    Structure.RelMap (L := tarskiLang) TarskiRel.betw ![x, y, z] ↔ Wbtw ℝ x y z := Iff.rfl

@[fo_interp] theorem relMap_cong (a b c d : EuclideanSpace ℝ (Fin 2)) :
    Structure.RelMap (L := tarskiLang) TarskiRel.cong ![a, b, c, d] ↔ dist a b = dist c d :=
  Iff.rfl

/-- **Algebraically closed fields of fixed characteristic.** The consequences of `ACF_p` (Tarski,
Chevalley; quantifier elimination). Complete for `p` prime or `0`. -/
def acfDP (p : ℕ) : SetDecisionProcedure {φ : Language.ring.Sentence | Theory.ACF p ⊨ᵇ φ} :=
  ACF.setDP p

theorem acfDP_isComplete (p : ℕ) (hp : p.Prime ∨ p = 0) : (acfDP p).IsComplete :=
  ACF.setDP_isComplete hp

/-- The ring structure on `ℂ`, global so that `fo_decide` can find it. -/
instance complexRingStructure : Language.ring.Structure ℂ :=
  (Ring.compatibleRingOfRing ℂ).toStructure

/-- **The complex field.** `Th(ℂ, 0, 1, +, ×, -)` is `ACF_0`, so `acfDP 0` decides it. -/
@[fo_decision_procedure]
def complexDP : DecisionProcedure Language.ring ℂ :=
  SetDecisionProcedure.toDecisionProcedure <| (acfDP 0).congr fun φ => by
    rw [Set.mem_ofPred_eq, mem_completeTheory]
    exact ((FirstOrder.Field.ACF_isComplete (Or.inr rfl)).realize_sentence_iff φ ℂ).symm

theorem complexDP_isComplete : complexDP.IsComplete :=
  acfDP_isComplete 0 (Or.inr rfl)

@[fo_interp] theorem funMap_add_complex (a b : ℂ) :
    Structure.funMap (L := Language.ring) ringFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem funMap_mul_complex (a b : ℂ) :
    Structure.funMap (L := Language.ring) ringFunc.mul ![a, b] = a * b := rfl

@[fo_interp] theorem funMap_neg_complex (a : ℂ) :
    Structure.funMap (L := Language.ring) ringFunc.neg ![a] = -a := rfl

@[fo_interp] theorem funMap_zero_complex :
    Structure.funMap (L := Language.ring) ringFunc.zero ![] = (0 : ℂ) := rfl

@[fo_interp] theorem funMap_one_complex :
    Structure.funMap (L := Language.ring) ringFunc.one ![] = (1 : ℂ) := rfl

/-- **p-adic fields.** `Th(ℚ_p)` as a valued field (Ax–Kochen, Ershov; Macintyre's quantifier
elimination). -/
def padicDP (p : ℕ) [Fact p.Prime] : DecisionProcedure valuedFieldLang ℚ_[p] := Padic.dp p

theorem padicDP_isComplete (p : ℕ) [Fact p.Prime] : (padicDP p).IsComplete :=
  Padic.dp_isComplete p

/-- **Finite fields.** The sentences true in every finite field (Ax 1968). -/
def finiteFieldsDP : SetDecisionProcedure
    {φ : Language.ring.Sentence | ∀ (K : Type) [Field K] [Finite K], K ⊨ φ} :=
  FinFields.dp

theorem finiteFieldsDP_isComplete : finiteFieldsDP.IsComplete := FinFields.dp_isComplete

/-- **Real Schanuel's conjecture.** If `x₁, …, xₙ` are real numbers linearly independent over
`ℚ`, then some `n` of the numbers `x₁, …, xₙ, exp x₁, …, exp xₙ` are algebraically independent
over `ℚ`. -/
def RealSchanuel : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), LinearIndependent ℚ x →
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n ∧
      AlgebraicIndependent ℚ fun i : s => Sum.elim x (Real.exp ∘ x) i.1

/-- **The real exponential field.** `Th(ℝ, 0, 1, +, ×, -, exp)` (Macintyre–Wilkie 1996). The
procedure's searches are only known to terminate assuming real Schanuel's conjecture, so it takes
a `fuel` bound and returns `none` when the fuel runs out; it is sound for every `fuel`.
(Conditional completeness `realExpDP_isComplete` remains an open challenge in
`EvenWrong.Tactics.DecidableTheories`.) -/
def realExpDP (fuel : ℕ) :
    letI := ringUnaryStructure ℝ Real.exp; DecisionProcedure ringUnaryLang ℝ :=
  RealExp.dp fuel

/-! ## Algebra -/

/-- **Abelian groups.** The sentences true in every abelian group (Szmielew). -/
def abelianGroupsDP :
    SetDecisionProcedure {φ : addGroupLang.Sentence | ∀ (A : Type) [AddCommGroup A], A ⊨ φ} :=
  AbelianGroups.dp

theorem abelianGroupsDP_isComplete : abelianGroupsDP.IsComplete := AbelianGroups.dp_isComplete

/-- **`(ℚ, +)`.** The theory of torsion-free divisible abelian groups (quantifier elimination). -/
@[fo_decision_procedure]
def ratAddDP : DecisionProcedure addGroupLang ℚ := LinearQE.addGroupDP ℚ

theorem ratAddDP_isComplete : ratAddDP.IsComplete := LinearQE.addGroupDP_isComplete

@[fo_interp] theorem funMap_zero_ratAdd :
    Structure.funMap (L := addGroupLang) AddGroupFunc.zero ![] = (0 : ℚ) := rfl

@[fo_interp] theorem funMap_add_ratAdd (a b : ℚ) :
    Structure.funMap (L := addGroupLang) AddGroupFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem funMap_neg_ratAdd (a : ℚ) :
    Structure.funMap (L := addGroupLang) AddGroupFunc.neg ![a] = -a := rfl

/-- **`(ℤ, +)`.** `Th(ℤ, 0, +, -)` (Presburger). -/
@[fo_decision_procedure]
def intAddDP : DecisionProcedure addGroupLang ℤ := Presburger.intAddDP

theorem intAddDP_isComplete : intAddDP.IsComplete := Presburger.intAddDP_isComplete

@[fo_interp] theorem funMap_zero_intAdd :
    Structure.funMap (L := addGroupLang) AddGroupFunc.zero ![] = (0 : ℤ) := rfl

@[fo_interp] theorem funMap_add_intAdd (a b : ℤ) :
    Structure.funMap (L := addGroupLang) AddGroupFunc.add ![a, b] = a + b := rfl

@[fo_interp] theorem funMap_neg_intAdd (a : ℤ) :
    Structure.funMap (L := addGroupLang) AddGroupFunc.neg ![a] = -a := rfl

/-- **Ordered abelian groups.** The sentences true in every ordered abelian group (Gurevich). -/
def orderedAbelianGroupsDP : SetDecisionProcedure {φ : orderedAddGroupLang.Sentence |
    ∀ (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A], A ⊨ φ} :=
  OrderedAbelianGroups.dp

theorem orderedAbelianGroupsDP_isComplete : orderedAbelianGroupsDP.IsComplete :=
  OrderedAbelianGroups.dp_isComplete

/-- **Modules.** The sentences true in every `ZMod n`-module (Baur–Monk's pp-elimination; Szmielew
for abelian groups of exponent `n`). Decided by Ehrenfeucht–Fraïssé games against finitely many
finite direct sums of cyclic groups. -/
def modulesDP (n : ℕ) [NeZero n] : SetDecisionProcedure {φ : (moduleLang n).Sentence |
    ∀ (A : Type) [AddCommGroup A] [Module (ZMod n) A], A ⊨ φ} := Modules.dp n

theorem modulesDP_isComplete (n : ℕ) [NeZero n] : (modulesDP n).IsComplete :=
  Modules.dp_isComplete n

/-- **Free groups.** The free group of rank 2 (equivalently, any nonabelian free group)
(Kharlampovich–Myasnikov; Sela). (Completeness `freeGroupDP_isComplete` remains an open
challenge in `EvenWrong.Tactics.DecidableTheories`.) -/
def freeGroupDP : DecisionProcedure groupLang (FreeGroup (Fin 2)) := FreeGroupProc.dp

/-! ## Beyond first order

Monadic second-order logic over a structure can be recast as first-order logic over its power set:
first-order variables become singletons. -/

/-- **S1S.** The monadic second-order theory of `(ℕ, S)` (Büchi, via automata on infinite words),
as the first-order theory of `(Set ℕ, ⊆, succ)`. -/
@[fo_decision_procedure]
def s1sDP : DecisionProcedure s1sLang (Set ℕ) := S1S.dp

theorem s1sDP_isComplete : s1sDP.IsComplete := S1S.dp_isComplete

@[fo_interp] theorem relMap_subset_s1s (X Y : Set ℕ) :
    Structure.RelMap (L := s1sLang) S1SRel.subset ![X, Y] ↔ X ⊆ Y := Iff.rfl

@[fo_interp] theorem relMap_succ_s1s (X Y : Set ℕ) :
    Structure.RelMap (L := s1sLang) S1SRel.succ ![X, Y] ↔ ∃ n, X = {n} ∧ Y = {n + 1} := Iff.rfl

/-- **S2S.** The monadic second-order theory of the infinite binary tree (Rabin, via automata on
infinite trees), as the first-order theory of `(Set (List Bool), ⊆, succ₀, succ₁)`. -/
@[fo_decision_procedure]
def s2sDP : DecisionProcedure s2sLang (Set (List Bool)) := S2S.dp

theorem s2sDP_isComplete : s2sDP.IsComplete := S2S.dp_isComplete

@[fo_interp] theorem relMap_subset_s2s (X Y : Set (List Bool)) :
    Structure.RelMap (L := s2sLang) S2SRel.subset ![X, Y] ↔ X ⊆ Y := Iff.rfl

@[fo_interp] theorem relMap_succ_s2s (b : Bool) (X Y : Set (List Bool)) :
    Structure.RelMap (L := s2sLang) (S2SRel.succ b) ![X, Y] ↔
      ∃ w, X = {w} ∧ Y = {w ++ [b]} := Iff.rfl

end FODecide.Theories
