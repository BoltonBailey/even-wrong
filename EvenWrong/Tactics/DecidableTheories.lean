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

/-!
# Decision procedures for decidable first-order theories (challenge statements)

Targets for the `fo_decide` framework: for each well-known decidable first-order theory, a
decision procedure together with a proof that it is complete. The `sorry`-free implementations
and proofs live in `NotWrong.Tactics.DecidableTheories` (and `NotWrong.Tactics.Procedures.*`).

* The theory of a single structure `M` gets a `FODecide.DecisionProcedure L M`, the type that
  `fo_decide` consumes, and a proof of `DecisionProcedure.IsComplete`.
* The theory of a class of structures (all Boolean algebras, all abelian groups, the consequences
  of `ACF p`, …) is not the theory of one structure, so it gets a `SetDecisionProcedure S` for the
  set `S` of sentences true in the class, and a proof of `SetDecisionProcedure.IsComplete`.

## What counts as filling a `sorry`

The *type* of a procedure is not the whole specification. Classically every structure has the
complete procedure `φ ↦ some (decide (M ⊨ φ))`, but it is noncomputable and useless to `fo_decide`,
which checks `dp.run φ = some true` with `decide +kernel`. A procedure filling one of the `def`s
below must be an actual algorithm:

* `run` is computable (the `def` is not `noncomputable`) and uses no `Classical` choice, no
  `Encodable.ofCountable` numbering of symbols, and no unbounded search (`Nat.find`, `Nat.rfind`);
* `run` is defined by structural recursion, so that the kernel can reduce it on concrete
  sentences;
* `run` is efficient enough that `fo_decide` closes small goals (quantifier elimination rather
  than brute-force search over models).

The test of a procedure is an `example … := by fo_decide using dp` on goals of the theory.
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
def pureEqualityDP : DecisionProcedure Language.empty ℕ := sorry

theorem pureEqualityDP_isComplete : pureEqualityDP.IsComplete := sorry

/-- **Dense linear orders without endpoints.** `Th(ℚ, ≤)` (Langford; quantifier elimination). -/
def dloDP : DecisionProcedure Language.order ℚ := sorry

theorem dloDP_isComplete : dloDP.IsComplete := sorry

/-- **Discrete orders.** `Th(ℕ, ≤)` (quantifier elimination after adding successor). -/
def natOrderDP : DecisionProcedure Language.order ℕ := sorry

theorem natOrderDP_isComplete : natOrderDP.IsComplete := sorry

/-- **Discrete orders.** `Th(ℤ, ≤)`. -/
def intOrderDP : DecisionProcedure Language.order ℤ := sorry

theorem intOrderDP_isComplete : intOrderDP.IsComplete := sorry

/-- **Successor.** `Th(ℕ, S, 0)` (quantifier elimination). -/
def succDP : DecisionProcedure succLang ℕ := sorry

theorem succDP_isComplete : succDP.IsComplete := sorry

/-- A graph on `ℕ` has the extension property if for all disjoint finite `U, V` some vertex
outside `U ∪ V` is adjacent to everything in `U` and nothing in `V`. Such graphs are exactly the
copies of the random (Rado) graph. -/
def ExtensionProperty (G : SimpleGraph ℕ) : Prop :=
  ∀ U V : Finset ℕ, Disjoint U V →
    ∃ z, z ∉ U ∧ z ∉ V ∧ (∀ u ∈ U, G.Adj z u) ∧ ∀ v ∈ V, ¬G.Adj z v

/-- **The random graph.** Its theory, axiomatised by the extension axioms, is complete. -/
def randomGraphDP : SetDecisionProcedure {φ : Language.graph.Sentence |
    ∀ G : SimpleGraph ℕ, ExtensionProperty G → letI := G.structure; ℕ ⊨ φ} := sorry

theorem randomGraphDP_isComplete : randomGraphDP.IsComplete := sorry

/-- **Boolean algebras.** The sentences true in every Boolean algebra (Tarski). -/
def booleanAlgebraDP :
    SetDecisionProcedure {φ : boolAlgLang.Sentence | ∀ (B : Type) [BooleanAlgebra B], B ⊨ φ} :=
  sorry

theorem booleanAlgebraDP_isComplete : booleanAlgebraDP.IsComplete := sorry

/-! ## Linear arithmetic -/

/-- **Presburger arithmetic.** `Th(ℕ, 0, 1, +, ≤)` (Presburger 1929; Cooper's algorithm). -/
def presburgerNatDP : DecisionProcedure orderedAddLang ℕ := sorry

theorem presburgerNatDP_isComplete : presburgerNatDP.IsComplete := sorry

/-- **Presburger arithmetic over `ℤ`.** `Th(ℤ, 0, 1, +, ≤)` (Cooper's algorithm). -/
def presburgerIntDP : DecisionProcedure orderedAddLang ℤ := sorry

theorem presburgerIntDP_isComplete : presburgerIntDP.IsComplete := sorry

/-- **Linear real arithmetic.** `Th(ℝ, 0, 1, +, ≤)` (Fourier–Motzkin, Ferrante–Rackoff,
Loos–Weispfenning). -/
def linearRealDP : DecisionProcedure orderedAddLang ℝ := sorry

theorem linearRealDP_isComplete : linearRealDP.IsComplete := sorry

/-- **Mixed integer-real arithmetic.** `Th(ℝ, 0, 1, +, ≤, ℤ)` (Weispfenning). -/
def mixedIntRealDP : DecisionProcedure mixedLang ℝ := sorry

theorem mixedIntRealDP_isComplete : mixedIntRealDP.IsComplete := sorry

/-- **Semenov arithmetic.** `Th(ℕ, 0, 1, +, x ↦ 2ˣ)` (Semenov). -/
def semenovDP : letI := addUnaryStructure (2 ^ ·); DecisionProcedure addUnaryLang ℕ := sorry

theorem semenovDP_isComplete :
    letI := addUnaryStructure (2 ^ ·); semenovDP.IsComplete := sorry

/-- **Büchi arithmetic.** `Th(ℕ, 0, 1, +, V_k)`, where `V_k x` is the largest power of `k` dividing
`x` (and `V_k 0 = 1`); decided with automata. Complete for `k ≥ 2`. -/
def buchiDP (k : ℕ) :
    letI := addUnaryStructure (k ^ padicValNat k ·); DecisionProcedure addUnaryLang ℕ := sorry

theorem buchiDP_isComplete (k : ℕ) (hk : 2 ≤ k) :
    letI := addUnaryStructure (k ^ padicValNat k ·); (buchiDP k).IsComplete := sorry

/-- **Skolem arithmetic.** `Th(ℕ, ×)` (Skolem 1930, Mostowski). -/
def skolemDP : DecisionProcedure mulLang ℕ := sorry

theorem skolemDP_isComplete : skolemDP.IsComplete := sorry

/-! ## Fields -/

/-- **Real closed fields.** `Th(ℝ, 0, 1, +, ×, -)` (Tarski; cylindrical algebraic decomposition).
The order is definable: `x ≤ y ↔ ∃ z, y = x + z * z`. -/
def realClosedFieldDP : DecisionProcedure Language.ring ℝ := sorry

theorem realClosedFieldDP_isComplete : realClosedFieldDP.IsComplete := sorry

/-- **Euclidean geometry.** The Euclidean plane with betweenness and equidistance (Tarski, by
interpreting it in real closed fields). -/
def euclideanGeometryDP : DecisionProcedure tarskiLang (EuclideanSpace ℝ (Fin 2)) := sorry

theorem euclideanGeometryDP_isComplete : euclideanGeometryDP.IsComplete := sorry

/-- **Algebraically closed fields of fixed characteristic.** The consequences of `ACF_p` (Tarski,
Chevalley; quantifier elimination). Complete for `p` prime or `0`. -/
def acfDP (p : ℕ) : SetDecisionProcedure {φ : Language.ring.Sentence | Theory.ACF p ⊨ᵇ φ} := sorry

theorem acfDP_isComplete (p : ℕ) (hp : p.Prime ∨ p = 0) : (acfDP p).IsComplete := sorry

/-- The ring structure on `ℂ`, global so that `fo_decide` can find it. -/
instance complexRingStructure : Language.ring.Structure ℂ :=
  (Ring.compatibleRingOfRing ℂ).toStructure

/-- **The complex field.** `Th(ℂ, 0, 1, +, ×, -)` is `ACF_0`, so `acfDP 0` decides it. -/
def complexDP : DecisionProcedure Language.ring ℂ := sorry

theorem complexDP_isComplete : complexDP.IsComplete := sorry

/-- **p-adic fields.** `Th(ℚ_p)` as a valued field (Ax–Kochen, Ershov; Macintyre's quantifier
elimination). -/
def padicDP (p : ℕ) [Fact p.Prime] : DecisionProcedure valuedFieldLang ℚ_[p] := sorry

theorem padicDP_isComplete (p : ℕ) [Fact p.Prime] : (padicDP p).IsComplete := sorry

/-- **Finite fields.** The sentences true in every finite field (Ax 1968). -/
def finiteFieldsDP : SetDecisionProcedure
    {φ : Language.ring.Sentence | ∀ (K : Type) [Field K] [Finite K], K ⊨ φ} := sorry

theorem finiteFieldsDP_isComplete : finiteFieldsDP.IsComplete := sorry

/-- **Real Schanuel's conjecture.** If `x₁, …, xₙ` are real numbers linearly independent over
`ℚ`, then some `n` of the numbers `x₁, …, xₙ, exp x₁, …, exp xₙ` are algebraically independent
over `ℚ`. -/
def RealSchanuel : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), LinearIndependent ℚ x →
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n ∧
      AlgebraicIndependent ℚ fun i : s => Sum.elim x (Real.exp ∘ x) i.1

/-- **The real exponential field.** `Th(ℝ, 0, 1, +, ×, -, exp)` (Macintyre–Wilkie 1996). The
procedure's searches are only known to terminate assuming real Schanuel's conjecture, so it takes
a `fuel` bound and returns `none` when the fuel runs out; it is sound for every `fuel`. -/
def realExpDP (fuel : ℕ) :
    letI := ringUnaryStructure ℝ Real.exp; DecisionProcedure ringUnaryLang ℝ := sorry

/-- Assuming real Schanuel's conjecture, every sentence is decided with enough fuel. -/
theorem realExpDP_isComplete (h : RealSchanuel) (φ : ringUnaryLang.Sentence) :
    letI := ringUnaryStructure ℝ Real.exp; ∃ fuel, ((realExpDP fuel).run φ).isSome := sorry

/-! ## Algebra -/

/-- **Abelian groups.** The sentences true in every abelian group (Szmielew). -/
def abelianGroupsDP :
    SetDecisionProcedure {φ : addGroupLang.Sentence | ∀ (A : Type) [AddCommGroup A], A ⊨ φ} :=
  sorry

theorem abelianGroupsDP_isComplete : abelianGroupsDP.IsComplete := sorry

/-- **`(ℚ, +)`.** The theory of torsion-free divisible abelian groups (quantifier elimination). -/
def ratAddDP : DecisionProcedure addGroupLang ℚ := sorry

theorem ratAddDP_isComplete : ratAddDP.IsComplete := sorry

/-- **`(ℤ, +)`.** `Th(ℤ, 0, +, -)` (Presburger). -/
def intAddDP : DecisionProcedure addGroupLang ℤ := sorry

theorem intAddDP_isComplete : intAddDP.IsComplete := sorry

/-- **Ordered abelian groups.** The sentences true in every ordered abelian group (Gurevich). -/
def orderedAbelianGroupsDP : SetDecisionProcedure {φ : orderedAddGroupLang.Sentence |
    ∀ (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A], A ⊨ φ} := sorry

theorem orderedAbelianGroupsDP_isComplete : orderedAbelianGroupsDP.IsComplete := sorry

/-- **Modules.** The sentences true in every `ZMod n`-module (Baur–Monk's pp-elimination; Szmielew
for abelian groups of exponent `n`). -/
def modulesDP (n : ℕ) [NeZero n] : SetDecisionProcedure {φ : (moduleLang n).Sentence |
    ∀ (A : Type) [AddCommGroup A] [Module (ZMod n) A], A ⊨ φ} := sorry

theorem modulesDP_isComplete (n : ℕ) [NeZero n] : (modulesDP n).IsComplete := sorry

/-- **Free groups.** The free group of rank 2 (equivalently, any nonabelian free group)
(Kharlampovich–Myasnikov; Sela). -/
def freeGroupDP : DecisionProcedure groupLang (FreeGroup (Fin 2)) := sorry

theorem freeGroupDP_isComplete : freeGroupDP.IsComplete := sorry

/-! ## Beyond first order

Monadic second-order logic over a structure can be recast as first-order logic over its power set:
first-order variables become singletons. -/

/-- **S1S.** The monadic second-order theory of `(ℕ, S)` (Büchi, via automata on infinite words),
as the first-order theory of `(Set ℕ, ⊆, succ)`. -/
def s1sDP : DecisionProcedure s1sLang (Set ℕ) := sorry

theorem s1sDP_isComplete : s1sDP.IsComplete := sorry

/-- **S2S.** The monadic second-order theory of the infinite binary tree (Rabin, via automata on
infinite trees), as the first-order theory of `(Set (List Bool), ⊆, succ₀, succ₁)`. -/
def s2sDP : DecisionProcedure s2sLang (Set (List Bool)) := sorry

theorem s2sDP_isComplete : s2sDP.IsComplete := sorry

end FODecide.Theories
