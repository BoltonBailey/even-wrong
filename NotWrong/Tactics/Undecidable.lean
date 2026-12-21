/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.Tactics.Languages
public import NotWrong.Tactics.Theories.Arithmetic
public import NotWrong.Tactics.Theories.Diophantine

/-!
# Solutions to `EvenWrong.Tactics.Undecidable`

`sorry`-free proofs of the undecidability challenges posed in `EvenWrong.Tactics.Undecidable`
(paired by `comparator/Undecidable.json`).

This module does **not** import `EvenWrong.Tactics.Undecidable`. The definitions `sentenceCode`,
`IsDecidable`, and `IsDecidableOn` are re-declared verbatim so that `comparator` can match the
declarations. (`ratField_undecidable` remains an open challenge in `EvenWrong.Tactics.Undecidable`.)
-/

@[expose] public section

namespace FODecide.Theories

open FirstOrder FirstOrder.Language Structure

universe u v

attribute [local instance] Ring.compatibleRingOfRing

/-! ## Decidability of a set of sentences (re-declared from `EvenWrong.Tactics.Undecidable`) -/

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

instance : Finite (Σ n, semiringLang.Functions n) :=
  finite_sigma_of_mem [⟨_, SemiringFunc.zero⟩, ⟨_, SemiringFunc.one⟩, ⟨_, SemiringFunc.add⟩,
    ⟨_, SemiringFunc.mul⟩] (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, semiringLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

instance : Finite (Σ n, ringUnaryLang.Functions n) :=
  finite_sigma_of_mem [⟨_, RingUnaryFunc.zero⟩, ⟨_, RingUnaryFunc.one⟩, ⟨_, RingUnaryFunc.add⟩,
    ⟨_, RingUnaryFunc.mul⟩, ⟨_, RingUnaryFunc.neg⟩, ⟨_, RingUnaryFunc.f⟩]
    (by rintro ⟨_, ⟨⟩⟩ <;> simp)
instance : Finite (Σ n, ringUnaryLang.Relations n) := finite_sigma_of_mem [] (by rintro ⟨_, ⟨⟩⟩)

/-! ## Undecidable theories -/

/-- `Th(ℕ, 0, 1, +, ×)` is undecidable (Gödel, Church, Turing). -/
theorem natArith_undecidable : ¬IsDecidable (semiringLang.completeTheory ℕ) := by
  letI : Encodable (Σ n, semiringLang.Functions n) := Encodable.ofCountable _
  letI : Encodable (Σ n, semiringLang.Relations n) := Encodable.ofCountable _
  rintro ⟨p, hp, h⟩
  let v : Fin 3 → semiringLang.Term (Fin 3) := Term.var
  have hD : Arith.ArithDef (Arith.InterpDef semiringLang (id : ℕ → ℕ)) := by
    refine Arith.arithDef_interp Function.injective_id ?_ ?_ ?_ ?_ ?_
    · convert (Set.definable_univ : (∅ : Set ℕ).Definable semiringLang Set.univ)
      simp
    · convert Arith.definable_term_eq (L := semiringLang) (M := ℕ) (Term.var (0 : Fin 1))
        (Term.func SemiringFunc.zero finZeroElim) using 1
      ext u
      exact Iff.rfl
    · convert Arith.definable_term_eq (L := semiringLang) (M := ℕ) (Term.var (0 : Fin 1))
        (Term.func SemiringFunc.one finZeroElim) using 1
      ext u
      exact Iff.rfl
    · convert Arith.definable_term_eq (L := semiringLang) (M := ℕ)
        (Term.func SemiringFunc.add ![v 0, v 1]) (v 2) using 1
      ext u
      simp only [id, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b, h0, h1, h2⟩ => show u 0 + u 1 = u 2 by rw [h0, h1, h2],
        fun h2 => ⟨_, _, rfl, rfl, (show u 0 + u 1 = u 2 from h2).symm⟩⟩
    · convert Arith.definable_term_eq (L := semiringLang) (M := ℕ)
        (Term.func SemiringFunc.mul ![v 0, v 1]) (v 2) using 1
      ext u
      simp only [id, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b, h0, h1, h2⟩ => show u 0 * u 1 = u 2 by rw [h0, h1, h2],
        fun h2 => ⟨_, _, rfl, rfl, (show u 0 * u 1 = u 2 from h2).symm⟩⟩
  exact Arith.not_computable_of_arithDef (z := SemiringFunc.zero) (o := SemiringFunc.one)
    (a := SemiringFunc.add) Function.injective_id hD (fun _ => rfl) (fun _ => rfl)
    (fun x m h0 h1 => show x 0 + x 1 = m + 1 by rw [h0, h1]; rfl) p hp
    fun φ => (h φ).trans (mem_completeTheory)

/-- `Th(ℤ, 0, 1, +, ×, -)` is undecidable. -/
theorem intRing_undecidable : ¬IsDecidable (Language.ring.completeTheory ℤ) := by
  letI : Encodable (Σ n, Language.ring.Functions n) := Encodable.ofCountable _
  letI : Encodable (Σ n, Language.ring.Relations n) := Encodable.ofCountable _
  rintro ⟨p, hp, h⟩
  refine Arith.not_computable_of_ring (L := Language.ring) (R := ℤ) (z := FirstOrder.Ring.zeroFunc)
    (o := FirstOrder.Ring.oneFunc) (a := FirstOrder.Ring.addFunc)
    (fun x => FirstOrder.Ring.CompatibleRing.funMap_zero x)
    (fun x => FirstOrder.Ring.CompatibleRing.funMap_one x)
    (fun x => FirstOrder.Ring.CompatibleRing.funMap_add x) ?_ ?_ p hp
    fun φ => (h φ).trans mem_completeTheory
  · convert Set.DefinableFun.fun_symbol (L := Language.ring) (M := ℤ) FirstOrder.Ring.mulFunc
      using 1
  · convert (Set.definable_univ : (∅ : Set ℤ).Definable Language.ring Set.univ)
    exact iff_of_true ⟨_, Int.cast_id⟩ trivial

/-- Even the existential sentences true in `ℤ` are undecidable (Hilbert's tenth problem:
Matiyasevich, Robinson, Davis, Putnam). -/
theorem intRing_existential_undecidable :
    ¬IsDecidableOn {φ : Language.ring.Sentence | BoundedFormula.IsExistential φ}
      (Language.ring.completeTheory ℤ) := by
  letI : Encodable (Σ n, Language.ring.Functions n) := Encodable.ofCountable _
  letI : Encodable (Σ n, Language.ring.Relations n) := Encodable.ofCountable _
  rintro ⟨p, hp, h⟩
  exact H10.not_computable_existential p hp fun φ hφ => (h φ hφ).trans mem_completeTheory

/-- A commutative ring of characteristic zero with a unary function, in which the integers are
definable, has an undecidable theory. -/
theorem ringUnary_undecidable (R : Type) [CommRing R] [CharZero R] (f : R → R)
    (hZ : letI := ringUnaryStructure R f
      (∅ : Set R).Definable ringUnaryLang {u : Fin 1 → R | u 0 ∈ Set.range (Int.cast : ℤ → R)}) :
    ¬IsDecidable (letI := ringUnaryStructure R f; ringUnaryLang.completeTheory R) := by
  letI := ringUnaryStructure R f
  letI : Encodable (Σ n, ringUnaryLang.Functions n) := Encodable.ofCountable _
  letI : Encodable (Σ n, ringUnaryLang.Relations n) := Encodable.ofCountable _
  rintro ⟨p, hp, h⟩
  refine Arith.not_computable_of_ring (L := ringUnaryLang) (R := R) (z := RingUnaryFunc.zero)
    (o := RingUnaryFunc.one) (a := RingUnaryFunc.add) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ?_ hZ p hp fun φ => (h φ).trans mem_completeTheory
  exact Set.DefinableFun.fun_symbol (L := ringUnaryLang) (M := R) RingUnaryFunc.mul

/-- The set `{x | ∀ y, f y = c → f (x * y) = c}` is definable in `(R, 0, 1, +, ×, -, f)` when
`c` is `0` or `1`. -/
theorem definable_ringUnary_stab (R : Type) [CommRing R] (f : R → R)
    (c : ringUnaryLang.Functions 0) :
    letI := ringUnaryStructure R f
    (∅ : Set R).Definable ringUnaryLang
      {u : Fin 1 → R | ∀ y, f y = funMap c finZeroElim → f (u 0 * y) = funMap c finZeroElim} := by
  letI := ringUnaryStructure R f
  let x : ringUnaryLang.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let y : ringUnaryLang.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inr 0)
  have hA := Arith.definable_term_eq (M := R) (Term.func RingUnaryFunc.f ![y])
    (Term.func c finZeroElim)
  have hB := Arith.definable_term_eq (M := R)
    (Term.func RingUnaryFunc.f ![Term.func RingUnaryFunc.mul ![x, y] ]) (Term.func c finZeroElim)
  have hS := (hA.compl.union hB).forall_of_finite
  have hc : ∀ g : Fin 0 → R, funMap c g = funMap c finZeroElim :=
    fun _ => congrArg _ (funext finZeroElim)
  have hf : ∀ g : Fin 1 → R, funMap (L := ringUnaryLang) (n := 1) RingUnaryFunc.f g = f (g 0) :=
    fun _ => rfl
  have hm : ∀ g : Fin 2 → R,
      funMap (L := ringUnaryLang) (n := 2) RingUnaryFunc.mul g = g 0 * g 1 := fun _ => rfl
  convert hS using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Term.realize_func,
    Term.realize_var, hf, hm, hc, Matrix.cons_val_zero, Matrix.cons_val_one, x, y, Sum.elim_inl,
    Sum.elim_inr, ← imp_iff_not_or]
  exact ⟨fun h u => h (u 0), fun h z => h fun _ => z⟩

/-- `Th(ℂ, +, ×, -, exp)` is undecidable: `ℤ` is definable as
`{z | ∀ w, exp w = 1 → exp (z * w) = 1}`. -/
theorem complexExp_undecidable :
    ¬IsDecidable (letI := ringUnaryStructure ℂ Complex.exp; ringUnaryLang.completeTheory ℂ) := by
  refine ringUnary_undecidable ℂ Complex.exp ?_
  convert definable_ringUnary_stab ℂ Complex.exp RingUnaryFunc.one using 1
  ext u
  change u 0 ∈ Set.range (Int.cast : ℤ → ℂ) ↔ ∀ y, Complex.exp y = 1 → Complex.exp (u 0 * y) = 1
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨m, hm⟩ y hy
    obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hy
    rw [Complex.exp_eq_one_iff, ← hm]
    exact ⟨m * n, by push_cast; ring⟩
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h _ (Complex.exp_two_pi_mul_I))
    exact ⟨n, (mul_right_cancel₀ h2 hn).symm⟩

/-- `Th(ℝ, +, ×, -, sin)` is undecidable: `ℤ` is definable via the zeros of `sin`. -/
theorem realSin_undecidable :
    ¬IsDecidable (letI := ringUnaryStructure ℝ Real.sin; ringUnaryLang.completeTheory ℝ) := by
  refine ringUnary_undecidable ℝ Real.sin ?_
  convert definable_ringUnary_stab ℝ Real.sin RingUnaryFunc.zero using 1
  ext u
  change u 0 ∈ Set.range (Int.cast : ℤ → ℝ) ↔ ∀ y, Real.sin y = 0 → Real.sin (u 0 * y) = 0
  constructor
  · rintro ⟨m, hm⟩ y hy
    obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hy
    rw [Real.sin_eq_zero_iff, ← hm]
    exact ⟨m * n, by push_cast; ring⟩
  · intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (h _ Real.sin_pi)
    exact ⟨n, mul_right_cancel₀ Real.pi_ne_zero hn⟩

end FODecide.Theories
