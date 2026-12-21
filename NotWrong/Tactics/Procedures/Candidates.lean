/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.Tactics.DecisionProcedure

/-!
# Deciding homogeneous structures by finitely many candidates

In a sufficiently homogeneous structure `M`, a quantifier `∃ x` over `M` in the presence of the
values `xs` of the earlier variables only needs to range over a finite list `cand xs` of
candidates: it is enough that every `x` is moved into `cand xs` by an automorphism of `M` fixing
`xs`. Then evaluating sentences with quantifiers restricted to the candidates is a decision
procedure (`DecisionProcedure.ofCandidates`), computable as soon as the candidates, the equality on
`M`, the function symbols and the relation symbols are.
-/

@[expose] public section

namespace FODecide

open FirstOrder FirstOrder.Language

universe u v w

variable {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] [DecidableEq M]

/-- Evaluate a formula with the quantifier `∀ x` ranging over `cand n xs`, where `xs` are the
values of the earlier variables. `rel` decides the relation symbols. -/
def evalCand (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ∀ n, (Fin n → M) → List M) : ∀ {n}, L.BoundedFormula Empty n → (Fin n → M) → Bool
  | _, .falsum, _ => false
  | _, .equal t₁ t₂, xs =>
    decide (t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs))
  | _, .rel R ts, xs => rel R fun i => (ts i).realize (Sum.elim Empty.elim xs)
  | _, .imp φ ψ, xs => !evalCand rel cand φ xs || evalCand rel cand ψ xs
  | n, .all φ, xs => (cand n xs).all fun x => evalCand rel cand φ (Fin.snoc xs x)

theorem evalCand_iff (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ Structure.RelMap R xs)
    (hcand : ∀ n (xs : Fin n → M) x, ∃ σ : M ≃[L] M, (∀ i, σ (xs i) = xs i) ∧ σ x ∈ cand n xs)
    (v : Empty → M) {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → M) :
    evalCand rel cand φ xs = true ↔ φ.Realize v xs := by
  have hv : v = Empty.elim := funext fun e => e.elim
  subst hv
  induction φ with
  | falsum => simp [evalCand, BoundedFormula.Realize]
  | equal t₁ t₂ => simp [evalCand, BoundedFormula.Realize]
  | rel R ts => simp [evalCand, BoundedFormula.Realize, hrel]
  | imp φ ψ ihφ ihψ =>
    simp only [evalCand, BoundedFormula.realize_imp, ← ihφ xs, ← ihψ xs]
    cases evalCand rel cand φ xs <;> simp
  | @all n φ ih =>
    simp only [evalCand, List.all_eq_true, BoundedFormula.realize_all]
    constructor
    · intro h x
      obtain ⟨σ, hσ, hx⟩ := hcand n xs x
      have h1 := (ih (Fin.snoc xs (σ x))).1 (h _ hx)
      have hcomp : (σ : M → M) ∘ Fin.snoc xs x = Fin.snoc xs (σ x) := by
        rw [Fin.comp_snoc]
        congr 1
        funext i
        exact hσ i
      have hv : (σ : M → M) ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e => e.elim
      rw [← hcomp, ← hv] at h1
      exact (StrongHomClass.realize_boundedFormula σ φ).1 h1
    · intro h x _
      exact (ih _).2 (h x)

/-- The decision procedure evaluating sentences with quantifiers ranging over candidates. -/
def DecisionProcedure.ofCandidates (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool)
    (cand : ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ Structure.RelMap R xs)
    (hcand : ∀ n (xs : Fin n → M) x, ∃ σ : M ≃[L] M, (∀ i, σ (xs i) = xs i) ∧ σ x ∈ cand n xs) :
    DecisionProcedure L M :=
  DecisionProcedure.ofBool (fun φ => evalCand rel cand φ default) fun φ =>
    (evalCand_iff rel cand hrel hcand default φ default).symm

theorem DecisionProcedure.ofCandidates_isComplete
    (rel : ∀ {l}, L.Relations l → (Fin l → M) → Bool) (cand : ∀ n, (Fin n → M) → List M)
    (hrel : ∀ {l} (R : L.Relations l) xs, rel R xs = true ↔ Structure.RelMap R xs)
    (hcand : ∀ n (xs : Fin n → M) x, ∃ σ : M ≃[L] M, (∀ i, σ (xs i) = xs i) ∧ σ x ∈ cand n xs) :
    (DecisionProcedure.ofCandidates rel cand hrel hcand).IsComplete :=
  DecisionProcedure.ofBool_isComplete _ _

end FODecide
