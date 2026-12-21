/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsRealize
public import EvenWrong.Tactics.Languages
public import EvenWrong.Tactics.SetDecisionProcedure

/-!
# Computable Decision Procedure for Ordered Abelian Groups (`Th(OAG)`)

Assembles the full computable decision procedure `FODecide.OrderedAbelianGroups.dp`
for `orderedAddGroupLang` (`{φ | ∀ (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A], A ⊨ φ}`)
from:
1. `ofOAGTerm` / `ofOAGFormula` / `ofOAGSentence`: computable translation from `orderedAddGroupLang`.
2. `elimAllG`: computable group quantifier elimination (`OrderedAbelianGroupsQE6`).
3. `transOAG` + `evalTrivialOAG`: computable reduction to colored linear orders (`OrderedAbelianGroupsTrans`).
4. `coValid`: computable Läuchli–Leonard decision procedure (`ColoredOrders`).
5. `spineAxioms_sound` + `spineAxioms_realize`: soundness and completeness (`OrderedAbelianGroupsSpine`, `OrderedAbelianGroupsRealize`).
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

open FirstOrder FirstOrder.Language FODecide.Theories FODecide.ColoredOrders

/-! ### Section 1: Computable Translation from `orderedAddGroupLang` to `OAGForm` -/

/-- Translate a term of `orderedAddGroupLang` with `n` bound variables to a `LinTerm n`.
    Variable `i : Fin n` maps to `LinTerm.var i.rev` so that `Fin.snoc` aligns with `Fin.cons`. -/
def ofOAGTerm {n : ℕ} : orderedAddGroupLang.Term (Empty ⊕ Fin n) → LinTerm n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => LinTerm.var i.rev
  | .func .zero _ => LinTerm.zero n
  | .func .add ts => LinTerm.add (ofOAGTerm (ts 0)) (ofOAGTerm (ts 1))
  | .func .neg ts => LinTerm.neg (ofOAGTerm (ts 0))

/-- Translate a bounded formula of `orderedAddGroupLang` with `n` bound variables to `OAGForm n 0`. -/
def ofOAGFormula : ∀ {n : ℕ}, orderedAddGroupLang.BoundedFormula Empty n → OAGForm n 0
  | _, .falsum => .falsum
  | _, .equal t1 t2 => .atom (.eq0 (LinTerm.sub (ofOAGTerm t1) (ofOAGTerm t2)))
  | _, .rel .le ts => OAGForm.not (.atom (.lt0 (LinTerm.sub (ofOAGTerm (ts 0)) (ofOAGTerm (ts 1)))))
  | _, .imp φ ψ => .imp (ofOAGFormula φ) (ofOAGFormula ψ)
  | _, .all φ => OAGForm.not (.exG (OAGForm.not (ofOAGFormula φ)))

/-- Translate a sentence of `orderedAddGroupLang` to a closed `OAGForm 0 0`. -/
def ofOAGSentence (φ : orderedAddGroupLang.Sentence) : OAGForm 0 0 :=
  ofOAGFormula φ

theorem ofOAGFormula_primesValid :
    ∀ {n : ℕ} (φ : orderedAddGroupLang.BoundedFormula Empty n), (ofOAGFormula φ).primesValid
  | _, .falsum => trivial
  | _, .equal _ _ => trivial
  | _, .rel .le _ => ⟨trivial, trivial⟩
  | _, .imp φ ψ => ⟨ofOAGFormula_primesValid φ, ofOAGFormula_primesValid ψ⟩
  | _, .all φ => ⟨⟨ofOAGFormula_primesValid φ, trivial⟩, trivial⟩

theorem ofOAGFormula_congrPlusModValid :
    ∀ {n : ℕ} (φ : orderedAddGroupLang.BoundedFormula Empty n), (ofOAGFormula φ).congrPlusModValid
  | _, .falsum => trivial
  | _, .equal _ _ => trivial
  | _, .rel .le _ => ⟨trivial, trivial⟩
  | _, .imp φ ψ => ⟨ofOAGFormula_congrPlusModValid φ, ofOAGFormula_congrPlusModValid ψ⟩
  | _, .all φ => ⟨⟨ofOAGFormula_congrPlusModValid φ, trivial⟩, trivial⟩

theorem ofOAGFormula_quotDimValid :
    ∀ {n : ℕ} (φ : orderedAddGroupLang.BoundedFormula Empty n), (ofOAGFormula φ).quotDimValid
  | _, .falsum => trivial
  | _, .equal _ _ => trivial
  | _, .rel .le _ => ⟨trivial, trivial⟩
  | _, .imp φ ψ => ⟨ofOAGFormula_quotDimValid φ, ofOAGFormula_quotDimValid ψ⟩
  | _, .all φ => ⟨⟨ofOAGFormula_quotDimValid φ, trivial⟩, trivial⟩

section TranslationSemantics

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

theorem ofOAGTerm_eval {n : ℕ} (xs : Fin n → G) :
    ∀ (t : orderedAddGroupLang.Term (Empty ⊕ Fin n)),
      (ofOAGTerm t).eval (xs ∘ Fin.rev) = t.realize (Sum.elim Empty.elim xs)
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => by
    simp [ofOAGTerm, LinTerm.eval_var, Function.comp]
  | .func .zero _ => by
    simp [ofOAGTerm, LinTerm.eval_zero, Term.realize, Structure.funMap]
  | .func .add ts => by
    simp only [ofOAGTerm, LinTerm.eval_add, Term.realize, Structure.funMap]
    rw [ofOAGTerm_eval xs (ts 0), ofOAGTerm_eval xs (ts 1)]
  | .func .neg ts => by
    simp only [ofOAGTerm, LinTerm.eval_neg, Term.realize, Structure.funMap]
    rw [ofOAGTerm_eval xs (ts 0)]

private theorem fin_cons_comp_rev {n : ℕ} (xs : Fin n → G) (a : G) :
    Fin.cons a (xs ∘ Fin.rev) = (Fin.snoc xs a) ∘ Fin.rev := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Fin.rev_zero, Fin.snoc_last]
  · simp [Fin.rev_succ, Fin.snoc_castSucc]

theorem ofOAGFormula_iff :
    ∀ {n : ℕ} (φ : orderedAddGroupLang.BoundedFormula Empty n) (xs : Fin n → G),
      (ofOAGFormula φ).Realize (xs ∘ Fin.rev) Fin.elim0 ↔ φ.Realize Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t1 t2, xs => by
    simp only [ofOAGFormula, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub,
      ofOAGTerm_eval, BoundedFormula.Realize, sub_eq_zero]
  | _, .rel .le ts, xs => by
    simp only [ofOAGFormula, OAGForm.realize_not, OAGForm.Realize, OAGAtom.Realize,
      LinTerm.eval_sub, ofOAGTerm_eval, BoundedFormula.Realize, Structure.RelMap,
      not_lt, sub_nonpos]
  | _, .imp φ ψ, xs => by
    simp only [ofOAGFormula, OAGForm.Realize, BoundedFormula.Realize]
    rw [ofOAGFormula_iff φ xs, ofOAGFormula_iff ψ xs]
  | _, .all φ, xs => by
    simp only [ofOAGFormula, OAGForm.realize_not, OAGForm.Realize, BoundedFormula.Realize]
    push Not
    exact forall_congr' fun a => by
      rw [fin_cons_comp_rev xs a]
      exact ofOAGFormula_iff φ (Fin.snoc xs a)

theorem ofOAGSentence_iff (φ : orderedAddGroupLang.Sentence) :
    (ofOAGSentence φ).Realize (G := G) Fin.elim0 Fin.elim0 ↔ G ⊨ φ := by
  have h1 := ofOAGFormula_iff (G := G) φ Fin.elim0
  have hrev : (Fin.elim0 : Fin 0 → G) ∘ Fin.rev = Fin.elim0 := funext fun i => i.elim0
  rw [hrev] at h1
  unfold ofOAGSentence
  rw [h1]
  change BoundedFormula.Realize φ Empty.elim Fin.elim0 ↔
    BoundedFormula.Realize φ (default : Empty → G) (default : Fin 0 → G)
  rw [Subsingleton.elim (default : Empty → G) Empty.elim,
      Subsingleton.elim (default : Fin 0 → G) Fin.elim0]

end TranslationSemantics

/-! ### Section 2: `spinePrimes` Primality & Fast Path for Quantifier-Free `COForm` -/

theorem OAGAtom.spinePrimes_prime {n m : ℕ} {a : OAGAtom n m} (hp : a.primesValid) :
    ∀ p ∈ a.spinePrimes, p.Prime := by
  cases a <;> simp only [OAGAtom.spinePrimes, OAGAtom.primesValid, List.not_mem_nil,
    List.mem_singleton, false_implies, forall_eq] at hp ⊢ <;> first | exact fun _ => trivial | exact hp

theorem OAGForm.spinePrimes_prime :
    ∀ {n m : ℕ} (φ : OAGForm n m), φ.primesValid → ∀ p ∈ φ.spinePrimes, p.Prime
  | _, _, .atom a, hp => a.spinePrimes_prime hp
  | _, _, .falsum, _ => by simp [OAGForm.spinePrimes]
  | _, _, .imp φ ψ, hp => by
    intro p hmem
    simp only [OAGForm.spinePrimes, List.mem_append] at hmem
    rcases hmem with h | h
    · exact φ.spinePrimes_prime hp.1 p h
    · exact ψ.spinePrimes_prime hp.2 p h
  | _, _, .exG _, _ => by simp [OAGForm.spinePrimes]
  | _, _, .exS q φ, hp => by
    intro p hmem
    simp only [OAGForm.spinePrimes, List.mem_cons] at hmem
    rcases hmem with rfl | h
    · exact hp.1
    · exact φ.spinePrimes_prime hp.2 p h
  | _, _, .exJ φ, hp => φ.spinePrimes_prime hp

/-- Computable fast-path evaluator for a closed quantifier-free `COForm c 0`. -/
def evalQFCO {c : ℕ} : ∀ {n : ℕ}, COForm c n → Bool
  | _, .falsum => false
  | _, .imp φ ψ => !evalQFCO φ || evalQFCO ψ
  | _, .lt _ _ => false
  | _, .eq _ _ => false
  | _, .col _ _ => false
  | _, .ex _ => false

theorem evalQFCO_iff {c : ℕ} {L : Type} [LinearOrder L] (col : L → Fin c) :
    ∀ (φ : COForm c 0), φ.qrank = 0 → (evalQFCO φ = true ↔ φ.Realize col Fin.elim0)
  | .falsum, _ => by simp [evalQFCO, COForm.Realize]
  | .imp φ ψ, hq => by
    simp only [COForm.qrank, Nat.max_eq_zero_iff] at hq
    simp only [evalQFCO, Bool.or_eq_true, Bool.not_eq_true', COForm.Realize]
    rw [← evalQFCO_iff col φ hq.1, ← evalQFCO_iff col ψ hq.2]
    cases evalQFCO φ <;> cases evalQFCO ψ <;> simp
  | .lt i _, _ => i.elim0
  | .eq i _, _ => i.elim0
  | .col i _, _ => i.elim0
  | .ex _, hq => by simp [COForm.qrank] at hq

/-! ### Section 3: Computable Decision Procedure `decideOAG` & `dp` -/

/-- Computable decision procedure for `Th(OAG)`:
    eliminates group quantifiers, checks the trivial group `{0}`, and checks all nontrivial
    ordered abelian groups via the colored linear order spine reduction. -/
def decideOAG (φ : orderedAddGroupLang.Sentence) : Bool :=
  let ψ := elimAllG (ofOAGSentence φ)
  if !evalTrivialOAG ψ then false
  else
    let P := ψ.spinePrimes.dedup
    let E := max 1 ψ.spineMaxE
    let D := max 1 ψ.spineMaxD
    let η := transOAG P E D ψ
    if η.qrank == 0 then evalQFCO η
    else coValid (.imp (spineAxioms P.length E D) η)

theorem decideOAG_iff (φ : orderedAddGroupLang.Sentence) :
    decideOAG φ = true ↔
      ∀ (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G], G ⊨ φ := by
  let ψ := elimAllG (ofOAGSentence φ)
  have hvalid := elimAllG_valid (ofOAGSentence φ)
    (ofOAGFormula_primesValid φ) (ofOAGFormula_congrPlusModValid φ)
  have hqf : ψ.isGroupQF = true := hvalid.1
  have hpr : ψ.primesValid := hvalid.2.1
  have hqd : ψ.quotDimValid := quotDimValid_elimAllG (ofOAGSentence φ)
    (ofOAGFormula_primesValid φ) (ofOAGFormula_congrPlusModValid φ) (ofOAGFormula_quotDimValid φ)
  let P := ψ.spinePrimes.dedup
  let E := max 1 ψ.spineMaxE
  let D := max 1 ψ.spineMaxD
  let η := transOAG P E D ψ
  have hP : ∀ p ∈ P, p.Prime := fun p hp =>
    ψ.spinePrimes_prime hpr p (List.mem_dedup.1 hp)
  have hPnodup : P.Nodup := List.nodup_dedup _
  have hE : 1 ≤ E := le_max_left 1 _
  have hD : 1 ≤ D := le_max_left 1 _
  have hsub : ∀ p ∈ ψ.spinePrimes, p ∈ P := fun p hp => List.mem_dedup.2 hp
  have hEa : ψ.spineMaxE ≤ E := le_max_right 1 _
  have hDa : ψ.spineMaxD ≤ D := le_max_right 1 _
  have hψ_iff : ∀ (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G],
      ψ.Realize (G := G) Fin.elim0 Fin.elim0 ↔ G ⊨ φ := fun G _ _ _ => by
    rw [realize_elimAllG (ofOAGSentence φ) (ofOAGFormula_primesValid φ)
      (ofOAGFormula_congrPlusModValid φ) Fin.elim0 Fin.elim0]
    exact ofOAGSentence_iff φ
  have hη_nontriv : ∀ (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G],
      η.Realize (oagSpineCol (G := G) P E D) Fin.elim0 ↔ G ⊨ φ := fun G _ _ _ _ => by
    rw [← hψ_iff G]
    exact realize_transOAG (G := G) hP hE hD ψ hqf hpr hqd hsub hEa hDa Fin.elim0 Fin.elim0
      (fun i => i.elim0)
  have hco_iff : (if η.qrank == 0 then evalQFCO η else coValid (.imp (spineAxioms P.length E D) η)) = true ↔
      ∀ (L : Type) [LinearOrder L] (col : L → Fin (numColors P.length E D)),
        (spineAxioms P.length E D).Realize col Fin.elim0 → η.Realize col Fin.elim0 := by
    by_cases hq0 : η.qrank = 0
    · simp only [hq0, beq_self_eq_true, ↓reduceIte]
      constructor
      · intro hev L _ col _
        exact (evalQFCO_iff col η hq0).1 hev
      · intro hall
        have hZ := hall (OAGSpine ℤ P) (oagSpineCol (G := ℤ) P E D)
          (spineAxioms_sound (G := ℤ) hP hE hD)
        exact (evalQFCO_iff (oagSpineCol (G := ℤ) P E D) η hq0).2 hZ
    · simp only [beq_iff_eq, hq0, ↓reduceIte, coValid_iff, COForm.Realize]
  unfold decideOAG
  change (if !evalTrivialOAG ψ then false
    else if η.qrank == 0 then evalQFCO η else coValid (.imp (spineAxioms P.length E D) η)) = true ↔ _
  by_cases htriv : evalTrivialOAG ψ = true
  · simp only [htriv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hco_iff]
    constructor
    · intro hall G _ _ _
      by_cases hnt : Nontrivial G
      · exact (hη_nontriv G).1 (hall (OAGSpine G P) (oagSpineCol (G := G) P E D)
          (spineAxioms_sound (G := G) hP hE hD))
      · haveI : Subsingleton G := not_nontrivial_iff_subsingleton.1 hnt
        exact (hψ_iff G).1 ((evalTrivialOAG_iff (G := G) ψ hqf hpr).1 htriv)
    · intro hall L _ col hax
      obtain ⟨G, _, _, _, _, hG_iff⟩ := spineAxioms_realize hP hPnodup hE hD L col hax η
      exact hG_iff.1 ((hη_nontriv G).2 (hall G))
  · simp only [htriv, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hall
    have hunit : PUnit ⊨ φ := hall PUnit
    have hψ_unit : ψ.Realize (G := PUnit) Fin.elim0 Fin.elim0 := (hψ_iff PUnit).2 hunit
    exact htriv ((evalTrivialOAG_iff (G := PUnit) ψ hqf hpr).2 hψ_unit)

/-- The computable `SetDecisionProcedure` for the theory of all ordered abelian groups. -/
def dp : SetDecisionProcedure {φ : orderedAddGroupLang.Sentence |
    ∀ (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A], A ⊨ φ} where
  run φ := some (decideOAG φ)
  sound φ b hb := by
    simp only [Option.some.injEq] at hb
    subst hb
    exact (decideOAG_iff φ).symm

theorem dp_isComplete : dp.IsComplete := fun _ => rfl

end FODecide.OrderedAbelianGroups
