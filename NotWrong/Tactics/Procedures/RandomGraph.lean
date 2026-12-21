/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.BackForth
public import EvenWrong.Tactics.SetDecisionProcedure

/-!
# The random graph

Any two graphs with the extension property are related by the back-and-forth system of partial
isomorphisms, so they satisfy the same sentences. One of them is the BIT graph on `ℕ`
(`i ~ j` when bit `j` of `i` or bit `i` of `j` is set), in which a vertex adjacent to exactly a
given set `S` of smaller vertices is `2 ^ B ||| ⋁_{w ∈ S} 2 ^ w` for large `B`. Quantifiers then
only need to range over the earlier values and one such vertex for each adjacency pattern.
-/

@[expose] public section

namespace FODecide.RandomGraph

open FirstOrder FirstOrder.Language Structure

/-- A graph has the extension property if for all disjoint finite `U, W` some vertex outside
`U ∪ W` is adjacent to everything in `U` and nothing in `W`. -/
def HasExt {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ U W : Finset V, Disjoint U W →
    ∃ z, z ∉ U ∧ z ∉ W ∧ (∀ u ∈ U, G.Adj z u) ∧ ∀ w ∈ W, ¬G.Adj z w

/-! ### Partial isomorphisms -/

section Piso

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- `xs` and `ys` have the same equalities and adjacencies. -/
def Piso {n : ℕ} (xs : Fin n → V) (ys : Fin n → W) : Prop :=
  ∀ i j, (xs i = xs j ↔ ys i = ys j) ∧ (G.Adj (xs i) (xs j) ↔ H.Adj (ys i) (ys j))

variable {G H}

theorem Piso.symm {n : ℕ} {xs : Fin n → V} {ys : Fin n → W} (h : Piso G H xs ys) :
    Piso H G ys xs :=
  fun i j => ⟨(h i j).1.symm, (h i j).2.symm⟩

theorem Piso.snoc {n : ℕ} {xs : Fin n → V} {ys : Fin n → W} (h : Piso G H xs ys) {x : V} {y : W}
    (hx : ∀ j, (x = xs j ↔ y = ys j) ∧ (G.Adj x (xs j) ↔ H.Adj y (ys j))) :
    Piso G H (Fin.snoc xs x) (Fin.snoc ys y) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
  · simp
  · exact hx _
  · exact ⟨by rw [eq_comm, (hx _).1, eq_comm], by rw [G.adj_comm, (hx _).2, H.adj_comm]⟩
  · exact h _ _

theorem Piso.forth (hH : HasExt H) {n : ℕ} {xs : Fin n → V} {ys : Fin n → W}
    (h : Piso G H xs ys) (x : V) : ∃ y, Piso G H (Fin.snoc xs x) (Fin.snoc ys y) := by
  classical
  by_cases hx : ∃ i, x = xs i
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨ys i, h.snoc fun j => h i j⟩
  push Not at hx
  let U := (Finset.univ.filter fun j => G.Adj x (xs j)).image ys
  let U' := (Finset.univ.filter fun j => ¬G.Adj x (xs j)).image ys
  have hd : Disjoint U U' := by
    rw [Finset.disjoint_left]
    simp only [U, U', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨j, hj, rfl⟩ ⟨l, hl, he⟩
    exact hl ((h l j).1.2 he ▸ hj)
  obtain ⟨z, hzU, hzU', hadj, hnadj⟩ := hH U U' hd
  refine ⟨z, h.snoc fun j => ?_⟩
  by_cases hj : G.Adj x (xs j)
  · have hm : ys j ∈ U := Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩
    exact ⟨iff_of_false (hx j) fun he => hzU (he ▸ hm), iff_of_true hj (hadj _ hm)⟩
  · have hm : ys j ∈ U' := Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩
    exact ⟨iff_of_false (hx j) fun he => hzU' (he ▸ hm), iff_of_false hj (hnadj _ hm)⟩

/-- Every term of the language of graphs is a variable. -/
theorem term_eq_var {n : ℕ} (t : Language.graph.Term (Empty ⊕ Fin n)) :
    ∃ i, t = Term.var (Sum.inr i) := by
  rcases t with (e | i) | ⟨f, _⟩
  · exact e.elim
  · exact ⟨i, rfl⟩
  · exact Empty.elim f

/-- Partial isomorphisms between graphs with the extension property form a back-and-forth
system. -/
def backForth (hG : HasExt G) (hH : HasExt H) :
    letI := G.structure; letI := H.structure; BackForth Language.graph V W :=
  letI := G.structure; letI := H.structure
  { E := fun _ _ xs ys => Piso G H xs ys
    eq_iff := fun _ _ xs ys h t₁ t₂ => by
      obtain ⟨i, rfl⟩ := term_eq_var t₁
      obtain ⟨j, rfl⟩ := term_eq_var t₂
      exact (h i j).1
    rel_iff := fun _ _ xs ys h l R ts => by
      cases R
      obtain ⟨i, hi⟩ := term_eq_var (ts 0)
      obtain ⟨j, hj⟩ := term_eq_var (ts 1)
      change G.Adj (tval xs (ts 0)) (tval xs (ts 1)) ↔ H.Adj (tval ys (ts 0)) (tval ys (ts 1))
      rw [hi, hj]
      exact (h i j).2
    forth := fun _ _ _ _ h x => h.forth hH x
    back := fun _ _ _ _ h y => by
      obtain ⟨x, hx⟩ := h.symm.forth hG y
      exact ⟨x, hx.symm⟩ }

/-- Graphs with the extension property satisfy the same sentences. -/
theorem realize_iff (hG : HasExt G) (hH : HasExt H) (φ : Language.graph.Sentence) :
    (letI := G.structure; V ⊨ φ) ↔ (letI := H.structure; W ⊨ φ) :=
  letI := G.structure; letI := H.structure
  (backForth hG hH).realize_sentence_iff
    (fun _ i => Fin.elim0 i) φ

end Piso

/-! ### The BIT graph -/

/-- The BIT graph: `i ~ j` when `i ≠ j` and bit `j` of `i` or bit `i` of `j` is set. -/
def bitGraph : SimpleGraph ℕ := SimpleGraph.fromRel fun i j => i.testBit j = true

/-- `2 ^ B` with the bits `S` added. -/
def orBits (S : List ℕ) (B : ℕ) : ℕ := S.foldr (fun w acc => acc ||| 2 ^ w) (2 ^ B)

theorem testBit_orBits (S : List ℕ) (B i : ℕ) :
    (orBits S B).testBit i = true ↔ B = i ∨ i ∈ S := by
  induction S with
  | nil => simp [orBits, Nat.testBit_two_pow]
  | cons w S ih =>
    simp only [orBits, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff,
      List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h.symm)]
    · rintro (h | h | h)
      exacts [Or.inl (Or.inl h), Or.inr h.symm, Or.inl (Or.inr h)]

theorem lt_orBits (S : List ℕ) {B w : ℕ} (hw : w < B) : w < orBits S B := by
  have h1 : 2 ^ B ≤ orBits S B := Nat.ge_two_pow_of_testBit (by simp [testBit_orBits])
  exact hw.trans (Nat.lt_two_pow_self.trans_le h1)

theorem adj_orBits {S : List ℕ} {B w : ℕ} (hw : w < B) :
    bitGraph.Adj (orBits S B) w ↔ w ∈ S := by
  have hlt := lt_orBits S hw
  rw [bitGraph, SimpleGraph.fromRel_adj, Nat.testBit_eq_false_of_lt (hlt.trans Nat.lt_two_pow_self)]
  simp [testBit_orBits, hlt.ne', hw.ne']

theorem bitGraph_hasExt : HasExt bitGraph := by
  intro U U' hd
  let B := (U ∪ U').sup id + 1
  have hB : ∀ w ∈ U ∪ U', w < B := fun w hw => Nat.lt_succ_of_le (Finset.le_sup (f := id) hw)
  refine ⟨orBits U.toList B, fun h => ?_, fun h => ?_, fun u hu => ?_, fun w hw => ?_⟩
  · exact (lt_orBits U.toList (hB _ (Finset.mem_union_left _ h))).false
  · exact (lt_orBits U.toList (hB _ (Finset.mem_union_right _ h))).false
  · rw [adj_orBits (hB _ (Finset.mem_union_left _ hu))]
    simpa using hu
  · rw [adj_orBits (hB _ (Finset.mem_union_right _ hw))]
    simpa using Finset.disjoint_right.1 hd hw

/-! ### Candidates in the BIT graph -/

/-- All lists of booleans of length `n`. -/
def patterns : ℕ → List (List Bool)
  | 0 => [List.nil]
  | n + 1 => (patterns n).flatMap fun l => [false :: l, true :: l]

theorem ofFn_mem_patterns : ∀ {n : ℕ} (f : Fin n → Bool), List.ofFn f ∈ patterns n
  | 0, _ => by simp [patterns]
  | n + 1, f => by
    rw [List.ofFn_succ, patterns, List.mem_flatMap]
    exact ⟨_, ofFn_mem_patterns fun i => f i.succ, by cases f 0 <;> simp⟩

/-- The values selected by a pattern. -/
def select {n : ℕ} (xs : Fin n → ℕ) (p : List Bool) : List ℕ :=
  (List.finRange n).filterMap fun j => if p.getD j.val false then some (xs j) else none

/-- A bound above all the values. -/
def bound {n : ℕ} (xs : Fin n → ℕ) : ℕ := (List.ofFn xs).sum + 1

theorem lt_bound {n : ℕ} (xs : Fin n → ℕ) (j : Fin n) : xs j < bound xs := by
  have : xs j ≤ (List.ofFn xs).sum := List.le_sum_of_mem (by simp)
  simp only [bound]
  omega

/-- The candidates: the earlier values, and a vertex for each adjacency pattern to them. -/
def cand (_k n : ℕ) (xs : Fin n → ℕ) : List ℕ :=
  List.ofFn xs ++ (patterns n).map fun p => orBits (select xs p) (bound xs)

/-- The BIT graph as a structure. -/
@[instance_reducible] def bitStructure : Language.graph.Structure ℕ := bitGraph.structure

attribute [local instance] bitStructure

theorem exists_cand (k n : ℕ) (xs : Fin n → ℕ) (x : ℕ) :
    ∃ y ∈ cand k n xs, ((backForth bitGraph_hasExt bitGraph_hasExt).E k (n + 1)
      (Fin.snoc xs x) (Fin.snoc xs y)) := by
  classical
  have hrefl : Piso bitGraph bitGraph xs xs := fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  by_cases hx : ∃ i, x = xs i
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨xs i, by simp [cand], hrefl.snoc fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  push Not at hx
  let p := List.ofFn fun j => decide (bitGraph.Adj x (xs j))
  refine ⟨orBits (select xs p) (bound xs), ?_, hrefl.snoc fun j => ⟨?_, ?_⟩⟩
  · simp only [cand, List.mem_append, List.mem_map]
    exact Or.inr ⟨p, ofFn_mem_patterns _, rfl⟩
  · exact iff_of_false (hx j) (lt_orBits _ (lt_bound xs j)).ne'
  · have hp : ∀ l : Fin n, p.getD l false = decide (bitGraph.Adj x (xs l)) := by
      intro l
      simp [p]
    rw [adj_orBits (lt_bound xs j)]
    simp only [select, List.mem_filterMap, List.mem_finRange, true_and, hp]
    constructor
    · intro h
      exact ⟨j, by simp [h]⟩
    · rintro ⟨l, hl⟩
      by_cases h : bitGraph.Adj x (xs l)
      · simp only [h, decide_true, ite_true, Option.some.injEq] at hl
        exact hl ▸ h
      · simp [h] at hl

/-- Deciding adjacency in the BIT graph. -/
def rel {l : ℕ} (R : Language.graph.Relations l) (xs : Fin l → ℕ) : Bool :=
  match l, R with
  | _, .adj => decide (xs 0 ≠ xs 1) && ((xs 0).testBit (xs 1) || (xs 1).testBit (xs 0))

theorem rel_iff {l : ℕ} (R : Language.graph.Relations l) (xs : Fin l → ℕ) :
    rel R xs = true ↔ RelMap R xs := by
  cases R
  change _ ↔ bitGraph.Adj _ _
  simp [rel, bitGraph, SimpleGraph.fromRel_adj]

/-- The decision procedure for the BIT graph. -/
def dp : DecisionProcedure Language.graph ℕ :=
  DecisionProcedure.ofBackForth rel cand rel_iff (backForth bitGraph_hasExt bitGraph_hasExt)
    exists_cand

theorem dp_isComplete : dp.IsComplete :=
  DecisionProcedure.ofBackForth_isComplete _ _ _ _ _

/-- The decision procedure for the sentences true in every graph on `ℕ` with the extension
property. -/
def setDP : Theories.SetDecisionProcedure {φ : Language.graph.Sentence |
    ∀ G : SimpleGraph ℕ, HasExt G → letI := G.structure; ℕ ⊨ φ} where
  run := dp.run
  sound φ b hb := by
    rw [← dp.sound φ b hb]
    exact ⟨fun h => h _ bitGraph_hasExt, fun h G hG => (realize_iff hG bitGraph_hasExt φ).2 h⟩

theorem setDP_isComplete : setDP.IsComplete :=
  dp_isComplete

end FODecide.RandomGraph
