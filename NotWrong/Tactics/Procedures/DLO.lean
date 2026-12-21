/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.Candidates

/-!
# Dense linear orders: `Th(ℚ, ≤)`

Given the values `xs` of the earlier variables, a new value `x` that is not among them lies in a
cell `(lo, hi)` between consecutive values (`lo` or `hi` missing for unbounded cells). A
piecewise-linear order automorphism of `ℚ` that is the identity outside the cell moves `x` to the
midpoint of the cell (or to `lo + 1`, `hi - 1`, or `0`). So a quantifier only needs to range over
the values `xs`, their midpoints, `xs ± 1` and `0`.
-/

@[expose] public section

namespace FODecide.DLO

open FirstOrder FirstOrder.Language

attribute [local instance] Language.orderStructure

instance : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩

/-! ### Piecewise-linear order automorphisms of `ℚ` -/

/-- The identity left of `c`, and a scaling by `k` around `c` right of `c`. -/
def scaleAbove (c k t : ℚ) : ℚ := if t ≤ c then t else c + (t - c) * k

/-- The identity right of `c`, and a scaling by `k` around `c` left of `c`. -/
def scaleBelow (c k t : ℚ) : ℚ := if c ≤ t then t else c + (t - c) * k

theorem scaleAbove_strictMono {c k : ℚ} (hk : 0 < k) : StrictMono (scaleAbove c k) := by
  intro s t hst
  unfold scaleAbove
  split_ifs with h1 h2 h2
  · exact hst
  · nlinarith
  · linarith
  · nlinarith

theorem scaleBelow_strictMono {c k : ℚ} (hk : 0 < k) : StrictMono (scaleBelow c k) := by
  intro s t hst
  unfold scaleBelow
  split_ifs with h1 h2 h2
  · exact hst
  · linarith
  · nlinarith
  · nlinarith

theorem scaleAbove_surjective {c k : ℚ} (hk : 0 < k) : Function.Surjective (scaleAbove c k) := by
  intro s
  by_cases hs : s ≤ c
  · exact ⟨s, by simp [scaleAbove, hs]⟩
  · refine ⟨c + (s - c) / k, ?_⟩
    have hpos : 0 < (s - c) / k := div_pos (by linarith) hk
    rw [scaleAbove, if_neg (by linarith)]
    field_simp
    ring

theorem scaleBelow_surjective {c k : ℚ} (hk : 0 < k) : Function.Surjective (scaleBelow c k) := by
  intro s
  by_cases hs : c ≤ s
  · exact ⟨s, by simp [scaleBelow, hs]⟩
  · refine ⟨c + (s - c) / k, ?_⟩
    have hneg : (s - c) / k < 0 := div_neg_of_neg_of_pos (by linarith) hk
    rw [scaleBelow, if_neg (by linarith)]
    field_simp
    ring

/-- A strictly monotone surjection of `ℚ` sending `x` to `y`, used left of `x`: a scaling around
`lo` if there is a lower bound, a translation otherwise. -/
def leftMap (lo : Option ℚ) (x y : ℚ) : ℚ → ℚ :=
  match lo with
  | some a => scaleAbove a ((y - a) / (x - a))
  | none => fun t => t + (y - x)

/-- The same, used right of `x`, with the upper bound `hi`. -/
def rightMap (hi : Option ℚ) (x y : ℚ) : ℚ → ℚ :=
  match hi with
  | some b => scaleBelow b ((b - y) / (b - x))
  | none => fun t => t + (y - x)

theorem leftMap_spec {lo : Option ℚ} {x y : ℚ} (hlo : ∀ a ∈ lo, a < x ∧ a < y) :
    StrictMono (leftMap lo x y) ∧ Function.Surjective (leftMap lo x y) ∧ leftMap lo x y x = y ∧
      ∀ a ∈ lo, ∀ t ≤ a, leftMap lo x y t = t := by
  cases lo with
  | none =>
    refine ⟨fun s t h => by simp [leftMap]; linarith, fun s => ⟨s - (y - x), by simp [leftMap]⟩,
      by simp [leftMap], by simp⟩
  | some a =>
    obtain ⟨hx, hy⟩ := hlo a rfl
    have hk : 0 < (y - a) / (x - a) := div_pos (by linarith) (by linarith)
    refine ⟨scaleAbove_strictMono hk, scaleAbove_surjective hk, ?_, ?_⟩
    · simp only [leftMap, scaleAbove, if_neg (not_le.2 hx)]
      field_simp
      ring
    · intro b hb t ht
      cases hb
      simp [leftMap, scaleAbove, ht]

theorem rightMap_spec {hi : Option ℚ} {x y : ℚ} (hhi : ∀ b ∈ hi, x < b ∧ y < b) :
    StrictMono (rightMap hi x y) ∧ Function.Surjective (rightMap hi x y) ∧
      rightMap hi x y x = y ∧ ∀ b ∈ hi, ∀ t, b ≤ t → rightMap hi x y t = t := by
  cases hi with
  | none =>
    refine ⟨fun s t h => by simp [rightMap]; linarith, fun s => ⟨s - (y - x), by simp [rightMap]⟩,
      by simp [rightMap], by simp⟩
  | some b =>
    obtain ⟨hx, hy⟩ := hhi b rfl
    have hk : 0 < (b - y) / (b - x) := div_pos (by linarith) (by linarith)
    refine ⟨scaleBelow_strictMono hk, scaleBelow_surjective hk, ?_, ?_⟩
    · simp only [rightMap, scaleBelow, if_neg (not_le.2 hx)]
      have : b - x ≠ 0 := by linarith
      field_simp
      ring
    · intro c hc t ht
      cases hc
      simp [rightMap, scaleBelow, ht]

/-- An order automorphism of `ℚ` sending `x` to `y` and fixing everything outside the cell
`(lo, hi)` containing both. -/
theorem exists_orderIso {lo hi : Option ℚ} {x y : ℚ} (hlo : ∀ a ∈ lo, a < x ∧ a < y)
    (hhi : ∀ b ∈ hi, x < b ∧ y < b) :
    ∃ σ : ℚ ≃o ℚ, σ x = y ∧ (∀ a ∈ lo, ∀ t ≤ a, σ t = t) ∧ ∀ b ∈ hi, ∀ t, b ≤ t → σ t = t := by
  obtain ⟨hLm, hLs, hLx, hLf⟩ := leftMap_spec hlo
  obtain ⟨hRm, hRs, hRx, hRf⟩ := rightMap_spec hhi
  let f : ℚ → ℚ := fun t => if t ≤ x then leftMap lo x y t else rightMap hi x y t
  have hf : StrictMono f := by
    intro s t hst
    simp only [f]
    split_ifs with h1 h2 h2
    · exact hLm hst
    · have := hRm (not_le.1 h2)
      have := hLm.monotone h1
      linarith
    · exact absurd (hst.le.trans h2) h1
    · exact hRm hst
  have hs : Function.Surjective f := by
    intro s
    by_cases hsy : s ≤ y
    · obtain ⟨t, ht⟩ := hLs s
      have htx : t ≤ x := by
        by_contra h
        have := hLm (not_le.1 h)
        linarith
      exact ⟨t, by simp [f, htx, ht]⟩
    · obtain ⟨t, ht⟩ := hRs s
      have htx : ¬t ≤ x := by
        intro h
        have := hRm.monotone h
        linarith
      exact ⟨t, by simp [f, htx, ht]⟩
  refine ⟨StrictMono.orderIsoOfSurjective f hf hs, ?_, ?_, ?_⟩
  · simp [f, hLx]
  · intro a ha t ht
    have : t ≤ x := ht.trans (hlo a ha).1.le
    simp [f, this, hLf a ha t ht]
  · intro b hb t ht
    have : ¬t ≤ x := not_le.2 (lt_of_lt_of_le (hhi b hb).1 ht)
    simp [f, this, hRf b hb t ht]

/-! ### Candidates -/

/-- The candidates for a new variable. -/
def cand (n : ℕ) (xs : Fin n → ℚ) : List ℚ :=
  0 :: (List.ofFn xs ++ (List.ofFn xs).map (· + 1) ++ (List.ofFn xs).map (· - 1) ++
    (List.ofFn xs).flatMap fun a => (List.ofFn xs).map fun b => (a + b) / 2)

theorem exists_cand (n : ℕ) (xs : Fin n → ℚ) (x : ℚ) :
    ∃ σ : ℚ ≃[Language.order] ℚ, (∀ i, σ (xs i) = xs i) ∧ σ x ∈ cand n xs := by
  classical
  by_cases hx : x ∈ Set.range xs
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨Language.Equiv.refl _ _, fun _ => rfl, by simp [cand]⟩
  have hcell : ∃ lo hi : Option ℚ, (∀ a ∈ lo, a < x ∧ ∃ i, xs i = a) ∧
      (∀ b ∈ hi, x < b ∧ ∃ i, xs i = b) ∧ (∀ i, xs i < x → ∃ a ∈ lo, xs i ≤ a) ∧
      ∀ i, x < xs i → ∃ b ∈ hi, b ≤ xs i := by
    let below := (Finset.univ.image xs).filter (· < x)
    let above := (Finset.univ.image xs).filter (x < ·)
    refine ⟨if h : below.Nonempty then some (below.max' h) else none,
      if h : above.Nonempty then some (above.min' h) else none, ?_, ?_, ?_, ?_⟩
    · intro a ha
      split_ifs at ha with h
      · cases ha
        have := Finset.max'_mem below h
        simp only [below, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at this
        exact ⟨this.2, this.1⟩
      · cases ha
    · intro b hb
      split_ifs at hb with h
      · cases hb
        have := Finset.min'_mem above h
        simp only [above, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at this
        exact ⟨this.2, this.1⟩
      · cases hb
    · intro i hi'
      have hm : xs i ∈ below := by simp [below, hi']
      exact ⟨_, by rw [dif_pos ⟨_, hm⟩]; rfl, Finset.le_max' below _ hm⟩
    · intro i hi'
      have hm : xs i ∈ above := by simp [above, hi']
      exact ⟨_, by rw [dif_pos ⟨_, hm⟩]; rfl, Finset.min'_le above _ hm⟩
  obtain ⟨lo, hi, hlo_mem, hhi_mem, hbelow, habove⟩ := hcell
  have hy : ∃ y, (∀ a ∈ lo, a < y) ∧ (∀ b ∈ hi, y < b) ∧ y ∈ cand n xs := by
    rcases lo with _ | a <;> rcases hi with _ | b
    · exact ⟨0, by simp, by simp, by simp [cand]⟩
    · obtain ⟨hb, j, rfl⟩ := hhi_mem _ rfl
      refine ⟨xs j - 1, by simp, by simp, ?_⟩
      simp [cand]
    · obtain ⟨ha, i, rfl⟩ := hlo_mem _ rfl
      refine ⟨xs i + 1, by simp, by simp, ?_⟩
      simp [cand]
    · obtain ⟨ha, i, rfl⟩ := hlo_mem _ rfl
      obtain ⟨hb, j, rfl⟩ := hhi_mem _ rfl
      refine ⟨(xs i + xs j) / 2, by simp; linarith, by simp; linarith, ?_⟩
      simp only [cand, List.mem_cons, List.mem_append, List.mem_map, List.mem_ofFn',
        List.mem_flatMap, Set.mem_range]
      exact Or.inr (Or.inr ⟨xs i, ⟨i, rfl⟩, xs j, ⟨j, rfl⟩, rfl⟩)
  obtain ⟨y, hy⟩ := hy
  obtain ⟨σ, hσx, hσlo, hσhi⟩ := exists_orderIso (lo := lo) (hi := hi) (x := x) (y := y)
    (fun a ha => ⟨(hlo_mem a ha).1, hy.1 a ha⟩) (fun b hb => ⟨(hhi_mem b hb).1, hy.2.1 b hb⟩)
  refine ⟨StrongHomClass.toEquiv σ, fun i => ?_, ?_⟩
  · change σ (xs i) = xs i
    rcases lt_or_gt_of_ne (fun h : xs i = x => hx ⟨i, h⟩) with h | h
    · obtain ⟨a, ha, hle⟩ := hbelow i h
      exact hσlo a ha _ hle
    · obtain ⟨b, hb, hle⟩ := habove i h
      exact hσhi b hb _ hle
  · change σ x ∈ cand n xs
    rw [hσx]
    exact hy.2.2

/-- Deciding `≤`. -/
def rel {l : ℕ} (R : Language.order.Relations l) (xs : Fin l → ℚ) : Bool :=
  match l, R with
  | _, .le => decide (xs 0 ≤ xs 1)

theorem rel_iff {l : ℕ} (R : Language.order.Relations l) (xs : Fin l → ℚ) :
    rel R xs = true ↔ Structure.RelMap R xs := by
  cases R
  simp [rel, Structure.RelMap]

/-- The decision procedure for `Th(ℚ, ≤)`. -/
def dp : DecisionProcedure Language.order ℚ :=
  DecisionProcedure.ofCandidates rel cand rel_iff exists_cand

theorem dp_isComplete : dp.IsComplete :=
  DecisionProcedure.ofCandidates_isComplete _ _ _ _

end FODecide.DLO
