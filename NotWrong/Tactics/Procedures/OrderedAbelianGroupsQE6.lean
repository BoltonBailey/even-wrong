/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsQE5

/-!
# Ordered Abelian Groups — Full Group Quantifier Elimination (`elimOneG`, `elimAllG`)

Assembles the single-variable group quantifier elimination `elimOneG` and full
bottom-up elimination `elimAllG` from the modular pieces in `QE3`–`QE5`:
- Point cases (`y' = a` for `a ∈ centers`, including `0`)
- Lower ray (`y' < a_hi ≤ c`) and upper ray (`c ≤ a_lo < y'`)
- Adjacent open interval (`a_lo < y' < a_hi`): near `a_lo`, near `a_hi`, and middle
  (discrete from `a_lo`, discrete from `a_hi`, and wide middle).
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

section QE6

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-! ### Helper lemmas for `yCongrQueries`, `yPlusModQueries`, `yCenters`, and geometric cuts -/

theorem OAGAtom.yCongrQueries_valid {n m : ℕ} {a : OAGAtom (n + 1) m}
    (hp : a.primesValid) :
    ∀ q ∈ a.yCongrQueries, q.2.1.Prime ∧ 1 ≤ q.2.2 := by
  cases a <;> simp only [OAGAtom.yCongrQueries, OAGAtom.primesValid] at hp ⊢ <;>
    (try split_ifs) <;> simp_all <;> omega

theorem OAGForm.yCongrQueries_valid {n : ℕ} :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.primesValid →
      ∀ q ∈ φ.yCongrQueries, q.2.1.Prime ∧ 1 ≤ q.2.2
  | _, .atom a, hp => by simpa [yCongrQueries] using a.yCongrQueries_valid hp
  | _, .falsum, _ => by simp [yCongrQueries]
  | _, .imp φ ψ, hp => by
    intro q hq
    simp only [yCongrQueries, List.mem_append] at hq
    rcases hq with h | h
    · exact yCongrQueries_valid φ hp.1 q h
    · exact yCongrQueries_valid ψ hp.2 q h
  | _, .exG _, _ => by simp [yCongrQueries]
  | _, .exS _ φ, hp => by simpa [yCongrQueries] using yCongrQueries_valid φ hp.2
  | _, .exJ φ, hp => by simpa [yCongrQueries] using yCongrQueries_valid φ hp

theorem OAGAtom.yPlusModQueries_valid {n m : ℕ} {a : OAGAtom (n + 1) m}
    (hp : a.primesValid) (hc : a.congrPlusModValid) :
    ∀ q ∈ a.yPlusModQueries, q.2.1.Prime ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧
      (q.1, q.2.1, q.2.2.2) ∈ a.yCongrQueries := by
  cases a <;> simp only [OAGAtom.yPlusModQueries, OAGAtom.yCongrQueries,
    OAGAtom.primesValid, OAGAtom.congrPlusModValid] at hp hc ⊢ <;>
    (try split_ifs) <;> simp_all <;> omega

theorem OAGForm.yPlusModQueries_valid {n : ℕ} :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.primesValid → φ.congrPlusModValid →
      ∀ q ∈ φ.yPlusModQueries, q.2.1.Prime ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧
        (q.1, q.2.1, q.2.2.2) ∈ φ.yCongrQueries
  | _, .atom a, hp, hc => by simpa [yPlusModQueries, yCongrQueries] using a.yPlusModQueries_valid hp hc
  | _, .falsum, _, _ => by simp [yPlusModQueries]
  | _, .imp φ ψ, hp, hc => by
    intro q hq
    simp only [yPlusModQueries, yCongrQueries, List.mem_append] at hq ⊢
    rcases hq with h | h
    · have ⟨h1, h2, h3, h4⟩ := yPlusModQueries_valid φ hp.1 hc.1 q h
      exact ⟨h1, h2, h3, Or.inl h4⟩
    · have ⟨h1, h2, h3, h4⟩ := yPlusModQueries_valid ψ hp.2 hc.2 q h
      exact ⟨h1, h2, h3, Or.inr h4⟩
  | _, .exG _, _, _ => by simp [yPlusModQueries]
  | _, .exS _ φ, hp, hc => by simpa [yPlusModQueries, yCongrQueries] using yPlusModQueries_valid φ hp.2 hc
  | _, .exJ φ, hp, hc => by simpa [yPlusModQueries, yCongrQueries] using yPlusModQueries_valid φ hp hc

theorem lt_of_archLower_lt_gap {a_lo a_hi y : G} (hlt : a_lo < a_hi)
    (hylo : a_lo < y) (harch : archLower (y - a_lo) < archLower (a_hi - a_lo)) :
    y < a_hi := by
  by_contra hge; push Not at hge
  have hmem : y - a_lo ∈ archLower (a_hi - a_lo) :=
    (mem_csub_iff_archLower_lt (ne_of_gt (sub_pos.2 hylo)) _).2 harch
  have hle : a_hi - a_lo ≤ y - a_lo := sub_le_sub_right hge a_lo
  exact not_mem_archLower (ne_of_gt (sub_pos.2 hlt))
    ((archLower (a_hi - a_lo)).convex' (le_of_lt (sub_pos.2 hlt)) hle hmem)

theorem gt_of_archLower_lt_gap {a_lo a_hi y : G} (hlt : a_lo < a_hi)
    (hyhi : y < a_hi) (harch : archLower (a_hi - y) < archLower (a_hi - a_lo)) :
    a_lo < y := by
  by_contra hle; push Not at hle
  have hmem : a_hi - y ∈ archLower (a_hi - a_lo) :=
    (mem_csub_iff_archLower_lt (ne_of_gt (sub_pos.2 hyhi)) _).2 harch
  have hle' : a_hi - a_lo ≤ a_hi - y := sub_le_sub_left hle a_hi
  exact not_mem_archLower (ne_of_gt (sub_pos.2 hlt))
    ((archLower (a_hi - a_lo)).convex' (le_of_lt (sub_pos.2 hlt)) hle' hmem)

theorem archLower_le_gap_of_mem_Ioo {a_lo a_hi y : G} (h1 : a_lo < y) (h2 : y < a_hi) :
    archLower (y - a_lo) ≤ archLower (a_hi - a_lo) ∧
    archLower (a_hi - y) ≤ archLower (a_hi - a_lo) := by
  have hd : 0 < a_hi - a_lo := sub_pos.2 (lt_trans h1 h2)
  constructor
  · by_contra hgt; push Not at hgt
    have hmem : a_hi - a_lo ∈ archLower (y - a_lo) :=
      (mem_csub_iff_archLower_lt (ne_of_gt hd) _).2 hgt
    exact not_mem_archLower (ne_of_gt (sub_pos.2 h1))
      ((archLower (y - a_lo)).convex' (le_of_lt (sub_pos.2 h1)) (sub_le_sub_right (le_of_lt h2) a_lo) hmem)
  · by_contra hgt; push Not at hgt
    have hmem : a_hi - a_lo ∈ archLower (a_hi - y) :=
      (mem_csub_iff_archLower_lt (ne_of_gt hd) _).2 hgt
    exact not_mem_archLower (ne_of_gt (sub_pos.2 h2))
      ((archLower (a_hi - y)).convex' (le_of_lt (sub_pos.2 h2)) (sub_le_sub_left (le_of_lt h1) a_hi) hmem)

theorem not_both_archLower_lt_gap {a_lo a_hi y : G} (h1 : a_lo < y) (h2 : y < a_hi) :
    ¬ (archLower (y - a_lo) < archLower (a_hi - a_lo) ∧
       archLower (a_hi - y) < archLower (a_hi - a_lo)) := by
  rintro ⟨hl, hr⟩
  have hm1 : y - a_lo ∈ archLower (a_hi - a_lo) :=
    (mem_csub_iff_archLower_lt (ne_of_gt (sub_pos.2 h1)) _).2 hl
  have hm2 : a_hi - y ∈ archLower (a_hi - a_lo) :=
    (mem_csub_iff_archLower_lt (ne_of_gt (sub_pos.2 h2)) _).2 hr
  have hsum : (y - a_lo) + (a_hi - y) = a_hi - a_lo := by abel
  exact not_mem_archLower (ne_of_gt (sub_pos.2 (lt_trans h1 h2)))
    (hsum ▸ (archLower (a_hi - a_lo)).add_mem hm1 hm2)

theorem exists_min_of_nonempty {α : Type*} (f : α → G) :
    ∀ (l : List α), l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun b hb => by simp at hb; subst hb; exact le_refl _⟩
  | a :: b :: tl, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := exists_min_of_nonempty f (b :: tl) (List.cons_ne_nil _ _)
    by_cases h : f a ≤ f m
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact le_refl _
      · exact le_trans h (hm_le x hx')
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact le_of_not_ge h
      · exact hm_le x hx'

theorem exists_max_of_nonempty {α : Type*} (f : α → G) :
    ∀ (l : List α), l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f b ≤ f a
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun b hb => by simp at hb; subst hb; exact le_refl _⟩
  | a :: b :: tl, _ => by
    obtain ⟨m, hm_mem, hm_ge⟩ := exists_max_of_nonempty f (b :: tl) (List.cons_ne_nil _ _)
    by_cases h : f m ≤ f a
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact le_refl _
      · exact le_trans (hm_ge x hx') h
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact le_of_not_ge h
      · exact hm_ge x hx'

/-! ### Formula builders for `elimOneG` -/

/-- Exact discrete coset formula `y' - (a + j • step0) ∈ H0` (inside `exJ` binding `H0 = .var 0`). -/
def exactCosetForm {n m : ℕ} (M K : ℕ)
    (centers : List (LinTerm n)) (primeExps : List (ℕ × ℕ))
    (cQueries : List (LinTerm n × ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (ψ1 : OAGForm (n + 1) (m + 1)) (a : LinTerm n) (j : ℤ) : OAGForm n (m + 1) :=
  let basePos : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p E =>
    { sub := .var 0, plusK := none, exp := E + 1, center := a, stepOff := j } ::
      mPrimeItems (primeFactorsPow M) p
  branchZeroModes (modesOf_exact K a j) centers (fun _ => .equivFree (.zero n)) fun zm =>
    solveCongrSys primeExps pQueries cQueries ψ1
      { zeroMode := zm, congrChoice := fun _ _ _ => .div } basePos (fun _ _ => [])

/-- Wide ray formula (`pos = true`: `y' > a`; `pos = false`: `y' < a`) at `H0 = .var 0`. -/
def wideRayForm {n m : ℕ} (M K : ℕ)
    (centers : List (LinTerm n)) (primeExps : List (ℕ × ℕ))
    (cQueries : List (LinTerm n × ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (ψ1 : OAGForm (n + 1) (m + 1)) (a : LinTerm n) (pos : Bool) : OAGForm n (m + 1) :=
  let basePos : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p E =>
    { sub := .var 0, plusK := some E, exp := E, center := a, stepOff := 0 } ::
      mPrimeItems (primeFactorsPow M) p
  branchZeroModes (modesOf_wideRay K a pos) centers (fun _ => .equivFree (.zero n)) fun zm =>
    solveCongrSys primeExps pQueries cQueries ψ1
      { zeroMode := zm, congrChoice := fun _ _ _ => .div } basePos (fun _ _ => [])

/-- Combined ray body (wide OR exact `1 ≤ j ≤ K` signed by `pos`) at `H0 = .var 0`. -/
def rayBodyForm {n m : ℕ} (M K : ℕ)
    (centers : List (LinTerm n)) (primeExps : List (ℕ × ℕ))
    (cQueries : List (LinTerm n × ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (ψ1 : OAGForm (n + 1) (m + 1)) (a : LinTerm n) (pos : Bool) : OAGForm n (m + 1) :=
  let exactList : List (OAGForm n (m + 1)) :=
    (List.range K).map fun i =>
      let j : ℤ := if pos then ((i + 1 : ℕ) : ℤ) else -((i + 1 : ℕ) : ℤ)
      exactCosetForm M K centers primeExps cQueries pQueries ψ1 a j
  .or (wideRayForm M K centers primeExps cQueries pQueries ψ1 a pos)
      (.and (.atom (.isDisc (.var 0))) (OAGForm.bigOr exactList))

/-- Wide middle interval body at `H0 = .var 0 = archLower (a_hi - a_lo)`. -/
def wideMidForm {n m : ℕ} (M K : ℕ)
    (centers : List (LinTerm n)) (primeExps : List (ℕ × ℕ))
    (cQueries : List (LinTerm n × ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (ψ1 : OAGForm (n + 1) (m + 1)) (a_lo a_hi : LinTerm n) : OAGForm n (m + 1) :=
  let basePos : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p E =>
    { sub := .var 0, plusK := some E, exp := E, center := a_lo, stepOff := 0 } ::
      mPrimeItems (primeFactorsPow M) p
  branchZeroModes (modesOf_wideMid K a_lo a_hi) centers (fun _ => .equivFree (.zero n)) fun zm =>
    solveCongrSys primeExps pQueries cQueries ψ1
      { zeroMode := zm, congrChoice := fun _ _ _ => .div } basePos (fun _ _ => [])

/-- Eliminate a single existential group quantifier `∃ y, φ(y, xs, Hs)` from a group-QF formula `φ`. -/
def elimOneG {n m : ℕ} (φ : OAGForm (n + 1) m) : OAGForm n m :=
  let M := φ.lcmCoeff0
  let ψ := φ.scale0 M
  let ψ1 := ψ.shiftS
  let K := ψ.yMaxStep
  let centers : List (LinTerm n) := (.zero n :: ψ.yCenters).dedup
  let cQueries : List (LinTerm n × ℕ × ℕ) := ψ.yCongrQueries.dedup
  let pQueries : List (LinTerm n × ℕ × ℕ × ℕ) := ψ.yPlusModQueries
  let rawPE : List (ℕ × ℕ) :=
    primeFactorsPow M ++
    cQueries.map (fun q => (q.2.1, q.2.2)) ++
    pQueries.map (fun q => (q.2.1, q.2.2.1))
  let primeExps := mergePrimeExps rawPE
  let M_all := primeExpsProd primeExps
  let leForm (u v : LinTerm n) : OAGForm n m :=
    .or (.atom (.lt0 (v.sub u))) (.atom (.eq0 (v.sub u)))
  -- 1. Point cases: y' = a for a ∈ centers
  let pointForms : List (OAGForm n m) :=
    centers.map fun a =>
      .and (OAGForm.bigAnd ((primeFactorsPow M).map fun pe =>
          .atom (.congr a .bot 0 pe.1 pe.2)))
        (ψ.substG0 a)
  -- 2. Lower ray cases: y' < a_hi ≤ c for all c ∈ centers
  let lowerRayForms : List (OAGForm n m) :=
    centers.map fun a_hi =>
      .and (OAGForm.bigAnd (centers.map fun c => leForm a_hi c))
        (.exJ (rayBodyForm M K centers primeExps cQueries pQueries ψ1 a_hi false))
  -- 3. Upper ray cases: c ≤ a_lo < y' for all c ∈ centers
  let upperRayForms : List (OAGForm n m) :=
    centers.map fun a_lo =>
      .and (OAGForm.bigAnd (centers.map fun c => leForm c a_lo))
        (.exJ (rayBodyForm M K centers primeExps cQueries pQueries ψ1 a_lo true))
  -- 4. Adjacent interval cases: a_lo < y' < a_hi with ∀ c ∈ centers, c ≤ a_lo ∨ a_hi ≤ c
  let intervalForms : List (OAGForm n m) :=
    centers.flatMap fun a_lo =>
      centers.map fun a_hi =>
        let d := a_hi.sub a_lo
        let adjGuard : OAGForm n m :=
          .and (.atom (.lt0 d))
            (OAGForm.bigAnd (centers.map fun c => .or (leForm c a_lo) (leForm a_hi c)))
        let ltGap : OAGForm n (m + 1) := .not (.atom (.congrPlus d (.var 0) 2 0))
        let eqGap : OAGForm n (m + 1) :=
          .and (.not (.atom (.congr d (.var 0) 0 2 0))) (.atom (.congrPlus d (.var 0) 2 0))
        let nearLo : OAGForm n m :=
          .exJ (.and ltGap (rayBodyForm M K centers primeExps cQueries pQueries ψ1 a_lo true))
        let nearHi : OAGForm n m :=
          .exJ (.and ltGap (rayBodyForm M K centers primeExps cQueries pQueries ψ1 a_hi false))
        let midDiscLo : List (OAGForm n (m + 1)) :=
          (List.range (2 * K + M_all)).map fun i =>
            let j : ℤ := ((i + 1 : ℕ) : ℤ)
            .and (.and (.atom (.isDisc (.var 0))) (.atom (.discPos d (.var 0) j)))
              (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a_lo j)
        let midDiscHi : List (OAGForm n (m + 1)) :=
          (List.range K).map fun i =>
            let j : ℤ := ((i + 1 : ℕ) : ℤ)
            .and (.and (.atom (.isDisc (.var 0))) (.atom (.discPos d (.var 0) j)))
              (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a_hi (-j))
        let midWide : OAGForm n (m + 1) :=
          .and (.or (.not (.atom (.isDisc (.var 0))))
                    (.atom (.discPos d (.var 0) ((2 * K + M_all + 1 : ℕ) : ℤ))))
            (wideMidForm M K centers primeExps cQueries pQueries ψ1 a_lo a_hi)
        let mid : OAGForm n m :=
          .exJ (.and eqGap (OAGForm.bigOr (midWide :: (midDiscLo ++ midDiscHi))))
        .and adjGuard (.or nearLo (.or nearHi mid))
  OAGForm.bigOr (pointForms ++ lowerRayForms ++ upperRayForms ++ intervalForms)

/-- Eliminate ALL group quantifiers bottom-up from any `OAGForm n m`. -/
def elimAllG : ∀ {n m : ℕ}, OAGForm n m → OAGForm n m
  | _, _, .atom a => .atom a
  | _, _, .falsum => .falsum
  | _, _, .imp φ ψ => .imp (elimAllG φ) (elimAllG ψ)
  | _, _, .exG φ => elimOneG (elimAllG φ)
  | _, _, .exS p φ => .exS p (elimAllG φ)
  | _, _, .exJ φ => .exJ (elimAllG φ)

/-! ### Syntactic validity preservation for `elimOneG` and `elimAllG` -/

theorem exactCosetForm_valid {n m : ℕ} {M : ℕ} (hM : 1 ≤ M) (K : ℕ)
    (centers : List (LinTerm n)) (primeExps : List (ℕ × ℕ))
    (cQueries : List (LinTerm n × ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (ψ1 : OAGForm (n + 1) (m + 1)) (a : LinTerm n) (j : ℤ)
    (hp : ψ1.primesValid) (hc : ψ1.congrPlusModValid)
    (hpe : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hpe_nd : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (hmP : ∀ q ∈ primeFactorsPow M, ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E)
    (hpQ : ∀ q ∈ pQueries, 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2.1 ≤ E)
    (hrem : ∀ q ∈ cQueries, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E) :
    (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a j).isGroupQF = true ∧
    (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a j).primesValid ∧
    (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a j).congrPlusModValid := by
  have hrem_p : ∀ q ∈ cQueries, q.2.1.Prime := fun q hq => by
    obtain ⟨_, E, hE, _⟩ := hrem q hq; exact (hpe (q.2.1, E) hE).1
  have hmP_full : ∀ q ∈ primeFactorsPow M, q.1.Prime ∧ 1 ≤ q.2 ∧ ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E :=
    fun q hq => ⟨((primeFactorsPow_spec hM).1 q hq).1, ((primeFactorsPow_spec hM).1 q hq).2, hmP q hq⟩
  refine ⟨?_, ?_, ?_⟩
  · exact isGroupQF_branchZeroModes _ (fun c gm hgm => (modesOf_exact_valid K a j c gm hgm).1)
      centers _ _ fun _ => isGroupQF_solveCongrSys _ _ _ _ _ _ _
  · exact primesValid_branchZeroModes _ (fun c gm hgm => (modesOf_exact_valid K a j c gm hgm).2.1)
      centers _ _ fun _ => primesValid_solveCongrSys _ _ (fun pe h => (hpe pe h).1) _ _ _ _ _ hp hrem_p
  · exact congrPlusModValid_branchZeroModes _ (fun c gm hgm => (modesOf_exact_valid K a j c gm hgm).2.2)
      centers _ _ fun _ => congrPlusModValid_solveCongrSys _ _ hpe_nd hpQ _ _ _ _ _ hc hrem
        (fun pe hpe_m x hx => by
          rcases List.mem_cons.1 hx with rfl | hm
          · simp [RawCongrItem.Valid]
          · exact (mPrimeItems_valid hmP_full hpe_nd hpe_m x hm).1)
        (fun _ _ _ hz => by simp at hz)

theorem wideRayForm_valid {n m : ℕ} {M : ℕ} (hM : 1 ≤ M) (K : ℕ)
    (centers : List (LinTerm n)) (primeExps : List (ℕ × ℕ))
    (cQueries : List (LinTerm n × ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (ψ1 : OAGForm (n + 1) (m + 1)) (a : LinTerm n) (pos : Bool)
    (hp : ψ1.primesValid) (hc : ψ1.congrPlusModValid)
    (hpe : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hpe_nd : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (hmP : ∀ q ∈ primeFactorsPow M, ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E)
    (hpQ : ∀ q ∈ pQueries, 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2.1 ≤ E)
    (hrem : ∀ q ∈ cQueries, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E) :
    (wideRayForm M K centers primeExps cQueries pQueries ψ1 a pos).isGroupQF = true ∧
    (wideRayForm M K centers primeExps cQueries pQueries ψ1 a pos).primesValid ∧
    (wideRayForm M K centers primeExps cQueries pQueries ψ1 a pos).congrPlusModValid := by
  have hrem_p : ∀ q ∈ cQueries, q.2.1.Prime := fun q hq => by
    obtain ⟨_, E, hE, _⟩ := hrem q hq; exact (hpe (q.2.1, E) hE).1
  have hmP_full : ∀ q ∈ primeFactorsPow M, q.1.Prime ∧ 1 ≤ q.2 ∧ ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E :=
    fun q hq => ⟨((primeFactorsPow_spec hM).1 q hq).1, ((primeFactorsPow_spec hM).1 q hq).2, hmP q hq⟩
  refine ⟨?_, ?_, ?_⟩
  · exact isGroupQF_branchZeroModes _ (fun c gm hgm => (modesOf_wideRay_valid K a pos c gm hgm).1)
      centers _ _ fun _ => isGroupQF_solveCongrSys _ _ _ _ _ _ _
  · exact primesValid_branchZeroModes _ (fun c gm hgm => (modesOf_wideRay_valid K a pos c gm hgm).2.1)
      centers _ _ fun _ => primesValid_solveCongrSys _ _ (fun pe h => (hpe pe h).1) _ _ _ _ _ hp hrem_p
  · exact congrPlusModValid_branchZeroModes _ (fun c gm hgm => (modesOf_wideRay_valid K a pos c gm hgm).2.2)
      centers _ _ fun _ => congrPlusModValid_solveCongrSys _ _ hpe_nd hpQ _ _ _ _ _ hc hrem
        (fun pe hpe_m x hx => by
          rcases List.mem_cons.1 hx with rfl | hm
          · simp [RawCongrItem.Valid, (hpe pe hpe_m).2]
          · exact (mPrimeItems_valid hmP_full hpe_nd hpe_m x hm).1)
        (fun _ _ _ hz => by simp at hz)

theorem rayBodyForm_valid {n m : ℕ} {M : ℕ} (hM : 1 ≤ M) (K : ℕ)
    (centers : List (LinTerm n)) (primeExps : List (ℕ × ℕ))
    (cQueries : List (LinTerm n × ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (ψ1 : OAGForm (n + 1) (m + 1)) (a : LinTerm n) (pos : Bool)
    (hp : ψ1.primesValid) (hc : ψ1.congrPlusModValid)
    (hpe : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hpe_nd : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (hmP : ∀ q ∈ primeFactorsPow M, ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E)
    (hpQ : ∀ q ∈ pQueries, 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2.1 ≤ E)
    (hrem : ∀ q ∈ cQueries, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E) :
    (rayBodyForm M K centers primeExps cQueries pQueries ψ1 a pos).isGroupQF = true ∧
    (rayBodyForm M K centers primeExps cQueries pQueries ψ1 a pos).primesValid ∧
    (rayBodyForm M K centers primeExps cQueries pQueries ψ1 a pos).congrPlusModValid := by
  have hw := wideRayForm_valid hM K centers primeExps cQueries pQueries ψ1 a pos hp hc hpe hpe_nd hmP hpQ hrem
  have hex : ∀ i ∈ List.range K,
      let j : ℤ := if pos then ((i + 1 : ℕ) : ℤ) else -((i + 1 : ℕ) : ℤ)
      (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a j).isGroupQF = true ∧
      (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a j).primesValid ∧
      (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a j).congrPlusModValid :=
    fun i _ => exactCosetForm_valid hM K centers primeExps cQueries pQueries ψ1 a _ hp hc hpe hpe_nd hmP hpQ hrem
  refine ⟨?_, ?_, ?_⟩
  · simp only [rayBodyForm, OAGForm.or, OAGForm.and, OAGForm.not, OAGForm.isGroupQF,
      Bool.and_eq_true, and_true, true_and]
    refine ⟨hw.1, isGroupQF_bigOr _ fun χ hχ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hχ
    exact (hex i hi).1
  · simp only [rayBodyForm, OAGForm.or, OAGForm.and, OAGForm.not, OAGForm.primesValid, OAGAtom.primesValid]
    refine ⟨⟨hw.2.1, trivial⟩, ⟨⟨trivial, ⟨primesValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hχ
    exact (hex i hi).2.1
  · simp only [rayBodyForm, OAGForm.or, OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid,
      OAGAtom.congrPlusModValid]
    refine ⟨⟨hw.2.2, trivial⟩, ⟨⟨trivial, ⟨congrPlusModValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hχ
    exact (hex i hi).2.2

theorem wideMidForm_valid {n m : ℕ} {M : ℕ} (hM : 1 ≤ M) (K : ℕ)
    (centers : List (LinTerm n)) (primeExps : List (ℕ × ℕ))
    (cQueries : List (LinTerm n × ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (ψ1 : OAGForm (n + 1) (m + 1)) (a_lo a_hi : LinTerm n)
    (hp : ψ1.primesValid) (hc : ψ1.congrPlusModValid)
    (hpe : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hpe_nd : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (hmP : ∀ q ∈ primeFactorsPow M, ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E)
    (hpQ : ∀ q ∈ pQueries, 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2.1 ≤ E)
    (hrem : ∀ q ∈ cQueries, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E) :
    (wideMidForm M K centers primeExps cQueries pQueries ψ1 a_lo a_hi).isGroupQF = true ∧
    (wideMidForm M K centers primeExps cQueries pQueries ψ1 a_lo a_hi).primesValid ∧
    (wideMidForm M K centers primeExps cQueries pQueries ψ1 a_lo a_hi).congrPlusModValid := by
  have hrem_p : ∀ q ∈ cQueries, q.2.1.Prime := fun q hq => by
    obtain ⟨_, E, hE, _⟩ := hrem q hq; exact (hpe (q.2.1, E) hE).1
  have hmP_full : ∀ q ∈ primeFactorsPow M, q.1.Prime ∧ 1 ≤ q.2 ∧ ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E :=
    fun q hq => ⟨((primeFactorsPow_spec hM).1 q hq).1, ((primeFactorsPow_spec hM).1 q hq).2, hmP q hq⟩
  refine ⟨?_, ?_, ?_⟩
  · exact isGroupQF_branchZeroModes _ (fun c gm hgm => (modesOf_wideMid_valid K a_lo a_hi c gm hgm).1)
      centers _ _ fun _ => isGroupQF_solveCongrSys _ _ _ _ _ _ _
  · exact primesValid_branchZeroModes _ (fun c gm hgm => (modesOf_wideMid_valid K a_lo a_hi c gm hgm).2.1)
      centers _ _ fun _ => primesValid_solveCongrSys _ _ (fun pe h => (hpe pe h).1) _ _ _ _ _ hp hrem_p
  · exact congrPlusModValid_branchZeroModes _ (fun c gm hgm => (modesOf_wideMid_valid K a_lo a_hi c gm hgm).2.2)
      centers _ _ fun _ => congrPlusModValid_solveCongrSys _ _ hpe_nd hpQ _ _ _ _ _ hc hrem
        (fun pe hpe_m x hx => by
          rcases List.mem_cons.1 hx with rfl | hm
          · simp [RawCongrItem.Valid, (hpe pe hpe_m).2]
          · exact (mPrimeItems_valid hmP_full hpe_nd hpe_m x hm).1)
        (fun _ _ _ hz => by simp at hz)

/-- Helper extracting `primeExps` invariants for `elimOneG`. -/
theorem elimOneG_primeExps_spec {n m : ℕ} (φ : OAGForm (n + 1) m)
    (hp : φ.primesValid) (hc : φ.congrPlusModValid) :
    let M := φ.lcmCoeff0
    let ψ := φ.scale0 M
    let cQueries := ψ.yCongrQueries.dedup
    let pQueries := ψ.yPlusModQueries
    let rawPE := primeFactorsPow M ++ cQueries.map (fun q => (q.2.1, q.2.2)) ++
      pQueries.map (fun q => (q.2.1, q.2.2.1))
    let primeExps := mergePrimeExps rawPE
    (∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2) ∧
    primeExps.Pairwise (fun a b => a.1 ≠ b.1) ∧
    (∀ q ∈ primeFactorsPow M, ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E) ∧
    (∀ q ∈ cQueries, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E) ∧
    (∀ q ∈ pQueries, 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2.1 ≤ E) := by
  intro M ψ cQueries pQueries rawPE primeExps
  have hM : 1 ≤ M := φ.lcmCoeff0_pos
  have hψp : ψ.primesValid := φ.primesValid_scale0 M hp
  have hψc : ψ.congrPlusModValid := φ.congrPlusModValid_scale0 M hc
  have hms := mergePrimeExps_spec rawPE
  have hraw : ∀ pe ∈ rawPE, pe.1.Prime ∧ 1 ≤ pe.2 := by
    intro pe hpe
    simp only [rawPE, List.mem_append, List.mem_map] at hpe
    rcases hpe with (h1 | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact (primeFactorsPow_spec hM).1 pe h1
    · exact ψ.yCongrQueries_valid hψp q (List.mem_dedup.1 hq)
    · have ⟨h1, h2, h3, _⟩ := ψ.yPlusModQueries_valid hψp hψc q hq
      exact ⟨h1, le_trans h2 h3⟩
  refine ⟨?_, hms.1, ?_, ?_, ?_⟩
  · intro pe hpe
    obtain ⟨pe', hpe'_mem, hp_eq, he_eq⟩ := hms.2.2.2.2 pe hpe
    rw [hp_eq, he_eq]; exact hraw pe' hpe'_mem
  · intro q hq
    exact hms.2.2.1 q (by simp [rawPE, hq])
  · intro q hq
    have hv := ψ.yCongrQueries_valid hψp q (List.mem_dedup.1 hq)
    exact ⟨hv.2, hms.2.2.1 (q.2.1, q.2.2) (by simp only [rawPE, List.mem_append, List.mem_map]; left; right; exact ⟨q, hq, rfl⟩)⟩
  · intro q hq
    have ⟨_, h2, h3, _⟩ := ψ.yPlusModQueries_valid hψp hψc q hq
    exact ⟨h2, h3, hms.2.2.1 (q.2.1, q.2.2.1) (by simp only [rawPE, List.mem_append, List.mem_map]; right; exact ⟨q, hq, rfl⟩)⟩

theorem elimOneG_valid {n m : ℕ} (φ : OAGForm (n + 1) m)
    (hqf : φ.isGroupQF = true) (hp : φ.primesValid) (hc : φ.congrPlusModValid) :
    (elimOneG φ).isGroupQF = true ∧ (elimOneG φ).primesValid ∧ (elimOneG φ).congrPlusModValid := by
  let M := φ.lcmCoeff0
  let ψ := φ.scale0 M
  let ψ1 := ψ.shiftS
  have hM : 1 ≤ M := φ.lcmCoeff0_pos
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hψp : ψ.primesValid := φ.primesValid_scale0 M hp
  have hψc : ψ.congrPlusModValid := φ.congrPlusModValid_scale0 M hc
  have hψ1qf : ψ1.isGroupQF = true := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.isGroupQF_shiftSAt]; exact hψqf
  have hψ1p : ψ1.primesValid := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.primesValid_shiftSAt]; exact hψp
  have hψ1c : ψ1.congrPlusModValid := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.congrPlusModValid_shiftSAt]; exact hψc
  obtain ⟨hpe_p, hpe_nd, hmP, hrem_spec, hpQ⟩ := elimOneG_primeExps_spec φ hp hc
  have hrb := fun a pos => rayBodyForm_valid hM ψ.yMaxStep (.zero n :: ψ.yCenters).dedup
    (mergePrimeExps (primeFactorsPow M ++ ψ.yCongrQueries.dedup.map (fun q => (q.2.1, q.2.2)) ++
      ψ.yPlusModQueries.map (fun q => (q.2.1, q.2.2.1))))
    ψ.yCongrQueries.dedup ψ.yPlusModQueries ψ1 a pos hψ1p hψ1c hpe_p hpe_nd hmP hpQ hrem_spec
  have hwm := fun a_lo a_hi => wideMidForm_valid hM ψ.yMaxStep (.zero n :: ψ.yCenters).dedup
    (mergePrimeExps (primeFactorsPow M ++ ψ.yCongrQueries.dedup.map (fun q => (q.2.1, q.2.2)) ++
      ψ.yPlusModQueries.map (fun q => (q.2.1, q.2.2.1))))
    ψ.yCongrQueries.dedup ψ.yPlusModQueries ψ1 a_lo a_hi hψ1p hψ1c hpe_p hpe_nd hmP hpQ hrem_spec
  have hec := fun a j => exactCosetForm_valid hM ψ.yMaxStep (.zero n :: ψ.yCenters).dedup
    (mergePrimeExps (primeFactorsPow M ++ ψ.yCongrQueries.dedup.map (fun q => (q.2.1, q.2.2)) ++
      ψ.yPlusModQueries.map (fun q => (q.2.1, q.2.2.1))))
    ψ.yCongrQueries.dedup ψ.yPlusModQueries ψ1 a j hψ1p hψ1c hpe_p hpe_nd hmP hpQ hrem_spec
  have hle_valid : ∀ u v : LinTerm n,
      (OAGForm.or (.atom (.lt0 (v.sub u))) (.atom (.eq0 (v.sub u))) : OAGForm n m).isGroupQF = true ∧
      (OAGForm.or (.atom (.lt0 (v.sub u))) (.atom (.eq0 (v.sub u))) : OAGForm n m).primesValid ∧
      (OAGForm.or (.atom (.lt0 (v.sub u))) (.atom (.eq0 (v.sub u))) : OAGForm n m).congrPlusModValid := by
    intro u v; simp [OAGForm.or, OAGForm.not, OAGForm.isGroupQF, OAGForm.primesValid,
      OAGForm.congrPlusModValid, OAGAtom.primesValid, OAGAtom.congrPlusModValid]
  refine ⟨isGroupQF_bigOr _ fun χ hχ => ?_, primesValid_bigOr _ fun χ hχ => ?_,
    congrPlusModValid_bigOr _ fun χ hχ => ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hχ
    rcases hχ with (((⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨a_lo, _, a_hi, _, rfl⟩)
    · simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true, and_true, true_and]
      exact ⟨isGroupQF_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl,
        by rw [OAGForm.isGroupQF_substG0]; exact hψqf⟩
    · simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true, and_true, true_and]
      exact ⟨isGroupQF_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact (hle_valid _ _).1,
        (hrb a false).1⟩
    · simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true, and_true, true_and]
      exact ⟨isGroupQF_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact (hle_valid _ _).1,
        (hrb a true).1⟩
    · simp only [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true, and_true, true_and]
      refine ⟨isGroupQF_bigAnd _ fun _ h => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
          simp [OAGForm.or, OAGForm.not, OAGForm.isGroupQF],
        (hrb a_lo true).1, (hrb a_hi false).1,
        isGroupQF_bigOr _ fun η hη => ?_⟩
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hη
      rcases hη with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp only [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true, and_true, true_and]
        exact (hwm a_lo a_hi).1
      · simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true, and_true, true_and]
        exact (hec a_lo _).1
      · simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true, and_true, true_and]
        exact (hec a_hi _).1
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hχ
    rcases hχ with (((⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨a_lo, _, a_hi, _, rfl⟩)
    · simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid]
      refine ⟨⟨primesValid_bigAnd _ fun _ h => ?_, ⟨?_, trivial⟩⟩, trivial⟩
      · obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 h
        simp only [OAGForm.primesValid, OAGAtom.primesValid]
        exact fun _ => ((primeFactorsPow_spec hM).1 pe hpe).1
      · exact (OAGForm.primesValid_substG0 a ψ hψqf).2 hψp
    · simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid]
      exact ⟨⟨primesValid_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact (hle_valid _ _).2.1,
        ⟨(hrb a false).2.1, trivial⟩⟩, trivial⟩
    · simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid]
      exact ⟨⟨primesValid_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact (hle_valid _ _).2.1,
        ⟨(hrb a true).2.1, trivial⟩⟩, trivial⟩
    · simp only [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.primesValid, OAGAtom.primesValid,
        and_true, true_and, ne_eq, not_true_eq_false, IsEmpty.forall_iff]
      refine ⟨primesValid_bigAnd _ fun _ h => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
          simp [OAGForm.or, OAGForm.not, OAGForm.primesValid, OAGAtom.primesValid],
        (hrb a_lo true).2.1, (hrb a_hi false).2.1,
        primesValid_bigOr _ fun η hη => ?_⟩
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hη
      rcases hη with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp only [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.primesValid, OAGAtom.primesValid, and_true, true_and]
        exact (hwm a_lo a_hi).2.1
      · simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid, OAGAtom.primesValid, and_true, true_and]
        exact (hec a_lo _).2.1
      · simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid, OAGAtom.primesValid, and_true, true_and]
        exact (hec a_hi _).2.1
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hχ
    rcases hχ with (((⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨a_lo, _, a_hi, _, rfl⟩)
    · simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
      refine ⟨⟨congrPlusModValid_bigAnd _ fun _ h => ?_, ⟨?_, trivial⟩⟩, trivial⟩
      · obtain ⟨pe, _, rfl⟩ := List.mem_map.1 h; trivial
      · exact (OAGForm.congrPlusModValid_substG0 a ψ hψqf).2 hψc
    · simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
      exact ⟨⟨congrPlusModValid_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact (hle_valid _ _).2.2,
        ⟨(hrb a false).2.2, trivial⟩⟩, trivial⟩
    · simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
      exact ⟨⟨congrPlusModValid_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact (hle_valid _ _).2.2,
        ⟨(hrb a true).2.2, trivial⟩⟩, trivial⟩
    · simp only [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid,
        and_true, true_and]
      refine ⟨congrPlusModValid_bigAnd _ fun _ h => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
          simp [OAGForm.or, OAGForm.not, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid],
        (hrb a_lo true).2.2, (hrb a_hi false).2.2,
        congrPlusModValid_bigOr _ fun η hη => ?_⟩
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hη
      rcases hη with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp only [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, and_true, true_and]
        exact (hwm a_lo a_hi).2.2
      · simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, and_true, true_and]
        exact (hec a_lo _).2.2
      · simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, and_true, true_and]
        exact (hec a_hi _).2.2

theorem elimAllG_valid :
    ∀ {n m : ℕ} (φ : OAGForm n m), φ.primesValid → φ.congrPlusModValid →
      (elimAllG φ).isGroupQF = true ∧ (elimAllG φ).primesValid ∧ (elimAllG φ).congrPlusModValid
  | _, _, .atom a, hp, hc => ⟨rfl, hp, hc⟩
  | _, _, .falsum, _, _ => ⟨rfl, trivial, trivial⟩
  | _, _, .imp φ ψ, hp, hc => by
    have h1 := elimAllG_valid φ hp.1 hc.1
    have h2 := elimAllG_valid ψ hp.2 hc.2
    exact ⟨by simp [elimAllG, OAGForm.isGroupQF, h1.1, h2.1], ⟨h1.2.1, h2.2.1⟩, ⟨h1.2.2, h2.2.2⟩⟩
  | _, _, .exG φ, hp, hc => by
    have h1 := elimAllG_valid φ hp hc
    exact elimOneG_valid (elimAllG φ) h1.1 h1.2.1 h1.2.2
  | _, _, .exS p φ, hp, hc => by
    have h1 := elimAllG_valid φ hp.2 hc
    exact ⟨h1.1, ⟨hp.1, h1.2.1⟩, h1.2.2⟩
  | _, _, .exJ φ, hp, hc => by
    have h1 := elimAllG_valid φ hp hc
    exact ⟨h1.1, h1.2.1, h1.2.2⟩

/-! ### Semantic characterization of `exactCosetForm`, `wideRayForm`, `rayBodyForm`, `wideMidForm` -/

/-- Semantic characterization of `exactCosetForm` given `IsStep H0 step0` and `j ≠ 0`. -/
theorem realize_exactCosetForm {n m : ℕ} (φ : OAGForm (n + 1) m)
    (hqf : φ.isGroupQF = true) (hp : φ.primesValid) (hc : φ.congrPlusModValid)
    (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G)
    {step0 : G} (hstep0 : IsStep H0 step0)
    (a : LinTerm n) {j : ℤ} (hj : j ≠ 0)
    (hnot_zero : ∀ c ∈ (.zero n :: (φ.scale0 φ.lcmCoeff0).yCenters).dedup,
      a.eval xs - c.eval xs + j • step0 ∉ H0) :
    let M := φ.lcmCoeff0
    let ψ := φ.scale0 M
    let ψ1 := ψ.shiftS
    let K := ψ.yMaxStep
    let centers := (.zero n :: ψ.yCenters).dedup
    let cQueries := ψ.yCongrQueries.dedup
    let pQueries := ψ.yPlusModQueries
    let rawPE := primeFactorsPow M ++ cQueries.map (fun q => (q.2.1, q.2.2)) ++
      pQueries.map (fun q => (q.2.1, q.2.2.1))
    let primeExps := mergePrimeExps rawPE
    (exactCosetForm M K centers primeExps cQueries pQueries ψ1 a j).Realize xs (Fin.cons H0 Hs) ↔
    ∃ y' : G, (y' - (a.eval xs + j • step0) ∈ H0 ∧ ∃ z : G, y' = M • z) ∧
      ψ.Realize (Fin.cons y' xs) Hs := by
  intro M ψ ψ1 K centers cQueries pQueries rawPE primeExps
  have hM : 1 ≤ M := φ.lcmCoeff0_pos
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hψu : ψ.headUnit := φ.headUnit_scale0 M
  have hψp : ψ.primesValid := φ.primesValid_scale0 M hp
  have hψc : ψ.congrPlusModValid := φ.congrPlusModValid_scale0 M hc
  have hψ1qf : ψ1.isGroupQF = true := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.isGroupQF_shiftSAt]; exact hψqf
  have hψ1u : ψ1.headUnit := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.headUnit_shiftSAt]; exact hψu
  have hψ1p : ψ1.primesValid := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.primesValid_shiftSAt]; exact hψp
  have hψ1c : ψ1.congrPlusModValid := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.congrPlusModValid_shiftSAt]; exact hψc
  have hψ1K : ψ1.yMaxStep ≤ K := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.yMaxStep_shiftSAt]
  obtain ⟨hpe_p, hpe_nd, hmP, hrem, hpQ⟩ := elimOneG_primeExps_spec φ hp hc
  have hmP_full : ∀ q ∈ primeFactorsPow M, q.1.Prime ∧ 1 ≤ q.2 ∧ ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E :=
    fun q hq => ⟨((primeFactorsPow_spec hM).1 q hq).1, ((primeFactorsPow_spec hM).1 q hq).2, hmP q hq⟩
  let P_geom : G → Prop := fun y' => y' - (a.eval xs + j • step0) ∈ H0 ∧ ∃ z : G, y' = M • z
  let basePos : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p E =>
    { sub := .var 0, plusK := none, exp := E + 1, center := a, stepOff := j } ::
      mPrimeItems (primeFactorsPow M) p
  have hspec := fun c hc_mem =>
    modesOf_exact_spec (m := m) K xs H0 Hs hstep0 a hj c P_geom (fun y hy => hy.1) (hnot_zero c hc_mem)
  dsimp only [exactCosetForm]
  refine realize_branchZeroModes K xs (Fin.cons H0 Hs) P_geom _ _ centers _ _
    (fun c hc_mem => (hspec c hc_mem).1)
    (fun c hc_mem gm hgm hguard y hy => (hspec c hc_mem).2 gm hgm hguard y hy)
    (fun zm _ hzm => ?_)
  have hsolve := realize_solveCongrSys primeExps pQueries hpe_p hpe_nd hpQ K xs P_geom
    cQueries (Fin.cons H0 Hs) ψ1 ⟨zm, fun _ _ _ => .div⟩ basePos basePos (fun _ _ => [])
    hψ1qf hψ1u hψ1p hψ1c hψ1K (List.nodup_dedup _) hrem
    (fun q hq => Or.inl (List.mem_dedup.2 (by dsimp only [ψ1] at hq; rwa [OAGForm.shiftS, OAGForm.yCongrQueries_shiftSAt] at hq)))
    (fun q hq => by
      dsimp only [ψ1] at hq; rw [OAGForm.shiftS, OAGForm.yPlusModQueries_shiftSAt] at hq
      exact Or.inl (List.mem_dedup.2 (ψ.yPlusModQueries_valid hψp hψc q hq).2.2.2))
    (fun q hq => by dsimp only [ψ1] at hq; rwa [OAGForm.shiftS, OAGForm.yPlusModQueries_shiftSAt] at hq)
    (fun _ _ _ hx => hx)
    (fun pe hpe x hx => by
      refine ⟨?_, fun hnot => absurd hx hnot⟩
      rcases List.mem_cons.1 hx with rfl | hm
      · simp [RawCongrItem.Valid]
      · exact (mPrimeItems_valid hmP_full hpe_nd hpe x hm).1)
    (fun _ _ _ hz => by simp at hz)
    (fun pe hpe x hx hne => by
      rcases List.mem_cons.1 hx with rfl | hm
      · exact ⟨step0, hstep0⟩
      · exact absurd (mPrimeItems_valid hmP_full hpe_nd hpe x hm).2.2 hne)
    (fun _ _ _ hz => by simp at hz)
    (fun y hy c hc_mem => by
      dsimp only [ψ1] at hc_mem; rw [OAGForm.shiftS, OAGForm.yCenters_shiftSAt] at hc_mem
      exact hzm c (List.mem_dedup.2 (List.mem_cons_of_mem _ hc_mem)) y hy)
    (fun y hy pe hpe x hx => by
      rcases List.mem_cons.1 hx with rfl | hm
      · unfold RawCongrItem.Holds
        simp only [Nat.not_succ_le_self, ↓reduceIte, SubTerm.eval, Fin.cons_zero, hj, sup_bot_eq]
        exact ⟨step0, hstep0, hy.1⟩
      · exact (mPrimeItems_holds_iff hM hmP hpe_nd xs (Fin.cons H0 Hs) y).2 hy.2 pe hpe x hm)
    (combine_exact hM hpe_p hpe_nd hmP xs H0 Hs hstep0 a hj)
  rw [hsolve]
  constructor
  · rintro ⟨y', hy', _, hψ1_real⟩
    exact ⟨y', hy', (OAGForm.realize_shiftS (Fin.cons y' xs) H0 Hs ψ).1 hψ1_real⟩
  · rintro ⟨y', hy', hψ_real⟩
    refine ⟨y', hy', fun pe hpe => ⟨fun x hx => ?_, fun _ hz => by simp at hz⟩,
      (OAGForm.realize_shiftS (Fin.cons y' xs) H0 Hs ψ).2 hψ_real⟩
    rcases List.mem_cons.1 hx with rfl | hm
    · unfold RawCongrItem.Holds
      simp only [Nat.not_succ_le_self, ↓reduceIte, SubTerm.eval, Fin.cons_zero, hj, sup_bot_eq]
      exact ⟨step0, hstep0, hy'.1⟩
    · exact (mPrimeItems_holds_iff hM hmP hpe_nd xs (Fin.cons H0 Hs) y').2 hy'.2 pe hpe x hm

/-- Semantic characterization of `wideRayForm` for a jump `H0` (`IsJump H0`). -/
theorem realize_wideRayForm {n m : ℕ} (φ : OAGForm (n + 1) m)
    (hqf : φ.isGroupQF = true) (hp : φ.primesValid) (hc : φ.congrPlusModValid)
    (xs : Fin n → G) (H0 : CSub G) (hJ : IsJump H0) (Hs : Fin m → CSub G)
    (a : LinTerm n) (pos : Bool)
    (hside : ∀ c ∈ (.zero n :: (φ.scale0 φ.lcmCoeff0).yCenters).dedup,
      (∀ H' : CSub G, H0 < H' → (if pos then a.eval xs - c.eval xs else c.eval xs - a.eval xs) ∈ H') →
      if pos then 0 ≤ a.eval xs - c.eval xs else a.eval xs - c.eval xs ≤ 0) :
    let M := φ.lcmCoeff0
    let ψ := φ.scale0 M
    let ψ1 := ψ.shiftS
    let K := ψ.yMaxStep
    let centers := (.zero n :: ψ.yCenters).dedup
    let cQueries := ψ.yCongrQueries.dedup
    let pQueries := ψ.yPlusModQueries
    let rawPE := primeFactorsPow M ++ cQueries.map (fun q => (q.2.1, q.2.2)) ++
      pQueries.map (fun q => (q.2.1, q.2.2.1))
    let primeExps := mergePrimeExps rawPE
    (wideRayForm M K centers primeExps cQueries pQueries ψ1 a pos).Realize xs (Fin.cons H0 Hs) ↔
    ∃ y' : G, ((y' - a.eval xs ≠ 0) ∧ archLower (y' - a.eval xs) = H0 ∧
        (pos = true ↔ 0 < y' - a.eval xs) ∧
        (∀ step0 : G, IsStep H0 step0 →
          if pos then 0 < (y' - a.eval xs) - (K : ℤ) • step0 ∧ (y' - a.eval xs) - (K : ℤ) • step0 ∉ H0
          else 0 < (a.eval xs - y') - (K : ℤ) • step0 ∧ (a.eval xs - y') - (K : ℤ) • step0 ∉ H0) ∧
        ∃ z : G, y' = M • z) ∧
      ψ.Realize (Fin.cons y' xs) Hs := by
  intro M ψ ψ1 K centers cQueries pQueries rawPE primeExps
  have hM : 1 ≤ M := φ.lcmCoeff0_pos
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hψu : ψ.headUnit := φ.headUnit_scale0 M
  have hψp : ψ.primesValid := φ.primesValid_scale0 M hp
  have hψc : ψ.congrPlusModValid := φ.congrPlusModValid_scale0 M hc
  have hψ1qf : ψ1.isGroupQF = true := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.isGroupQF_shiftSAt]; exact hψqf
  have hψ1u : ψ1.headUnit := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.headUnit_shiftSAt]; exact hψu
  have hψ1p : ψ1.primesValid := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.primesValid_shiftSAt]; exact hψp
  have hψ1c : ψ1.congrPlusModValid := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.congrPlusModValid_shiftSAt]; exact hψc
  have hψ1K : ψ1.yMaxStep ≤ K := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.yMaxStep_shiftSAt]
  obtain ⟨hpe_p, hpe_nd, hmP, hrem, hpQ⟩ := elimOneG_primeExps_spec φ hp hc
  have hmP_full : ∀ q ∈ primeFactorsPow M, q.1.Prime ∧ 1 ≤ q.2 ∧ ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E :=
    fun q hq => ⟨((primeFactorsPow_spec hM).1 q hq).1, ((primeFactorsPow_spec hM).1 q hq).2, hmP q hq⟩
  let P_raw : G → Prop := fun y' =>
    (y' - a.eval xs ≠ 0) ∧ archLower (y' - a.eval xs) = H0 ∧
    (pos = true ↔ 0 < y' - a.eval xs) ∧
    (∀ step0 : G, IsStep H0 step0 →
      if pos then 0 < (y' - a.eval xs) - (K : ℤ) • step0 ∧ (y' - a.eval xs) - (K : ℤ) • step0 ∉ H0
      else 0 < (a.eval xs - y') - (K : ℤ) • step0 ∧ (a.eval xs - y') - (K : ℤ) • step0 ∉ H0)
  let P_geom : G → Prop := fun y' => P_raw y' ∧ ∃ z : G, y' = M • z
  let basePos : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p E =>
    { sub := .var 0, plusK := some E, exp := E, center := a, stepOff := 0 } ::
      mPrimeItems (primeFactorsPow M) p
  have hM_all : 1 ≤ primeExpsProd primeExps := primeExpsProd_pos hpe_p
  have hwitness : ∀ r : G,
      (∀ H' : CSub G, H0 < H' → ∃ h ∈ H', ∃ g : G, r - a.eval xs = h + (primeExpsProd primeExps) • g) →
      ∃ y : G, P_raw y ∧ ∃ g : G, y - r = (primeExpsProd primeExps) • g := by
    intro r hr
    cases pos with
    | true =>
      obtain ⟨y, hy_gt, hy_L, hy_disc, g, hyg⟩ :=
        exists_in_upper_ray_of_jump (a := a.eval xs) (r := r) hJ K hM_all hr
      exact ⟨y, ⟨ne_of_gt (sub_pos.2 hy_gt), hy_L, by simp [sub_pos.2 hy_gt],
        fun st hst => by simp only [↓reduceIte]; exact hy_disc st hst⟩, g, hyg⟩
    | false =>
      obtain ⟨y, hy_lt, hy_L, hy_disc, g, hyg⟩ :=
        exists_in_lower_ray_of_jump (a := a.eval xs) (r := r) hJ K hM_all hr
      have harch : archLower (y - a.eval xs) = H0 := by
        have : y - a.eval xs = -(a.eval xs - y) := by abel
        rw [this, archLower_neg']; exact hy_L
      exact ⟨y, ⟨ne_of_lt (sub_neg.2 hy_lt), harch,
        by simp [not_lt_of_ge (sub_nonpos.2 (le_of_lt hy_lt))],
        fun st hst => by simp only [Bool.false_eq_true, ↓reduceIte]; exact hy_disc st hst⟩, g, hyg⟩
  dsimp only [wideRayForm]
  refine realize_branchZeroModes K xs (Fin.cons H0 Hs) P_geom _ _ centers _ _
    (fun c hc_mem => (modesOf_wideRay_spec K xs H0 Hs a pos c P_geom (fun y hy => hy.1) (hside c hc_mem)).1)
    (fun c hc_mem => (modesOf_wideRay_spec K xs H0 Hs a pos c P_geom (fun y hy => hy.1) (hside c hc_mem)).2)
    (fun zm _ hzm => ?_)
  have hsolve := realize_solveCongrSys primeExps pQueries hpe_p hpe_nd hpQ K xs P_geom
    cQueries (Fin.cons H0 Hs) ψ1 ⟨zm, fun _ _ _ => .div⟩ basePos basePos (fun _ _ => [])
    hψ1qf hψ1u hψ1p hψ1c hψ1K (List.nodup_dedup _) hrem
    (fun q hq => Or.inl (List.mem_dedup.2 (by dsimp only [ψ1] at hq; rwa [OAGForm.shiftS, OAGForm.yCongrQueries_shiftSAt] at hq)))
    (fun q hq => by
      dsimp only [ψ1] at hq; rw [OAGForm.shiftS, OAGForm.yPlusModQueries_shiftSAt] at hq
      exact Or.inl (List.mem_dedup.2 (ψ.yPlusModQueries_valid hψp hψc q hq).2.2.2))
    (fun q hq => by dsimp only [ψ1] at hq; rwa [OAGForm.shiftS, OAGForm.yPlusModQueries_shiftSAt] at hq)
    (fun _ _ _ hx => hx)
    (fun pe hpe x hx => by
      refine ⟨?_, fun hnot => absurd hx hnot⟩
      rcases List.mem_cons.1 hx with rfl | hm
      · simp [RawCongrItem.Valid, (hpe_p pe hpe).2]
      · exact (mPrimeItems_valid hmP_full hpe_nd hpe x hm).1)
    (fun _ _ _ hz => by simp at hz)
    (fun pe hpe x hx hne => by
      rcases List.mem_cons.1 hx with rfl | hm
      · exact absurd rfl hne
      · exact absurd (mPrimeItems_valid hmP_full hpe_nd hpe x hm).2.2 hne)
    (fun _ _ _ hz => by simp at hz)
    (fun y hy c hc_mem => by
      dsimp only [ψ1] at hc_mem; rw [OAGForm.shiftS, OAGForm.yCenters_shiftSAt] at hc_mem
      exact hzm c (List.mem_dedup.2 (List.mem_cons_of_mem _ hc_mem)) y hy)
    (fun y hy pe hpe x hx => by
      rcases List.mem_cons.1 hx with rfl | hm
      · unfold RawCongrItem.Holds
        simp only [le_refl, ↓reduceIte, SubTerm.eval, Fin.cons_zero]
        refine AddSubgroup.mem_sup_left ((mem_PlusSub_of_pos (hpe_p pe hpe).2).2 fun H' hH' => ?_)
        exact ⟨y - a.eval xs, (mem_csub_iff_archLower_lt hy.1.1 H').2 (hy.1.2.1 ▸ hH'), 0, by simp⟩
      · exact (mPrimeItems_holds_iff hM hmP hpe_nd xs (Fin.cons H0 Hs) y).2 hy.2 pe hpe x hm)
    (combine_wide hM hpe_p hpe_nd hmP xs H0 Hs a P_raw hwitness)
  rw [hsolve]
  constructor
  · rintro ⟨y', hy', _, hψ1_real⟩
    exact ⟨y', ⟨hy'.1.1, hy'.1.2.1, hy'.1.2.2.1, hy'.1.2.2.2, hy'.2⟩,
      (OAGForm.realize_shiftS (Fin.cons y' xs) H0 Hs ψ).1 hψ1_real⟩
  · rintro ⟨y', ⟨hne, harch, hpos, hwide, hM_y⟩, hψ_real⟩
    refine ⟨y', ⟨⟨hne, harch, hpos, hwide⟩, hM_y⟩, fun pe hpe => ⟨fun x hx => ?_, fun _ hz => by simp at hz⟩,
      (OAGForm.realize_shiftS (Fin.cons y' xs) H0 Hs ψ).2 hψ_real⟩
    rcases List.mem_cons.1 hx with rfl | hm
    · unfold RawCongrItem.Holds
      simp only [le_refl, ↓reduceIte, SubTerm.eval, Fin.cons_zero]
      refine AddSubgroup.mem_sup_left ((mem_PlusSub_of_pos (hpe_p pe hpe).2).2 fun H' hH' => ?_)
      exact ⟨y' - a.eval xs, (mem_csub_iff_archLower_lt hne H').2 (harch ▸ hH'), 0, by simp⟩
    · exact (mPrimeItems_holds_iff hM hmP hpe_nd xs (Fin.cons H0 Hs) y').2 hM_y pe hpe x hm

/-- Semantic characterization of `rayBodyForm` for a jump `H0`. -/
theorem realize_rayBodyForm {n m : ℕ} (φ : OAGForm (n + 1) m)
    (hqf : φ.isGroupQF = true) (hp : φ.primesValid) (hc : φ.congrPlusModValid)
    (xs : Fin n → G) (H0 : CSub G) (hJ : IsJump H0) (Hs : Fin m → CSub G)
    (a : LinTerm n) (pos : Bool)
    (hside : ∀ c ∈ (.zero n :: (φ.scale0 φ.lcmCoeff0).yCenters).dedup,
      (∀ H' : CSub G, H0 < H' → (if pos then a.eval xs - c.eval xs else c.eval xs - a.eval xs) ∈ H') →
      if pos then 0 ≤ a.eval xs - c.eval xs else a.eval xs - c.eval xs ≤ 0) :
    let M := φ.lcmCoeff0
    let ψ := φ.scale0 M
    let ψ1 := ψ.shiftS
    let K := ψ.yMaxStep
    let centers := (.zero n :: ψ.yCenters).dedup
    let cQueries := ψ.yCongrQueries.dedup
    let pQueries := ψ.yPlusModQueries
    let rawPE := primeFactorsPow M ++ cQueries.map (fun q => (q.2.1, q.2.2)) ++
      pQueries.map (fun q => (q.2.1, q.2.2.1))
    let primeExps := mergePrimeExps rawPE
    (rayBodyForm M K centers primeExps cQueries pQueries ψ1 a pos).Realize xs (Fin.cons H0 Hs) ↔
    ∃ y' : G, (y' - a.eval xs ≠ 0) ∧ archLower (y' - a.eval xs) = H0 ∧
      (pos = true ↔ 0 < y' - a.eval xs) ∧ (∃ z : G, y' = M • z) ∧
      ψ.Realize (Fin.cons y' xs) Hs := by
  intro M ψ ψ1 K centers cQueries pQueries rawPE primeExps
  have hnot_zero_of_side : ∀ {step0 : G} (_ : IsStep H0 step0) {j : ℤ}
      (_ : if pos then 0 < j else j < 0),
      ∀ c ∈ centers, a.eval xs - c.eval xs + j • step0 ∉ H0 := by
    intro step0 hstep0 j hjs c hc_mem hmem
    have hplus : ∀ H' : CSub G, H0 < H' →
        (if pos then a.eval xs - c.eval xs else c.eval xs - a.eval xs) ∈ H' := by
      intro H' hH'
      have hstH' : j • step0 ∈ H' := H'.zsmul_mem (step_mem_of_lt hstep0 hH') j
      have hac : a.eval xs - c.eval xs ∈ H' := by
        have : a.eval xs - c.eval xs = (a.eval xs - c.eval xs + j • step0) - j • step0 := by abel
        rw [this]; exact H'.sub_mem (le_of_lt hH' _ hmem) hstH'
      cases pos with
      | true => exact hac
      | false => simpa [neg_sub] using H'.neg_mem hac
    have hs := hside c hc_mem hplus
    cases pos with
    | true =>
      simp only [↓reduceIte] at hjs hs
      have hpos_j : 0 < j • step0 := zsmul_pos hstep0.1 hjs
      have hle_j : j • step0 ≤ a.eval xs - c.eval xs + j • step0 := le_add_of_nonneg_left hs
      exact absurd ((zsmul_step_mem_iff hstep0 _).1 (H0.convex' (le_of_lt hpos_j) hle_j hmem)) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hjs hs
      have hpos_j : 0 < (-j) • step0 := zsmul_pos hstep0.1 (by omega)
      have hle_j : (-j) • step0 ≤ -(a.eval xs - c.eval xs + j • step0) := by
        have : -(a.eval xs - c.eval xs + j • step0) - (-j) • step0 = -(a.eval xs - c.eval xs) := by
          rw [neg_zsmul]; abel
        exact le_of_sub_nonneg (this ▸ neg_nonneg.2 hs)
      exact absurd ((zsmul_step_mem_iff hstep0 _).1 (H0.convex' (le_of_lt hpos_j) hle_j (H0.neg_mem hmem))) (by omega)
  simp only [rayBodyForm, OAGForm.realize_or, OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize,
    SubTerm.eval, Fin.cons_zero, OAGForm.realize_bigOr]
  have hwr := realize_wideRayForm φ hqf hp hc xs H0 hJ Hs a pos hside
  dsimp only at hwr; rw [hwr]
  constructor
  · rintro (⟨y', ⟨hne, harch, hpos, _, hM_y⟩, hψ⟩ | ⟨⟨step0, hstep0⟩, χ, hχ, hχ_real⟩)
    · exact ⟨y', hne, harch, hpos, hM_y, hψ⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hχ
      let j : ℤ := if pos then ((i + 1 : ℕ) : ℤ) else -((i + 1 : ℕ) : ℤ)
      have hj : j ≠ 0 := by cases pos <;> dsimp [j] <;> omega
      have hjs : if pos then 0 < j else j < 0 := by cases pos <;> dsimp [j] <;> simp <;> omega
      have hec := realize_exactCosetForm φ hqf hp hc xs H0 Hs hstep0 a hj (hnot_zero_of_side hstep0 hjs)
      dsimp only at hec; rw [hec] at hχ_real
      obtain ⟨y', ⟨hyH, hM_y⟩, hψ⟩ := hχ_real
      have hdiff : (y' - a.eval xs) - j • step0 ∈ H0 := by
        have : (y' - a.eval xs) - j • step0 = y' - (a.eval xs + j • step0) := by abel
        rwa [this]
      have hne : y' - a.eval xs ≠ 0 := (eq_archLower_of_step_congr0 hj ⟨step0, hstep0, hdiff⟩).1
      have harch : archLower (y' - a.eval xs) = H0 := (eq_archLower_of_step_congr0 hj ⟨step0, hstep0, hdiff⟩).2.symm
      have hj_not : j • step0 ∉ H0 := by rw [zsmul_step_mem_iff hstep0]; exact hj
      have hpos : pos = true ↔ 0 < y' - a.eval xs := by
        rw [pos_iff_of_diff_mem hdiff hj_not, zsmul_pos_iff_of_pos hstep0.1]
        cases pos <;> dsimp [j] <;> simp <;> omega
      exact ⟨y', hne, harch, hpos, hM_y, hψ⟩
  · rintro ⟨y', hne, harch, hpos, hM_y, hψ⟩
    by_cases hdisc : IsDiscreteAt H0
    · obtain ⟨step0, hstep0⟩ := hdisc
      have hcp : ∀ H' : CSub G, H0 < H' → y' - a.eval xs ∈ H' :=
        fun H' hH' => (mem_csub_iff_archLower_lt hne H').2 (harch ▸ hH')
      obtain ⟨r, hr_mem⟩ := exists_zsmul_step_sub_mem hstep0 hcp
      have hr_ne : r ≠ 0 := by
        intro h0; subst h0; simp only [zero_zsmul, sub_zero] at hr_mem
        exact not_mem_archLower hne (harch ▸ hr_mem)
      have hr_sign : pos = true ↔ 0 < r := by
        have hr_not : r • step0 ∉ H0 := by rw [zsmul_step_mem_iff hstep0]; exact hr_ne
        rw [hpos, pos_iff_of_diff_mem hr_mem hr_not, zsmul_pos_iff_of_pos hstep0.1]
      by_cases hsmall : r.natAbs ≤ K
      · right
        have hr_abs1 : 1 ≤ r.natAbs := Int.natAbs_pos.2 hr_ne
        refine ⟨⟨step0, hstep0⟩, _, List.mem_map.2 ⟨r.natAbs - 1, List.mem_range.2 (by dsimp only [K, ψ, M] at hsmall ⊢; omega), rfl⟩, ?_⟩
        have hj_eq : (if pos then ((r.natAbs - 1 + 1 : ℕ) : ℤ) else -((r.natAbs - 1 + 1 : ℕ) : ℤ)) = r := by
          cases pos with
          | true => simp only [↓reduceIte]; have : 0 < r := hr_sign.1 rfl; omega
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; have : ¬ 0 < r := fun h => Bool.false_ne_true (hr_sign.2 h); omega
        have hrs : if pos then 0 < r else r < 0 := by
          cases pos with
          | true => simp [hr_sign.1 rfl]
          | false => have : ¬ 0 < r := fun h => Bool.false_ne_true (hr_sign.2 h); simp; omega
        have hec := realize_exactCosetForm φ hqf hp hc xs H0 Hs hstep0 a hr_ne (hnot_zero_of_side hstep0 hrs)
        dsimp only at hec; rw [hj_eq, hec]
        exact ⟨y', ⟨by
          have heq1 : y' - (a.eval xs + r • step0) = (y' - a.eval xs) - r • step0 := by abel
          rw [heq1]; exact hr_mem, hM_y⟩, hψ⟩
      · left
        refine ⟨y', ⟨hne, harch, hpos, fun st hst => ?_, hM_y⟩, hψ⟩
        have hst_diff : step0 - st ∈ H0 := isStep_diff_mem hstep0 hst
        cases pos with
        | true =>
          have hr_gt : (K : ℤ) < r := by have := hr_sign.1 rfl; omega
          simp only [↓reduceIte]
          have hd' : ((y' - a.eval xs) - (K : ℤ) • st) - (r - (K : ℤ)) • step0 ∈ H0 := by
            have : ((y' - a.eval xs) - (K : ℤ) • st) - (r - (K : ℤ)) • step0 =
                ((y' - a.eval xs) - r • step0) + (K : ℤ) • (step0 - st) := by rw [sub_zsmul, zsmul_sub]; abel
            rw [this]; exact H0.add_mem hr_mem (H0.zsmul_mem hst_diff K)
          have hnot : (r - (K : ℤ)) • step0 ∉ H0 := by rw [zsmul_step_mem_iff hstep0]; omega
          exact ⟨(pos_iff_of_diff_mem hd' hnot).2 (zsmul_pos hstep0.1 (by omega)),
            fun hm => hnot (by
              have : (r - (K : ℤ)) • step0 = ((y' - a.eval xs) - (K : ℤ) • st) -
                  (((y' - a.eval xs) - (K : ℤ) • st) - (r - (K : ℤ)) • step0) := by abel
              rw [this]; exact H0.sub_mem hm hd')⟩
        | false =>
          have hr_lt : r < -(K : ℤ) := by have : ¬ 0 < r := fun h => Bool.false_ne_true (hr_sign.2 h); omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hd' : ((a.eval xs - y') - (K : ℤ) • st) - (-r - (K : ℤ)) • step0 ∈ H0 := by
            have : ((a.eval xs - y') - (K : ℤ) • st) - (-r - (K : ℤ)) • step0 =
                -((y' - a.eval xs) - r • step0) + (K : ℤ) • (step0 - st) := by
              rw [sub_zsmul, neg_zsmul, zsmul_sub]; abel
            rw [this]; exact H0.add_mem (H0.neg_mem hr_mem) (H0.zsmul_mem hst_diff K)
          have hnot : (-r - (K : ℤ)) • step0 ∉ H0 := by rw [zsmul_step_mem_iff hstep0]; omega
          exact ⟨(pos_iff_of_diff_mem hd' hnot).2 (zsmul_pos hstep0.1 (by omega)),
            fun hm => hnot (by
              have : (-r - (K : ℤ)) • step0 = ((a.eval xs - y') - (K : ℤ) • st) -
                  (((a.eval xs - y') - (K : ℤ) • st) - (-r - (K : ℤ)) • step0) := by abel
              rw [this]; exact H0.sub_mem hm hd')⟩
    · left
      exact ⟨y', ⟨hne, harch, hpos, fun st hst => absurd ⟨st, hst⟩ hdisc, hM_y⟩, hψ⟩

/-- Semantic characterization of `wideMidForm` at `H0 = archLower (a_hi - a_lo)` when wide. -/
theorem realize_wideMidForm {n m : ℕ} (φ : OAGForm (n + 1) m)
    (hqf : φ.isGroupQF = true) (hp : φ.primesValid) (hc : φ.congrPlusModValid)
    (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G)
    (a_lo a_hi : LinTerm n) (hlt : a_lo.eval xs < a_hi.eval xs)
    (hH0 : H0 = archLower (a_hi.eval xs - a_lo.eval xs))
    (hcut : ∀ c ∈ (.zero n :: (φ.scale0 φ.lcmCoeff0).yCenters).dedup,
      c.eval xs ≤ a_lo.eval xs ∨ a_hi.eval xs ≤ c.eval xs)
    (hwide_gap : ∀ step : G, IsStep H0 step →
      0 < (a_hi.eval xs - a_lo.eval xs) - ((2 * (φ.scale0 φ.lcmCoeff0).yMaxStep +
        primeExpsProd (mergePrimeExps (primeFactorsPow φ.lcmCoeff0 ++
          (φ.scale0 φ.lcmCoeff0).yCongrQueries.dedup.map (fun q => (q.2.1, q.2.2)) ++
          (φ.scale0 φ.lcmCoeff0).yPlusModQueries.map (fun q => (q.2.1, q.2.2.1)))) + 1 : ℕ) : ℤ) • step ∧
      (a_hi.eval xs - a_lo.eval xs) - ((2 * (φ.scale0 φ.lcmCoeff0).yMaxStep +
        primeExpsProd (mergePrimeExps (primeFactorsPow φ.lcmCoeff0 ++
          (φ.scale0 φ.lcmCoeff0).yCongrQueries.dedup.map (fun q => (q.2.1, q.2.2)) ++
          (φ.scale0 φ.lcmCoeff0).yPlusModQueries.map (fun q => (q.2.1, q.2.2.1)))) + 1 : ℕ) : ℤ) • step ∉ H0) :
    let M := φ.lcmCoeff0
    let ψ := φ.scale0 M
    let ψ1 := ψ.shiftS
    let K := ψ.yMaxStep
    let centers := (.zero n :: ψ.yCenters).dedup
    let cQueries := ψ.yCongrQueries.dedup
    let pQueries := ψ.yPlusModQueries
    let rawPE := primeFactorsPow M ++ cQueries.map (fun q => (q.2.1, q.2.2)) ++
      pQueries.map (fun q => (q.2.1, q.2.2.1))
    let primeExps := mergePrimeExps rawPE
    (wideMidForm M K centers primeExps cQueries pQueries ψ1 a_lo a_hi).Realize xs (Fin.cons H0 Hs) ↔
    ∃ y' : G, (a_lo.eval xs < y' ∧ y' < a_hi.eval xs ∧
        archLower (y' - a_lo.eval xs) = H0 ∧ archLower (a_hi.eval xs - y') = H0 ∧
        (∀ step0 : G, IsStep H0 step0 →
          0 < (y' - a_lo.eval xs) - (K : ℤ) • step0 ∧ (y' - a_lo.eval xs) - (K : ℤ) • step0 ∉ H0 ∧
          0 < (a_hi.eval xs - y') - (K : ℤ) • step0 ∧ (a_hi.eval xs - y') - (K : ℤ) • step0 ∉ H0) ∧
        ∃ z : G, y' = M • z) ∧
      ψ.Realize (Fin.cons y' xs) Hs := by
  intro M ψ ψ1 K centers cQueries pQueries rawPE primeExps
  have hM : 1 ≤ M := φ.lcmCoeff0_pos
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hψu : ψ.headUnit := φ.headUnit_scale0 M
  have hψp : ψ.primesValid := φ.primesValid_scale0 M hp
  have hψc : ψ.congrPlusModValid := φ.congrPlusModValid_scale0 M hc
  have hψ1qf : ψ1.isGroupQF = true := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.isGroupQF_shiftSAt]; exact hψqf
  have hψ1u : ψ1.headUnit := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.headUnit_shiftSAt]; exact hψu
  have hψ1p : ψ1.primesValid := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.primesValid_shiftSAt]; exact hψp
  have hψ1c : ψ1.congrPlusModValid := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.congrPlusModValid_shiftSAt]; exact hψc
  have hψ1K : ψ1.yMaxStep ≤ K := by dsimp only [ψ1]; rw [OAGForm.shiftS, OAGForm.yMaxStep_shiftSAt]
  obtain ⟨hpe_p, hpe_nd, hmP, hrem, hpQ⟩ := elimOneG_primeExps_spec φ hp hc
  have hmP_full : ∀ q ∈ primeFactorsPow M, q.1.Prime ∧ 1 ≤ q.2 ∧ ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E :=
    fun q hq => ⟨((primeFactorsPow_spec hM).1 q hq).1, ((primeFactorsPow_spec hM).1 q hq).2, hmP q hq⟩
  let P_raw : G → Prop := fun y' =>
    a_lo.eval xs < y' ∧ y' < a_hi.eval xs ∧
    archLower (y' - a_lo.eval xs) = H0 ∧ archLower (a_hi.eval xs - y') = H0 ∧
    ∀ step0 : G, IsStep H0 step0 →
      0 < (y' - a_lo.eval xs) - (K : ℤ) • step0 ∧ (y' - a_lo.eval xs) - (K : ℤ) • step0 ∉ H0 ∧
      0 < (a_hi.eval xs - y') - (K : ℤ) • step0 ∧ (a_hi.eval xs - y') - (K : ℤ) • step0 ∉ H0
  let P_geom : G → Prop := fun y' => P_raw y' ∧ ∃ z : G, y' = M • z
  let basePos : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p E =>
    { sub := .var 0, plusK := some E, exp := E, center := a_lo, stepOff := 0 } ::
      mPrimeItems (primeFactorsPow M) p
  have hM_all : 1 ≤ primeExpsProd primeExps := primeExpsProd_pos hpe_p
  have hwitness : ∀ r : G,
      (∀ H' : CSub G, H0 < H' → ∃ h ∈ H', ∃ g : G, r - a_lo.eval xs = h + (primeExpsProd primeExps) • g) →
      ∃ y : G, P_raw y ∧ ∃ g : G, y - r = (primeExpsProd primeExps) • g := by
    intro r hr
    subst hH0
    obtain ⟨y, h1, h2, h3, h4, h5, g, hg⟩ :=
      exists_in_middle_interval hlt K hM_all hwide_gap hr
    exact ⟨y, ⟨h1, h2, h3, h4, h5⟩, g, hg⟩
  dsimp only [wideMidForm]
  refine realize_branchZeroModes K xs (Fin.cons H0 Hs) P_geom _ _ centers _ _
    (fun c hc_mem => (modesOf_wideMid_spec K xs H0 Hs a_lo a_hi c (hcut c hc_mem) P_geom (fun y hy => hy.1)).1)
    (fun c hc_mem => (modesOf_wideMid_spec K xs H0 Hs a_lo a_hi c (hcut c hc_mem) P_geom (fun y hy => hy.1)).2)
    (fun zm _ hzm => ?_)
  have hsolve := realize_solveCongrSys primeExps pQueries hpe_p hpe_nd hpQ K xs P_geom
    cQueries (Fin.cons H0 Hs) ψ1 ⟨zm, fun _ _ _ => .div⟩ basePos basePos (fun _ _ => [])
    hψ1qf hψ1u hψ1p hψ1c hψ1K (List.nodup_dedup _) hrem
    (fun q hq => Or.inl (List.mem_dedup.2 (by dsimp only [ψ1] at hq; rwa [OAGForm.shiftS, OAGForm.yCongrQueries_shiftSAt] at hq)))
    (fun q hq => by
      dsimp only [ψ1] at hq; rw [OAGForm.shiftS, OAGForm.yPlusModQueries_shiftSAt] at hq
      exact Or.inl (List.mem_dedup.2 (ψ.yPlusModQueries_valid hψp hψc q hq).2.2.2))
    (fun q hq => by dsimp only [ψ1] at hq; rwa [OAGForm.shiftS, OAGForm.yPlusModQueries_shiftSAt] at hq)
    (fun _ _ _ hx => hx)
    (fun pe hpe x hx => by
      refine ⟨?_, fun hnot => absurd hx hnot⟩
      rcases List.mem_cons.1 hx with rfl | hm
      · simp [RawCongrItem.Valid, (hpe_p pe hpe).2]
      · exact (mPrimeItems_valid hmP_full hpe_nd hpe x hm).1)
    (fun _ _ _ hz => by simp at hz)
    (fun pe hpe x hx hne => by
      rcases List.mem_cons.1 hx with rfl | hm
      · exact absurd rfl hne
      · exact absurd (mPrimeItems_valid hmP_full hpe_nd hpe x hm).2.2 hne)
    (fun _ _ _ hz => by simp at hz)
    (fun y hy c hc_mem => by
      dsimp only [ψ1] at hc_mem; rw [OAGForm.shiftS, OAGForm.yCenters_shiftSAt] at hc_mem
      exact hzm c (List.mem_dedup.2 (List.mem_cons_of_mem _ hc_mem)) y hy)
    (fun y hy pe hpe x hx => by
      rcases List.mem_cons.1 hx with rfl | hm
      · unfold RawCongrItem.Holds
        simp only [le_refl, ↓reduceIte, SubTerm.eval, Fin.cons_zero]
        refine AddSubgroup.mem_sup_left ((mem_PlusSub_of_pos (hpe_p pe hpe).2).2 fun H' hH' => ?_)
        exact ⟨y - a_lo.eval xs, (mem_csub_iff_archLower_lt (ne_of_gt (sub_pos.2 hy.1.1)) H').2
          (hy.1.2.2.1 ▸ hH'), 0, by simp⟩
      · exact (mPrimeItems_holds_iff hM hmP hpe_nd xs (Fin.cons H0 Hs) y).2 hy.2 pe hpe x hm)
    (combine_wide hM hpe_p hpe_nd hmP xs H0 Hs a_lo P_raw hwitness)
  rw [hsolve]
  constructor
  · rintro ⟨y', hy', _, hψ1_real⟩
    exact ⟨y', ⟨hy'.1.1, hy'.1.2.1, hy'.1.2.2.1, hy'.1.2.2.2.1, hy'.1.2.2.2.2, hy'.2⟩,
      (OAGForm.realize_shiftS (Fin.cons y' xs) H0 Hs ψ).1 hψ1_real⟩
  · rintro ⟨y', ⟨h1, h2, h3, h4, h5, hM_y⟩, hψ_real⟩
    refine ⟨y', ⟨⟨h1, h2, h3, h4, h5⟩, hM_y⟩, fun pe hpe => ⟨fun x hx => ?_, fun _ hz => by simp at hz⟩,
      (OAGForm.realize_shiftS (Fin.cons y' xs) H0 Hs ψ).2 hψ_real⟩
    rcases List.mem_cons.1 hx with rfl | hm
    · unfold RawCongrItem.Holds
      simp only [le_refl, ↓reduceIte, SubTerm.eval, Fin.cons_zero]
      refine AddSubgroup.mem_sup_left ((mem_PlusSub_of_pos (hpe_p pe hpe).2).2 fun H' hH' => ?_)
      exact ⟨y' - a_lo.eval xs, (mem_csub_iff_archLower_lt (ne_of_gt (sub_pos.2 h1)) H').2 (h3 ▸ hH'), 0, by simp⟩
    · exact (mPrimeItems_holds_iff hM hmP hpe_nd xs (Fin.cons H0 Hs) y').2 hM_y pe hpe x hm

/-! ### Main QE Theorems: `realize_elimOneG` and `realize_elimAllG` -/

theorem realize_elimOneG {n m : ℕ} (φ : OAGForm (n + 1) m)
    (hqf : φ.isGroupQF = true) (hp : φ.primesValid) (hc : φ.congrPlusModValid)
    (xs : Fin n → G) (Hs : Fin m → CSub G) :
    (elimOneG φ).Realize xs Hs ↔ ∃ y : G, φ.Realize (Fin.cons y xs) Hs := by
  let M := φ.lcmCoeff0
  let ψ := φ.scale0 M
  let ψ1 := ψ.shiftS
  let K := ψ.yMaxStep
  let centers := (.zero n :: ψ.yCenters).dedup
  let cQueries := ψ.yCongrQueries.dedup
  let pQueries := ψ.yPlusModQueries
  let rawPE := primeFactorsPow M ++ cQueries.map (fun q => (q.2.1, q.2.2)) ++
    pQueries.map (fun q => (q.2.1, q.2.2.1))
  let primeExps := mergePrimeExps rawPE
  let M_all := primeExpsProd primeExps
  have hM : 1 ≤ M := φ.lcmCoeff0_pos
  have hψqf : ψ.isGroupQF = true := φ.isGroupQF_scale0 M hqf
  have hscale_iff : (∃ y : G, φ.Realize (Fin.cons y xs) Hs) ↔
      ∃ y' : G, (∃ z : G, y' = M • z) ∧ ψ.Realize (Fin.cons y' xs) Hs := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨M • y, ⟨y, rfl⟩, (φ.realize_scale0 hM hqf (dvd_refl _) hp y xs Hs).2 hy⟩
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      exact ⟨y, (φ.realize_scale0 hM hqf (dvd_refl _) hp y xs Hs).1 hy⟩
  rw [hscale_iff]
  have hle_iff : ∀ u v : LinTerm n,
      (OAGForm.or (.atom (.lt0 (v.sub u))) (.atom (.eq0 (v.sub u)))).Realize xs Hs ↔
      u.eval xs ≤ v.eval xs := by
    intro u v
    simp only [OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, sub_pos, sub_eq_zero]
    constructor
    · rintro (h | h); exact le_of_lt h; exact le_of_eq h.symm
    · intro h; exact (lt_or_eq_of_le h).imp id Eq.symm
  -- Helper for near-endpoint `hside`:
  have hside_nearLo : ∀ (a_lo a_hi : LinTerm n) (H0 : CSub G),
      a_lo.eval xs < a_hi.eval xs →
      (∀ c ∈ centers, c.eval xs ≤ a_lo.eval xs ∨ a_hi.eval xs ≤ c.eval xs) →
      H0 < archLower (a_hi.eval xs - a_lo.eval xs) →
      ∀ c ∈ centers,
        (∀ H' : CSub G, H0 < H' → a_lo.eval xs - c.eval xs ∈ H') → 0 ≤ a_lo.eval xs - c.eval xs := by
    intro a_lo a_hi H0 hlt hcut hH0 c hc_mem hplus
    rcases hcut c hc_mem with hle | hge
    · exact sub_nonneg.2 hle
    · exfalso
      have hmem : a_lo.eval xs - c.eval xs ∈ archLower (a_hi.eval xs - a_lo.eval xs) :=
        hplus _ hH0
      have hneg : c.eval xs - a_lo.eval xs ∈ archLower (a_hi.eval xs - a_lo.eval xs) := by
        have := (archLower (a_hi.eval xs - a_lo.eval xs)).neg_mem hmem
        simpa [neg_sub] using this
      have hle_d : a_hi.eval xs - a_lo.eval xs ≤ c.eval xs - a_lo.eval xs := sub_le_sub_right hge _
      exact not_mem_archLower (ne_of_gt (sub_pos.2 hlt))
        ((archLower (a_hi.eval xs - a_lo.eval xs)).convex' (le_of_lt (sub_pos.2 hlt)) hle_d hneg)
  have hside_nearHi : ∀ (a_lo a_hi : LinTerm n) (H0 : CSub G),
      a_lo.eval xs < a_hi.eval xs →
      (∀ c ∈ centers, c.eval xs ≤ a_lo.eval xs ∨ a_hi.eval xs ≤ c.eval xs) →
      H0 < archLower (a_hi.eval xs - a_lo.eval xs) →
      ∀ c ∈ centers,
        (∀ H' : CSub G, H0 < H' → c.eval xs - a_hi.eval xs ∈ H') → a_hi.eval xs - c.eval xs ≤ 0 := by
    intro a_lo a_hi H0 hlt hcut hH0 c hc_mem hplus
    rcases hcut c hc_mem with hle | hge
    · exfalso
      have hmem : c.eval xs - a_hi.eval xs ∈ archLower (a_hi.eval xs - a_lo.eval xs) :=
        hplus _ hH0
      have hneg : a_hi.eval xs - c.eval xs ∈ archLower (a_hi.eval xs - a_lo.eval xs) := by
        have := (archLower (a_hi.eval xs - a_lo.eval xs)).neg_mem hmem
        simpa [neg_sub] using this
      have hle_d : a_hi.eval xs - a_lo.eval xs ≤ a_hi.eval xs - c.eval xs := sub_le_sub_left hle _
      exact not_mem_archLower (ne_of_gt (sub_pos.2 hlt))
        ((archLower (a_hi.eval xs - a_lo.eval xs)).convex' (le_of_lt (sub_pos.2 hlt)) hle_d hneg)
    · exact sub_nonpos.2 hge
  dsimp only [elimOneG]
  rw [OAGForm.realize_bigOr]
  constructor
  · -- Soundness: any branch of `elimOneG` yields `y' ∈ M • G` realizing `ψ`.
    rintro ⟨χ, hχ, hχ_real⟩
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hχ
    rcases hχ with (((⟨a, _, rfl⟩ | ⟨a_hi, _, rfl⟩) | ⟨a_lo, _, rfl⟩) | ⟨a_lo, _, a_hi, _, rfl⟩)
    · -- Point case
      rw [OAGForm.realize_and, OAGForm.realize_bigAnd, OAGForm.realize_substG0 a ψ hψqf] at hχ_real
      refine ⟨a.eval xs, (mem_nsmul_iff_primeFactorsPow hM (a.eval xs)).2 fun pe hpe => ?_, hχ_real.2⟩
      have h1 := hχ_real.1 _ (List.mem_map.2 ⟨pe, hpe, rfl⟩)
      have hpe1 : 1 ≤ pe.2 := ((primeFactorsPow_spec hM).1 pe hpe).2
      simp only [OAGForm.Realize, OAGAtom.Realize, SubTerm.eval, show pe.2 ≠ 0 by omega,
        ↓reduceIte, zero_zsmul, sub_zero] at h1
      obtain ⟨h, hh, g, heq⟩ := h1
      have hh0 : h = 0 := hh
      exact ⟨g, by simpa [hh0] using heq⟩
    · -- Lower ray
      rw [OAGForm.realize_and, OAGForm.realize_bigAnd] at hχ_real
      obtain ⟨H0, hJ, hbody⟩ := hχ_real.2
      have hside : ∀ c ∈ centers, (∀ H' : CSub G, H0 < H' → c.eval xs - a_hi.eval xs ∈ H') →
          a_hi.eval xs - c.eval xs ≤ 0 := fun c hc_mem _ =>
        sub_nonpos.2 ((hle_iff a_hi c).1 (hχ_real.1 _ (List.mem_map.2 ⟨c, hc_mem, rfl⟩)))
      obtain ⟨y', _, _, _, hM_y, hψ⟩ :=
        (realize_rayBodyForm φ hqf hp hc xs H0 hJ Hs a_hi false hside).1 hbody
      exact ⟨y', hM_y, hψ⟩
    · -- Upper ray
      rw [OAGForm.realize_and, OAGForm.realize_bigAnd] at hχ_real
      obtain ⟨H0, hJ, hbody⟩ := hχ_real.2
      have hside : ∀ c ∈ centers, (∀ H' : CSub G, H0 < H' → a_lo.eval xs - c.eval xs ∈ H') →
          0 ≤ a_lo.eval xs - c.eval xs := fun c hc_mem _ =>
        sub_nonneg.2 ((hle_iff c a_lo).1 (hχ_real.1 _ (List.mem_map.2 ⟨c, hc_mem, rfl⟩)))
      obtain ⟨y', _, _, _, hM_y, hψ⟩ :=
        (realize_rayBodyForm φ hqf hp hc xs H0 hJ Hs a_lo true hside).1 hbody
      exact ⟨y', hM_y, hψ⟩
    · -- Interval `(a_lo, a_hi)`
      rw [OAGForm.realize_and, OAGForm.realize_and, OAGForm.realize_bigAnd,
        OAGForm.realize_or, OAGForm.realize_or] at hχ_real
      have hlt : a_lo.eval xs < a_hi.eval xs := by
        simpa [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, sub_pos] using hχ_real.1.1
      have hcut : ∀ c ∈ centers, c.eval xs ≤ a_lo.eval xs ∨ a_hi.eval xs ≤ c.eval xs := by
        intro c hc_mem
        have h1 := hχ_real.1.2 _ (List.mem_map.2 ⟨c, hc_mem, rfl⟩)
        rw [OAGForm.realize_or, hle_iff, hle_iff] at h1
        exact h1
      rcases hχ_real.2 with ⟨H0, hJ, hnearLo⟩ | ⟨H0, hJ, hnearHi⟩ | ⟨H0, hJ, hmid⟩
      · -- Near `a_lo`
        rw [OAGForm.realize_and, OAGForm.realize_not] at hnearLo
        simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
          Fin.cons_zero, ↓reduceIte, congrPlus0_iff, not_or, not_le] at hnearLo
        obtain ⟨y', _, _, _, hM_y, hψ⟩ := (realize_rayBodyForm φ hqf hp hc xs H0 hJ Hs a_lo true
          (hside_nearLo a_lo a_hi H0 hlt hcut hnearLo.1.2)).1 hnearLo.2
        exact ⟨y', hM_y, hψ⟩
      · -- Near `a_hi`
        rw [OAGForm.realize_and, OAGForm.realize_not] at hnearHi
        simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
          Fin.cons_zero, ↓reduceIte, congrPlus0_iff, not_or, not_le] at hnearHi
        obtain ⟨y', _, _, _, hM_y, hψ⟩ := (realize_rayBodyForm φ hqf hp hc xs H0 hJ Hs a_hi false
          (hside_nearHi a_lo a_hi H0 hlt hcut hnearHi.1.2)).1 hnearHi.2
        exact ⟨y', hM_y, hψ⟩
      · -- Middle (`H0 = archLower (a_hi - a_lo)`)
        rw [OAGForm.realize_and, OAGForm.realize_and, OAGForm.realize_not, OAGForm.realize_bigOr] at hmid
        simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
          Fin.cons_zero, ↓reduceIte, zero_zsmul, sub_zero] at hmid
        have hH0 : H0 = archLower (a_hi.eval xs - a_lo.eval xs) :=
          ((archLower_eq_iff (ne_of_gt (sub_pos.2 hlt)) H0).2 ⟨hmid.1.1, hmid.1.2⟩).symm
        obtain ⟨η, hη, hη_real⟩ := hmid.2
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hη
        rcases hη with rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
        · -- Wide middle
          rw [OAGForm.realize_and, OAGForm.realize_or, OAGForm.realize_not] at hη_real
          have hwide_gap : ∀ step : G, IsStep H0 step →
              0 < (a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step ∧
              (a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step ∉ H0 := by
            intro step hst
            rcases hη_real.1 with hnd | hdp
            · exact absurd ⟨step, hst⟩ hnd
            · simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
                Fin.cons_zero, Nat.cast_ne_zero.2 (Nat.succ_ne_zero _), ↓reduceIte] at hdp
              obtain ⟨st', hst', hpos', hnot'⟩ := hdp
              have hdiff_st : ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step) -
                  ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • st') ∈ H0 := by
                have : ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step) -
                    ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • st') =
                    ((2 * K + M_all + 1 : ℕ) : ℤ) • (st' - step) := by rw [zsmul_sub]; abel
                rw [this]; exact H0.zsmul_mem (isStep_diff_mem hst' hst) _
              refine ⟨(pos_iff_of_diff_mem hdiff_st hnot').2 hpos', fun hm => hnot' ?_⟩
              have : (a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • st' =
                  ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step) -
                  (((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step) -
                    ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • st')) := by abel
              rw [this]; exact H0.sub_mem hm hdiff_st
          obtain ⟨y', ⟨_, _, _, _, _, hM_y⟩, hψ⟩ :=
            (realize_wideMidForm φ hqf hp hc xs H0 Hs a_lo a_hi hlt hH0 hcut hwide_gap).1 hη_real.2
          exact ⟨y', hM_y, hψ⟩
        · -- Discrete from `a_lo`
          rw [OAGForm.realize_and, OAGForm.realize_and] at hη_real
          obtain ⟨step0, hstep0⟩ := hη_real.1.1
          have hdp := hη_real.1.2
          simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
            Fin.cons_zero, Nat.cast_ne_zero.2 (Nat.succ_ne_zero i), ↓reduceIte] at hdp
          obtain ⟨st', hst', hdp_pos, hdp_not⟩ := hdp
          have hnot_zero : ∀ c ∈ centers, a_lo.eval xs - c.eval xs + ((i + 1 : ℕ) : ℤ) • step0 ∉ H0 := by
            intro c hc_mem hmem
            rcases hcut c hc_mem with hle | hge
            · have hp1 : 0 < ((i + 1 : ℕ) : ℤ) • step0 := zsmul_pos hstep0.1 (by omega)
              have hle1 : ((i + 1 : ℕ) : ℤ) • step0 ≤ a_lo.eval xs - c.eval xs + ((i + 1 : ℕ) : ℤ) • step0 :=
                le_add_of_nonneg_left (sub_nonneg.2 hle)
              exact absurd ((zsmul_step_mem_iff hstep0 _).1 (H0.convex' (le_of_lt hp1) hle1 hmem)) (by omega)
            · have hdiff_st : ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) -
                  ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • st') ∈ H0 := by
                have : ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) -
                    ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • st') =
                    ((i + 1 : ℕ) : ℤ) • (st' - step0) := by rw [zsmul_sub]; abel
                rw [this]; exact H0.zsmul_mem (isStep_diff_mem hst' hstep0) _
              have hp0 : 0 < (a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0 :=
                (pos_iff_of_diff_mem hdiff_st hdp_not).2 hdp_pos
              have hle1 : (a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0 ≤
                  -(a_lo.eval xs - c.eval xs + ((i + 1 : ℕ) : ℤ) • step0) := by
                have : -(a_lo.eval xs - c.eval xs + ((i + 1 : ℕ) : ℤ) • step0) -
                    ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) = c.eval xs - a_hi.eval xs := by abel
                exact le_of_sub_nonneg (this ▸ sub_nonneg.2 hge)
              have hm0 : (a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0 ∈ H0 :=
                H0.convex' (le_of_lt hp0) hle1 (H0.neg_mem hmem)
              apply hdp_not
              have : (a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • st' =
                  ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) -
                  (((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) -
                    ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • st')) := by abel
              rw [this]; exact H0.sub_mem hm0 hdiff_st
          obtain ⟨y', ⟨_, hM_y⟩, hψ⟩ :=
            (realize_exactCosetForm φ hqf hp hc xs H0 Hs hstep0 a_lo (by omega : ((i + 1 : ℕ) : ℤ) ≠ 0) hnot_zero).1 hη_real.2
          exact ⟨y', hM_y, hψ⟩
        · -- Discrete from `a_hi`
          rw [OAGForm.realize_and, OAGForm.realize_and] at hη_real
          obtain ⟨step0, hstep0⟩ := hη_real.1.1
          have hdp := hη_real.1.2
          simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
            Fin.cons_zero, Nat.cast_ne_zero.2 (Nat.succ_ne_zero i), ↓reduceIte] at hdp
          obtain ⟨st', hst', hdp_pos, hdp_not⟩ := hdp
          have hnot_zero : ∀ c ∈ centers, a_hi.eval xs - c.eval xs + (-((i + 1 : ℕ) : ℤ)) • step0 ∉ H0 := by
            intro c hc_mem hmem
            rcases hcut c hc_mem with hle | hge
            · have hdiff_st : ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) -
                  ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • st') ∈ H0 := by
                have : ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) -
                    ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • st') =
                    ((i + 1 : ℕ) : ℤ) • (st' - step0) := by rw [zsmul_sub]; abel
                rw [this]; exact H0.zsmul_mem (isStep_diff_mem hst' hstep0) _
              have hp0 : 0 < (a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0 :=
                (pos_iff_of_diff_mem hdiff_st hdp_not).2 hdp_pos
              have hle1 : (a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0 ≤
                  a_hi.eval xs - c.eval xs + (-((i + 1 : ℕ) : ℤ)) • step0 := by
                have : (a_hi.eval xs - c.eval xs + (-((i + 1 : ℕ) : ℤ)) • step0) -
                    ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) = a_lo.eval xs - c.eval xs := by
                  rw [neg_zsmul]; abel
                exact le_of_sub_nonneg (this ▸ sub_nonneg.2 hle)
              have hm0 : (a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0 ∈ H0 :=
                H0.convex' (le_of_lt hp0) hle1 hmem
              apply hdp_not
              have : (a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • st' =
                  ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) -
                  (((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • step0) -
                    ((a_hi.eval xs - a_lo.eval xs) - ((i + 1 : ℕ) : ℤ) • st')) := by abel
              rw [this]; exact H0.sub_mem hm0 hdiff_st
            · have hp1 : 0 < ((i + 1 : ℕ) : ℤ) • step0 := zsmul_pos hstep0.1 (by omega)
              have hle1 : ((i + 1 : ℕ) : ℤ) • step0 ≤ -(a_hi.eval xs - c.eval xs + (-((i + 1 : ℕ) : ℤ)) • step0) := by
                have : -(a_hi.eval xs - c.eval xs + (-((i + 1 : ℕ) : ℤ)) • step0) - ((i + 1 : ℕ) : ℤ) • step0 =
                    c.eval xs - a_hi.eval xs := by rw [neg_zsmul]; abel
                exact le_of_sub_nonneg (this ▸ sub_nonneg.2 hge)
              exact absurd ((zsmul_step_mem_iff hstep0 _).1 (H0.convex' (le_of_lt hp1) hle1 (H0.neg_mem hmem))) (by omega)
          obtain ⟨y', ⟨_, hM_y⟩, hψ⟩ :=
            (realize_exactCosetForm φ hqf hp hc xs H0 Hs hstep0 a_hi (by omega : -((i + 1 : ℕ) : ℤ) ≠ 0) hnot_zero).1 hη_real.2
          exact ⟨y', hM_y, hψ⟩
  · -- Completeness: given `y' ∈ M • G` realizing `ψ`, find the geometric cut containing `y'`.
    rintro ⟨y', hM_y, hψ⟩
    have hcenters_ne : centers ≠ [] := by
      intro h
      have h0 : LinTerm.zero n ∈ centers := List.mem_dedup.2 List.mem_cons_self
      rw [h] at h0; simp at h0
    -- Case 1: `y'` equals some center `a ∈ centers`
    by_cases hpt : ∃ a ∈ centers, y' = a.eval xs
    · obtain ⟨a, ha_mem, rfl⟩ := hpt
      refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨a, ha_mem, rfl⟩))), ?_⟩
      rw [OAGForm.realize_and, OAGForm.realize_bigAnd, OAGForm.realize_substG0 a ψ hψqf]
      refine ⟨fun χ hχ => ?_, hψ⟩
      obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hχ
      have hpe1 : 1 ≤ pe.2 := ((primeFactorsPow_spec hM).1 pe hpe).2
      obtain ⟨g, hg⟩ := (mem_nsmul_iff_primeFactorsPow hM (a.eval xs)).1 hM_y pe hpe
      simp only [OAGForm.Realize, OAGAtom.Realize, SubTerm.eval, show pe.2 ≠ 0 by omega,
        ↓reduceIte, zero_zsmul, sub_zero]
      exact ⟨0, rfl, g, by simpa using hg⟩
    · push Not at hpt
      -- Case 2: `y'` is strictly below all centers (lower ray)
      by_cases hlow : ∀ c ∈ centers, y' < c.eval xs
      · obtain ⟨a_hi, ha_mem, ha_min⟩ := exists_min_of_nonempty (fun c : LinTerm n => c.eval xs) centers hcenters_ne
        refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨a_hi, ha_mem, rfl⟩))), ?_⟩
        rw [OAGForm.realize_and, OAGForm.realize_bigAnd]
        refine ⟨fun χ hχ => ?_, ?_⟩
        · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.1 hχ
          exact (hle_iff a_hi c).2 (ha_min c hc_mem)
        · have hne : y' - a_hi.eval xs ≠ 0 := ne_of_lt (sub_neg.2 (hlow a_hi ha_mem))
          refine ⟨archLower (y' - a_hi.eval xs), ⟨_, hne, rfl⟩, ?_⟩
          have hside : ∀ c ∈ centers,
              (∀ H' : CSub G, archLower (y' - a_hi.eval xs) < H' → c.eval xs - a_hi.eval xs ∈ H') →
              a_hi.eval xs - c.eval xs ≤ 0 := fun c hc_mem _ => sub_nonpos.2 (ha_min c hc_mem)
          have hrb := realize_rayBodyForm φ hqf hp hc xs _ ⟨_, hne, rfl⟩ Hs a_hi false hside
          dsimp only at hrb; rw [hrb]
          exact ⟨y', hne, rfl, by simp [not_lt_of_ge (sub_nonpos.2 (le_of_lt (hlow a_hi ha_mem)))], hM_y, hψ⟩
      -- Case 3: `y'` is strictly above all centers (upper ray)
      · by_cases hhigh : ∀ c ∈ centers, c.eval xs < y'
        · obtain ⟨a_lo, ha_mem, ha_max⟩ := exists_max_of_nonempty (fun c : LinTerm n => c.eval xs) centers hcenters_ne
          refine ⟨_, List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.2 ⟨a_lo, ha_mem, rfl⟩)), ?_⟩
          rw [OAGForm.realize_and, OAGForm.realize_bigAnd]
          refine ⟨fun χ hχ => ?_, ?_⟩
          · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.1 hχ
            exact (hle_iff c a_lo).2 (ha_max c hc_mem)
          · have hne : y' - a_lo.eval xs ≠ 0 := ne_of_gt (sub_pos.2 (hhigh a_lo ha_mem))
            refine ⟨archLower (y' - a_lo.eval xs), ⟨_, hne, rfl⟩, ?_⟩
            have hside : ∀ c ∈ centers,
                (∀ H' : CSub G, archLower (y' - a_lo.eval xs) < H' → a_lo.eval xs - c.eval xs ∈ H') →
                0 ≤ a_lo.eval xs - c.eval xs := fun c hc_mem _ => sub_nonneg.2 (ha_max c hc_mem)
            have hrb := realize_rayBodyForm φ hqf hp hc xs _ ⟨_, hne, rfl⟩ Hs a_lo true hside
            dsimp only at hrb; rw [hrb]
            exact ⟨y', hne, rfl, by simp [sub_pos.2 (hhigh a_lo ha_mem)], hM_y, hψ⟩
        -- Case 4: `y'` lies strictly between adjacent centers `a_lo < y' < a_hi`
        · push Not at hlow hhigh
          obtain ⟨c1, hc1_mem, hc1_le⟩ := hlow
          obtain ⟨c2, hc2_mem, hc2_ge⟩ := hhigh
          have hc1_lt : c1.eval xs < y' := lt_of_le_of_ne hc1_le (Ne.symm (hpt c1 hc1_mem))
          have hc2_gt : y' < c2.eval xs := lt_of_le_of_ne hc2_ge (hpt c2 hc2_mem)
          classical
          let loList := centers.filter fun c => decide (c.eval xs < y')
          let hiList := centers.filter fun c => decide (y' < c.eval xs)
          have hlo_ne : loList ≠ [] := by
            intro h; have : c1 ∈ loList := List.mem_filter.2 ⟨hc1_mem, decide_eq_true hc1_lt⟩
            rw [h] at this; simp at this
          have hhi_ne : hiList ≠ [] := by
            intro h; have : c2 ∈ hiList := List.mem_filter.2 ⟨hc2_mem, decide_eq_true hc2_gt⟩
            rw [h] at this; simp at this
          obtain ⟨a_lo, halo_f, halo_max⟩ := exists_max_of_nonempty (fun c : LinTerm n => c.eval xs) loList hlo_ne
          obtain ⟨a_hi, hahi_f, hahi_min⟩ := exists_min_of_nonempty (fun c : LinTerm n => c.eval xs) hiList hhi_ne
          have halo_mem : a_lo ∈ centers := (List.mem_filter.1 halo_f).1
          have hahi_mem : a_hi ∈ centers := (List.mem_filter.1 hahi_f).1
          have hylo : a_lo.eval xs < y' := of_decide_eq_true (List.mem_filter.1 halo_f).2
          have hyhi : y' < a_hi.eval xs := of_decide_eq_true (List.mem_filter.1 hahi_f).2
          have hlt : a_lo.eval xs < a_hi.eval xs := lt_trans hylo hyhi
          have hcut : ∀ c ∈ centers, c.eval xs ≤ a_lo.eval xs ∨ a_hi.eval xs ≤ c.eval xs := by
            intro c hc_mem
            rcases lt_trichotomy (c.eval xs) y' with hlt_c | heq_c | hgt_c
            · exact Or.inl (halo_max c (List.mem_filter.2 ⟨hc_mem, decide_eq_true hlt_c⟩))
            · exact absurd heq_c.symm (hpt c hc_mem)
            · exact Or.inr (hahi_min c (List.mem_filter.2 ⟨hc_mem, decide_eq_true hgt_c⟩))
          refine ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨a_lo, halo_mem,
            List.mem_map.2 ⟨a_hi, hahi_mem, rfl⟩⟩), ?_⟩
          rw [OAGForm.realize_and, OAGForm.realize_and, OAGForm.realize_bigAnd,
            OAGForm.realize_or, OAGForm.realize_or]
          refine ⟨⟨by simp [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, sub_pos, hlt],
            fun χ hχ => ?_⟩, ?_⟩
          · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.1 hχ
            rw [OAGForm.realize_or, hle_iff, hle_iff]
            exact hcut c hc_mem
          · have ⟨hle_lo, hle_hi⟩ := archLower_le_gap_of_mem_Ioo hylo hyhi
            let H_gap := archLower (a_hi.eval xs - a_lo.eval xs)
            by_cases hnear_lo : archLower (y' - a_lo.eval xs) < H_gap
            · left
              have hne : y' - a_lo.eval xs ≠ 0 := ne_of_gt (sub_pos.2 hylo)
              refine ⟨archLower (y' - a_lo.eval xs), ⟨_, hne, rfl⟩, ?_⟩
              rw [OAGForm.realize_and, OAGForm.realize_not]
              refine ⟨?_, ?_⟩
              · simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
                  Fin.cons_zero, ↓reduceIte, congrPlus0_iff, not_or, not_le]
                exact ⟨ne_of_gt (sub_pos.2 hlt), hnear_lo⟩
              · have hrb := realize_rayBodyForm φ hqf hp hc xs _ ⟨_, hne, rfl⟩ Hs a_lo true
                  (hside_nearLo a_lo a_hi _ hlt hcut hnear_lo)
                dsimp only at hrb; rw [hrb]
                exact ⟨y', hne, rfl, by simp [sub_pos.2 hylo], hM_y, hψ⟩
            · by_cases hnear_hi : archLower (a_hi.eval xs - y') < H_gap
              · right; left
                have hne : y' - a_hi.eval xs ≠ 0 := ne_of_lt (sub_neg.2 hyhi)
                have harch_neg : archLower (y' - a_hi.eval xs) = archLower (a_hi.eval xs - y') := by
                  have : y' - a_hi.eval xs = -(a_hi.eval xs - y') := by abel
                  rw [this, archLower_neg']
                refine ⟨archLower (y' - a_hi.eval xs), ⟨_, hne, rfl⟩, ?_⟩
                rw [OAGForm.realize_and, OAGForm.realize_not]
                refine ⟨?_, ?_⟩
                · simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
                    Fin.cons_zero, ↓reduceIte, congrPlus0_iff, not_or, not_le]
                  exact ⟨ne_of_gt (sub_pos.2 hlt), harch_neg.symm ▸ hnear_hi⟩
                · have hrb := realize_rayBodyForm φ hqf hp hc xs _ ⟨_, hne, rfl⟩ Hs a_hi false
                    (hside_nearHi a_lo a_hi _ hlt hcut (harch_neg.symm ▸ hnear_hi))
                  dsimp only at hrb; rw [hrb]
                  exact ⟨y', hne, rfl, by simp [not_lt_of_ge (sub_nonpos.2 (le_of_lt hyhi))], hM_y, hψ⟩
              · -- Middle: `archLower (y' - a_lo) = H_gap = archLower (a_hi - y')`
                right; right
                have heq_lo : archLower (y' - a_lo.eval xs) = H_gap := le_antisymm hle_lo (le_of_not_gt hnear_lo)
                have heq_hi : archLower (a_hi.eval xs - y') = H_gap := le_antisymm hle_hi (le_of_not_gt hnear_hi)
                have hd_ne : a_hi.eval xs - a_lo.eval xs ≠ 0 := ne_of_gt (sub_pos.2 hlt)
                refine ⟨H_gap, ⟨_, hd_ne, rfl⟩, ?_⟩
                rw [OAGForm.realize_and, OAGForm.realize_and, OAGForm.realize_not, OAGForm.realize_bigOr]
                refine ⟨⟨by
                  simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
                    Fin.cons_zero, ↓reduceIte, zero_zsmul, sub_zero]
                  exact not_mem_archLower hd_ne,
                  by
                  simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
                    Fin.cons_zero, ↓reduceIte]
                  exact fun H' hH' => (mem_csub_iff_archLower_lt hd_ne H').2 hH'⟩, ?_⟩
                by_cases hdisc : IsDiscreteAt H_gap
                · obtain ⟨step0, hstep0⟩ := hdisc
                  have hcp_lo : ∀ H' : CSub G, H_gap < H' → y' - a_lo.eval xs ∈ H' :=
                    fun H' hH' => (mem_csub_iff_archLower_lt (ne_of_gt (sub_pos.2 hylo)) H').2 (heq_lo ▸ hH')
                  have hcp_hi : ∀ H' : CSub G, H_gap < H' → a_hi.eval xs - y' ∈ H' :=
                    fun H' hH' => (mem_csub_iff_archLower_lt (ne_of_gt (sub_pos.2 hyhi)) H').2 (heq_hi ▸ hH')
                  obtain ⟨r1, hr1_mem⟩ := exists_zsmul_step_sub_mem hstep0 hcp_lo
                  obtain ⟨r2, hr2_mem⟩ := exists_zsmul_step_sub_mem hstep0 hcp_hi
                  have hr1_ne : r1 ≠ 0 := by
                    intro h0; subst h0; simp only [zero_zsmul, sub_zero] at hr1_mem
                    exact not_mem_archLower (ne_of_gt (sub_pos.2 hylo)) (heq_lo ▸ hr1_mem)
                  have hr2_ne : r2 ≠ 0 := by
                    intro h0; subst h0; simp only [zero_zsmul, sub_zero] at hr2_mem
                    exact not_mem_archLower (ne_of_gt (sub_pos.2 hyhi)) (heq_hi ▸ hr2_mem)
                  have hr1_pos : 0 < r1 := by
                    have hnot : r1 • step0 ∉ H_gap := by rw [zsmul_step_mem_iff hstep0]; exact hr1_ne
                    exact (zsmul_pos_iff_of_pos (k := r1) hstep0.1).1 ((pos_iff_of_diff_mem hr1_mem hnot).1 (sub_pos.2 hylo))
                  have hr2_pos : 0 < r2 := by
                    have hnot : r2 • step0 ∉ H_gap := by rw [zsmul_step_mem_iff hstep0]; exact hr2_ne
                    exact (zsmul_pos_iff_of_pos (k := r2) hstep0.1).1 ((pos_iff_of_diff_mem hr2_mem hnot).1 (sub_pos.2 hyhi))
                  have hsum_mem : (a_hi.eval xs - a_lo.eval xs) - (r1 + r2) • step0 ∈ H_gap := by
                    have : (a_hi.eval xs - a_lo.eval xs) - (r1 + r2) • step0 =
                        ((y' - a_lo.eval xs) - r1 • step0) + ((a_hi.eval xs - y') - r2 • step0) := by
                      rw [add_zsmul]; abel
                    rw [this]; exact H_gap.add_mem hr1_mem hr2_mem
                  have hdiscPos_of_lt : ∀ m : ℤ, 0 < m → m < r1 + r2 →
                      0 < (a_hi.eval xs - a_lo.eval xs) - m • step0 ∧
                      (a_hi.eval xs - a_lo.eval xs) - m • step0 ∉ H_gap := by
                    intro m _ hmlt
                    have hd' : ((a_hi.eval xs - a_lo.eval xs) - m • step0) - ((r1 + r2) - m) • step0 ∈ H_gap := by
                      have : ((a_hi.eval xs - a_lo.eval xs) - m • step0) - ((r1 + r2) - m) • step0 =
                          (a_hi.eval xs - a_lo.eval xs) - (r1 + r2) • step0 := by rw [sub_zsmul]; abel
                      rwa [this]
                    have hnot : ((r1 + r2) - m) • step0 ∉ H_gap := by rw [zsmul_step_mem_iff hstep0]; omega
                    exact ⟨(pos_iff_of_diff_mem hd' hnot).2 (zsmul_pos hstep0.1 (by omega)),
                      fun hm => hnot (by
                        have : ((r1 + r2) - m) • step0 = ((a_hi.eval xs - a_lo.eval xs) - m • step0) -
                            (((a_hi.eval xs - a_lo.eval xs) - m • step0) - ((r1 + r2) - m) • step0) := by abel
                        rw [this]; exact H_gap.sub_mem hm hd')⟩
                  by_cases h1 : r1 ≤ ((2 * K + M_all : ℕ) : ℤ)
                  · -- Discrete from `a_lo`
                    refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
                      (List.mem_map.2 ⟨r1.toNat - 1, List.mem_range.2 (by
                        dsimp only [K, M_all, primeExps, rawPE, cQueries, pQueries, ψ, M] at h1; omega), rfl⟩)), ?_⟩
                    have hr1_eq : ((r1.toNat - 1 + 1 : ℕ) : ℤ) = r1 := by omega
                    have ⟨hdp1, hdp2⟩ := hdiscPos_of_lt r1 hr1_pos (by omega)
                    have hnot_zero : ∀ c ∈ centers, a_lo.eval xs - c.eval xs + r1 • step0 ∉ H_gap := by
                      intro c hc_mem hmem
                      rcases hcut c hc_mem with hle | hge
                      · exact absurd ((zsmul_step_mem_iff hstep0 _).1
                          (H_gap.convex' (le_of_lt (zsmul_pos hstep0.1 hr1_pos))
                            (le_add_of_nonneg_left (sub_nonneg.2 hle)) hmem)) hr1_ne
                      · have hle1 : (a_hi.eval xs - a_lo.eval xs) - r1 • step0 ≤
                            -(a_lo.eval xs - c.eval xs + r1 • step0) := by
                          have : -(a_lo.eval xs - c.eval xs + r1 • step0) -
                              ((a_hi.eval xs - a_lo.eval xs) - r1 • step0) = c.eval xs - a_hi.eval xs := by abel
                          exact le_of_sub_nonneg (this ▸ sub_nonneg.2 hge)
                        exact hdp2 (H_gap.convex' (le_of_lt hdp1) hle1 (H_gap.neg_mem hmem))
                    have hec := realize_exactCosetForm φ hqf hp hc xs H_gap Hs hstep0 a_lo hr1_ne hnot_zero
                    dsimp only at hec
                    rw [hr1_eq, OAGForm.realize_and, OAGForm.realize_and, hec]
                    refine ⟨⟨⟨step0, hstep0⟩, ?_⟩, y', ⟨?_, hM_y⟩, hψ⟩
                    · simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
                        Fin.cons_zero, hr1_ne, ↓reduceIte]
                      exact ⟨step0, hstep0, hdp1, hdp2⟩
                    · have : y' - (a_lo.eval xs + r1 • step0) = (y' - a_lo.eval xs) - r1 • step0 := by abel
                      rwa [this]
                  · by_cases h2 : r2 ≤ (K : ℤ)
                    · -- Discrete from `a_hi`
                      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _
                        (List.mem_map.2 ⟨r2.toNat - 1, List.mem_range.2 (by dsimp only [K, ψ, M] at h2; omega), rfl⟩)), ?_⟩
                      have hr2_eq : ((r2.toNat - 1 + 1 : ℕ) : ℤ) = r2 := by omega
                      have ⟨hdp1, hdp2⟩ := hdiscPos_of_lt r2 hr2_pos (by omega)
                      have hnot_zero : ∀ c ∈ centers, a_hi.eval xs - c.eval xs + (-r2) • step0 ∉ H_gap := by
                        intro c hc_mem hmem
                        rcases hcut c hc_mem with hle | hge
                        · have hle1 : (a_hi.eval xs - a_lo.eval xs) - r2 • step0 ≤
                              a_hi.eval xs - c.eval xs + (-r2) • step0 := by
                            have : (a_hi.eval xs - c.eval xs + (-r2) • step0) -
                                ((a_hi.eval xs - a_lo.eval xs) - r2 • step0) = a_lo.eval xs - c.eval xs := by
                              rw [neg_zsmul]; abel
                            exact le_of_sub_nonneg (this ▸ sub_nonneg.2 hle)
                          exact hdp2 (H_gap.convex' (le_of_lt hdp1) hle1 hmem)
                        · have hle1 : r2 • step0 ≤ -(a_hi.eval xs - c.eval xs + (-r2) • step0) := by
                            have : -(a_hi.eval xs - c.eval xs + (-r2) • step0) - r2 • step0 =
                                c.eval xs - a_hi.eval xs := by rw [neg_zsmul]; abel
                            exact le_of_sub_nonneg (this ▸ sub_nonneg.2 hge)
                          exact absurd ((zsmul_step_mem_iff hstep0 _).1
                            (H_gap.convex' (le_of_lt (zsmul_pos hstep0.1 hr2_pos)) hle1 (H_gap.neg_mem hmem))) hr2_ne
                      have hec := realize_exactCosetForm φ hqf hp hc xs H_gap Hs hstep0 a_hi (by omega : -r2 ≠ 0) hnot_zero
                      dsimp only at hec
                      rw [hr2_eq, OAGForm.realize_and, OAGForm.realize_and, hec]
                      refine ⟨⟨⟨step0, hstep0⟩, ?_⟩, y', ⟨?_, hM_y⟩, hψ⟩
                      · simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
                          Fin.cons_zero, hr2_ne, ↓reduceIte]
                        exact ⟨step0, hstep0, hdp1, hdp2⟩
                      · have : y' - (a_hi.eval xs + (-r2) • step0) = -((a_hi.eval xs - y') - r2 • step0) := by
                          rw [neg_zsmul]; abel
                        rw [this]; exact H_gap.neg_mem hr2_mem
                    · -- Wide middle (discrete with `r1 > 2*K + M_all` and `r2 > K`)
                      have hwide_gap : ∀ step : G, IsStep H_gap step →
                          0 < (a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step ∧
                          (a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step ∉ H_gap := by
                        intro step hst
                        have ⟨hp0, hn0⟩ := hdiscPos_of_lt ((2 * K + M_all + 1 : ℕ) : ℤ) (by omega) (by omega)
                        have hdiff_st : ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step) -
                            ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step0) ∈ H_gap := by
                          have : ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step) -
                              ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step0) =
                              ((2 * K + M_all + 1 : ℕ) : ℤ) • (step0 - step) := by rw [zsmul_sub]; abel
                          rw [this]; exact H_gap.zsmul_mem (isStep_diff_mem hstep0 hst) _
                        exact ⟨(pos_iff_of_diff_mem hdiff_st hn0).2 hp0, fun hm => hn0 (by
                          have : (a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step0 =
                              ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step) -
                              (((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step) -
                                ((a_hi.eval xs - a_lo.eval xs) - ((2 * K + M_all + 1 : ℕ) : ℤ) • step0)) := by abel
                          rw [this]; exact H_gap.sub_mem hm hdiff_st)⟩
                      refine ⟨_, List.mem_cons_self, ?_⟩
                      have hwm := realize_wideMidForm φ hqf hp hc xs H_gap Hs a_lo a_hi hlt rfl hcut hwide_gap
                      dsimp only at hwm
                      rw [OAGForm.realize_and, OAGForm.realize_or, OAGForm.realize_not, hwm]
                      refine ⟨Or.inr ?_, y', ⟨hylo, hyhi, heq_lo, heq_hi, fun st hst => ?_, hM_y⟩, hψ⟩
                      · simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
                          Fin.cons_zero, Nat.cast_ne_zero.2 (Nat.succ_ne_zero _), ↓reduceIte]
                        exact ⟨step0, hstep0, hwide_gap step0 hstep0⟩
                      · have hst_diff : step0 - st ∈ H_gap := isStep_diff_mem hstep0 hst
                        have hd1 : ((y' - a_lo.eval xs) - (K : ℤ) • st) - (r1 - (K : ℤ)) • step0 ∈ H_gap := by
                          have : ((y' - a_lo.eval xs) - (K : ℤ) • st) - (r1 - (K : ℤ)) • step0 =
                              ((y' - a_lo.eval xs) - r1 • step0) + (K : ℤ) • (step0 - st) := by
                            rw [sub_zsmul, zsmul_sub]; abel
                          rw [this]; exact H_gap.add_mem hr1_mem (H_gap.zsmul_mem hst_diff K)
                        have hn1 : (r1 - (K : ℤ)) • step0 ∉ H_gap := by rw [zsmul_step_mem_iff hstep0]; omega
                        have hd2 : ((a_hi.eval xs - y') - (K : ℤ) • st) - (r2 - (K : ℤ)) • step0 ∈ H_gap := by
                          have : ((a_hi.eval xs - y') - (K : ℤ) • st) - (r2 - (K : ℤ)) • step0 =
                              ((a_hi.eval xs - y') - r2 • step0) + (K : ℤ) • (step0 - st) := by
                            rw [sub_zsmul, zsmul_sub]; abel
                          rw [this]; exact H_gap.add_mem hr2_mem (H_gap.zsmul_mem hst_diff K)
                        have hn2 : (r2 - (K : ℤ)) • step0 ∉ H_gap := by rw [zsmul_step_mem_iff hstep0]; omega
                        refine ⟨(pos_iff_of_diff_mem hd1 hn1).2 (zsmul_pos hstep0.1 (by omega)),
                          fun hm => hn1 (by
                            have : (r1 - (K : ℤ)) • step0 = ((y' - a_lo.eval xs) - (K : ℤ) • st) -
                                (((y' - a_lo.eval xs) - (K : ℤ) • st) - (r1 - (K : ℤ)) • step0) := by abel
                            rw [this]; exact H_gap.sub_mem hm hd1),
                          (pos_iff_of_diff_mem hd2 hn2).2 (zsmul_pos hstep0.1 (by omega)),
                          fun hm => hn2 (by
                            have : (r2 - (K : ℤ)) • step0 = ((a_hi.eval xs - y') - (K : ℤ) • st) -
                                (((a_hi.eval xs - y') - (K : ℤ) • st) - (r2 - (K : ℤ)) • step0) := by abel
                            rw [this]; exact H_gap.sub_mem hm hd2)⟩
                · -- Wide middle (dense `H_gap`)
                  refine ⟨_, List.mem_cons_self, ?_⟩
                  have hwm := realize_wideMidForm φ hqf hp hc xs H_gap Hs a_lo a_hi hlt rfl hcut
                    (fun st hst => absurd ⟨st, hst⟩ hdisc)
                  dsimp only at hwm
                  rw [OAGForm.realize_and, OAGForm.realize_or, OAGForm.realize_not, hwm]
                  exact ⟨Or.inl hdisc, y', ⟨hylo, hyhi, heq_lo, heq_hi,
                    fun st hst => absurd ⟨st, hst⟩ hdisc, hM_y⟩, hψ⟩

/-- Full group quantifier elimination theorem: `elimAllG φ` is semantically equivalent to `φ`! -/
theorem realize_elimAllG :
    ∀ {n m : ℕ} (φ : OAGForm n m), φ.primesValid → φ.congrPlusModValid →
      ∀ (xs : Fin n → G) (Hs : Fin m → CSub G),
        (elimAllG φ).Realize xs Hs ↔ φ.Realize xs Hs
  | _, _, .atom _, _, _, _, _ => Iff.rfl
  | _, _, .falsum, _, _, _, _ => Iff.rfl
  | _, _, .imp φ ψ, hp, hc, xs, Hs => by
    simp only [elimAllG, OAGForm.Realize]
    rw [realize_elimAllG φ hp.1 hc.1 xs Hs, realize_elimAllG ψ hp.2 hc.2 xs Hs]
  | _, _, .exG φ, hp, hc, xs, Hs => by
    have hv := elimAllG_valid φ hp hc
    simp only [elimAllG, OAGForm.Realize]
    rw [realize_elimOneG (elimAllG φ) hv.1 hv.2.1 hv.2.2 xs Hs]
    exact exists_congr fun y => realize_elimAllG φ hp hc (Fin.cons y xs) Hs
  | _, _, .exS p φ, hp, hc, xs, Hs => by
    simp only [elimAllG, OAGForm.Realize]
    exact exists_congr fun S => and_congr_right fun _ => realize_elimAllG φ hp.2 hc xs (Fin.cons S Hs)
  | _, _, .exJ φ, hp, hc, xs, Hs => by
    simp only [elimAllG, OAGForm.Realize]
    exact exists_congr fun H => and_congr_right fun _ => realize_elimAllG φ hp hc xs (Fin.cons H Hs)

end QE6

end FODecide.OrderedAbelianGroups
