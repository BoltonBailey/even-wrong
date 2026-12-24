module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import NotWrong.Tactics.Procedures.ColoredOrders

/-!
# Computable Decision Procedure for Ordered Abelian Groups (`Th(OAG)`)

Following Gurevich (1964), Schmitt (1982), and Cluckers–Halupczok (2011), we reduce the
first-order theory of ordered abelian groups (`orderedAddGroupLang`) to the first-order theory
of colored linear orders (`ColoredOrders.lean`, Läuchli–Leonard 1966).

## Structure of this file
1. **Convex subgroups** `CSub G` and their linear order under inclusion.
2. **Definable convex subgroups** `H_n n a` (for `n ≥ 2`): `a ∈ K + nG ↔ H_n n a < K`.
3. **Archimedean jumps** `archLower d < archUpper d` and the interval-congruence criterion.
4. **Spine structure, relative quantifier elimination, spine realization, and `dp`**.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

open ColoredOrders

/-! ## Section 1: Convex Subgroups of an Ordered Abelian Group -/

/-- A convex subgroup of an ordered abelian group `G`. -/
structure CSub (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] where
  toAddSubgroup : AddSubgroup G
  convex' : ∀ {x y : G}, 0 ≤ y → y ≤ x → x ∈ toAddSubgroup → y ∈ toAddSubgroup

namespace CSub

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

instance : SetLike (CSub G) G where
  coe H := (H.toAddSubgroup : Set G)
  coe_injective := fun ⟨H1, _⟩ ⟨H2, _⟩ h => by
    congr 1; exact SetLike.coe_injective h

@[ext] theorem ext {H1 H2 : CSub G} (h : ∀ x, x ∈ H1 ↔ x ∈ H2) : H1 = H2 :=
  SetLike.ext h

@[simp] theorem mem_toAddSubgroup (H : CSub G) (x : G) :
    x ∈ H.toAddSubgroup ↔ x ∈ H := Iff.rfl

theorem zero_mem (H : CSub G) : (0 : G) ∈ H := H.toAddSubgroup.zero_mem
theorem add_mem (H : CSub G) {x y : G} (hx : x ∈ H) (hy : y ∈ H) : x + y ∈ H :=
  H.toAddSubgroup.add_mem hx hy
theorem neg_mem (H : CSub G) {x : G} (hx : x ∈ H) : -x ∈ H := H.toAddSubgroup.neg_mem hx
theorem sub_mem (H : CSub G) {x y : G} (hx : x ∈ H) (hy : y ∈ H) : x - y ∈ H :=
  H.toAddSubgroup.sub_mem hx hy
theorem nsmul_mem (H : CSub G) {x : G} (hx : x ∈ H) (n : ℕ) : n • x ∈ H :=
  H.toAddSubgroup.nsmul_mem hx n
theorem zsmul_mem (H : CSub G) {x : G} (hx : x ∈ H) (k : ℤ) : k • x ∈ H :=
  H.toAddSubgroup.zsmul_mem hx k

theorem sum_mem (H : CSub G) {ι : Type*} (s : Finset ι) {f : ι → G} (hf : ∀ i ∈ s, f i ∈ H) :
    s.sum f ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact H.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem abs_mem_iff (H : CSub G) (x : G) : |x| ∈ H ↔ x ∈ H := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact H.toAddSubgroup.neg_mem_iff

theorem mem_of_abs_le (H : CSub G) {x y : G} (hle : |y| ≤ |x|) (hx : x ∈ H) : y ∈ H :=
  (H.abs_mem_iff y).1 (H.convex' (abs_nonneg y) hle ((H.abs_mem_iff x).2 hx))

theorem mem_of_between (H : CSub G) {a b c : G} (ha : a ∈ H) (hc : c ∈ H)
    (hab : a ≤ b) (hbc : b ≤ c) : b ∈ H := by
  have h1 : 0 ≤ b - a := sub_nonneg.2 hab
  have h2 : b - a ≤ c - a := sub_le_sub_right hbc a
  have hba : b - a ∈ H := H.convex' h1 h2 (H.sub_mem hc ha)
  simpa using H.add_mem hba ha

theorem lt_of_mem_of_not_mem_pos (H : CSub G) {x y : G}
    (hx : x ∈ H) (hy : y ∉ H) (hypos : 0 < y) : x < y := by
  by_contra hge
  have hle : y ≤ x := le_of_not_gt hge
  exact hy (H.convex' (le_of_lt hypos) hle hx)

/-- Bottom convex subgroup `{0}`. -/
def bot : CSub G where
  toAddSubgroup := ⊥
  convex' := fun h0y hyx hx => by
    rw [AddSubgroup.mem_bot] at hx ⊢
    rw [hx] at hyx
    exact le_antisymm hyx h0y

/-- Top convex subgroup `G`. -/
def top : CSub G where
  toAddSubgroup := ⊤
  convex' := fun _ _ _ => trivial

/-- Convex subgroups are linearly ordered by inclusion. -/
theorem subset_total (H1 H2 : CSub G) : (∀ x ∈ H1, x ∈ H2) ∨ (∀ x ∈ H2, x ∈ H1) := by
  by_cases h : ∀ x ∈ H1, x ∈ H2
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨a, ha1, ha2⟩ := h
    have ha_abs1 : |a| ∈ H1 := (H1.abs_mem_iff a).2 ha1
    have ha_abs2 : |a| ∉ H2 := fun h2 => ha2 ((H2.abs_mem_iff a).1 h2)
    intro x hx2
    have hlt : |x| < |a| := by
      by_contra hge
      have hle : |a| ≤ |x| := le_of_not_gt hge
      exact ha_abs2 (H2.convex' (abs_nonneg a) hle ((H2.abs_mem_iff x).2 hx2))
    exact H1.mem_of_abs_le (le_of_lt hlt) ha1

noncomputable instance : LinearOrder (CSub G) where
  le H1 H2 := ∀ x ∈ H1, x ∈ H2
  le_refl _ _ h := h
  le_trans _ _ _ h12 h23 x hx := h23 x (h12 x hx)
  le_antisymm _ _ h12 h21 := SetLike.ext fun x => ⟨h12 x, h21 x⟩
  le_total := subset_total
  toDecidableLE := Classical.decRel _

instance : BoundedOrder (CSub G) where
  bot := bot
  top := top
  bot_le H x hx := by
    change x ∈ (⊥ : AddSubgroup G) at hx
    rw [AddSubgroup.mem_bot] at hx
    exact hx ▸ H.zero_mem
  le_top _ _ _ := trivial

theorem le_iff {H1 H2 : CSub G} : H1 ≤ H2 ↔ ∀ x ∈ H1, x ∈ H2 := Iff.rfl

theorem lt_iff {H1 H2 : CSub G} : H1 < H2 ↔ H1 ≤ H2 ∧ ∃ x ∈ H2, x ∉ H1 := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨hle, hnot⟩
    refine ⟨hle, ?_⟩
    rw [le_iff] at hnot
    push Not at hnot
    exact hnot
  · rintro ⟨hle, x, hx2, hx1⟩
    exact ⟨hle, fun h21 => hx1 (h21 x hx2)⟩

/-- Key divisibility property of convex subgroups: for `H ≤ K` and `k ∈ K`, `k ∈ H + nG ↔ k ∈ H + nK`. -/
theorem mem_add_nsmul_iff_within {H K : CSub G} (hHK : H ≤ K) {n : ℕ} (hn : 1 ≤ n)
    {k : G} (hk : k ∈ K) :
    (∃ h ∈ H, ∃ y : G, k = h + n • y) ↔ (∃ h ∈ H, ∃ y ∈ K, k = h + n • y) := by
  constructor
  · rintro ⟨h, hh, y, rfl⟩
    refine ⟨h, hh, y, ?_, rfl⟩
    have hny : n • y ∈ K := by
      have : n • y = (h + n • y) - h := by abel
      rw [this]; exact K.sub_mem hk (hHK h hh)
    have habs : |y| ≤ |n • y| := by
      have h1 : |n • y| = n • |y| := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy, abs_of_nonneg (nsmul_nonneg hy n)]
        · rw [abs_of_nonpos hy, abs_of_nonpos (nsmul_nonpos hy n), ← smul_neg]
      rw [h1]
      have hsub : 1 ≤ n := hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hsub
      rw [add_nsmul, one_nsmul]
      exact le_add_of_nonneg_left (nsmul_nonneg (abs_nonneg y) m)
    exact K.mem_of_abs_le habs hny
  · rintro ⟨h, hh, y, _, rfl⟩
    exact ⟨h, hh, y, rfl⟩

/-- Intersection of any family of convex subgroups. -/
def iInf' {ι : Sort*} (f : ι → CSub G) : CSub G where
  toAddSubgroup := ⨅ i, (f i).toAddSubgroup
  convex' := fun h0y hyx hx => by
    rw [AddSubgroup.mem_iInf] at hx ⊢
    intro i; exact (f i).convex' h0y hyx (hx i)

/-- Union of any nonempty family of convex subgroups (valid because `CSub G` is linearly ordered!). -/
def sSup' (S : Set (CSub G)) : CSub G where
  toAddSubgroup :=
    { carrier := {x | x = 0 ∨ ∃ H ∈ S, x ∈ H}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro x y (rfl | ⟨H1, h1, hx⟩) (rfl | ⟨H2, h2, hy⟩)
        · exact Or.inl (add_zero 0)
        · exact Or.inr ⟨H2, h2, by simpa using hy⟩
        · exact Or.inr ⟨H1, h1, by simpa using hx⟩
        · rcases le_total H1 H2 with h12 | h21
          · exact Or.inr ⟨H2, h2, H2.add_mem (h12 x hx) hy⟩
          · exact Or.inr ⟨H1, h1, H1.add_mem hx (h21 y hy)⟩
      neg_mem' := by
        rintro x (rfl | ⟨H, hS, hx⟩)
        · exact Or.inl neg_zero
        · exact Or.inr ⟨H, hS, H.neg_mem hx⟩ }
  convex' := by
    rintro x y h0y hyx (rfl | ⟨H, hS, hx⟩)
    · exact Or.inl (le_antisymm hyx h0y)
    · exact Or.inr ⟨H, hS, H.convex' h0y hyx hx⟩

end CSub

/-! ## Section 2: Definable Convex Subgroups `H_n n a` -/

section DefinableConvex

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Auxiliary set `S_n(a) = {x ∈ G | ∀ y ∈ G, |x| < |a - n • y|}`. -/
def S_n (n : ℕ) (a : G) : Set G :=
  {x : G | ∀ y : G, |x| < |a - n • y|}

/-- The stabilizer `H_n(a) = {x ∈ G | ∀ z ∈ S_n(a), z + x ∈ S_n(a)}`. -/
def H_n (n : ℕ) (a : G) : CSub G where
  toAddSubgroup :=
    { carrier := {x : G | ∀ z ∈ S_n n a, z + x ∈ S_n n a}
      zero_mem' := fun z hz => by simpa using hz
      add_mem' := fun {x y} hx hy z hz => by
        have h1 := hy (z + x) (hx z hz)
        rwa [add_assoc] at h1
      neg_mem' := fun {x} hx z hz => by
        have hneg_S : ∀ u ∈ S_n n a, -u ∈ S_n n a := fun u hu y => by
          rw [abs_neg]; exact hu y
        have h1 : -z + x ∈ S_n n a := hx (-z) (hneg_S z hz)
        have h2 : -(-z + x) ∈ S_n n a := hneg_S _ h1
        simpa [sub_eq_add_neg, add_comm] using h2 }
  convex' := by
    intro x u h0u hux hx z hz y
    -- Show `|z + u| < |a - n • y|` using `z ∈ S_n`, `z + x ∈ S_n`, and `0 + x ∈ S_n` (if `0 ∈ S_n`).
    have hzx : z + x ∈ S_n n a := hx z hz
    have h0S : (0 : G) ∈ S_n n a := fun w => by
      rw [abs_zero]; exact lt_of_le_of_lt (abs_nonneg z) (hz w)
    have hxS : x ∈ S_n n a := by simpa using hx 0 h0S
    rcases le_total 0 z with hz0 | hz0
    · -- `0 ≤ z` and `0 ≤ u ≤ x`, so `|z + u| = z + u ≤ z + x = |z + x|`
      have h1 : |z + u| ≤ |z + x| := by
        rw [abs_of_nonneg (add_nonneg hz0 h0u), abs_of_nonneg (add_nonneg hz0 (le_trans h0u hux))]
        exact add_le_add_right hux z
      exact lt_of_le_of_lt h1 (hzx y)
    · -- `z ≤ 0` and `0 ≤ u ≤ x`
      rcases le_total 0 (z + u) with hzu | hzu
      · -- `0 ≤ z + u ≤ u ≤ x = |x|`
        have h1 : |z + u| ≤ |x| := by
          rw [abs_of_nonneg hzu, abs_of_nonneg (le_trans h0u hux)]
          exact le_trans (add_le_of_nonpos_left hz0) hux
        exact lt_of_le_of_lt h1 (hxS y)
      · -- `z ≤ z + u ≤ 0`, so `|z + u| = -(z + u) ≤ -z = |z|`
        have h1 : |z + u| ≤ |z| := by
          rw [abs_of_nonpos hzu, abs_of_nonpos hz0]
          exact neg_le_neg (le_add_of_nonneg_right h0u)
        exact lt_of_le_of_lt h1 (hz y)

theorem H_n_eq_top_of_mem_nsmul {n : ℕ} {a : G} (h : ∃ y : G, a = n • y) :
    H_n n a = ⊤ := by
  ext x
  constructor
  · intro _; trivial
  · intro _ z hz
    obtain ⟨y, rfl⟩ := h
    have := hz y
    simp only [sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (abs_nonneg z))

theorem not_mem_H_n_add_nsmul {n : ℕ} {a : G} (hna : ¬ ∃ y : G, a = n • y) :
    ¬ ∃ h ∈ H_n n a, ∃ y : G, a = h + n • y := by
  rintro ⟨h, hh, y, rfl⟩
  have h0S : (0 : G) ∈ S_n n (h + n • y) := fun w => by
    rw [abs_zero]
    exact abs_pos.2 (fun heq => hna ⟨w, sub_eq_zero.1 heq⟩)
  have hhS : h ∈ S_n n (h + n • y) := by simpa using hh 0 h0S
  have hlt := hhS y
  simp only [add_sub_cancel_right] at hlt
  exact lt_irrefl _ hlt

/-- **Fundamental Theorem of `H_n`**: for `n ≥ 2` and `a ∉ nG`, `H_n n a` is the largest convex
    subgroup `K` with `a ∉ K + nG`; equivalently, `a ∈ K + nG ↔ H_n n a < K`. -/
theorem le_H_n_of_not_mem_add_nsmul {n : ℕ} (hn : 2 ≤ n) {a : G}
    {K : CSub G} (hK : ¬ ∃ h ∈ K, ∃ y : G, a = h + n • y) :
    K ≤ H_n n a := by
  intro x hx z hz y
  by_contra hge
  have hle : |a - n • y| ≤ |z + x| := le_of_not_gt hge
  -- First, `|a - n • y|` cannot be bounded by any element of `K`, otherwise `a - n • y ∈ K`
  have hnot_in_K : a - n • y ∉ K := fun hmem =>
    hK ⟨a - n • y, hmem, y, by abel⟩
  have habs_not_in_K : ∀ u ∈ K, |u| < |a - n • y| := fun u hu => by
    by_contra h
    exact hnot_in_K (K.mem_of_abs_le (le_of_not_gt h) hu)
  -- In particular `|z| > |x|` (else `|z + x| ≤ 2 • |x| ∈ K`)
  have hx_lt_z : |x| < |z| := by
    by_contra hzx
    have h1 : |z + x| ≤ |x| + |x| := le_trans (abs_add_le z x) (add_le_add_left (le_of_not_gt hzx) _)
    have h2 : |a - n • y| ≤ |x| + |x| := le_trans hle h1
    have h2x : |x| + |x| ∈ K := K.add_mem ((K.abs_mem_iff x).2 hx) ((K.abs_mem_iff x).2 hx)
    exact hnot_in_K (K.mem_of_abs_le (by rwa [abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg x))]) h2x)
  have hle2 : |a - n • y| ≤ |z| + |x| := le_trans hle (abs_add_le z x)
  -- Since `n - 1 ≥ 1` and `(n - 1) • |x| ∈ K`, we have `(n - 1) • |x| < |a - n • y|`
  have hnm1 : (n - 1) • |x| < |a - n • y| := by
    have hmem : (n - 1) • |x| ∈ K := K.nsmul_mem ((K.abs_mem_iff x).2 hx) (n - 1)
    have := habs_not_in_K _ hmem
    rwa [abs_of_nonneg (nsmul_nonneg (abs_nonneg x) (n - 1))] at this
  -- Also `2 • |x| ≤ n • |x|` since `2 ≤ n`
  have h2le : |x| + |x| ≤ n • |x| := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [add_nsmul, two_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg (abs_nonneg x) m)
  have hn_eq : (n - 1) • |x| + |x| = n • |x| := by
    have : n - 1 + 1 = n := by omega
    rw [← succ_nsmul, this]
  -- Shift `y` by `± |x|` to make `|a - n • y'| < |z|`, contradicting `z ∈ S_n n a`!
  rcases le_total 0 (a - n • y) with hpos | hneg
  · -- `a - n • y ≥ 0`: set `y' = y + |x|`
    have habs_eq : |a - n • y| = a - n • y := abs_of_nonneg hpos
    rw [habs_eq] at hle2 hnm1
    have hdiff : a - n • (y + |x|) = (a - n • y) - n • |x| := by rw [smul_add]; abel
    have hlt_z : |a - n • (y + |x|)| < |z| := by
      rw [hdiff, abs_lt]
      constructor
      · -- `-|z| < (a - n • y) - n • |x|`
        have h1 : -|x| < (a - n • y) - n • |x| := by
          rw [← hn_eq, sub_add_eq_sub_sub, lt_sub_iff_add_lt]
          have : -|x| + |x| = 0 := neg_add_cancel |x|
          rw [← sub_pos] at hnm1
          calc -|x| + |x| = 0 := this
            _ < (a - n • y) - (n - 1) • |x| := hnm1
        exact lt_trans (neg_lt_neg hx_lt_z) h1
      · -- `(a - n • y) - n • |x| < |z|`
        have h1 : (a - n • y) - n • |x| ≤ (|z| + |x|) - (|x| + |x|) := sub_le_sub hle2 h2le
        have h2 : (|z| + |x|) - (|x| + |x|) = |z| - |x| := by abel
        rw [h2] at h1
        exact lt_of_le_of_lt h1 (sub_lt_self |z| (by
          by_contra h0
          have hx0 : |x| = 0 := le_antisymm (le_of_not_gt h0) (abs_nonneg x)
          rw [hx0, add_zero] at hle2
          exact not_lt_of_ge hle2 (by rw [← habs_eq]; exact hz y)))
    exact not_lt_of_gt hlt_z (hz (y + |x|))
  · -- `a - n • y ≤ 0`: set `y' = y - |x|`
    have habs_eq : |a - n • y| = -(a - n • y) := abs_of_nonpos hneg
    rw [habs_eq] at hle2 hnm1
    have hdiff : a - n • (y - |x|) = (a - n • y) + n • |x| := by rw [smul_sub]; abel
    have hlt_z : |a - n • (y - |x|)| < |z| := by
      rw [hdiff, abs_lt]
      constructor
      · -- `-|z| < (a - n • y) + n • |x|`
        have h1 : -(|z| + |x|) + (|x| + |x|) ≤ (a - n • y) + n • |x| :=
          add_le_add (neg_le.1 hle2) h2le
        have h2 : -(|z| + |x|) + (|x| + |x|) = -|z| + |x| := by abel
        rw [h2] at h1
        have hxpos : 0 < |x| := by
          by_contra h0
          have hx0 : |x| = 0 := le_antisymm (le_of_not_gt h0) (abs_nonneg x)
          rw [hx0, add_zero] at hle2
          exact not_lt_of_ge hle2 (by rw [← habs_eq]; exact hz y)
        exact lt_of_lt_of_le (lt_add_of_pos_right (-|z|) hxpos) h1
      · -- `(a - n • y) + n • |x| < |z|`
        have h1 : (a - n • y) + n • |x| < |x| := by
          have hneg' : (a - n • y) + (n - 1) • |x| < 0 := by
            have := add_lt_add_right hnm1 (a - n • y)
            rwa [add_neg_cancel] at this
          calc (a - n • y) + n • |x|
              = ((a - n • y) + (n - 1) • |x|) + |x| := by rw [← hn_eq, add_assoc]
            _ < 0 + |x| := add_lt_add_left hneg' |x|
            _ = |x| := zero_add |x|
        exact lt_trans h1 hx_lt_z
    exact not_lt_of_gt hlt_z (hz (y - |x|))

theorem mem_add_nsmul_iff_H_n_lt {n : ℕ} (hn : 2 ≤ n) {a : G}
    (hna : ¬ ∃ y : G, a = n • y) (K : CSub G) :
    (∃ h ∈ K, ∃ y : G, a = h + n • y) ↔ H_n n a < K := by
  constructor
  · intro hmem
    by_contra hle
    have hKH : K ≤ H_n n a := le_of_not_gt hle
    obtain ⟨h, hh, y, rfl⟩ := hmem
    exact not_mem_H_n_add_nsmul hna ⟨h, hKH h hh, y, rfl⟩
  · intro hlt
    by_contra hnot
    exact not_le_of_gt hlt (le_H_n_of_not_mem_add_nsmul hn hnot)

theorem H_n_add_nsmul {n : ℕ} (a b : G) : H_n n (a + n • b) = H_n n a := by
  have hS : S_n n (a + n • b) = S_n n a := by
    ext x; simp only [S_n, Set.mem_setOf_eq]
    constructor
    · intro h y
      have := h (y + b)
      rwa [smul_add, show a + n • b - (n • y + n • b) = a - n • y by abel] at this
    · intro h y
      have := h (y - b)
      rwa [smul_sub, show a - (n • y - n • b) = a + n • b - n • y by abel] at this
  ext x; change (∀ z ∈ S_n n (a + n • b), z + x ∈ S_n n (a + n • b)) ↔ _
  rw [hS]; rfl

theorem H_n_neg {n : ℕ} (a : G) : H_n n (-a) = H_n n a := by
  have hS : S_n n (-a) = S_n n a := by
    ext x; simp only [S_n, Set.mem_setOf_eq]
    constructor
    · intro h y
      have := h (-y)
      rwa [smul_neg, show -a - -(n • y) = -(a - n • y) by abel, abs_neg] at this
    · intro h y
      have := h (-y)
      rwa [smul_neg, show a - -(n • y) = -(-a - n • y) by abel, abs_neg] at this
  ext x; change (∀ z ∈ S_n n (-a), z + x ∈ S_n n (-a)) ↔ _
  rw [hS]; rfl

theorem H_n_add_of_ne {n : ℕ} (hn : 2 ≤ n) {a b : G}
    (ha : ¬ ∃ y : G, a = n • y) (hb : ¬ ∃ y : G, b = n • y)
    (hne : H_n n a ≠ H_n n b) :
    (¬ ∃ y : G, a + b = n • y) ∧ H_n n (a + b) = max (H_n n a) (H_n n b) := by
  wlog hlt : H_n n a < H_n n b generalizing a b
  · have hgt : H_n n b < H_n n a := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have ⟨h1, h2⟩ := this hb ha hne.symm hgt
    rw [add_comm] at h1
    rw [add_comm, max_comm] at h2
    exact ⟨h1, h2⟩
  have ha_in : ∃ h ∈ H_n n b, ∃ y : G, a = h + n • y :=
    (mem_add_nsmul_iff_H_n_lt hn ha (H_n n b)).2 hlt
  have hab_not : ¬ ∃ h ∈ H_n n b, ∃ y : G, a + b = h + n • y := by
    rintro ⟨h1, hh1, y1, heq1⟩
    obtain ⟨h2, hh2, y2, rfl⟩ := ha_in
    exact not_mem_H_n_add_nsmul hb
      ⟨h1 - h2, (H_n n b).sub_mem hh1 hh2, y1 - y2, by
        rw [smul_sub]
        have : b = (h2 + n • y2 + b) - (h2 + n • y2) := by abel
        rw [this, heq1]; abel⟩
  have hab_ndiv : ¬ ∃ y : G, a + b = n • y := fun ⟨y, hy⟩ =>
    hab_not ⟨0, (H_n n b).zero_mem, y, by simpa using hy⟩
  refine ⟨hab_ndiv, ?_⟩
  rw [max_eq_right (le_of_lt hlt)]
  apply le_antisymm
  · by_contra hgt
    have hlt2 : H_n n b < H_n n (a + b) := lt_of_not_ge hgt
    have hb_in : ∃ h ∈ H_n n (a + b), ∃ y : G, b = h + n • y :=
      (mem_add_nsmul_iff_H_n_lt hn hb (H_n n (a + b))).2 hlt2
    have ha_in2 : ∃ h ∈ H_n n (a + b), ∃ y : G, a = h + n • y :=
      (mem_add_nsmul_iff_H_n_lt hn ha (H_n n (a + b))).2 (lt_trans hlt hlt2)
    obtain ⟨h1, hh1, y1, rfl⟩ := ha_in2
    obtain ⟨h2, hh2, y2, rfl⟩ := hb_in
    exact not_mem_H_n_add_nsmul hab_ndiv
      ⟨h1 + h2, (H_n n _).add_mem hh1 hh2, y1 + y2, by rw [smul_add]; abel⟩
  · exact le_H_n_of_not_mem_add_nsmul hn hab_not

end DefinableConvex

/-! ## Section 3: Archimedean Jumps and the Interval–Congruence Criterion -/

section ArchimedeanJumps

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The largest convex subgroup not containing `d` (`V(d)`). -/
def archLower (d : G) : CSub G :=
  CSub.sSup' {H : CSub G | d ∉ H}

/-- The smallest convex subgroup containing `d` (`V(d)^+`). -/
def archUpper (d : G) : CSub G :=
  CSub.iInf' (fun H : {H : CSub G // d ∈ H} => H.1)

theorem not_mem_archLower {d : G} (hd : d ≠ 0) : d ∉ archLower d := by
  rintro (h0 | ⟨H, hH, hdH⟩)
  · exact hd h0
  · exact hH hdH

theorem mem_archUpper (d : G) : d ∈ archUpper d := by
  change d ∈ ⨅ H : {H : CSub G // d ∈ H}, H.1.toAddSubgroup
  rw [AddSubgroup.mem_iInf]
  intro H; exact H.2

theorem le_archLower_of_not_mem {d : G} {H : CSub G} (h : d ∉ H) : H ≤ archLower d :=
  fun _ hx => Or.inr ⟨H, h, hx⟩

theorem archUpper_le_of_mem {d : G} {H : CSub G} (h : d ∈ H) : archUpper d ≤ H := fun x hx => by
  change x ∈ ⨅ K : {K : CSub G // d ∈ K}, K.1.toAddSubgroup at hx
  rw [AddSubgroup.mem_iInf] at hx
  exact hx ⟨H, h⟩

theorem archLower_lt_archUpper {d : G} (hd : d ≠ 0) : archLower d < archUpper d := by
  by_contra h
  exact not_mem_archLower hd (le_of_not_gt h d (mem_archUpper d))

theorem archUpper_mem_iff_exists_nsmul {d : G} (x : G) :
    x ∈ archUpper d ↔ ∃ n : ℕ, |x| ≤ n • |d| := by
  constructor
  · intro hx
    -- The set `{y | ∃ n, |y| ≤ n • |d|}` is a convex subgroup containing `d`!
    let K : CSub G :=
      { toAddSubgroup :=
          { carrier := {y | ∃ n : ℕ, |y| ≤ n • |d|}
            zero_mem' := ⟨0, by simp⟩
            add_mem' := fun {u v} ⟨n1, h1⟩ ⟨n2, h2⟩ =>
              ⟨n1 + n2, by
                rw [add_nsmul]
                exact le_trans (abs_add_le u v) (add_le_add h1 h2)⟩
            neg_mem' := fun {u} ⟨n, hn⟩ => ⟨n, by rwa [abs_neg]⟩ }
        convex' := fun {u v} h0v hvu ⟨n, hn⟩ =>
          ⟨n, le_trans (by rwa [abs_of_nonneg h0v])
            (le_trans hvu (le_trans (le_abs_self u) hn))⟩ }
    have hdK : d ∈ K := ⟨1, by simp⟩
    exact archUpper_le_of_mem hdK x hx
  · rintro ⟨n, hn⟩
    have hnd : n • |d| ∈ archUpper d :=
      (archUpper d).nsmul_mem (((archUpper d).abs_mem_iff d).2 (mem_archUpper d)) n
    exact (archUpper d).mem_of_abs_le (by rwa [abs_of_nonneg (nsmul_nonneg (abs_nonneg d) n)]) hnd

theorem archLower_mem_iff_forall_nsmul {d : G} (hd : d ≠ 0) (x : G) :
    x ∈ archLower d ↔ ∀ n : ℕ, n • |x| < |d| := by
  constructor
  · intro hx n
    by_contra hge
    have hle : |d| ≤ n • |x| := le_of_not_gt hge
    have hnx : n • |x| ∈ archLower d :=
      (archLower d).nsmul_mem (((archLower d).abs_mem_iff x).2 hx) n
    exact not_mem_archLower hd ((archLower d).mem_of_abs_le
      (by rwa [abs_of_nonneg (nsmul_nonneg (abs_nonneg x) n)]) hnx)
  · intro hall
    -- The convex subgroup generated by `x` does not contain `d`
    let K : CSub G :=
      { toAddSubgroup :=
          { carrier := {y | ∃ n : ℕ, |y| ≤ n • |x|}
            zero_mem' := ⟨0, by simp⟩
            add_mem' := fun {u v} ⟨n1, h1⟩ ⟨n2, h2⟩ =>
              ⟨n1 + n2, by rw [add_nsmul]; exact le_trans (abs_add_le u v) (add_le_add h1 h2)⟩
            neg_mem' := fun {u} ⟨n, hn⟩ => ⟨n, by rwa [abs_neg]⟩ }
        convex' := fun {u v} h0v hvu ⟨n, hn⟩ =>
          ⟨n, le_trans (by rwa [abs_of_nonneg h0v])
            (le_trans hvu (le_trans (le_abs_self u) hn))⟩ }
    have hdK : d ∉ K := fun ⟨n, hn⟩ => not_lt_of_ge hn (hall n)
    exact le_archLower_of_not_mem hdK x ⟨1, by simp⟩

/-- A jump `archLower d < archUpper d` is either discrete (has a minimal positive element mod
    `archLower d`) or dense (for every `M ≥ 1` and `x ∈ archUpper d \ archLower d`, `x > 0`,
    there exists `u > 0` in `archUpper d \ archLower d` with `M • u < x`). -/
def JumpDiscrete (d : G) : Prop :=
  ∃ e ∈ archUpper d, 0 < e ∧ e ∉ archLower d ∧
    ∀ x ∈ archUpper d, 0 < x → x ∉ archLower d → e - x ≤ 0 ∨ e - x ∈ archLower d

/-- In a dense Archimedean jump, for every `M ≥ 1` and every `x ∈ archUpper d \ archLower d`
    with `x > 0`, there is `u ∈ archUpper d \ archLower d` with `0 < u` and `M • u < x`. -/
theorem exists_small_of_not_jumpDiscrete {d : G} (hd : 0 < d) (hdense : ¬ JumpDiscrete d) :
    ∀ (M : ℕ), 1 ≤ M → ∀ x ∈ archUpper d, 0 < x → x ∉ archLower d →
      ∃ u ∈ archUpper d, 0 < u ∧ u ∉ archLower d ∧ M • u < x ∧ x - M • u ∉ archLower d := by
  -- First prove for `M = 2` (halving), then iterate!
  have hhalf : ∀ x ∈ archUpper d, 0 < x → x ∉ archLower d →
      ∃ u ∈ archUpper d, 0 < u ∧ u ∉ archLower d ∧ u + u < x ∧ x - (u + u) ∉ archLower d := by
    intro x hxU hx0 hxL
    -- Since `x` is NOT a minimal positive element mod `archLower d`, there is `y` strictly below `x` mod `archLower d`
    have hnotmin : ¬ ∀ y ∈ archUpper d, 0 < y → y ∉ archLower d → x - y ≤ 0 ∨ x - y ∈ archLower d :=
      fun h => hdense ⟨x, hxU, hx0, hxL, h⟩
    push Not at hnotmin
    obtain ⟨y, hyU, hy0, hyL, hxy_pos, hxyL⟩ := hnotmin
    -- Wait: `0 < y < x` and `x - y ∉ archLower d`. Take `u = min y (x - y)`?
    -- Wait: `2 • min y (x - y) ≤ x`, could `2 • u = x` mod `archLower d`?
    -- If so, do ONE more step on `u` to get strictly `< u` mod `archLower d`, then `2 • u' < x`!
    let v := min y (x - y)
    have hvU : v ∈ archUpper d := by
      dsimp only [v]
      rcases le_total y (x - y) with h | h
      · rw [min_eq_left h]; exact hyU
      · rw [min_eq_right h]; exact (archUpper d).sub_mem hxU hyU
    have hv0 : 0 < v := lt_min hy0 hxy_pos
    have hvL : v ∉ archLower d := by
      dsimp only [v]
      rcases le_total y (x - y) with h | h
      · rw [min_eq_left h]; exact hyL
      · rw [min_eq_right h]; exact hxyL
    have h2v : v + v ≤ x := by
      have h1 : v ≤ y := min_le_left _ _
      have h2 : v ≤ x - y := min_le_right _ _
      have h3 : v + v ≤ y + (x - y) := add_le_add h1 h2
      simpa using h3
    -- Now find `u` strictly below `v` mod `archLower d`!
    have hnotmin_v : ¬ ∀ w ∈ archUpper d, 0 < w → w ∉ archLower d →
        v - w ≤ 0 ∨ v - w ∈ archLower d := fun h => hdense ⟨v, hvU, hv0, hvL, h⟩
    push Not at hnotmin_v
    obtain ⟨u, huU, hu0, huL, hvu_pos, hvuL⟩ := hnotmin_v
    have huv : u < v := sub_pos.1 hvu_pos
    refine ⟨u, huU, hu0, huL, lt_of_lt_of_le (add_lt_add huv huv) h2v, ?_⟩
    intro hmem
    have h1 : 0 < v - u := hvu_pos
    have h2 : v - u ≤ x - (u + u) := by
      have : v + v - (u + u) = (v - u) + (v - u) := by abel
      exact le_trans (le_add_of_nonneg_right (le_of_lt hvu_pos))
        (this ▸ sub_le_sub_right h2v (u + u))
    exact hvuL ((archLower d).convex' (le_of_lt h1) h2 hmem)
  -- Iterate halving `k` times to get `2^k • u < x` (and choose `2^k ≥ M`)
  have hpow : ∀ k : ℕ, ∀ x ∈ archUpper d, 0 < x → x ∉ archLower d →
      ∃ u ∈ archUpper d, 0 < u ∧ u ∉ archLower d ∧ (2 ^ k) • u < x ∧ x - (2 ^ k) • u ∉ archLower d := by
    intro k
    induction k with
    | zero =>
      intro x hxU hx0 hxL
      obtain ⟨u, huU, hu0, huL, h2u, hdiff⟩ := hhalf x hxU hx0 hxL
      refine ⟨u, huU, hu0, huL, ?_, ?_⟩
      · rw [pow_zero, one_nsmul]; exact lt_trans (lt_add_of_pos_right u hu0) h2u
      · rw [pow_zero, one_nsmul]
        intro hmem
        exact hdiff ((archLower d).convex' (le_of_lt (sub_pos.2 h2u))
          (sub_le_sub_left (le_of_lt (lt_add_of_pos_right u hu0)) x) hmem)
    | succ k ih =>
      intro x hxU hx0 hxL
      obtain ⟨v, hvU, hv0, hvL, h2v, hdiffv⟩ := hhalf x hxU hx0 hxL
      obtain ⟨u, huU, hu0, huL, hkv, hdiffu⟩ := ih v hvU hv0 hvL
      have h1 : (2 ^ (k + 1)) • u = (2 ^ k) • u + (2 ^ k) • u := by
        rw [pow_succ', two_mul, add_nsmul]
      refine ⟨u, huU, hu0, huL, ?_, ?_⟩
      · rw [h1]; exact lt_trans (add_lt_add hkv hkv) h2v
      · rw [h1]
        intro hmem
        have hle : x - (v + v) ≤ x - ((2 ^ k) • u + (2 ^ k) • u) :=
          sub_le_sub_left (le_of_lt (add_lt_add hkv hkv)) x
        exact hdiffv ((archLower d).convex' (le_of_lt (sub_pos.2 h2v)) hle hmem)
  intro M hM x hxU hx0 hxL
  obtain ⟨u, huU, hu0, huL, h2Mu, hdiff⟩ := hpow M x hxU hx0 hxL
  have hMle : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
  have hMu_le : M • u ≤ (2 ^ M) • u := nsmul_le_nsmul_left (le_of_lt hu0) hMle
  refine ⟨u, huU, hu0, huL, lt_of_le_of_lt hMu_le h2Mu, ?_⟩
  intro hmem
  exact hdiff ((archLower d).convex' (le_of_lt (sub_pos.2 h2Mu)) (sub_le_sub_left hMu_le x) hmem)

/-- In a dense Archimedean jump, every coset `r + M • G` intersecting `archUpper d + M • G`
    actually intersects the open interval `(0, d)`! -/
theorem exists_in_interval_of_dense_jump {d r : G} (hd : 0 < d) (hdense : ¬ JumpDiscrete d)
    {M : ℕ} (hM : 1 ≤ M)
    (hr : ∃ w ∈ archUpper d, ∃ g : G, r = w + M • g) :
    ∃ y : G, 0 < y ∧ y < d ∧ ∃ g : G, y - r = M • g := by
  obtain ⟨w, hwU, g, rfl⟩ := hr
  -- Find `u ∈ archUpper d \ archLower d` with `0 < u` and `M • u < d`
  obtain ⟨u, huU, hu0, huL, hMu_lt, hdiffL⟩ :=
    exists_small_of_not_jumpDiscrete hd hdense M hM d (mem_archUpper d) hd (not_mem_archLower (ne_of_gt hd))
  -- Since `u ∈ archUpper d \ archLower d`, `archUpper u = archUpper d`, so `|w| ≤ k • u` for some `k`!
  have harch_u : ∀ x ∈ archUpper d, ∃ k : ℕ, |x| ≤ k • u := by
    intro x hx
    obtain ⟨n1, hn1⟩ := (archUpper_mem_iff_exists_nsmul (d := d) x).1 hx
    -- Since `u ∉ archLower d`, `∃ n2, |d| ≤ n2 • |u|`
    have hu_not : ¬ ∀ n : ℕ, n • |u| < |d| := fun hall =>
      huL ((archLower_mem_iff_forall_nsmul (ne_of_gt hd) u).2 hall)
    push Not at hu_not
    obtain ⟨n2, hn2⟩ := hu_not
    rw [abs_of_pos hu0] at hn2
    refine ⟨n1 * n2, le_trans hn1 ?_⟩
    rw [mul_nsmul']
    exact nsmul_le_nsmul_right hn2 n1
  -- Shift `w` upward by `k • (M • u)` so it becomes `> 0`
  obtain ⟨k0, hk0⟩ := harch_u w hwU
  let w0 := w + (k0 + 1) • (M • u)
  have hw0_pos : 0 < w0 := by
    have h1 : |w| ≤ k0 • u := hk0
    have h2 : k0 • u ≤ k0 • (M • u) := by
      rw [← mul_nsmul]
      exact nsmul_le_nsmul_left (le_of_lt hu0) (Nat.le_mul_of_pos_left k0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hM))
    have h3 : 0 < M • u := nsmul_pos hu0 (by omega)
    have h4 : -|w| ≤ w := neg_abs_le w
    have h5 : 0 ≤ w + k0 • (M • u) := by
      have : -|w| + |w| ≤ w + k0 • (M • u) := add_le_add h4 (le_trans h1 h2)
      rwa [neg_add_cancel] at this
    rw [show w0 = w + k0 • (M • u) + M • u by simp only [w0, succ_nsmul]; abel]
    exact add_pos_of_nonneg_of_pos h5 h3
  have hw0U : w0 ∈ archUpper d :=
    (archUpper d).add_mem hwU ((archUpper d).nsmul_mem ((archUpper d).nsmul_mem huU M) (k0 + 1))
  -- Now subtract `M • u` as many times as possible while staying `> 0`!
  obtain ⟨k1, hk1⟩ := harch_u w0 hw0U
  have hex : ∃ k : ℕ, w0 ≤ (k + 1) • (M • u) := by
    refine ⟨k1, ?_⟩
    have h1 : w0 ≤ |w0| := le_abs_self w0
    have h2 : k1 • u ≤ (k1 + 1) • (M • u) := by
      rw [← mul_nsmul]
      exact nsmul_le_nsmul_left (le_of_lt hu0) (by nlinarith)
    exact le_trans h1 (le_trans hk1 h2)
  classical
  let k := Nat.find hex
  have hk_spec : w0 ≤ (k + 1) • (M • u) := Nat.find_spec hex
  let y := w0 - k • (M • u)
  have hy_pos : 0 < y := by
    dsimp only [y]
    cases hk_eq : k with
    | zero => simpa using hw0_pos
    | succ k' =>
      have hlt : k' < k := by omega
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      exact sub_pos.2 hnot
  have hy_lt : y < d := by
    have hy_le : y ≤ M • u := by
      dsimp only [y]
      rw [succ_nsmul] at hk_spec
      exact sub_le_iff_le_add'.2 hk_spec
    exact lt_of_le_of_lt hy_le hMu_lt
  refine ⟨y, hy_pos, hy_lt, (k0 + 1 : ℤ) • u - (k : ℤ) • u - g, ?_⟩
  -- `y - (w + M • g) = M • (((k0 + 1) - k) • u - g)`
  have h1 : y = w + (k0 + 1) • (M • u) - k • (M • u) := rfl
  rw [h1, smul_sub, smul_sub]
  have h2 : (M : ℕ) • ((k0 + 1 : ℤ) • u) = (k0 + 1) • (M • u) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_comm]; norm_cast
  have h3 : (M : ℕ) • ((k : ℤ) • u) = k • (M • u) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_comm]; norm_cast
  rw [h2, h3]
  abel

/-- In a discrete Archimedean jump `archLower d < archUpper d` with minimal positive element `e`,
    every element `x ∈ archUpper d` is uniquely an integer multiple `k • e` modulo `archLower d`. -/
theorem exists_zsmul_sub_mem_archLower_of_discrete {d e : G} (hd : 0 < d)
    (heU : e ∈ archUpper d) (he0 : 0 < e) (heL : e ∉ archLower d)
    (heMin : ∀ x ∈ archUpper d, 0 < x → x ∉ archLower d → e - x ≤ 0 ∨ e - x ∈ archLower d)
    (x : G) (hxU : x ∈ archUpper d) :
    ∃ k : ℤ, x - k • e ∈ archLower d := by
  -- First prove for `0 ≤ x` by Archimedean property + `Nat.find`
  have hnonneg : ∀ y ∈ archUpper d, 0 ≤ y → ∃ k : ℕ, y - k • e ∈ archLower d := by
    intro y hyU hy0
    -- Since `e ∉ archLower d`, `∃ n2, |d| ≤ n2 • |e|`
    have he_not : ¬ ∀ n : ℕ, n • |e| < |d| := fun hall =>
      heL ((archLower_mem_iff_forall_nsmul (ne_of_gt hd) e).2 hall)
    push Not at he_not
    obtain ⟨n2, hn2⟩ := he_not
    rw [abs_of_pos he0] at hn2
    obtain ⟨n1, hn1⟩ := (archUpper_mem_iff_exists_nsmul (d := d) y).1 hyU
    have hex : ∃ k : ℕ, y < (k + 1) • e := by
      refine ⟨n1 * n2, ?_⟩
      have h1 : y ≤ (n1 * n2) • e := by
        rw [← abs_of_nonneg hy0, mul_nsmul']
        exact le_trans hn1 (nsmul_le_nsmul_right hn2 n1)
      rw [succ_nsmul]
      exact lt_of_le_of_lt h1 (lt_add_of_pos_right _ he0)
    classical
    let k := Nat.find hex
    have hk_lt : y < (k + 1) • e := Nat.find_spec hex
    have hk_le : k • e ≤ y := by
      cases hk : k with
      | zero => simpa using hy0
      | succ k' =>
        have hnot := Nat.find_min hex (by omega : k' < k)
        exact le_of_not_gt hnot
    by_cases hnotL : y - k • e ∈ archLower d
    · exact ⟨k, hnotL⟩
    · have hpos : 0 < y - k • e := by
        rcases eq_or_lt_of_le hk_le with heq | hlt
        · exact absurd (by rw [heq, sub_self]; exact (archLower d).zero_mem) hnotL
        · exact sub_pos.2 hlt
      have hykU : y - k • e ∈ archUpper d :=
        (archUpper d).sub_mem hyU ((archUpper d).nsmul_mem heU k)
      rcases heMin (y - k • e) hykU hpos hnotL with hle | hmem
      · have : (k + 1) • e ≤ y := by
          rw [succ_nsmul]
          have : e ≤ y - k • e := sub_nonpos.1 hle
          exact add_le_of_le_sub_left this
        exact absurd this (not_le_of_gt hk_lt)
      · refine ⟨k + 1, ?_⟩
        have heq : y - (k + 1) • e = -(e - (y - k • e)) := by rw [succ_nsmul]; abel
        rw [heq]
        exact (archLower d).neg_mem hmem
  rcases le_total 0 x with hx0 | hx0
  · obtain ⟨k, hk⟩ := hnonneg x hxU hx0
    exact ⟨k, by simpa [natCast_zsmul] using hk⟩
  · obtain ⟨k, hk⟩ := hnonneg (-x) ((archUpper d).neg_mem hxU) (neg_nonneg.2 hx0)
    refine ⟨-(k : ℤ), ?_⟩
    have : x - (-(k : ℤ)) • e = -(-x - k • e) := by rw [neg_smul, natCast_zsmul]; abel
    rw [this]
    exact (archLower d).neg_mem hk

/-- If `r ∈ archLower d + M • G` and `archLower d ≠ ⊥`, then `(0, d)` ALWAYS contains `y ≡ r (mod M • G)`. -/
theorem exists_in_interval_of_mem_archLower_add_nsmul {d r : G} (hd : 0 < d)
    (hne : archLower d ≠ ⊥) {M : ℕ} (hM : 1 ≤ M)
    (hr : ∃ h ∈ archLower d, ∃ g : G, r = h + M • g) :
    ∃ y : G, 0 < y ∧ y < d ∧ ∃ g : G, y - r = M • g := by
  obtain ⟨h, hh, g, rfl⟩ := hr
  have hex : ∃ v ∈ archLower d, 0 < v := by
    by_contra hall; push Not at hall
    apply hne
    ext x; constructor
    · intro hx
      have h1 : |x| ∈ archLower d := ((archLower d).abs_mem_iff x).2 hx
      have h2 : |x| ≤ 0 := hall |x| h1
      have h3 : |x| = 0 := le_antisymm h2 (abs_nonneg x)
      exact abs_eq_zero.1 h3
    · intro hx
      change x = 0 at hx; rw [hx]; exact (archLower d).zero_mem
  obtain ⟨v, hv, hv0⟩ := hex
  let u := |h| + v
  have huL : u ∈ archLower d := (archLower d).add_mem (((archLower d).abs_mem_iff h).2 hh) hv
  have hu0 : 0 ≤ u := add_nonneg (abs_nonneg h) (le_of_lt hv0)
  let y := h + M • u
  have hyL : y ∈ archLower d := (archLower d).add_mem hh ((archLower d).nsmul_mem huL M)
  have hy0 : 0 < y := by
    have h1 : u ≤ M • u := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
      rw [add_nsmul, one_nsmul]; exact le_add_of_nonneg_left (nsmul_nonneg hu0 m)
    have h2 : 0 ≤ h + |h| := by
      have := add_le_add_left (neg_abs_le h) |h|
      rwa [neg_add_cancel] at this
    have h3 : h + |h| + v ≤ h + M • u := by
      have : h + u ≤ h + M • u := add_le_add_right h1 h
      simpa only [u, add_assoc] using this
    exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos h2 hv0) h3
  have hyd : y < d :=
    (archLower d).lt_of_mem_of_not_mem_pos hyL (not_mem_archLower (ne_of_gt hd)) hd
  refine ⟨y, hy0, hyd, u - g, ?_⟩
  simp only [y, smul_sub]; abel

/-! ## Section 4: Discreteness at `H` and the Spine–Dimension Bridge -/

/-- `H` has a discrete immediate successor jump (`G / H` has a minimal positive element). -/
def IsDiscreteAt (H : CSub G) : Prop :=
  ∃ e : G, 0 < e ∧ e ∉ H ∧ ∀ x : G, 0 < x → x ∉ H → e - x ≤ 0 ∨ e - x ∈ H

theorem isDiscreteAt_unique_step {H : CSub G} {e1 e2 : G}
    (he1 : 0 < e1 ∧ e1 ∉ H ∧ ∀ x : G, 0 < x → x ∉ H → e1 - x ≤ 0 ∨ e1 - x ∈ H)
    (he2 : 0 < e2 ∧ e2 ∉ H ∧ ∀ x : G, 0 < x → x ∉ H → e2 - x ≤ 0 ∨ e2 - x ∈ H) :
    e1 - e2 ∈ H := by
  rcases he1.2.2 e2 he2.1 he2.2.1 with h1 | h1
  · rcases he2.2.2 e1 he1.1 he1.2.1 with h2 | h2
    · have : e1 = e2 := le_antisymm (sub_nonpos.1 h1) (sub_nonpos.1 h2)
      rw [this, sub_self]; exact H.zero_mem
    · have : e1 - e2 = -(e2 - e1) := by abel
      rw [this]; exact H.neg_mem h2
  · exact h1

theorem isDiscreteAt_archLower_iff_jumpDiscrete {d : G} (hd : 0 < d) :
    IsDiscreteAt (archLower d) ↔ JumpDiscrete d := by
  constructor
  · rintro ⟨e, he0, heL, heMin⟩
    have heU : e ∈ archUpper d := by
      rcases heMin d hd (not_mem_archLower (ne_of_gt hd)) with hle | hmem
      · exact (archUpper d).convex' (le_of_lt he0) (sub_nonpos.1 hle) (mem_archUpper d)
      · have hL_le : archLower d ≤ archUpper d := le_of_lt (archLower_lt_archUpper (ne_of_gt hd))
        have : e = (e - d) + d := by abel
        rw [this]; exact (archUpper d).add_mem (hL_le _ hmem) (mem_archUpper d)
    exact ⟨e, heU, he0, heL, fun x _ hx0 hxL => heMin x hx0 hxL⟩
  · rintro ⟨e, heU, he0, heL, heMin⟩
    refine ⟨e, he0, heL, fun x hx0 hxL => ?_⟩
    by_cases hxU : x ∈ archUpper d
    · exact heMin x hxU hx0 hxL
    · left; exact sub_nonpos.2 (le_of_lt ((archUpper d).lt_of_mem_of_not_mem_pos heU hxU hx0))

/-- `L' / (L + p • L')` has `𝔽_p`-dimension at least `r` (represented via `Fin r → G` in `L'`). -/
def HasDimAtLeast (p : ℕ) (L L' : CSub G) (r : ℕ) : Prop :=
  ∃ a : Fin r → G, (∀ i, a i ∈ L') ∧
    ∀ c : Fin r → ℕ, (∀ i, c i < p) → (∃ i, c i ≠ 0) →
      ¬ ∃ h ∈ L, ∃ y : G, (Finset.univ.sum fun i => c i • a i) = h + p • y

/-- The `p`-jump quotient `Q_p(H)` has `𝔽_p`-dimension at least `d`. -/
def HasJumpDimAtLeast (p : ℕ) (H : CSub G) (d : ℕ) : Prop :=
  ∃ a : Fin d → G,
    (∀ i, (¬ ∃ y : G, a i = p • y) ∧ H_n p (a i) = H) ∧
    ∀ c : Fin d → ℕ, (∀ i, c i < p) → (∃ i, c i ≠ 0) →
      ¬ ∃ h ∈ H, ∃ y : G, (Finset.univ.sum fun i => c i • a i) = h + p • y

private theorem subMod_eq_of_le {a b p : ℕ} (ha : a < p) (hba : b ≤ a) :
    (a + p - b) % p = a - b := by
  have h1 : a + p - b = (a - b) + p := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem subMod_eq_of_lt {a b p : ℕ} (hb : b < p) (hab : a < b) :
    (a + p - b) % p = a + p - b :=
  Nat.mod_eq_of_lt (by omega)

private theorem mod_eq_zero_of_add_mod_eq {a b p : ℕ} (h : (a + b) % p = b % p) :
    a % p = 0 := by
  by_cases hp : p = 0
  · subst hp; simp at h; omega
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    rw [Nat.add_mod] at h
    have h1 := Nat.mod_lt a hp0
    have h2 := Nat.mod_lt b hp0
    by_cases hlt : a % p + b % p < p
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hsub : (a % p + b % p) % p = a % p + b % p - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega

private theorem zsmul_finset_sum {G : Type*} [AddCommGroup G] {ι : Type*}
    (s : Finset ι) (f : ι → G) (n : ℤ) :
    n • s.sum f = s.sum (fun i => n • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]

private theorem exists_ne_map_eq_of_card_lt' {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (h : Fintype.card β < Fintype.card α) :
    ∃ x y : α, x ≠ y ∧ f x = f y := by
  classical
  have h1 : (Finset.univ : Finset β).card < (Finset.univ : Finset α).card := h
  obtain ⟨x, _, y, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to h1 (fun _ _ => Finset.mem_univ _)
  exact ⟨x, y, hne, heq⟩

private theorem finset_sum_nsmul {G : Type*} [AddCommGroup G] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (x : G) :
    (s.sum f) • x = s.sum (fun i => f i • x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_nsmul, ih]

private theorem nsmul_finset_sum {G : Type*} [AddCommGroup G] {ι : Type*}
    (s : Finset ι) (f : ι → G) (n : ℕ) :
    n • s.sum f = s.sum (fun i => n • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]

/-- Helper: `c • a ∉ H + pG` when `1 ≤ c < p`, `p` prime, and `a ∉ H + pG`. -/
theorem nsmul_not_mem_add_psmul {p : ℕ} (hp : p.Prime) {H : CSub G} {a : G}
    (ha : ¬ ∃ h ∈ H, ∃ y : G, a = h + p • y) {c : ℕ} (hc0 : 0 < c) (hcp : c < p) :
    ¬ ∃ h ∈ H, ∃ y : G, c • a = h + p • y := by
  rintro ⟨h, hh, y, heq⟩
  have hcop : Nat.Coprime c p := ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hc0 hcp)).symm
  have hbez := Nat.gcd_eq_gcd_ab c p
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let u : ℤ := Nat.gcdA c p
  let v : ℤ := Nat.gcdB c p
  have huv : (c : ℤ) * u + (p : ℤ) * v = 1 := hbez.symm
  refine ha ⟨u • h, H.zsmul_mem hh u, u • y + v • a, ?_⟩
  have h2 : u • (p • y) = p • (u • y) := by
    rw [← natCast_zsmul, smul_comm, natCast_zsmul]
  have h3 : v • (p • a) = p • (v • a) := by
    rw [← natCast_zsmul, smul_comm, natCast_zsmul]
  calc a = (1 : ℤ) • a := (one_zsmul a).symm
    _ = ((c : ℤ) * u + (p : ℤ) * v) • a := by rw [huv]
    _ = u • (c • a) + v • (p • a) := by
      rw [add_smul, mul_comm (c : ℤ) u, mul_smul, natCast_zsmul, mul_comm (p : ℤ) v, mul_smul, natCast_zsmul]
    _ = u • (h + p • y) + p • (v • a) := by rw [heq, h3]
    _ = u • h + p • (u • y + v • a) := by rw [smul_add, h2, smul_add]; abel

/-- For a prime `p` and `1 ≤ c < p`, `H_n p (c • a) = H_n p a`. -/
theorem H_n_nsmul_of_prime {p : ℕ} (hp : p.Prime) {a : G}
    (ha : ¬ ∃ y : G, a = p • y) {c : ℕ} (hc0 : 0 < c) (hcp : c < p) :
    H_n p (c • a) = H_n p a := by
  have ha_bot : ¬ ∃ h ∈ (⊥ : CSub G), ∃ y : G, a = h + p • y := by
    rintro ⟨h, hh, y0, hy0⟩
    change h = 0 at hh
    rw [hh, zero_add] at hy0
    exact ha ⟨y0, hy0⟩
  have hca : ¬ ∃ y : G, c • a = p • y := fun ⟨y, hy⟩ =>
    nsmul_not_mem_add_psmul hp ha_bot hc0 hcp ⟨0, (⊥ : CSub G).zero_mem, y, by simpa using hy⟩
  apply le_antisymm
  · by_contra hgt
    have hlt : H_n p a < H_n p (c • a) := lt_of_not_ge hgt
    obtain ⟨h, hh, y, heq⟩ := (mem_add_nsmul_iff_H_n_lt hp.two_le ha (H_n p (c • a))).2 hlt
    exact not_mem_H_n_add_nsmul hca
      ⟨c • h, (H_n p (c • a)).nsmul_mem hh c, c • y, by rw [heq, smul_add, smul_comm]⟩
  · apply le_H_n_of_not_mem_add_nsmul hp.two_le
    exact nsmul_not_mem_add_psmul hp (not_mem_H_n_add_nsmul ha) hc0 hcp

/-- **Spine–Dimension Bridge (←)**: a finite chain of spine points `L ≤ H_0 < ... < H_{t-1} < L'`
    with jump dimensions `d_i` summing to `r` witnesses `HasDimAtLeast p L L' r`. -/
theorem hasDimAtLeast_of_spine_chain {p : ℕ} (hp : p.Prime) {L L' : CSub G}
    {t : ℕ} (H : Fin t → CSub G) (hH_mono : StrictMono H)
    (hH_lo : ∀ i, L ≤ H i) (hH_hi : ∀ i, H i < L')
    (d : Fin t → ℕ) (hdim : ∀ i, HasJumpDimAtLeast p (H i) (d i)) :
    HasDimAtLeast p L L' (Finset.univ.sum d) := by
  classical
  -- For each `i : Fin t`, pick `a i : Fin (d i) → G` with `H_n p (a i j) = H i` and shift into `L'`
  have hshift : ∀ i : Fin t, ∃ b : Fin (d i) → G,
      (∀ j, b j ∈ L') ∧
      (∀ j, (¬ ∃ y : G, b j = p • y) ∧ H_n p (b j) = H i) ∧
      ∀ c : Fin (d i) → ℕ, (∀ j, c j < p) → (∃ j, c j ≠ 0) →
        ¬ ∃ h ∈ H i, ∃ y : G, (Finset.univ.sum fun j => c j • b j) = h + p • y := by
    intro i
    obtain ⟨a, haH, haind⟩ := hdim i
    have hmem : ∀ j, ∃ h ∈ L', ∃ y : G, a j = h + p • y := fun j =>
      (mem_add_nsmul_iff_H_n_lt hp.two_le (haH j).1 L').2 (by rw [(haH j).2]; exact hH_hi i)
    let b : Fin (d i) → G := fun j => Classical.choose (hmem j)
    have hbL' : ∀ j, b j ∈ L' := fun j => (Classical.choose_spec (hmem j)).1
    have hbeq : ∀ j, ∃ y : G, a j = b j + p • y := fun j => (Classical.choose_spec (hmem j)).2
    refine ⟨b, hbL', fun j => ?_, fun c hcp hcne => ?_⟩
    · obtain ⟨y, hy⟩ := hbeq j
      have hnd : ¬ ∃ w : G, b j = p • w := by
        rintro ⟨w, hw⟩
        exact (haH j).1 ⟨w + y, by rw [hy, hw, smul_add]⟩
      have hHn : H_n p (b j) = H i := by
        rw [← (haH j).2, hy, H_n_add_nsmul]
      exact ⟨hnd, hHn⟩
    · rintro ⟨h, hh, y, heq⟩
      let ys : Fin (d i) → G := fun j => Classical.choose (hbeq j)
      have hys : ∀ j, a j = b j + p • ys j := fun j => Classical.choose_spec (hbeq j)
      refine haind c hcp hcne ⟨h, hh, y + Finset.univ.sum (fun j => c j • ys j), ?_⟩
      have hsum : (Finset.univ.sum fun j => c j • a j) =
          (Finset.univ.sum fun j => c j • b j) + p • (Finset.univ.sum fun j => c j • ys j) := by
        rw [nsmul_finset_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hys j, smul_add, smul_comm]
      rw [hsum, heq, smul_add]; abel
  -- Collect all `(i, j)` pairs into a single `Fin (∑ d)` via `Fintype.equivFin`
  let B : ∀ i : Fin t, Fin (d i) → G := fun i => Classical.choose (hshift i)
  have hB_spec : ∀ i,
      (∀ j, B i j ∈ L') ∧
      (∀ j, (¬ ∃ y : G, B i j = p • y) ∧ H_n p (B i j) = H i) ∧
      ∀ c : Fin (d i) → ℕ, (∀ j, c j < p) → (∃ j, c j ≠ 0) →
        ¬ ∃ h ∈ H i, ∃ y : G, (Finset.univ.sum fun j => c j • B i j) = h + p • y :=
    fun i => Classical.choose_spec (hshift i)
  let eqv : (Σ i : Fin t, Fin (d i)) ≃ Fin (Finset.univ.sum d) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun k => B (eqv.symm k).1 (eqv.symm k).2, fun k => (hB_spec _).1 _, ?_⟩
  intro c hcp hcne
  -- Regroup the sum by `i : Fin t`: `S i := ∑ j : Fin (d i), c (eqv ⟨i, j⟩) • B i j`
  let S : Fin t → G := fun i => Finset.univ.sum fun j : Fin (d i) => c (eqv ⟨i, j⟩) • B i j
  have hsum_eq : (Finset.univ.sum fun k => c k • B (eqv.symm k).1 (eqv.symm k).2) =
      Finset.univ.sum S := by
    rw [← Equiv.sum_comp eqv (fun k => c k • B (eqv.symm k).1 (eqv.symm k).2)]
    trans (Finset.univ.sum fun p : Σ i : Fin t, Fin (d i) => c (eqv p) • B p.1 p.2)
    · apply Finset.sum_congr rfl; intro p _; rw [Equiv.symm_apply_apply]
    · exact Fintype.sum_sigma (fun p : Σ i : Fin t, Fin (d i) => c (eqv p) • B p.1 p.2)
  rw [hsum_eq]
  -- Pick the LARGEST `i0 : Fin t` with `∃ j, c (eqv ⟨i0, j⟩) ≠ 0`
  have hex_i : ∃ i : Fin t, ∃ j : Fin (d i), c (eqv ⟨i, j⟩) ≠ 0 := by
    obtain ⟨k, hk⟩ := hcne
    exact ⟨(eqv.symm k).1, (eqv.symm k).2, by simpa using hk⟩
  let active : Finset (Fin t) := Finset.univ.filter fun i => ∃ j : Fin (d i), c (eqv ⟨i, j⟩) ≠ 0
  have hact_ne : active.Nonempty := by
    obtain ⟨i, hi⟩ := hex_i
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  let i0 : Fin t := active.max' hact_ne
  have hi0_act : ∃ j : Fin (d i0), c (eqv ⟨i0, j⟩) ≠ 0 :=
    (Finset.mem_filter.1 (Finset.max'_mem active hact_ne)).2
  -- `S i0 ∉ H i0 + pG`, while for every `i ≠ i0`:
  --   if `i > i0`, `S i = 0`; if `i < i0`, `S i ∈ H i0 + pG` (since `H i < H i0`)!
  have hSi_in : ∀ i : Fin t, i ≠ i0 → ∃ h ∈ H i0, ∃ y : G, S i = h + p • y := by
    intro i hne
    by_cases hact : ∃ j : Fin (d i), c (eqv ⟨i, j⟩) ≠ 0
    · have hle : i ≤ i0 := Finset.le_max' active i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hact⟩)
      have hlt : i < i0 := lt_of_le_of_ne hle hne
      have hHi : H i < H i0 := hH_mono hlt
      -- Every `B i j` has `H_n p (B i j) = H i < H i0`, so `B i j ∈ H i0 + pG`!
      have hBij : ∀ j : Fin (d i), ∃ h ∈ H i0, ∃ y : G, B i j = h + p • y := fun j =>
        (mem_add_nsmul_iff_H_n_lt hp.two_le ((hB_spec i).2.1 j).1 (H i0)).2
          (by rw [((hB_spec i).2.1 j).2]; exact hHi)
      let hs : Fin (d i) → G := fun j => Classical.choose (hBij j)
      let ys : Fin (d i) → G := fun j => Classical.choose (Classical.choose_spec (hBij j)).2
      refine ⟨Finset.univ.sum fun j => c (eqv ⟨i, j⟩) • hs j,
        (H i0).sum_mem Finset.univ (fun j _ => (H i0).nsmul_mem (Classical.choose_spec (hBij j)).1 _),
        Finset.univ.sum fun j => c (eqv ⟨i, j⟩) • ys j, ?_⟩
      rw [nsmul_finset_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have heq := Classical.choose_spec (Classical.choose_spec (hBij j)).2
      rw [heq, smul_add, smul_comm]
    · push Not at hact
      refine ⟨0, (H i0).zero_mem, 0, ?_⟩
      simp [S, hact]
  -- Sum over `i ≠ i0` lies in `H i0 + pG`
  have hrest : ∃ h ∈ H i0, ∃ y : G, (Finset.univ.erase i0).sum S = h + p • y := by
    let hs : Fin t → G := fun i => if h : i = i0 then 0 else Classical.choose (hSi_in i h)
    let ys : Fin t → G := fun i => if h : i = i0 then 0 else
      Classical.choose (Classical.choose_spec (hSi_in i h)).2
    refine ⟨(Finset.univ.erase i0).sum hs,
      (H i0).sum_mem (Finset.univ.erase i0) (fun i hi => by
        have hne : i ≠ i0 := (Finset.mem_erase.1 hi).1
        simp only [hs, dite_eq_right hne]
        exact (Classical.choose_spec (hSi_in i hne)).1),
      (Finset.univ.erase i0).sum ys, ?_⟩
    rw [nsmul_finset_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ i0 := (Finset.mem_erase.1 hi).1
    simp only [hs, ys, dite_eq_right hne]
    exact Classical.choose_spec (Classical.choose_spec (hSi_in i hne)).2
  -- Therefore `∑ S ∉ H i0 + pG`, hence `∉ L + pG` since `L ≤ H i0`!
  rintro ⟨h, hhL, y, heq⟩
  obtain ⟨hr, hhr, yr, hreq⟩ := hrest
  have hsplit : Finset.univ.sum S = S i0 + (Finset.univ.erase i0).sum S :=
    (Finset.add_sum_erase Finset.univ S (Finset.mem_univ i0)).symm
  rw [hsplit, hreq] at heq
  exact (hB_spec i0).2.2 (fun j => c (eqv ⟨i0, j⟩)) (fun j => hcp _) hi0_act
    ⟨h - hr, (H i0).sub_mem (hH_lo i0 h hhL) hhr, y - yr, by
      change S i0 = _
      rw [smul_sub]
      have : S i0 = (S i0 + (hr + p • yr)) - (hr + p • yr) := by abel
      rw [this, heq]; abel⟩

set_option maxHeartbeats 800000 in
/-- **Spine–Dimension Bridge (→)**: if `HasDimAtLeast p L L' r`, then there exists a finite
    strictly increasing chain of spine points `L ≤ H_0 < ... < H_{t-1} < L'` with jump
    dimensions `d_i ≥ 1` summing to `r`. -/
theorem spine_chain_of_hasDimAtLeast {p : ℕ} (hp : p.Prime) :
    ∀ (r : ℕ) {L L' : CSub G}, L ≤ L' → HasDimAtLeast p L L' r →
      ∃ (t : ℕ) (H : Fin t → CSub G) (d : Fin t → ℕ),
        StrictMono H ∧ (∀ i, L ≤ H i) ∧ (∀ i, H i < L') ∧
        (∀ i, 1 ≤ d i) ∧ (∀ i, HasJumpDimAtLeast p (H i) (d i)) ∧
        Finset.univ.sum d = r := by
  classical
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro L L' hLL' hdim
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, rfl⟩
    · obtain ⟨a, haL', haind⟩ := hdim
      have hp0 : 0 < p := hp.pos
      -- Linear combination `v c := ∑ i, (c i).val • a i` for `c : Fin r → Fin p`
      let v (c : Fin r → Fin p) : G := Finset.univ.sum fun i => (c i).val • a i
      have hvL' : ∀ c, v c ∈ L' := fun c =>
        L'.sum_mem Finset.univ (fun i _ => L'.nsmul_mem (haL' i) _)
      have hv_notL : ∀ c : Fin r → Fin p, (∃ i, (c i).val ≠ 0) →
          ¬ ∃ h ∈ L, ∃ y : G, v c = h + p • y := fun c hc =>
        haind (fun i => (c i).val) (fun i => (c i).isLt) hc
      have hv_ndiv : ∀ c : Fin r → Fin p, (∃ i, (c i).val ≠ 0) →
          ¬ ∃ y : G, v c = p • y := fun c hc ⟨y, hy⟩ =>
        hv_notL c hc ⟨0, L.zero_mem, y, by simpa using hy⟩
      have hv_bounds : ∀ c : Fin r → Fin p, (∃ i, (c i).val ≠ 0) →
          L ≤ H_n p (v c) ∧ H_n p (v c) < L' := fun c hc =>
        ⟨le_H_n_of_not_mem_add_nsmul hp.two_le (hv_notL c hc),
         (mem_add_nsmul_iff_H_n_lt hp.two_le (hv_ndiv c hc) L').1
           ⟨v c, hvL' c, 0, by simp⟩⟩
      -- Nonzero coefficient vectors
      let nz : Finset (Fin r → Fin p) := Finset.univ.filter (fun c => ∃ i, (c i).val ≠ 0)
      have hnz_ne : nz.Nonempty := by
        let c0 : Fin r → Fin p := fun i =>
          if i = ⟨0, hrpos⟩ then ⟨1, hp.one_lt⟩ else ⟨0, hp0⟩
        refine ⟨c0, Finset.mem_filter.2 ⟨Finset.mem_univ c0, ⟨⟨0, hrpos⟩, by simp [c0]⟩⟩⟩
      -- Maximum `H_n p (v c)` over `c ∈ nz`
      let Hset : Finset (CSub G) := nz.image (fun c => H_n p (v c))
      have hHset_ne : Hset.Nonempty := hnz_ne.image _
      let Hmax : CSub G := Hset.max' hHset_ne
      obtain ⟨cmax, hcmax_mem, hcmax_eq⟩ := Finset.mem_image.1 (Finset.max'_mem Hset hHset_ne)
      have hHmax_bounds : L ≤ Hmax ∧ Hmax < L' := by
        dsimp only [Hmax]; rw [← hcmax_eq]
        exact hv_bounds cmax (Finset.mem_filter.1 hcmax_mem).2
      have hHmax_ge : ∀ c : Fin r → Fin p, (∃ i, (c i).val ≠ 0) → H_n p (v c) ≤ Hmax :=
        fun c hc => Finset.le_max' Hset _ (Finset.mem_image.2 ⟨c,
          Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩, rfl⟩)
      -- Helper: for any `c ∈ nz`, `v c ∉ Hmax + pG ↔ H_n p (v c) = Hmax`
      have hv_eq_Hmax_iff : ∀ c : Fin r → Fin p, (∃ i, (c i).val ≠ 0) →
          (¬ ∃ h ∈ Hmax, ∃ y : G, v c = h + p • y) → H_n p (v c) = Hmax := fun c hc hnot =>
        le_antisymm (hHmax_ge c hc) (le_H_n_of_not_mem_add_nsmul hp.two_le hnot)
      -- Pick maximal `d ≤ r` such that `∃ M : Fin d → (Fin r → Fin p)` with `b j := v (M j)`
      -- `𝔽_p`-linearly independent mod `Hmax + pG`!
      let good (d : ℕ) : Prop :=
        ∃ M : Fin d → (Fin r → Fin p),
          ∀ e : Fin d → ℕ, (∀ j, e j < p) → (∃ j, e j ≠ 0) →
            ¬ ∃ h ∈ Hmax, ∃ y : G, (Finset.univ.sum fun j => e j • v (M j)) = h + p • y
      have hgood1 : good 1 := by
        refine ⟨fun _ => cmax, fun e hep hene => ?_⟩
        obtain ⟨j, hj⟩ := hene
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        have hcmax_not : ¬ ∃ h ∈ Hmax, ∃ y : G, v cmax = h + p • y := by
          dsimp only [Hmax]; rw [← hcmax_eq]
          exact not_mem_H_n_add_nsmul (hv_ndiv cmax (Finset.mem_filter.1 hcmax_mem).2)
        exact nsmul_not_mem_add_psmul hp hcmax_not (Nat.pos_of_ne_zero hj) (hep 0)
      have hgood_le : ∀ d, good d → d ≤ r := by
        intro d ⟨M, hMind⟩
        by_contra hgt
        -- Pigeonhole: `(Fin d → Fin p)` has `p^d > p^r` elements, map to `Fin r → Fin p` via `e ↦ (i ↦ (∑ j, e j * M j i) % p)`!
        let T : (Fin d → Fin p) → (Fin r → Fin p) := fun e i =>
          ⟨(Finset.univ.sum fun j => (e j).val * (M j i).val) % p, Nat.mod_lt _ hp0⟩
        have hcard : Fintype.card (Fin r → Fin p) < Fintype.card (Fin d → Fin p) := by
          simp only [Fintype.card_fun, Fintype.card_fin]
          exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_of_not_ge hgt)
        obtain ⟨e1, e2, hne12, heqT⟩ := exists_ne_map_eq_of_card_lt' T hcard
        -- `e(j) := (e1 j + p - e2 j) % p` is nonzero and `∑ e_j • v (M j) ∈ pG ⊆ Hmax + pG`!
        let e : Fin d → ℕ := fun j => ((e1 j).val + p - (e2 j).val) % p
        have hep : ∀ j, e j < p := fun j => Nat.mod_lt _ hp0
        have hene : ∃ j, e j ≠ 0 := by
          have : ∃ j, e1 j ≠ e2 j := Function.ne_iff.1 hne12
          obtain ⟨j, hj⟩ := this
          refine ⟨j, ?_⟩
          have h1 := (e1 j).isLt; have h2 := (e2 j).isLt
          have hne_val : (e1 j).val ≠ (e2 j).val := fun h => hj (Fin.ext h)
          dsimp only [e]
          by_cases hle : (e2 j).val ≤ (e1 j).val
          · rw [subMod_eq_of_le h1 hle]; omega
          · rw [subMod_eq_of_lt h2 (Nat.lt_of_not_ge hle)]; omega
        -- Show `∑ j, e j • v (M j) ∈ pG`!
        have hsum_in : ∃ y : G, (Finset.univ.sum fun j => e j • v (M j)) = p • y := by
          -- First expand `∑ j, e j • v (M j) = ∑ i, (∑ j, e j * M j i) • a i`
          have hexp : (Finset.univ.sum fun j => e j • v (M j)) =
              Finset.univ.sum fun i : Fin r => (Finset.univ.sum fun j : Fin d => e j * (M j i).val) • a i := by
            simp only [v]
            trans (Finset.univ.sum fun j => Finset.univ.sum fun i => (e j * (M j i).val) • a i)
            · apply Finset.sum_congr rfl; intro j _
              rw [nsmul_finset_sum]
              apply Finset.sum_congr rfl; intro i _; rw [← mul_nsmul']
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              rw [finset_sum_nsmul]
          rw [hexp]
          have hdiv_i : ∀ i : Fin r, p ∣ Finset.univ.sum fun j : Fin d => e j * (M j i).val := by
            intro i
            have hT_i : (Finset.univ.sum fun j => (e1 j).val * (M j i).val) % p =
                        (Finset.univ.sum fun j => (e2 j).val * (M j i).val) % p :=
              congrArg Fin.val (congrFun heqT i)
            have hmod_e : ∀ j : Fin d, (e j + (e2 j).val) % p = (e1 j).val % p := fun j => by
              have h1 := (e1 j).isLt; have h2 := (e2 j).isLt
              dsimp only [e]
              by_cases hle : (e2 j).val ≤ (e1 j).val
              · rw [subMod_eq_of_le h1 hle, Nat.sub_add_cancel hle]
              · rw [subMod_eq_of_lt h2 (Nat.lt_of_not_ge hle)]
                have hadd : (e1 j).val + p - (e2 j).val + (e2 j).val = (e1 j).val + p := by omega
                rw [hadd, Nat.add_mod_right]
            have hsum_mod : (Finset.univ.sum fun j => (e j + (e2 j).val) * (M j i).val) % p =
                            (Finset.univ.sum fun j => (e1 j).val * (M j i).val) % p := by
              conv_lhs => rw [Finset.sum_nat_mod]
              conv_rhs => rw [Finset.sum_nat_mod]
              congr 1
              apply Finset.sum_congr rfl; intro j _
              rw [Nat.mul_mod, hmod_e j, ← Nat.mul_mod]
            have hadd : (Finset.univ.sum fun j => (e j + (e2 j).val) * (M j i).val) =
                (Finset.univ.sum fun j => e j * (M j i).val) +
                (Finset.univ.sum fun j => (e2 j).val * (M j i).val) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; rw [add_mul]
            rw [hadd, hT_i] at hsum_mod
            exact Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_add_mod_eq hsum_mod)
          refine ⟨Finset.univ.sum fun i => ((Finset.univ.sum fun j => e j * (M j i).val) / p) • a i, ?_⟩
          rw [nsmul_finset_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [← mul_nsmul', Nat.mul_div_cancel' (hdiv_i i)]
        obtain ⟨y, hy⟩ := hsum_in
        exact hMind e hep hene ⟨0, Hmax.zero_mem, y, by simpa using hy⟩
      -- Choose maximal `d` in `[1, r]` with `good d`
      let goodSet : Finset ℕ := (Finset.range (r + 1)).filter good
      have hgoodSet_ne : goodSet.Nonempty :=
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hgood1⟩⟩
      let d : ℕ := goodSet.max' hgoodSet_ne
      have hd_good : good d := (Finset.mem_filter.1 (Finset.max'_mem goodSet hgoodSet_ne)).2
      have hd_ge1 : 1 ≤ d := Finset.le_max' goodSet 1
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hgood1⟩)
      have hd_le_r : d ≤ r := hgood_le d hd_good
      have hnot_good_succ : ¬ good (d + 1) := fun h => by
        have hle := hgood_le (d + 1) h
        have hmem : d + 1 ∈ goodSet := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩
        have := Finset.le_max' goodSet (d + 1) hmem
        omega
      obtain ⟨M, hMind⟩ := hd_good
      -- Step 1: `HasJumpDimAtLeast p Hmax d` witnessed by `b j := v (M j)`!
      have hJump : HasJumpDimAtLeast p Hmax d := by
        refine ⟨fun j => v (M j), fun j => ?_, hMind⟩
        have hnotH : ¬ ∃ h ∈ Hmax, ∃ y : G, v (M j) = h + p • y := by
          have := hMind (fun k => if k = j then 1 else 0)
            (fun k => by split_ifs <;> [exact hp.one_lt; exact hp0])
            ⟨j, by simp⟩
          simpa using this
        have hMj_ne : ∃ i, (M j i).val ≠ 0 := by
          by_contra hall; push Not at hall
          apply hnotH
          refine ⟨0, Hmax.zero_mem, 0, ?_⟩
          simp [v, hall]
        exact ⟨hv_ndiv (M j) hMj_ne, hv_eq_Hmax_iff (M j) hMj_ne hnotH⟩
      -- Step 2: By maximality of `d`, every `a i` is in `span(b) + Hmax + pG`!
      have hproj : ∀ i : Fin r, ∃ coeff : Fin d → Fin p,
          ∃ h ∈ Hmax, ∃ y : G, a i = (Finset.univ.sum fun j => (coeff j).val • v (M j)) + h + p • y := by
        intro i
        let ei : Fin r → Fin p := fun k => if k = i then ⟨1, hp.one_lt⟩ else ⟨0, hp0⟩
        have hvei : v ei = a i := by
          dsimp only [v]
          rw [Finset.sum_eq_single i]
          · simp [ei]
          · intro k _ hki; simp [ei, hki]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        let M' : Fin (d + 1) → (Fin r → Fin p) := Fin.snoc M ei
        have hdep : ∃ e : Fin (d + 1) → ℕ, (∀ j, e j < p) ∧ (∃ j, e j ≠ 0) ∧
            ∃ h ∈ Hmax, ∃ y : G, (Finset.univ.sum fun j => e j • v (M' j)) = h + p • y := by
          by_contra hall
          apply hnot_good_succ
          refine ⟨M', fun e hep hene hmem => hall ⟨e, hep, hene, hmem⟩⟩
        obtain ⟨e, hep, hene, h, hh, y, heq⟩ := hdep
        rw [Fin.sum_univ_castSucc] at heq
        simp only [M', Fin.snoc_castSucc, Fin.snoc_last, hvei] at heq
        -- `e (Fin.last d)` MUST be nonzero (otherwise contradicts `hMind`)!
        have helast_ne : e (Fin.last d) ≠ 0 := by
          intro h0
          rw [h0, zero_smul, add_zero] at heq
          have hene' : ∃ j : Fin d, e j.castSucc ≠ 0 := by
            obtain ⟨j, hj⟩ := hene
            refine Fin.lastCases ?_ (fun j0 h => ⟨j0, h⟩) j hj
            intro h'; exact absurd h0 h'
          exact hMind (fun j => e j.castSucc) (fun j => hep j.castSucc) hene' ⟨h, hh, y, heq⟩
        -- Invert `c0 := e (Fin.last d)` mod `p`: `∃ inv < p, (inv * c0) % p = 1`
        have hc0_pos : 0 < e (Fin.last d) := Nat.pos_of_ne_zero helast_ne
        have hc0_lt : e (Fin.last d) < p := hep (Fin.last d)
        have hcop : Nat.Coprime (e (Fin.last d)) p :=
          ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hc0_pos hc0_lt)).symm
        let u : ℤ := Nat.gcdA (e (Fin.last d)) p
        let w : ℤ := Nat.gcdB (e (Fin.last d)) p
        have hbez := Nat.gcd_eq_gcd_ab (e (Fin.last d)) p
        rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
        have huw : (e (Fin.last d) : ℤ) * u + (p : ℤ) * w = 1 := hbez.symm
        -- Multiply `e_last • a i = h + p • y - ∑ j, e_j • v (M j)` by `u`!
        let coeff : Fin d → Fin p := fun j =>
          ⟨((-u * (e j.castSucc : ℤ)) % (p : ℤ)).toNat, by
            have hmod := Int.emod_lt_of_pos (-u * (e j.castSucc : ℤ)) (Int.natCast_pos.2 hp0)
            have hnn := Int.emod_nonneg (-u * (e j.castSucc : ℤ)) (ne_of_gt (Int.natCast_pos.2 hp0))
            omega⟩
        have hcoeff_eq : ∀ j : Fin d, ∃ q : ℤ,
            -u * (e j.castSucc : ℤ) = ((coeff j).val : ℤ) + (p : ℤ) * q := fun j => by
          refine ⟨(-u * (e j.castSucc : ℤ)) / (p : ℤ), ?_⟩
          have hnn := Int.emod_nonneg (-u * (e j.castSucc : ℤ)) (ne_of_gt (Int.natCast_pos.2 hp0))
          have hval : ((coeff j).val : ℤ) = (-u * (e j.castSucc : ℤ)) % (p : ℤ) :=
            Int.toNat_of_nonneg hnn
          rw [hval, add_comm]
          exact (Int.mul_ediv_add_emod _ _).symm
        let qs : Fin d → ℤ := fun j => Classical.choose (hcoeff_eq j)
        have hqs : ∀ j : Fin d, -u * (e j.castSucc : ℤ) = ((coeff j).val : ℤ) + (p : ℤ) * qs j :=
          fun j => Classical.choose_spec (hcoeff_eq j)
        refine ⟨coeff, u • h, Hmax.zsmul_mem hh u,
          u • y + w • a i + Finset.univ.sum (fun j => qs j • v (M j)), ?_⟩
        have h1 : a i = u • (e (Fin.last d) • a i) + p • (w • a i) := by
          have hwa : w • (p • a i) = p • (w • a i) := by
            rw [← natCast_zsmul, smul_comm, natCast_zsmul]
          calc a i = (1 : ℤ) • a i := (one_zsmul _).symm
            _ = ((e (Fin.last d) : ℤ) * u + (p : ℤ) * w) • a i := by rw [huw]
            _ = u • (e (Fin.last d) • a i) + w • (p • a i) := by
              rw [add_smul, mul_comm _ u, mul_smul, natCast_zsmul,
                  mul_comm _ w, mul_smul, natCast_zsmul]
            _ = u • (e (Fin.last d) • a i) + p • (w • a i) := by rw [hwa]
        have h2 : e (Fin.last d) • a i = h + p • y - Finset.univ.sum (fun j : Fin d => e j.castSucc • v (M j)) := by
          have : (Finset.univ.sum fun j : Fin d => e j.castSucc • v (M j)) + e (Fin.last d) • a i = h + p • y := heq
          calc e (Fin.last d) • a i
              = ((Finset.univ.sum fun j : Fin d => e j.castSucc • v (M j)) + e (Fin.last d) • a i) -
                (Finset.univ.sum fun j : Fin d => e j.castSucc • v (M j)) := by abel
            _ = h + p • y - Finset.univ.sum (fun j : Fin d => e j.castSucc • v (M j)) := by rw [this]
        have h3 : -(u • Finset.univ.sum (fun j : Fin d => e j.castSucc • v (M j))) =
            (Finset.univ.sum fun j : Fin d => (coeff j).val • v (M j)) +
            p • (Finset.univ.sum fun j : Fin d => qs j • v (M j)) := by
          rw [nsmul_finset_sum, ← Finset.sum_add_distrib]
          have hneg_sum : -(u • Finset.univ.sum (fun j : Fin d => e j.castSucc • v (M j))) =
              Finset.univ.sum (fun j : Fin d => (-u * (e j.castSucc : ℤ)) • v (M j)) := by
            rw [← neg_smul, zsmul_finset_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [mul_smul, natCast_zsmul]
          rw [hneg_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [hqs j, add_smul, natCast_zsmul, mul_smul, natCast_zsmul]
        conv_lhs => rw [h1]
        rw [h2, smul_sub, smul_add, sub_eq_add_neg, h3]
        have huy : u • (p • y) = p • (u • y) := by rw [← natCast_zsmul, smul_comm, natCast_zsmul]
        rw [huy, smul_add, smul_add]; abel
      -- Step 3: Pigeonhole to get `HasDimAtLeast p L Hmax (r - d)`!
      let C : Fin r → (Fin d → Fin p) := fun i => Classical.choose (hproj i)
      let U : Fin r → G := fun i => Classical.choose (Classical.choose_spec (hproj i))
      have hU_mem : ∀ i, U i ∈ Hmax := fun i => (Classical.choose_spec (Classical.choose_spec (hproj i))).1
      have hU_eq : ∀ i, ∃ y : G, a i = (Finset.univ.sum fun j => (C i j).val • v (M j)) + U i + p • y :=
        fun i => (Classical.choose_spec (Classical.choose_spec (hproj i))).2
      -- Map `c : Fin r → Fin p` to `T c : Fin d → Fin p`, `(T c) j = (∑ i, c i * C i j) % p`
      let T : (Fin r → Fin p) → (Fin d → Fin p) := fun c j =>
        ⟨(Finset.univ.sum fun i => (c i).val * (C i j).val) % p, Nat.mod_lt _ hp0⟩
      -- By pigeonhole, some fiber `F = {c | T c = y0}` has size `≥ p^(r - d)`!
      have hfiber_big : ∃ y0 : Fin d → Fin p,
          p ^ (r - d) ≤ (Finset.univ.filter (fun c => T c = y0)).card := by
        by_contra hall; push Not at hall
        have hsum_lt : Finset.univ.sum (fun y0 : Fin d → Fin p =>
            (Finset.univ.filter (fun c => T c = y0)).card) <
            Finset.univ.sum (fun _ : Fin d → Fin p => p ^ (r - d)) := by
          apply Finset.sum_lt_sum_of_nonempty (⟨fun _ => ⟨0, hp0⟩, Finset.mem_univ _⟩)
          intro y0 _; exact hall y0
        have hlhs : Finset.univ.sum (fun y0 : Fin d → Fin p =>
            (Finset.univ.filter (fun c => T c = y0)).card) = p ^ r := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          simp [Fintype.card_fun, Fintype.card_fin]
        have hrhs : Finset.univ.sum (fun _ : Fin d → Fin p => p ^ (r - d)) = p ^ r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            smul_eq_mul, ← Nat.pow_add, Nat.add_sub_of_le hd_le_r]
        omega
      obtain ⟨y0, hy0⟩ := hfiber_big
      let F := Finset.univ.filter (fun c : Fin r → Fin p => T c = y0)
      have hF_ne : F.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (Nat.pow_pos hp0) hy0)
      obtain ⟨c0, hc0F⟩ := hF_ne
      -- Shift `F` by `-c0` mod `p` into `ker T`!
      let subMod (c1 c2 : Fin r → Fin p) : Fin r → Fin p := fun i =>
        ⟨((c1 i).val + p - (c2 i).val) % p, Nat.mod_lt _ hp0⟩
      let Kfin : Finset (Fin r → Fin p) := F.image (fun c => subMod c c0)
      have hsub_inj : Set.InjOn (fun c => subMod c c0) (F : Set (Fin r → Fin p)) := by
        intro c1 _ c2 _ heq
        funext i
        have hi := congrArg Fin.val (congrFun heq i)
        have h1 := (c1 i).isLt; have h2 := (c2 i).isLt; have h0 := (c0 i).isLt
        dsimp only [subMod] at hi
        apply Fin.ext
        by_cases ha : (c0 i).val ≤ (c1 i).val <;> by_cases hb : (c0 i).val ≤ (c2 i).val
        · rw [subMod_eq_of_le h1 ha, subMod_eq_of_le h2 hb] at hi; omega
        · rw [subMod_eq_of_le h1 ha, subMod_eq_of_lt h0 (Nat.lt_of_not_ge hb)] at hi; omega
        · rw [subMod_eq_of_lt h0 (Nat.lt_of_not_ge ha), subMod_eq_of_le h2 hb] at hi; omega
        · rw [subMod_eq_of_lt h0 (Nat.lt_of_not_ge ha), subMod_eq_of_lt h0 (Nat.lt_of_not_ge hb)] at hi; omega
      have hK_card : p ^ (r - d) ≤ Kfin.card := by
        rw [Finset.card_image_of_injOn hsub_inj]; exact hy0
      -- Every `c ∈ Kfin` has `v c ∈ Hmax + pG` (in fact `∃ w ∈ Hmax, ∃ y, v c = w + p • y`)!
      have hK_in_Hmax : ∀ c ∈ Kfin, ∃ w ∈ Hmax, ∃ y : G, v c = w + p • y := by
        intro c hc
        obtain ⟨c1, hc1F, rfl⟩ := Finset.mem_image.1 hc
        have hT1 : T c1 = y0 := (Finset.mem_filter.1 hc1F).2
        have hT0 : T c0 = y0 := (Finset.mem_filter.1 hc0F).2
        -- For every `j`, `p ∣ ∑ i, (subMod c1 c0 i).val * (C i j).val`
        have hdiv_j : ∀ j : Fin d, p ∣ Finset.univ.sum fun i : Fin r =>
            (subMod c1 c0 i).val * (C i j).val := by
          intro j
          have hTeq : (Finset.univ.sum fun i => (c1 i).val * (C i j).val) % p =
                      (Finset.univ.sum fun i => (c0 i).val * (C i j).val) % p :=
            congrArg Fin.val (congrFun (hT1.trans hT0.symm) j)
          have hmod_i : ∀ i : Fin r, ((subMod c1 c0 i).val + (c0 i).val) % p = (c1 i).val % p := fun i => by
            have h1 := (c1 i).isLt; have h0 := (c0 i).isLt
            dsimp only [subMod]
            by_cases hle : (c0 i).val ≤ (c1 i).val
            · rw [subMod_eq_of_le h1 hle, Nat.sub_add_cancel hle]
            · rw [subMod_eq_of_lt h0 (Nat.lt_of_not_ge hle)]
              have hadd : (c1 i).val + p - (c0 i).val + (c0 i).val = (c1 i).val + p := by omega
              rw [hadd, Nat.add_mod_right]
          have hsum_mod : (Finset.univ.sum fun i => ((subMod c1 c0 i).val + (c0 i).val) * (C i j).val) % p =
                          (Finset.univ.sum fun i => (c1 i).val * (C i j).val) % p := by
            conv_lhs => rw [Finset.sum_nat_mod]
            conv_rhs => rw [Finset.sum_nat_mod]
            congr 1; apply Finset.sum_congr rfl; intro i _
            rw [Nat.mul_mod, hmod_i i, ← Nat.mul_mod]
          have hadd : (Finset.univ.sum fun i => ((subMod c1 c0 i).val + (c0 i).val) * (C i j).val) =
              (Finset.univ.sum fun i => (subMod c1 c0 i).val * (C i j).val) +
              (Finset.univ.sum fun i => (c0 i).val * (C i j).val) := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; rw [add_mul]
          rw [hadd, hTeq] at hsum_mod
          exact Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_add_mod_eq hsum_mod)
        -- Expand `v (subMod c1 c0)` using `hU_eq`!
        let ys : Fin r → G := fun i => Classical.choose (hU_eq i)
        have hys : ∀ i, a i = (Finset.univ.sum fun j => (C i j).val • v (M j)) + U i + p • ys i :=
          fun i => Classical.choose_spec (hU_eq i)
        refine ⟨Finset.univ.sum (fun i => (subMod c1 c0 i).val • U i),
          Hmax.sum_mem Finset.univ (fun i _ => Hmax.nsmul_mem (hU_mem i) _),
          (Finset.univ.sum fun j : Fin d =>
            ((Finset.univ.sum fun i : Fin r => (subMod c1 c0 i).val * (C i j).val) / p) • v (M j)) +
          (Finset.univ.sum fun i => (subMod c1 c0 i).val • ys i), ?_⟩
        dsimp only [v]
        have h1 : (Finset.univ.sum fun i => (subMod c1 c0 i).val • a i) =
            (Finset.univ.sum fun i => (subMod c1 c0 i).val • (Finset.univ.sum fun j => (C i j).val • v (M j))) +
            (Finset.univ.sum fun i => (subMod c1 c0 i).val • U i) +
            p • (Finset.univ.sum fun i => (subMod c1 c0 i).val • ys i) := by
          rw [nsmul_finset_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [hys i, smul_add, smul_add, smul_comm]
        have h2 : (Finset.univ.sum fun i => (subMod c1 c0 i).val • (Finset.univ.sum fun j => (C i j).val • v (M j))) =
            p • (Finset.univ.sum fun j : Fin d =>
              ((Finset.univ.sum fun i : Fin r => (subMod c1 c0 i).val * (C i j).val) / p) • v (M j)) := by
          trans (Finset.univ.sum fun i => Finset.univ.sum fun j => ((subMod c1 c0 i).val * (C i j).val) • v (M j))
          · apply Finset.sum_congr rfl; intro i _
            rw [nsmul_finset_sum]; apply Finset.sum_congr rfl; intro j _; rw [← mul_nsmul']
          · rw [Finset.sum_comm, nsmul_finset_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [← finset_sum_nsmul, ← mul_nsmul', Nat.mul_div_cancel' (hdiv_j j)]
        rw [h1, h2, smul_add]; abel
      -- Step 4: Greedily extract `r - d` elements of `Hmax` that are `𝔽_p`-independent mod `L + pG`!
      have hK_dist : ∀ c1 ∈ Kfin, ∀ c2 ∈ Kfin, c1 ≠ c2 →
          ¬ ∃ h ∈ L, ∃ y : G, v c1 - v c2 = h + p • y := by
        intro c1 _ c2 _ hne ⟨h, hh, y, heq⟩
        have hne' : ∃ i, (subMod c1 c2 i).val ≠ 0 := by
          obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
          refine ⟨i, ?_⟩
          have h1 := (c1 i).isLt; have h2 := (c2 i).isLt
          have : (c1 i).val ≠ (c2 i).val := fun h => hi (Fin.ext h)
          dsimp only [subMod]
          by_cases hle : (c2 i).val ≤ (c1 i).val
          · rw [subMod_eq_of_le h1 hle]; omega
          · rw [subMod_eq_of_lt h2 (Nat.lt_of_not_ge hle)]; omega
        -- `v (subMod c1 c2) ≡ v c1 - v c2 (mod pG)`
        have hdiff_mod : ∃ y' : G, v (subMod c1 c2) = (v c1 - v c2) + p • y' := by
          have hi : ∀ i : Fin r, ∃ q : ℤ, ((subMod c1 c2 i).val : ℤ) =
              ((c1 i).val : ℤ) - ((c2 i).val : ℤ) + (p : ℤ) * q := fun i => by
            have h1 := (c1 i).isLt; have h2 := (c2 i).isLt
            dsimp only [subMod]
            by_cases hle : (c2 i).val ≤ (c1 i).val
            · refine ⟨0, ?_⟩; rw [subMod_eq_of_le h1 hle]; omega
            · refine ⟨1, ?_⟩; rw [subMod_eq_of_lt h2 (Nat.lt_of_not_ge hle)]; omega
          let qs : Fin r → ℤ := fun i => Classical.choose (hi i)
          have hqs : ∀ i, ((subMod c1 c2 i).val : ℤ) = ((c1 i).val : ℤ) - ((c2 i).val : ℤ) + (p : ℤ) * qs i :=
            fun i => Classical.choose_spec (hi i)
          refine ⟨Finset.univ.sum fun i => qs i • a i, ?_⟩
          dsimp only [v]
          rw [nsmul_finset_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [← natCast_zsmul, hqs i, add_smul, sub_smul, natCast_zsmul, natCast_zsmul,
              mul_smul, natCast_zsmul]
        obtain ⟨y', hy'⟩ := hdiff_mod
        exact hv_notL (subMod c1 c2) hne' ⟨h, hh, y + y', by rw [hy', heq, smul_add]; abel⟩
      -- Extract `k` independent elements for any `k ≤ r - d` by induction on `k`!
      have hextract : ∀ k : ℕ, k ≤ r - d →
          ∃ B : Fin k → G, (∀ j, B j ∈ Hmax) ∧
            ∀ e : Fin k → ℕ, (∀ j, e j < p) → (∃ j, e j ≠ 0) →
              ¬ ∃ h ∈ L, ∃ y : G, (Finset.univ.sum fun j => e j • B j) = h + p • y := by
        intro k hk
        induction k with
        | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun _ _ ⟨j, _⟩ => j.elim0⟩
        | succ k ihk =>
          obtain ⟨B, hBH, hBind⟩ := ihk (by omega)
          -- Every `c ∈ Kfin` cannot lie in `span(B) + L + pG`, because `span(B)` has `≤ p^k < p^(r-d)` cosets!
          have hex_out : ∃ c ∈ Kfin, ∀ e : Fin k → Fin p,
              ¬ ∃ h ∈ L, ∃ y : G, v c = (Finset.univ.sum fun j => (e j).val • B j) + h + p • y := by
            by_contra hall; push Not at hall
            let pick : (c : Kfin) → (Fin k → Fin p) := fun c => Classical.choose (hall c.1 c.2)
            have hcard : Fintype.card (Fin k → Fin p) < Fintype.card Kfin := by
              rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
              exact lt_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt (by omega : k < r - d)) hK_card
            obtain ⟨c1, c2, hne12, hpeq⟩ := exists_ne_map_eq_of_card_lt' pick hcard
            obtain ⟨h1, hh1, y1, heq1⟩ := Classical.choose_spec (hall c1.1 c1.2)
            obtain ⟨h2, hh2, y2, heq2⟩ := Classical.choose_spec (hall c2.1 c2.2)
            have heq_span : (Finset.univ.sum fun j => (pick c1 j).val • B j) =
                            (Finset.univ.sum fun j => (pick c2 j).val • B j) := by rw [hpeq]
            exact hK_dist c1.1 c1.2 c2.1 c2.2 (fun h => hne12 (Subtype.ext h))
              ⟨h1 - h2, L.sub_mem hh1 hh2, y1 - y2, by
                change v c1.1 - v c2.1 = _
                rw [heq1, heq2, ← heq_span, smul_sub]; abel⟩
          obtain ⟨cnew, hcnewK, hcnew_out⟩ := hex_out
          obtain ⟨wnew, hwnewH, ynew, hwnew_eq⟩ := hK_in_Hmax cnew hcnewK
          refine ⟨Fin.snoc B wnew, Fin.lastCases (by simpa using hwnewH) (fun j => by simpa using hBH j), ?_⟩
          intro e hep hene ⟨h, hh, y, heq⟩
          rw [Fin.sum_univ_castSucc] at heq
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq
          by_cases hlast : e (Fin.last k) = 0
          · rw [hlast, zero_smul, add_zero] at heq
            have hene' : ∃ j : Fin k, e j.castSucc ≠ 0 := by
              obtain ⟨j, hj⟩ := hene
              refine Fin.lastCases (fun h' => absurd hlast h') (fun j0 h => ⟨j0, h⟩) j hj
            exact hBind (fun j => e j.castSucc) (fun j => hep j.castSucc) hene' ⟨h, hh, y, heq⟩
          · -- Invert `e (Fin.last k)` mod `p` to put `v cnew ∈ span(B) + L + pG`, contradicting `hcnew_out`!
            have hc0_pos : 0 < e (Fin.last k) := Nat.pos_of_ne_zero hlast
            have hc0_lt : e (Fin.last k) < p := hep (Fin.last k)
            have hcop : Nat.Coprime (e (Fin.last k)) p :=
              ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hc0_pos hc0_lt)).symm
            let u : ℤ := Nat.gcdA (e (Fin.last k)) p
            let w : ℤ := Nat.gcdB (e (Fin.last k)) p
            have hbez := Nat.gcd_eq_gcd_ab (e (Fin.last k)) p
            rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
            have huw : (e (Fin.last k) : ℤ) * u + (p : ℤ) * w = 1 := hbez.symm
            let coeff : Fin k → Fin p := fun j =>
              ⟨((-u * (e j.castSucc : ℤ)) % (p : ℤ)).toNat, by
                have hmod := Int.emod_lt_of_pos (-u * (e j.castSucc : ℤ)) (Int.natCast_pos.2 hp0)
                have hnn := Int.emod_nonneg (-u * (e j.castSucc : ℤ)) (ne_of_gt (Int.natCast_pos.2 hp0))
                omega⟩
            have hcoeff_eq : ∀ j : Fin k, ∃ q : ℤ,
                -u * (e j.castSucc : ℤ) = ((coeff j).val : ℤ) + (p : ℤ) * q := fun j => by
              refine ⟨(-u * (e j.castSucc : ℤ)) / (p : ℤ), ?_⟩
              have hnn := Int.emod_nonneg (-u * (e j.castSucc : ℤ)) (ne_of_gt (Int.natCast_pos.2 hp0))
              have hval : ((coeff j).val : ℤ) = (-u * (e j.castSucc : ℤ)) % (p : ℤ) :=
                Int.toNat_of_nonneg hnn
              rw [hval, add_comm]
              exact (Int.mul_ediv_add_emod _ _).symm
            let qs : Fin k → ℤ := fun j => Classical.choose (hcoeff_eq j)
            have hqs : ∀ j : Fin k, -u * (e j.castSucc : ℤ) = ((coeff j).val : ℤ) + (p : ℤ) * qs j :=
              fun j => Classical.choose_spec (hcoeff_eq j)
            refine hcnew_out coeff ⟨u • h, L.zsmul_mem hh u,
              u • y + w • wnew + Finset.univ.sum (fun j => qs j • B j) + ynew, ?_⟩
            rw [hwnew_eq]
            have h1 : wnew = u • (e (Fin.last k) • wnew) + p • (w • wnew) := by
              have hwa : w • (p • wnew) = p • (w • wnew) := by
                rw [← natCast_zsmul, smul_comm, natCast_zsmul]
              calc wnew = (1 : ℤ) • wnew := (one_zsmul _).symm
                _ = ((e (Fin.last k) : ℤ) * u + (p : ℤ) * w) • wnew := by rw [huw]
                _ = u • (e (Fin.last k) • wnew) + w • (p • wnew) := by
                  rw [add_smul, mul_comm _ u, mul_smul, natCast_zsmul,
                      mul_comm _ w, mul_smul, natCast_zsmul]
                _ = u • (e (Fin.last k) • wnew) + p • (w • wnew) := by rw [hwa]
            have h2 : e (Fin.last k) • wnew = h + p • y - Finset.univ.sum (fun j : Fin k => e j.castSucc • B j) := by
              calc e (Fin.last k) • wnew
                  = ((Finset.univ.sum fun j : Fin k => e j.castSucc • B j) + e (Fin.last k) • wnew) -
                    (Finset.univ.sum fun j : Fin k => e j.castSucc • B j) := by abel
                _ = h + p • y - Finset.univ.sum (fun j : Fin k => e j.castSucc • B j) := by rw [heq]
            have h3 : -(u • Finset.univ.sum (fun j : Fin k => e j.castSucc • B j)) =
                (Finset.univ.sum fun j : Fin k => (coeff j).val • B j) +
                p • (Finset.univ.sum fun j : Fin k => qs j • B j) := by
              rw [nsmul_finset_sum, ← Finset.sum_add_distrib]
              have hneg_sum : -(u • Finset.univ.sum (fun j : Fin k => e j.castSucc • B j)) =
                  Finset.univ.sum (fun j : Fin k => (-u * (e j.castSucc : ℤ)) • B j) := by
                rw [← neg_smul, zsmul_finset_sum]
                apply Finset.sum_congr rfl; intro j _
                rw [mul_smul, natCast_zsmul]
              rw [hneg_sum]
              apply Finset.sum_congr rfl; intro j _
              rw [hqs j, add_smul, natCast_zsmul, mul_smul, natCast_zsmul]
            conv_lhs => rw [h1]
            rw [h2, smul_sub, smul_add, sub_eq_add_neg, h3]
            have huy : u • (p • y) = p • (u • y) := by rw [← natCast_zsmul, smul_comm, natCast_zsmul]
            rw [huy, smul_add, smul_add, smul_add]; abel
      -- Step 5: Apply strong IH to `(L, Hmax)` with `r - d < r`, then append `(Hmax, d)`!
      have hdim_sub : HasDimAtLeast p L Hmax (r - d) := hextract (r - d) le_rfl
      obtain ⟨t0, H0, d0, hH0_sm, hH0_lo, hH0_hi, hd0_pos, hd0_jump, hd0_sum⟩ :=
        ih (r - d) (by omega) hHmax_bounds.1 hdim_sub
      refine ⟨t0 + 1, Fin.snoc H0 Hmax, Fin.snoc d0 d, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ ?_ j
        · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) ?_ i
          intro i0 _; simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hH0_hi i0
        · intro j0
          refine Fin.lastCases ?_ ?_ i
          · intro h; exact absurd h (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last j0)))
          · intro i0 h
            simp only [Fin.snoc_castSucc]
            exact hH0_sm (Fin.castSucc_lt_castSucc_iff.1 h)
      · exact Fin.lastCases (by simpa using hHmax_bounds.1) (fun i => by simpa using hH0_lo i)
      · exact Fin.lastCases (by simpa using hHmax_bounds.2)
          (fun i => by simpa using lt_trans (hH0_hi i) hHmax_bounds.2)
      · exact Fin.lastCases (by simpa using hd_ge1) (fun i => by simpa using hd0_pos i)
      · exact Fin.lastCases (by simpa using hJump) (fun i => by simpa using hd0_jump i)
      · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, hd0_sum]; omega

/-- For prime `p`, `e ≥ 1`, and `a ∉ p^e • G`, `H_n (p ^ e) a` is ALREADY a `p`-spine subgroup
    `H_n p u` for some `u ∉ p • G`. -/
theorem H_n_prime_pow_mem_S_p {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {a : G}
    (ha : ¬ ∃ y : G, a = (p ^ e) • y) :
    ∃ u : G, (¬ ∃ y : G, u = p • y) ∧ H_n p u = H_n (p ^ e) a := by
  classical
  have hpe2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  let H := H_n (p ^ e) a
  have ha_notH : ¬ ∃ h ∈ H, ∃ y : G, a = h + (p ^ e) • y := not_mem_H_n_add_nsmul ha
  -- Largest `j < e` with `a ∈ H + p^j • G` (exists since `j = 0` works and `j = e` fails)
  have hex_fail : ∃ k : ℕ, ¬ ∃ h ∈ H, ∃ y : G, a = h + (p ^ k) • y := ⟨e, ha_notH⟩
  let k0 := Nat.find hex_fail
  have hk0_le : k0 ≤ e := Nat.find_min' hex_fail ha_notH
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hzero : Nat.find hex_fail = 0 := by omega
    have hfail := Nat.find_spec hex_fail
    rw [hzero] at hfail
    exact hfail ⟨0, H.zero_mem, a, by simp⟩
  let j := k0 - 1
  have hj_lt : j < k0 := by omega
  have hj_mem : ∃ h ∈ H, ∃ u : G, a = h + (p ^ j) • u := by
    by_contra hnot
    exact Nat.find_min hex_fail hj_lt hnot
  obtain ⟨h0, hh0, u, hu_eq⟩ := hj_mem
  have hu_notH : ¬ ∃ h ∈ H, ∃ y : G, u = h + p • y := by
    rintro ⟨h1, hh1, y, rfl⟩
    have hfail := Nat.find_spec hex_fail
    refine hfail ⟨h0 + (p ^ j) • h1, H.add_mem hh0 (H.nsmul_mem hh1 _), y, ?_⟩
    have hk0_eq : Nat.find hex_fail = j + 1 := by omega
    rw [hk0_eq, pow_succ, hu_eq, smul_add, ← mul_nsmul']; abel
  have hu_ndiv : ¬ ∃ y : G, u = p • y := fun ⟨y, hy⟩ =>
    hu_notH ⟨0, H.zero_mem, y, by simpa using hy⟩
  refine ⟨u, hu_ndiv, le_antisymm ?_ (le_H_n_of_not_mem_add_nsmul hp.two_le hu_notH)⟩
  -- Show `H_n p u ≤ H`: for every `K > H`, `u ∈ K + p • G`!
  by_contra hgt
  have hlt : H < H_n p u := lt_of_not_ge hgt
  obtain ⟨hK, hhK, yK, haK⟩ := (mem_add_nsmul_iff_H_n_lt hpe2 ha (H_n p u)).2 hlt
  -- `p^j • u = a - h0 = (hK - h0) + p^e • yK = (hK - h0) + p^j • (p^(e - j) • yK)`
  have hsub_mem : (p ^ j) • (u - (p ^ (e - j)) • yK) ∈ H_n p u := by
    have h1 : (p ^ j) • (u - (p ^ (e - j)) • yK) = hK - h0 := by
      rw [smul_sub, ← mul_nsmul', ← pow_add, Nat.add_sub_of_le (by omega : j ≤ e)]
      have : (p ^ j) • u = a - h0 := by rw [hu_eq]; abel
      rw [this, haK]; abel
    rw [h1]
    exact (H_n p u).sub_mem hhK (le_of_lt hlt h0 hh0)
  have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  have hu_sub : u - (p ^ (e - j)) • yK ∈ H_n p u := by
    have habs : |u - (p ^ (e - j)) • yK| ≤ |(p ^ j) • (u - (p ^ (e - j)) • yK)| := by
      have h1 : |(p ^ j) • (u - (p ^ (e - j)) • yK)| = (p ^ j) • |u - (p ^ (e - j)) • yK| := by
        rcases le_total 0 (u - (p ^ (e - j)) • yK) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (nsmul_nonneg h _)]
        · rw [abs_of_nonpos h, abs_of_nonpos (nsmul_nonpos h _), ← smul_neg]
      rw [h1]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpj_pos
      rw [hm, add_nsmul, one_nsmul]
      exact le_add_of_nonneg_left (nsmul_nonneg (abs_nonneg _) m)
    exact (H_n p u).mem_of_abs_le habs hsub_mem
  have hej_pos : 1 ≤ e - j := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hej_pos
  exact not_mem_H_n_add_nsmul hu_ndiv
    ⟨u - (p ^ (e - j)) • yK, hu_sub, (p ^ m) • yK, by
      rw [← mul_nsmul', ← pow_succ', show m + 1 = e - j by omega]; abel⟩

/-- **Prime-power coset counting (lower bound)**: if `HasDimAtLeast p L L' r`, then for every
    `e ≥ 1` there exist `p ^ (e * r)` elements of `L'` pairwise incongruent mod `L + p^e • G`. -/
theorem exists_incongr_prime_pow {p : ℕ} (hp : p.Prime) {L L' : CSub G} {r : ℕ}
    (hdim : HasDimAtLeast p L L' r) (e : ℕ) :
    ∃ f : (Fin r → Fin (p ^ e)) → G, (∀ c, f c ∈ L') ∧
      ∀ c1 c2, c1 ≠ c2 → ¬ ∃ h ∈ L, ∃ y : G, f c1 - f c2 = h + (p ^ e) • y := by
  obtain ⟨a, haL', haind⟩ := hdim
  refine ⟨fun c => Finset.univ.sum fun i => (c i).val • a i,
    fun c => L'.sum_mem Finset.univ (fun i _ => L'.nsmul_mem (haL' i) _), ?_⟩
  -- Prove by induction on `e`!
  induction e with
  | zero =>
    intro c1 c2 hne
    exfalso; apply hne; funext i
    have h1 := (c1 i).isLt; have h2 := (c2 i).isLt
    simp only [pow_zero] at h1 h2
    exact Fin.ext (by omega)
  | succ e ih =>
    intro c1 c2 hne ⟨h, hh, y, heq⟩
    -- Check if `c1 ≡ c2 (mod p)` componentwise; if not, contradicts `haind`!
    by_cases hmod : ∀ i : Fin r, (c1 i).val % p = (c2 i).val % p
    · -- Write `c1 i = r_i + p * q1 i`, `c2 i = r_i + p * q2 i`, then divide by `p`!
      have hp0 : 0 < p := hp.pos
      let q1 : Fin r → Fin (p ^ e) := fun i =>
        ⟨(c1 i).val / p, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (c1 i).isLt)⟩
      let q2 : Fin r → Fin (p ^ e) := fun i =>
        ⟨(c2 i).val / p, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (c2 i).isLt)⟩
      have hqne : q1 ≠ q2 := by
        intro hq; apply hne; funext i
        have hqi : (c1 i).val / p = (c2 i).val / p := congrArg Fin.val (congrFun hq i)
        have hmi := hmod i
        apply Fin.ext
        rw [← Nat.div_add_mod (c1 i).val p, ← Nat.div_add_mod (c2 i).val p, hqi, hmi]
      -- `∑ (c1 i - c2 i) • a i = p • ∑ (q1 i - q2 i) • a i = h + p^(e+1) • y`
      have hp_eq : p • ((Finset.univ.sum fun i => (q1 i).val • a i) -
                        (Finset.univ.sum fun i => (q2 i).val • a i)) = h + (p ^ (e + 1)) • y := by
        rw [smul_sub, nsmul_finset_sum, nsmul_finset_sum, ← Finset.sum_sub_distrib, ← heq,
            ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        have h1 : (c1 i).val = p * (q1 i).val + (c1 i).val % p := (Nat.div_add_mod _ p).symm
        have h2 : (c2 i).val = p * (q2 i).val + (c2 i).val % p := (Nat.div_add_mod _ p).symm
        rw [h1, h2, hmod i, add_nsmul, add_nsmul, mul_nsmul', mul_nsmul']
        abel
      -- Since `p • (diff - p^e • y) = h ∈ L` and `L` is convex, `diff - p^e • y ∈ L`!
      have hdiff_mem : (Finset.univ.sum fun i => (q1 i).val • a i) -
          (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y ∈ L := by
        have hmul : p • ((Finset.univ.sum fun i => (q1 i).val • a i) -
            (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y) = h := by
          rw [smul_sub, hp_eq, ← mul_nsmul', ← pow_succ']; abel
        have habs : |(Finset.univ.sum fun i => (q1 i).val • a i) -
            (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y| ≤ |h| := by
          rw [← hmul]
          have h1 : |p • ((Finset.univ.sum fun i => (q1 i).val • a i) -
              (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y)| =
              p • |(Finset.univ.sum fun i => (q1 i).val • a i) -
              (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y| := by
            rcases le_total 0 ((Finset.univ.sum fun i => (q1 i).val • a i) -
                (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y) with h0 | h0
            · rw [abs_of_nonneg h0, abs_of_nonneg (nsmul_nonneg h0 _)]
            · rw [abs_of_nonpos h0, abs_of_nonpos (nsmul_nonpos h0 _), ← smul_neg]
          rw [h1]
          calc |(Finset.univ.sum fun i => (q1 i).val • a i) -
                (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y|
              = 1 • |(Finset.univ.sum fun i => (q1 i).val • a i) -
                (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y| := (one_nsmul _).symm
            _ ≤ p • |(Finset.univ.sum fun i => (q1 i).val • a i) -
                (Finset.univ.sum fun i => (q2 i).val • a i) - (p ^ e) • y| :=
                nsmul_le_nsmul_left (abs_nonneg _) hp.one_le
        exact L.mem_of_abs_le habs hh
      exact ih q1 q2 hqne ⟨_, hdiff_mem, y, by abel⟩
    · -- Some `i` has `(c1 i) % p ≠ (c2 i) % p`: reduces mod `p` to contradict `haind`!
      push Not at hmod
      obtain ⟨i0, hi0⟩ := hmod
      let d : Fin r → ℕ := fun i => ((c1 i).val % p + p - (c2 i).val % p) % p
      have hdp : ∀ i, d i < p := fun i => Nat.mod_lt _ hp.pos
      have hdne : ∃ i, d i ≠ 0 := by
        refine ⟨i0, ?_⟩
        have h1 := Nat.mod_lt (c1 i0).val hp.pos
        have h2 := Nat.mod_lt (c2 i0).val hp.pos
        dsimp only [d]
        by_cases hle : (c2 i0).val % p ≤ (c1 i0).val % p
        · rw [subMod_eq_of_le h1 hle]; omega
        · rw [subMod_eq_of_lt h2 (Nat.lt_of_not_ge hle)]; omega
      have hdiff_i : ∀ i : Fin r, ∃ q : ℤ,
          (d i : ℤ) = ((c1 i).val : ℤ) - ((c2 i).val : ℤ) + (p : ℤ) * q := fun i => by
        have h1 := Nat.mod_lt (c1 i).val hp.pos
        have h2 := Nat.mod_lt (c2 i).val hp.pos
        have hdiv1 := Nat.div_add_mod (c1 i).val p
        have hdiv2 := Nat.div_add_mod (c2 i).val p
        have h1z : ((c1 i).val : ℤ) = (p : ℤ) * ((c1 i).val / p : ℕ) + ((c1 i).val % p : ℕ) := by
          exact_mod_cast hdiv1.symm
        have h2z : ((c2 i).val : ℤ) = (p : ℤ) * ((c2 i).val / p : ℕ) + ((c2 i).val % p : ℕ) := by
          exact_mod_cast hdiv2.symm
        dsimp only [d]
        by_cases hle : (c2 i).val % p ≤ (c1 i).val % p
        · refine ⟨(((c2 i).val / p : ℕ) : ℤ) - (((c1 i).val / p : ℕ) : ℤ), ?_⟩
          rw [subMod_eq_of_le h1 hle, Nat.cast_sub hle]; linarith
        · refine ⟨(((c2 i).val / p : ℕ) : ℤ) - (((c1 i).val / p : ℕ) : ℤ) + 1, ?_⟩
          rw [subMod_eq_of_lt h2 (Nat.lt_of_not_ge hle), Nat.cast_sub (by omega), Nat.cast_add]; linarith
      let qs : Fin r → ℤ := fun i => Classical.choose (hdiff_i i)
      have hqs : ∀ i, (d i : ℤ) = ((c1 i).val : ℤ) - ((c2 i).val : ℤ) + (p : ℤ) * qs i :=
        fun i => Classical.choose_spec (hdiff_i i)
      refine haind d hdp hdne ⟨h, hh, (p ^ e) • y + Finset.univ.sum (fun i => qs i • a i), ?_⟩
      have hsum : (Finset.univ.sum fun i => d i • a i) =
          ((Finset.univ.sum fun i => (c1 i).val • a i) - (Finset.univ.sum fun i => (c2 i).val • a i)) +
          p • (Finset.univ.sum fun i => qs i • a i) := by
        rw [nsmul_finset_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← natCast_zsmul, hqs i, add_smul, sub_smul, natCast_zsmul, natCast_zsmul,
            mul_smul, natCast_zsmul]
      rw [hsum, heq, smul_add, ← mul_nsmul', ← pow_succ']; abel

/-- **Prime-power coset counting (upper bound)**: if `¬ HasDimAtLeast p L L' r`, then among any
    `p ^ (e * (r - 1)) + 1` (actually `p ^ (e * r)` when `r` is the bound) elements of `L'`,
    two are congruent mod `L + p^e • G`! More precisely, if `¬ HasDimAtLeast p L L' (r + 1)`,
    then any `f : Fin (p ^ (e * r) + 1) → G` in `L'` has `i ≠ j` with `f i - f j ∈ L + p^e • G`. -/
theorem exists_congr_of_not_hasDimAtLeast {p : ℕ} (hp : p.Prime) {L L' : CSub G} (hLL' : L ≤ L')
    {r : ℕ} (hnot : ¬ HasDimAtLeast p L L' (r + 1)) (e : ℕ)
    (f : Fin (p ^ (e * r) + 1) → G) (hf : ∀ i, f i ∈ L') :
    ∃ i j : Fin (p ^ (e * r) + 1), i ≠ j ∧ ∃ h ∈ L, ∃ y : G, f i - f j = h + (p ^ e) • y := by
  classical
  -- First pick a maximal `𝔽_p`-independent basis `B : Fin d → G` in `L'` mod `L + pG` (`d ≤ r`)!
  let ind (d : ℕ) : Prop := HasDimAtLeast p L L' d
  have hind0 : ind 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
  let S : Finset ℕ := (Finset.range (r + 1)).filter ind
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hind0⟩⟩
  let d := S.max' hSne
  have hd_ind : ind d := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
  have hd_le : d ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.max'_mem S hSne)).1)
  have hnot_succ : ¬ ind (d + 1) := by
    intro h
    by_cases hlt : d < r
    · have hmem : d + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩
      have := Finset.le_max' S (d + 1) hmem
      omega
    · have : d = r := by omega
      rw [this] at h; exact hnot h
  obtain ⟨B, hBL', hBind⟩ := hd_ind
  -- Every `x ∈ L'` is in `span_{Fin p}(B) + L + pG` (by maximality of `d`)!
  have hspan1 : ∀ x ∈ L', ∃ c : Fin d → Fin p,
      ∃ h ∈ L, ∃ y ∈ L', x = (Finset.univ.sum fun j => (c j).val • B j) + h + p • y := by
    intro x hxL'
    have hdep : ∃ c : Fin (d + 1) → ℕ, (∀ j, c j < p) ∧ (∃ j, c j ≠ 0) ∧
        ∃ h ∈ L, ∃ y : G, (Finset.univ.sum fun j => c j • Fin.snoc B x j) = h + p • y := by
      by_contra hall
      apply hnot_succ
      exact ⟨Fin.snoc B x, Fin.lastCases (by simpa using hxL') (fun j => by simpa using hBL' j),
        fun c hcp hcne hmem => hall ⟨c, hcp, hcne, hmem⟩⟩
    obtain ⟨c, hcp, hcne, h, hh, y, heq⟩ := hdep
    rw [Fin.sum_univ_castSucc] at heq
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq
    have hlast : c (Fin.last d) ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero] at heq
      have hcne' : ∃ j : Fin d, c j.castSucc ≠ 0 := by
        obtain ⟨j, hj⟩ := hcne
        exact Fin.lastCases (fun h' => absurd h0 h') (fun j0 h => ⟨j0, h⟩) j hj
      exact hBind (fun j => c j.castSucc) (fun j => hcp j.castSucc) hcne' ⟨h, hh, y, heq⟩
    have hc0_pos : 0 < c (Fin.last d) := Nat.pos_of_ne_zero hlast
    have hc0_lt : c (Fin.last d) < p := hcp (Fin.last d)
    have hcop : Nat.Coprime (c (Fin.last d)) p :=
      ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hc0_pos hc0_lt)).symm
    let u : ℤ := Nat.gcdA (c (Fin.last d)) p
    let w : ℤ := Nat.gcdB (c (Fin.last d)) p
    have hbez := Nat.gcd_eq_gcd_ab (c (Fin.last d)) p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have huw : (c (Fin.last d) : ℤ) * u + (p : ℤ) * w = 1 := hbez.symm
    let coeff : Fin d → Fin p := fun j =>
      ⟨((-u * (c j.castSucc : ℤ)) % (p : ℤ)).toNat, by
        have hmod := Int.emod_lt_of_pos (-u * (c j.castSucc : ℤ)) (Int.natCast_pos.2 hp.pos)
        have hnn := Int.emod_nonneg (-u * (c j.castSucc : ℤ)) (ne_of_gt (Int.natCast_pos.2 hp.pos))
        omega⟩
    have hcoeff_eq : ∀ j : Fin d, ∃ q : ℤ,
        -u * (c j.castSucc : ℤ) = ((coeff j).val : ℤ) + (p : ℤ) * q := fun j => by
      refine ⟨(-u * (c j.castSucc : ℤ)) / (p : ℤ), ?_⟩
      have hnn := Int.emod_nonneg (-u * (c j.castSucc : ℤ)) (ne_of_gt (Int.natCast_pos.2 hp.pos))
      have hval : ((coeff j).val : ℤ) = (-u * (c j.castSucc : ℤ)) % (p : ℤ) := Int.toNat_of_nonneg hnn
      rw [hval, add_comm]; exact (Int.mul_ediv_add_emod _ _).symm
    let qs : Fin d → ℤ := fun j => Classical.choose (hcoeff_eq j)
    have hqs : ∀ j, -u * (c j.castSucc : ℤ) = ((coeff j).val : ℤ) + (p : ℤ) * qs j :=
      fun j => Classical.choose_spec (hcoeff_eq j)
    have hex_G : ∃ h' ∈ L, ∃ y' : G, x - (Finset.univ.sum fun j => (coeff j).val • B j) = h' + p • y' := by
      refine ⟨u • h, L.zsmul_mem hh u, u • y + w • x + Finset.univ.sum (fun j => qs j • B j), ?_⟩
      have h1 : x = u • (c (Fin.last d) • x) + p • (w • x) := by
        have hwx : w • (p • x) = p • (w • x) := by rw [← natCast_zsmul, smul_comm, natCast_zsmul]
        calc x = (1 : ℤ) • x := (one_zsmul _).symm
          _ = ((c (Fin.last d) : ℤ) * u + (p : ℤ) * w) • x := by rw [huw]
          _ = u • (c (Fin.last d) • x) + w • (p • x) := by
            rw [add_smul, mul_comm _ u, mul_smul, natCast_zsmul, mul_comm _ w, mul_smul, natCast_zsmul]
          _ = u • (c (Fin.last d) • x) + p • (w • x) := by rw [hwx]
      have h2 : c (Fin.last d) • x = h + p • y - Finset.univ.sum (fun j : Fin d => c j.castSucc • B j) := by
        calc c (Fin.last d) • x
            = ((Finset.univ.sum fun j : Fin d => c j.castSucc • B j) + c (Fin.last d) • x) -
              (Finset.univ.sum fun j : Fin d => c j.castSucc • B j) := by abel
          _ = h + p • y - Finset.univ.sum (fun j : Fin d => c j.castSucc • B j) := by rw [heq]
      have h3 : -(u • Finset.univ.sum (fun j : Fin d => c j.castSucc • B j)) =
          (Finset.univ.sum fun j : Fin d => (coeff j).val • B j) +
          p • (Finset.univ.sum fun j : Fin d => qs j • B j) := by
        rw [nsmul_finset_sum, ← Finset.sum_add_distrib]
        have hneg_sum : -(u • Finset.univ.sum (fun j : Fin d => c j.castSucc • B j)) =
            Finset.univ.sum (fun j : Fin d => (-u * (c j.castSucc : ℤ)) • B j) := by
          rw [← neg_smul, zsmul_finset_sum]
          apply Finset.sum_congr rfl; intro j _; rw [mul_smul, natCast_zsmul]
        rw [hneg_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [hqs j, add_smul, natCast_zsmul, mul_smul, natCast_zsmul]
      conv_lhs => rw [h1, h2, smul_sub, smul_add, sub_eq_add_neg (u • h + u • (p • y)), h3]
      have huy : u • (p • y) = p • (u • y) := by rw [← natCast_zsmul, smul_comm, natCast_zsmul]
      rw [huy, smul_add, smul_add]; abel
    have hdiffL' : x - (Finset.univ.sum fun j => (coeff j).val • B j) ∈ L' :=
      L'.sub_mem hxL' (L'.sum_mem Finset.univ (fun j _ => L'.nsmul_mem (hBL' j) _))
    obtain ⟨h', hh', y', hy'L', heq'⟩ :=
      (CSub.mem_add_nsmul_iff_within hLL' hp.one_le hdiffL').1 hex_G
    exact ⟨coeff, h', hh', y', hy'L', by
      have : x = (Finset.univ.sum fun j => (coeff j).val • B j) +
          (x - (Finset.univ.sum fun j => (coeff j).val • B j)) := by abel
      rw [this, heq']; abel⟩
  -- By induction on `k`, every `x ∈ L'` is in `span_{Fin (p^k)}(B) + L + p^k • L'`!
  have hspank : ∀ k : ℕ, ∀ x ∈ L', ∃ c : Fin d → Fin (p ^ k),
      ∃ h ∈ L, ∃ y ∈ L', x = (Finset.univ.sum fun j => (c j).val • B j) + h + (p ^ k) • y := by
    intro k
    induction k with
    | zero =>
      intro x hxL'
      exact ⟨fun _ => ⟨0, by simp⟩, 0, L.zero_mem, x, hxL', by simp⟩
    | succ k ihk =>
      intro x hxL'
      obtain ⟨c0, h0, hh0, y0, hy0L', hx0⟩ := hspan1 x hxL'
      obtain ⟨ck, hk, hhk, yk, hykL', hy0⟩ := ihk y0 hy0L'
      let c : Fin d → Fin (p ^ (k + 1)) := fun j =>
        ⟨(c0 j).val + p * (ck j).val, by
          have h1 := (c0 j).isLt; have h2 := (ck j).isLt
          rw [pow_succ']
          have : p * (ck j).val + p ≤ p * p ^ k := by
            rw [← mul_add_one]; exact Nat.mul_le_mul_left p h2
          omega⟩
      refine ⟨c, h0 + p • hk, L.add_mem hh0 (L.nsmul_mem hhk p), yk, hykL', ?_⟩
      rw [hx0, hy0, smul_add, smul_add, ← mul_nsmul', ← pow_succ']
      have hsum : (Finset.univ.sum fun j => (c j).val • B j) =
          (Finset.univ.sum fun j => (c0 j).val • B j) +
          p • (Finset.univ.sum fun j => (ck j).val • B j) := by
        rw [nsmul_finset_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [c, add_nsmul, mul_nsmul']
      rw [hsum]; abel
  -- Pigeonhole on `i ↦ c(f i) : Fin (p^(e*r) + 1) → (Fin d → Fin (p^e))`!
  let coord : Fin (p ^ (e * r) + 1) → (Fin d → Fin (p ^ e)) := fun i =>
    Classical.choose (hspank e (f i) (hf i))
  have hcard : Fintype.card (Fin d → Fin (p ^ e)) < Fintype.card (Fin (p ^ (e * r) + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← Nat.pow_mul]
    have hle : p ^ (e * d) ≤ p ^ (e * r) := Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left e hd_le)
    omega
  obtain ⟨i, j, hne, hceq⟩ := exists_ne_map_eq_of_card_lt' coord hcard
  obtain ⟨hi, hhi, yi, _, hfi⟩ := Classical.choose_spec (hspank e (f i) (hf i))
  obtain ⟨hj, hhj, yj, _, hfj⟩ := Classical.choose_spec (hspank e (f j) (hf j))
  have hsum_eq : (Finset.univ.sum fun k => (coord i k).val • B k) =
                 (Finset.univ.sum fun k => (coord j k).val • B k) := by rw [hceq]
  refine ⟨i, j, hne, hi - hj, L.sub_mem hhi hhj, yi - yj, ?_⟩
  rw [hfi, hfj, ← hsum_eq, smul_sub]; abel

/-! ## Section 5: The Nested-Coset Tree-Covering Theorem -/

/-- Smallest `d : ℕ` such that `K < p ^ (E * d)` (for `p ≥ 2`, `E ≥ 1`). -/
def minDimFor (p E K : ℕ) : ℕ :=
  if p ≤ 1 ∨ E = 0 then 0
  else
    let rec go : ℕ → ℕ → ℕ
      | 0, d => d
      | fuel + 1, d => if K < p ^ (E * d) then d else go fuel (d + 1)
    go (K + 1) 0

private lemma minDimFor_go_spec {p E K : ℕ} (hp : 2 ≤ p) (hE : 1 ≤ E) :
    ∀ (fuel d : ℕ), K + 1 ≤ fuel + d →
      K < p ^ (E * minDimFor.go p E K fuel d) ∧
      ∀ d' < minDimFor.go p E K fuel d, d ≤ d' → p ^ (E * d') ≤ K
  | 0, d, hle => by
    simp only [minDimFor.go]
    refine ⟨?_, fun d' h1 h2 => by omega⟩
    have hd : K < d := by omega
    have hpow : d < 2 ^ d := Nat.lt_two_pow_self
    have h2p : 2 ^ d ≤ p ^ (E * d) := by
      calc 2 ^ d ≤ p ^ d := Nat.pow_le_pow_left hp d
        _ ≤ p ^ (E * d) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left d hE)
    omega
  | fuel + 1, d, hle => by
    simp only [minDimFor.go]
    split_ifs with hlt
    · exact ⟨hlt, fun d' h1 h2 => by omega⟩
    · have ⟨h1, h2⟩ := minDimFor_go_spec (K := K) hp hE fuel (d + 1) (by omega)
      refine ⟨h1, fun d' hd' hdd' => ?_⟩
      rcases eq_or_lt_of_le hdd' with rfl | hgt
      · exact le_of_not_gt hlt
      · exact h2 d' hd' hgt

theorem minDimFor_spec {p E K : ℕ} (hp : 2 ≤ p) (hE : 1 ≤ E) :
    K < p ^ (E * minDimFor p E K) ∧
    ∀ d' < minDimFor p E K, p ^ (E * d') ≤ K := by
  have hcond : ¬ (p ≤ 1 ∨ E = 0) := by omega
  simp only [minDimFor, hcond, ↓reduceIte]
  have ⟨h1, h2⟩ := minDimFor_go_spec (K := K) hp hE (K + 1) 0 (by omega)
  exact ⟨h1, fun d' hd' => h2 d' hd' (Nat.zero_le d')⟩

/-- Exact characterization of when a convex subgroup `L_{t}` contains an element avoiding
    finitely many forbidden cosets `v_i + L_{ℓ_i} + p^E • G` (for a chain `L_0 ≤ ... ≤ L_t`). -/
noncomputable def TreeUncovered {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (p E : ℕ) : ∀ {t : ℕ}, (Fin (t + 1) → CSub G) → List (G × Fin (t + 1)) → Prop
  | 0, L, forb =>
    ∀ x ∈ forb, ¬ ∃ h ∈ L 0, ∃ y : G, x.1 = h + (p ^ E) • y
  | t + 1, L, forb =>
    let active := forb.filter (fun x => (Classical.propDecidable (∃ h ∈ L (Fin.last (t + 1)), ∃ y : G, x.1 = h + (p ^ E) • y)).decide)
    (∀ x ∈ active, x.2 ≠ Fin.last (t + 1)) ∧
    ( (∃ K : ℕ,
        (∀ f : Fin (K + 1) → G, (∀ i, ∃ x ∈ active, f i = x.1) →
          ∃ i j : Fin (K + 1), i ≠ j ∧ ∃ h ∈ L (Fin.last t).castSucc, ∃ y : G,
            f i - f j = h + (p ^ E) • y) ∧
        HasDimAtLeast p (L (Fin.last t).castSucc) (L (Fin.last (t + 1))) (minDimFor p E K))
      ∨
      (∃ r ∈ active,
        let sameCoset := active.filter (fun x =>
          (Classical.propDecidable (∃ h ∈ L (Fin.last t).castSucc, ∃ y : G, x.1 - r.1 = h + (p ^ E) • y)).decide)
        let subForb : List (G × Fin (t + 1)) :=
          sameCoset.filterMap fun x =>
            if h : x.2.val < t + 1 then some (x.1 - r.1, ⟨x.2.val, h⟩) else none
        TreeUncovered p E (fun i : Fin (t + 1) => L i.castSucc) subForb) )

/-- **Tree-Covering Theorem**: for prime `p`, `E ≥ 1`, and a monotone chain `L : Fin (t + 1) → CSub G`,
    `L (Fin.last t)` contains an element avoiding all `(v, ℓ) ∈ forb` mod `L ℓ + p^E • G`
    if and only if `TreeUncovered p E L forb`. -/
theorem exists_avoid_cosets_iff {p E : ℕ} (hp : p.Prime) (hE : 1 ≤ E) :
    ∀ {t : ℕ} (L : Fin (t + 1) → CSub G) (_ : Monotone L) (forb : List (G × Fin (t + 1))),
      (∃ y ∈ L (Fin.last t), ∀ x ∈ forb, ¬ ∃ h ∈ L x.2, ∃ g : G, y - x.1 = h + (p ^ E) • g) ↔
      TreeUncovered p E L forb
  | 0, L, _, forb => by
    simp only [TreeUncovered]
    constructor
    · rintro ⟨y, hyL, havoid⟩ ⟨v, ℓ⟩ hmem ⟨h, hh, g, rfl⟩
      have hℓ : ℓ = 0 := Fin.ext (by omega)
      subst hℓ
      exact havoid (h + (p ^ E) • g, 0) hmem ⟨y - h, (L 0).sub_mem hyL hh, -g, by
        dsimp only; rw [smul_neg]; abel⟩
    · intro hnot
      refine ⟨0, (L 0).zero_mem, fun ⟨v, ℓ⟩ hmem ⟨h, hh, g, heq⟩ => ?_⟩
      have hℓ : ℓ = 0 := Fin.ext (by omega)
      subst hℓ
      dsimp only at hh heq
      exact hnot (v, 0) hmem ⟨-h, (L 0).neg_mem hh, -g, by
        dsimp only; rw [smul_neg]; have : v = -(0 - v) := by abel
        conv_lhs => rw [this]
        rw [heq]; abel⟩
  | t + 1, L, hLmono, forb => by
    classical
    let Ltop := L (Fin.last (t + 1))
    let Lprev := L (Fin.last t).castSucc
    have hLprev_le : Lprev ≤ Ltop := hLmono (Fin.le_last _)
    let active := forb.filter (fun x =>
      (Classical.propDecidable (∃ h ∈ Ltop, ∃ y : G, x.1 = h + (p ^ E) • y)).decide)
    have hmem_act : ∀ x, x ∈ active ↔ x ∈ forb ∧ ∃ h ∈ Ltop, ∃ y : G, x.1 = h + (p ^ E) • y := by
      intro x; simp only [active, List.mem_filter, decide_eq_true_eq]
    simp only [TreeUncovered]
    constructor
    · rintro ⟨y, hyL, havoid⟩
      refine ⟨?_, ?_⟩
      · intro x hx hlast
        obtain ⟨hxf, h, hh, g, hxeq⟩ := (hmem_act x).1 hx
        have hxL : L x.2 = Ltop := by rw [hlast]
        exact havoid x hxf ⟨y - h, hxL ▸ Ltop.sub_mem hyL hh, -g, by rw [hxeq, smul_neg]; abel⟩
      · by_cases hhit : ∃ r ∈ active, ∃ h ∈ Lprev, ∃ g : G, y - r.1 = h + (p ^ E) • g
        · right
          obtain ⟨r, hr_act, h0, hh0, g0, hyr⟩ := hhit
          refine ⟨r, hr_act, ?_⟩
          rw [← exists_avoid_cosets_iff hp hE (fun i : Fin (t + 1) => L i.castSucc)
            (fun i j hij => hLmono (Fin.castSucc_le_castSucc_iff.2 hij))]
          refine ⟨h0, hh0, ?_⟩
          intro x hx_sub ⟨hx, hhx, gx, heqx⟩
          rw [List.mem_filterMap] at hx_sub
          obtain ⟨z, hz_same, hopt⟩ := hx_sub
          split_ifs at hopt with hz_lt
          injection hopt with hxz; subst hxz
          rw [List.mem_filter] at hz_same
          have hzf : z ∈ forb := ((hmem_act z).1 hz_same.1).1
          have hLz : L (⟨z.2.val, hz_lt⟩ : Fin (t + 1)).castSucc = L z.2 :=
            congrArg L (Fin.ext rfl)
          dsimp only at hhx heqx
          rw [hLz] at hhx
          exact havoid z hzf ⟨hx, hhx, gx + g0, by
            rw [smul_add]
            have : y - z.1 = (h0 - (z.1 - r.1)) + (p ^ E) • g0 := by
              have : y - r.1 = h0 + (p ^ E) • g0 := hyr
              calc y - z.1 = (y - r.1) - (z.1 - r.1) := by abel
                _ = (h0 + (p ^ E) • g0) - (z.1 - r.1) := by rw [this]
                _ = (h0 - (z.1 - r.1)) + (p ^ E) • g0 := by abel
            rw [this, heqx]; abel⟩
        · left
          let incongr (K : ℕ) : Prop :=
            ∃ f : Fin K → G, (∀ i, ∃ x ∈ active, f i = x.1) ∧
              ∀ i j : Fin K, i ≠ j → ¬ ∃ h ∈ Lprev, ∃ g : G, f i - f j = h + (p ^ E) • g
          have hinc0 : incongr 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
          have hinc_le : ∀ K, incongr K → K ≤ active.length := by
            intro K ⟨f, hf_act, hf_inc⟩
            by_contra hgt
            let pick : Fin K → Fin active.length := fun i =>
              let x := Classical.choose (hf_act i)
              have hx : x ∈ active := (Classical.choose_spec (hf_act i)).1
              ⟨active.idxOf x, List.idxOf_lt_length_iff.2 hx⟩
            have hcard : Fintype.card (Fin active.length) < Fintype.card (Fin K) := by
              simp; omega
            obtain ⟨i, j, hne, hpeq⟩ := exists_ne_map_eq_of_card_lt' pick hcard
            have hxi := Classical.choose_spec (hf_act i)
            have hxj := Classical.choose_spec (hf_act j)
            have heq_x : Classical.choose (hf_act i) = Classical.choose (hf_act j) := by
              have hidx : active.idxOf (Classical.choose (hf_act i)) =
                          active.idxOf (Classical.choose (hf_act j)) := congrArg Fin.val hpeq
              have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hxi.1)
              have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hxj.1)
              rw [← h1, ← h2]; congr 1
            have hfeq : f i = f j := by rw [hxi.2, hxj.2, heq_x]
            exact hf_inc i j hne ⟨0, Lprev.zero_mem, 0, by rw [hfeq, sub_self]; simp⟩
          let S : Finset ℕ := (Finset.range (active.length + 1)).filter incongr
          have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hinc0⟩⟩
          let K := S.max' hSne
          have hK_inc : incongr K := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
          have hnot_succ : ¬ incongr (K + 1) := by
            intro h
            have hle := hinc_le (K + 1) h
            have hmem : K + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩
            have := Finset.le_max' S (K + 1) hmem
            omega
          refine ⟨K, ?_, ?_⟩
          · intro f hf_act
            by_contra hall; push Not at hall
            exact hnot_succ ⟨f, hf_act, fun i j hne ⟨h, hh, g, heq⟩ => hall i j hne h hh g heq⟩
          · by_contra hnotdim
            obtain ⟨f, hf_act, hf_inc⟩ := hK_inc
            have hf_shift : ∀ i : Fin K, ∃ w ∈ Ltop, ∃ g : G, f i = w + (p ^ E) • g := fun i => by
              obtain ⟨x, hx_act, hfx⟩ := hf_act i
              rw [hfx]; exact ((hmem_act x).1 hx_act).2
            let W : Fin (K + 1) → G :=
              Fin.snoc (fun i : Fin K => Classical.choose (hf_shift i)) y
            have hW_mem : ∀ i, W i ∈ Ltop :=
              Fin.lastCases (by simpa [W] using hyL)
                (fun i => by simpa [W] using (Classical.choose_spec (hf_shift i)).1)
            have hW_inc : ∀ i j : Fin (K + 1), i ≠ j →
                ¬ ∃ h ∈ Lprev, ∃ g : G, W i - W j = h + (p ^ E) • g := by
              intro i j hne ⟨h, hh, g, heq⟩
              revert hne heq
              refine Fin.lastCases ?_ ?_ i
              · refine Fin.lastCases (fun hne => absurd rfl hne) ?_ j
                intro j0 _ heq
                simp only [W, Fin.snoc_last, Fin.snoc_castSucc] at heq
                obtain ⟨g1, hg1⟩ := (Classical.choose_spec (hf_shift j0)).2
                obtain ⟨x, hx_act, hfx⟩ := hf_act j0
                exact hhit ⟨x, hx_act, h, hh, g - g1, by
                  rw [← hfx, hg1, smul_sub]
                  have : y - (Classical.choose (hf_shift j0) + (p ^ E) • g1) =
                      (y - Classical.choose (hf_shift j0)) - (p ^ E) • g1 := by abel
                  rw [this, heq]; abel⟩
              · intro i0
                refine Fin.lastCases ?_ ?_ j
                · intro _ heq
                  simp only [W, Fin.snoc_last, Fin.snoc_castSucc] at heq
                  obtain ⟨g1, hg1⟩ := (Classical.choose_spec (hf_shift i0)).2
                  obtain ⟨x, hx_act, hfx⟩ := hf_act i0
                  exact hhit ⟨x, hx_act, -h, Lprev.neg_mem hh, -g - g1, by
                    rw [← hfx, hg1, smul_sub, smul_neg]
                    have : y - (Classical.choose (hf_shift i0) + (p ^ E) • g1) =
                        -(Classical.choose (hf_shift i0) - y) - (p ^ E) • g1 := by abel
                    rw [this, heq]; abel⟩
                · intro j0 hne heq
                  simp only [W, Fin.snoc_castSucc] at heq
                  have hne' : i0 ≠ j0 := fun h => hne (congrArg Fin.castSucc h)
                  obtain ⟨g1, hg1⟩ := (Classical.choose_spec (hf_shift i0)).2
                  obtain ⟨g2, hg2⟩ := (Classical.choose_spec (hf_shift j0)).2
                  exact hf_inc i0 j0 hne' ⟨h, hh, g + g1 - g2, by
                    rw [hg1, hg2, smul_sub, smul_add]
                    have : (Classical.choose (hf_shift i0) + (p ^ E) • g1) -
                           (Classical.choose (hf_shift j0) + (p ^ E) • g2) =
                           (Classical.choose (hf_shift i0) - Classical.choose (hf_shift j0)) +
                           (p ^ E) • g1 - (p ^ E) • g2 := by abel
                    rw [this, heq]; abel⟩
            have hmd_pos : 1 ≤ minDimFor p E K := by
              by_contra h0
              have hmd0 : minDimFor p E K = 0 := by omega
              rw [hmd0] at hnotdim
              exact hnotdim ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
            have hle_K : p ^ (E * (minDimFor p E K - 1)) ≤ K :=
              (minDimFor_spec hp.two_le hE).2 (minDimFor p E K - 1) (by omega)
            have hnot_succ' : ¬ HasDimAtLeast p Lprev Ltop ((minDimFor p E K - 1) + 1) := by
              rwa [Nat.sub_add_cancel hmd_pos]
            let W' : Fin (p ^ (E * (minDimFor p E K - 1)) + 1) → G :=
              fun i => W ⟨i.val, by omega⟩
            obtain ⟨i, j, hne, hmem⟩ :=
              exists_congr_of_not_hasDimAtLeast hp hLprev_le hnot_succ' E W' (fun i => hW_mem _)
            exact hW_inc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
              (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hmem
    · rintro ⟨hno_last, hcaseA | hcaseB⟩
      · obtain ⟨K, hK_bound, hdim⟩ := hcaseA
        obtain ⟨f, hfL, hf_inc⟩ := exists_incongr_prime_pow hp hdim E
        have hex_free : ∃ c : Fin (minDimFor p E K) → Fin (p ^ E),
            ∀ x ∈ active, ¬ ∃ h ∈ Lprev, ∃ g : G, f c - x.1 = h + (p ^ E) • g := by
          by_contra hall; push Not at hall
          have hcard : K + 1 ≤ Fintype.card (Fin (minDimFor p E K) → Fin (p ^ E)) := by
            simp only [Fintype.card_fun, Fintype.card_fin, ← Nat.pow_mul]
            exact (minDimFor_spec hp.two_le hE).1
          let eqv := Fintype.equivFin (Fin (minDimFor p E K) → Fin (p ^ E))
          let pickX : Fin (K + 1) → G := fun i =>
            (Classical.choose (hall (eqv.symm ⟨i.val, by omega⟩))).1
          have hpick_act : ∀ i : Fin (K + 1), ∃ x ∈ active, pickX i = x.1 := fun i =>
            ⟨Classical.choose (hall (eqv.symm ⟨i.val, by omega⟩)),
             (Classical.choose_spec (hall (eqv.symm ⟨i.val, by omega⟩))).1, rfl⟩
          obtain ⟨i, j, hne, h0, hh0, g0, heq0⟩ := hK_bound pickX hpick_act
          obtain ⟨h1, hh1, g1, heq1⟩ := (Classical.choose_spec (hall (eqv.symm ⟨i.val, by omega⟩))).2
          obtain ⟨h2, hh2, g2, heq2⟩ := (Classical.choose_spec (hall (eqv.symm ⟨j.val, by omega⟩))).2
          have hcne : eqv.symm ⟨i.val, by omega⟩ ≠ eqv.symm ⟨j.val, by omega⟩ := fun h =>
            hne (Fin.ext (by simpa using congrArg Fin.val (eqv.symm.injective h)))
          exact hf_inc _ _ hcne ⟨h1 - h2 + h0, Lprev.add_mem (Lprev.sub_mem hh1 hh2) hh0,
            g1 - g2 + g0, by
              rw [smul_add, smul_sub]
              have : f (eqv.symm ⟨i.val, by omega⟩) - f (eqv.symm ⟨j.val, by omega⟩) =
                  (f (eqv.symm ⟨i.val, by omega⟩) - pickX i) -
                  (f (eqv.symm ⟨j.val, by omega⟩) - pickX j) + (pickX i - pickX j) := by abel
              rw [this, heq1, heq2, heq0]; abel⟩
        obtain ⟨c, hc_free⟩ := hex_free
        refine ⟨f c, hfL c, fun x hxf ⟨h, hh, g, heq⟩ => ?_⟩
        by_cases hxact : x ∈ active
        · have hne_last : x.2 ≠ Fin.last (t + 1) := hno_last x hxact
          have hle_prev : L x.2 ≤ Lprev := by
            apply hLmono
            show x.2.val ≤ t
            have hlt := x.2.isLt
            have : x.2.val ≠ t + 1 := fun h => hne_last (Fin.ext h)
            omega
          exact hc_free x hxact ⟨h, hle_prev h hh, g, heq⟩
        · have hnot_in : ¬ ∃ h' ∈ Ltop, ∃ g' : G, x.1 = h' + (p ^ E) • g' := fun h' =>
            hxact ((hmem_act x).2 ⟨hxf, h'⟩)
          exact hnot_in ⟨f c - h, Ltop.sub_mem (hfL c) (hLmono (Fin.le_last _) h hh), -g, by
            rw [smul_neg]
            have : x.1 = f c - (f c - x.1) := by abel
            rw [this, heq]; abel⟩
      · obtain ⟨r, hr_act, hsub⟩ := hcaseB
        rw [← exists_avoid_cosets_iff hp hE (fun i : Fin (t + 1) => L i.castSucc)
          (fun i j hij => hLmono (Fin.castSucc_le_castSucc_iff.2 hij))] at hsub
        obtain ⟨y', hy'L, hy'avoid⟩ := hsub
        obtain ⟨w, hwL, gr, hreq⟩ := ((hmem_act r).1 hr_act).2
        refine ⟨w + y', Ltop.add_mem hwL (hLprev_le y' hy'L), fun x hxf ⟨h, hh, g, heq⟩ => ?_⟩
        by_cases hxact : x ∈ active
        · have hne_last : x.2 ≠ Fin.last (t + 1) := hno_last x hxact
          have hxlt : x.2.val < t + 1 := by
            have := x.2.isLt; have : x.2.val ≠ t + 1 := fun h => hne_last (Fin.ext h); omega
          have hle_prev : L x.2 ≤ Lprev := hLmono (by show x.2.val ≤ t; omega)
          have hsame : ∃ h1 ∈ Lprev, ∃ g1 : G, x.1 - r.1 = h1 + (p ^ E) • g1 :=
            ⟨y' - h, Lprev.sub_mem hy'L (hle_prev h hh), -(gr + g), by
              rw [smul_neg, smul_add]
              have : x.1 - r.1 = (w + y' - r.1) - (w + y' - x.1) := by abel
              rw [this, hreq, heq]; abel⟩
          have hmem_sub : (x.1 - r.1, (⟨x.2.val, hxlt⟩ : Fin (t + 1))) ∈
              (active.filter (fun z =>
                (Classical.propDecidable (∃ h ∈ Lprev, ∃ y : G, z.1 - r.1 = h + (p ^ E) • y)).decide)).filterMap
                (fun z => if h : z.2.val < t + 1 then some (z.1 - r.1, (⟨z.2.val, h⟩ : Fin (t + 1))) else none) := by
            rw [List.mem_filterMap]
            exact ⟨x, List.mem_filter.2 ⟨hxact, decide_eq_true hsame⟩, by rw [dite_eq_left hxlt]⟩
          have hLx : L (⟨x.2.val, hxlt⟩ : Fin (t + 1)).castSucc = L x.2 :=
            congrArg L (Fin.ext rfl)
          exact hy'avoid _ hmem_sub ⟨h, hLx.symm ▸ hh, g + gr, by
            dsimp only; rw [smul_add]
            have : y' - (x.1 - r.1) = (w + y' - x.1) + (r.1 - w) := by abel
            rw [this, heq, hreq]; abel⟩
        · have hnot_in : ¬ ∃ h' ∈ Ltop, ∃ g' : G, x.1 = h' + (p ^ E) • g' := fun h' =>
            hxact ((hmem_act x).2 ⟨hxf, h'⟩)
          exact hnot_in ⟨w + y' - h, Ltop.sub_mem (Ltop.add_mem hwL (hLprev_le y' hy'L))
            (hLmono (Fin.le_last _) h hh), -g, by
              rw [smul_neg]
              have : x.1 = (w + y') - (w + y' - x.1) := by abel
              rw [this, heq]; abel⟩

/-! ## Section 6: CRT and Generalized Interval–Congruence Bridges -/

/-- Chinese Remainder Theorem in any abelian group `G`: pairwise coprime moduli `m_i` can be
    solved simultaneously. -/
theorem crt_nsmul {G : Type*} [AddCommGroup G] :
    ∀ (s : ℕ) (m : Fin s → ℕ) (_ : ∀ i j : Fin s, i ≠ j → Nat.Coprime (m i) (m j))
      (y : Fin s → G),
      ∃ z : G, ∀ i : Fin s, ∃ g : G, z - y i = (m i) • g
  | 0, _, _, _ => ⟨0, fun i => i.elim0⟩
  | s + 1, m, hcop, y => by
    obtain ⟨z0, hz0⟩ := crt_nsmul s (fun i => m i.castSucc)
      (fun i j hij => hcop i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.1 h)))
      (fun i => y i.castSucc)
    let M0 : ℕ := Finset.univ.prod (fun i : Fin s => m i.castSucc)
    have hcop_last : Nat.Coprime M0 (m (Fin.last s)) := by
      dsimp only [M0]
      induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        exact (hcop a.castSucc (Fin.last s) (Fin.castSucc_ne_last a)).mul_left ih
    let u : ℤ := Nat.gcdA M0 (m (Fin.last s))
    let v : ℤ := Nat.gcdB M0 (m (Fin.last s))
    have hbez := Nat.gcd_eq_gcd_ab M0 (m (Fin.last s))
    rw [hcop_last.gcd_eq_one, Nat.cast_one] at hbez
    have huv : (M0 : ℤ) * u + (m (Fin.last s) : ℤ) * v = 1 := hbez.symm
    let z : G := z0 + ((M0 : ℤ) * u) • (y (Fin.last s) - z0)
    refine ⟨z, Fin.lastCases ?_ ?_⟩
    · refine ⟨v • (z0 - y (Fin.last s)), ?_⟩
      have h1 : z - y (Fin.last s) = (1 - (M0 : ℤ) * u) • (z0 - y (Fin.last s)) := by
        dsimp only [z]
        rw [sub_smul, one_zsmul, show y (Fin.last s) - z0 = -(z0 - y (Fin.last s)) by abel, smul_neg]
        abel
      have h2 : 1 - (M0 : ℤ) * u = (m (Fin.last s) : ℤ) * v := by linarith
      rw [h1, h2, mul_smul, natCast_zsmul]
    · intro i
      obtain ⟨g0, hg0⟩ := hz0 i
      have hdvd : m i.castSucc ∣ M0 :=
        Finset.dvd_prod_of_mem (fun j : Fin s => m j.castSucc) (Finset.mem_univ i)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨g0 + ((q : ℤ) * u) • (y (Fin.last s) - z0), ?_⟩
      dsimp only [z]
      rw [smul_add, show z0 + ((M0 : ℤ) * u) • (y (Fin.last s) - z0) - y i.castSucc =
            (z0 - y i.castSucc) + ((M0 : ℤ) * u) • (y (Fin.last s) - z0) by abel,
          hg0, hq, Nat.cast_mul, mul_assoc, mul_smul, natCast_zsmul]

/-- **ArchUpper Membership Bridge**: for prime `p`, `E ≥ 1`, and `d ≠ 0`,
    `v ∈ archUpper d + p^E • G ↔ ∀ H ∈ S_p(G), d ∈ H → v ∈ H + p^E • G`. -/
theorem mem_archUpper_add_prime_pow_iff {p E : ℕ} (hp : p.Prime) (hE : 1 ≤ E)
    {d v : G} :
    (∃ h ∈ archUpper d, ∃ y : G, v = h + (p ^ E) • y) ↔
    ∀ H : CSub G, HasJumpDimAtLeast p H 1 → d ∈ H → ∃ h ∈ H, ∃ y : G, v = h + (p ^ E) • y := by
  constructor
  · rintro ⟨h, hh, y, rfl⟩ H _ hdH
    exact ⟨h, archUpper_le_of_mem hdH h hh, y, rfl⟩
  · intro hall
    by_contra hnot
    have hpe2 : 2 ≤ p ^ E := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ E := Nat.pow_le_pow_right hp.pos hE
    have hv_ndiv : ¬ ∃ y : G, v = (p ^ E) • y := fun ⟨y, hy⟩ =>
      hnot ⟨0, (archUpper d).zero_mem, y, by simpa using hy⟩
    have hle : archUpper d ≤ H_n (p ^ E) v := le_H_n_of_not_mem_add_nsmul hpe2 hnot
    obtain ⟨u, hu_ndiv, hu_eq⟩ := H_n_prime_pow_mem_S_p hp hE hv_ndiv
    have hjump : HasJumpDimAtLeast p (H_n (p ^ E) v) 1 := by
      refine ⟨fun _ => u, fun _ => ⟨hu_ndiv, hu_eq⟩, fun c hcp hcne => ?_⟩
      obtain ⟨j, hj⟩ := hcne
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [← hu_eq]
      exact nsmul_not_mem_add_psmul hp (not_mem_H_n_add_nsmul hu_ndiv) (Nat.pos_of_ne_zero hj) (hcp 0)
    have hd_mem : d ∈ H_n (p ^ E) v := hle d (mem_archUpper d)
    exact not_mem_H_n_add_nsmul hv_ndiv (hall (H_n (p ^ E) v) hjump hd_mem)

/-- Strengthened dense-jump interval lemma: in a dense Archimedean jump `archLower d < archUpper d`,
    for every `M ≥ 1` and `r ∈ archUpper d + M • G`, there exists `y ∈ (0, d)` with
    `y ∉ archLower d`, `d - y ∉ archLower d`, and `y ≡ r (mod M • G)`. -/
theorem exists_strict_in_interval_of_dense_jump {d r : G} (hd : 0 < d) (hdense : ¬ JumpDiscrete d)
    {M : ℕ} (hM : 1 ≤ M)
    (hr : ∃ w ∈ archUpper d, ∃ g : G, r = w + M • g) :
    ∃ y : G, 0 < y ∧ y < d ∧ y ∉ archLower d ∧ d - y ∉ archLower d ∧ ∃ g : G, y - r = M • g := by
  -- Pick `u ∈ archUpper d \ archLower d` with `0 < u` and `(3 * M) • u < d`
  obtain ⟨u, huU, hu0, huL, h3Mu_lt, _⟩ :=
    exists_small_of_not_jumpDiscrete hd hdense (3 * M) (by omega) d
      (mem_archUpper d) hd (not_mem_archLower (ne_of_gt hd))
  have hMu_pos : 0 < M • u := nsmul_pos hu0 (by omega)
  have hMu_notL : M • u ∉ archLower d := by
    intro hmem
    have hle : u ≤ M • u := by
      calc u = 1 • u := (one_nsmul u).symm
        _ ≤ M • u := nsmul_le_nsmul_left (le_of_lt hu0) hM
    exact huL ((archLower d).convex' (le_of_lt hu0) hle hmem)
  -- Apply `exists_in_interval_of_dense_jump` to `d' := M • u` and `r' := r - M • u`!
  have hr' : ∃ w ∈ archUpper (M • u), ∃ g : G, r - M • u = w + M • g := by
    obtain ⟨w, hwU, g, rfl⟩ := hr
    -- `archUpper (M • u) = archUpper d` since `M • u ∈ archUpper d \ archLower d`!
    have hU_eq : archUpper (M • u) = archUpper d := by
      apply le_antisymm
      · exact archUpper_le_of_mem ((archUpper d).nsmul_mem huU M)
      · by_contra hgt
        have hlt : archUpper (M • u) < archUpper d := lt_of_not_ge hgt
        have hd_not : d ∉ archUpper (M • u) := fun hdM => not_le_of_gt hlt (archUpper_le_of_mem hdM)
        exact hMu_notL (le_archLower_of_not_mem hd_not (M • u) (mem_archUpper (M • u)))
    rw [hU_eq]
    exact ⟨w - M • u, (archUpper d).sub_mem hwU ((archUpper d).nsmul_mem huU M), g, by abel⟩
  have hdense' : ¬ JumpDiscrete (M • u) := by
    have hL_eq : archLower (M • u) = archLower d := by
      apply le_antisymm
      · apply le_archLower_of_not_mem
        intro hdM
        have hle := archUpper_le_of_mem hdM
        exact not_mem_archLower (ne_of_gt hMu_pos) (hle (M • u) ((archUpper d).nsmul_mem huU M))
      · exact le_archLower_of_not_mem hMu_notL
    have hU_eq : archUpper (M • u) = archUpper d := by
      apply le_antisymm
      · exact archUpper_le_of_mem ((archUpper d).nsmul_mem huU M)
      · by_contra hgt
        have hlt : archUpper (M • u) < archUpper d := lt_of_not_ge hgt
        have hd_not : d ∉ archUpper (M • u) := fun hdM => not_le_of_gt hlt (archUpper_le_of_mem hdM)
        exact hMu_notL (le_archLower_of_not_mem hd_not (M • u) (mem_archUpper (M • u)))
    rintro ⟨e, heU, he0, heL, heMin⟩
    rw [hU_eq] at heU
    rw [hL_eq] at heL
    exact hdense ⟨e, heU, he0, heL, fun x hxU hx0 hxL =>
      by simpa [hL_eq] using heMin x (hU_eq.symm ▸ hxU) hx0 (hL_eq.symm ▸ hxL)⟩
  obtain ⟨y0, hy0_pos, hy0_lt, g, hgy0⟩ :=
    exists_in_interval_of_dense_jump hMu_pos hdense' hM hr'
  let y := M • u + y0
  have h3eq : (3 * M) • u = M • u + M • u + M • u := by
    rw [show 3 * M = M + M + M by omega, add_nsmul, add_nsmul]
  have hy_pos : 0 < y := add_pos hMu_pos hy0_pos
  have hy_lt : y < d := by
    have h1 : y < M • u + M • u := add_lt_add_right hy0_lt (M • u)
    have h2 : M • u + M • u < (3 * M) • u := by
      rw [h3eq]; exact lt_add_of_pos_right _ hMu_pos
    exact lt_trans (lt_trans h1 h2) h3Mu_lt
  have hy_notL : y ∉ archLower d := fun hmem =>
    hMu_notL ((archLower d).convex' (le_of_lt hMu_pos) (le_of_lt (lt_add_of_pos_right _ hy0_pos)) hmem)
  have hdy_notL : d - y ∉ archLower d := fun hmem => by
    have hle : M • u ≤ d - y := by
      have h1 : y + M • u < d := by
        have : y + M • u < M • u + M • u + M • u := by
          have := add_lt_add_right hy0_lt (M • u)
          exact add_lt_add_left this (M • u)
        exact lt_trans this (h3eq ▸ h3Mu_lt)
      exact le_of_lt (lt_sub_iff_add_lt'.2 h1)
    exact hMu_notL ((archLower d).convex' (le_of_lt hMu_pos) hle hmem)
  refine ⟨y, hy_pos, hy_lt, hy_notL, hdy_notL, g, ?_⟩
  have : y - r = y0 - (r - M • u) := by dsimp only [y]; abel
  rw [this, hgy0]

/-- Strengthened discrete-jump wide-interval lemma: if `archLower d < archUpper d` is discrete with
    minimal positive step `e` and `d` is at least `M + 2` steps above `0` (i.e. `0 < d - (M + 1) • e`
    and `d - (M + 1) • e ∉ archLower d`), then for every `r ∈ archUpper d + M • G`, there exists
    `y ∈ (0, d)` with `y ∉ archLower d`, `d - y ∉ archLower d`, and `y ≡ r (mod M • G)`. -/
theorem exists_strict_in_interval_of_discrete_jump_wide {d e r : G} (hd : 0 < d)
    (heU : e ∈ archUpper d) (he0 : 0 < e) (heL : e ∉ archLower d)
    (heMin : ∀ x ∈ archUpper d, 0 < x → x ∉ archLower d → e - x ≤ 0 ∨ e - x ∈ archLower d)
    {M : ℕ} (hM : 1 ≤ M)
    (hwide_pos : 0 < d - (M + 1) • e) (hwide_notL : d - (M + 1) • e ∉ archLower d)
    (hr : ∃ w ∈ archUpper d, ∃ g : G, r = w + M • g) :
    ∃ y : G, 0 < y ∧ y < d ∧ y ∉ archLower d ∧ d - y ∉ archLower d ∧ ∃ g : G, y - r = M • g := by
  obtain ⟨w, hwU, g, rfl⟩ := hr
  obtain ⟨k, hk⟩ := exists_zsmul_sub_mem_archLower_of_discrete hd heU he0 heL heMin w hwU
  have hMpos : (0 : ℤ) < (M : ℤ) := by omega
  let rem : ℤ := k % (M : ℤ)
  have hrem0 : 0 ≤ rem := Int.emod_nonneg k (ne_of_gt hMpos)
  have hremM : rem < (M : ℤ) := Int.emod_lt_of_pos k hMpos
  let j : ℕ := if rem = 0 then M else rem.toNat
  have hj1 : 1 ≤ j := by
    dsimp only [j]; split_ifs with h0
    · exact hM
    · omega
  have hjM : j ≤ M := by
    dsimp only [j]; split_ifs with h0
    · exact le_refl M
    · omega
  have hjk : (M : ℤ) ∣ ((j : ℤ) - k) := by
    have hmod : (j : ℤ) % (M : ℤ) = k % (M : ℤ) := by
      dsimp only [j]; split_ifs with h0
      · rw [Int.emod_self, ← h0]
      · have htoNat : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
        rw [htoNat, Int.emod_eq_of_lt hrem0 hremM]
    exact Int.dvd_iff_emod_eq_zero.2 (by
      rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  obtain ⟨q, hq⟩ := hjk
  let h0 := w - k • e
  let y := j • e + h0
  have hje_pos : 0 < j • e := nsmul_pos he0 (by omega)
  have hje_notL : j • e ∉ archLower d := fun hmem => by
    have hle : e ≤ j • e := by
      calc e = 1 • e := (one_nsmul e).symm
        _ ≤ j • e := nsmul_le_nsmul_left (le_of_lt he0) hj1
    exact heL ((archLower d).convex' (le_of_lt he0) hle hmem)
  have hy_notL : y ∉ archLower d := fun hmem =>
    hje_notL (by
      have := (archLower d).sub_mem hmem hk
      have heq : y - h0 = j • e := by dsimp only [y]; abel
      rwa [heq] at this)
  have hy_pos : 0 < y := by
    by_contra hle; push_neg at hle
    have hle' : j • e ≤ -h0 := by
      have := add_le_add_right hle (-h0)
      simpa [y, add_assoc] using this
    exact hje_notL ((archLower d).convex' (le_of_lt hje_pos) hle' ((archLower d).neg_mem hk))
  have hdiff_ge : d - (M + 1) • e ≤ d - j • e := by
    have hle : j • e ≤ (M + 1) • e := nsmul_le_nsmul_left (le_of_lt he0) (by omega)
    exact sub_le_sub_left hle d
  have hdj_pos : 0 < d - j • e := lt_of_lt_of_le hwide_pos hdiff_ge
  have hdj_notL : d - j • e ∉ archLower d := fun hmem =>
    hwide_notL ((archLower d).convex' (le_of_lt hwide_pos) hdiff_ge hmem)
  have hdy_eq : d - y = (d - j • e) - h0 := by dsimp only [y]; abel
  have hdy_notL : d - y ∉ archLower d := fun hmem =>
    hdj_notL (by
      rw [hdy_eq] at hmem
      have := (archLower d).add_mem hmem hk
      rwa [sub_add_cancel] at this)
  have hy_lt : y < d := by
    rw [← sub_pos]
    by_contra hle; push_neg at hle
    rw [hdy_eq] at hle
    have hle' : d - j • e ≤ h0 := sub_nonpos.1 hle
    exact hdj_notL ((archLower d).convex' (le_of_lt hdj_pos) hle' hk)
  refine ⟨y, hy_pos, hy_lt, hy_notL, hdy_notL, q • e - g, ?_⟩
  have h1 : y - (w + M • g) = ((j : ℤ) - k) • e - M • g := by
    dsimp only [y, h0]
    rw [sub_zsmul, natCast_zsmul]
    abel
  rw [h1, hq, mul_smul, natCast_zsmul, smul_sub]

/-- Narrow discrete-jump characterization: if `archLower d < archUpper d` is discrete with step `e`
    and `d - k • e ∈ archLower d` (with `k ≥ 1`), then the elements `y ∈ (0, d)` with
    `y ∉ archLower d` and `d - y ∉ archLower d` are precisely the union of the cosets
    `j • e + archLower d` for `1 ≤ j < k`. -/
theorem mem_strict_interval_iff_discrete_cosets {d e : G} (hd : 0 < d)
    (heU : e ∈ archUpper d) (he0 : 0 < e) (heL : e ∉ archLower d)
    (heMin : ∀ x ∈ archUpper d, 0 < x → x ∉ archLower d → e - x ≤ 0 ∨ e - x ∈ archLower d)
    {k : ℕ} (hdk : d - k • e ∈ archLower d) (y : G) :
    (0 < y ∧ y < d ∧ y ∉ archLower d ∧ d - y ∉ archLower d) ↔
    ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ y - j • e ∈ archLower d := by
  constructor
  · rintro ⟨hy0, hyd, hyL, hdyL⟩
    have hyU : y ∈ archUpper d :=
      (archUpper d).convex' (le_of_lt hy0) (le_of_lt hyd) (mem_archUpper d)
    obtain ⟨m, hm⟩ := exists_zsmul_sub_mem_archLower_of_discrete hd heU he0 heL heMin y hyU
    have hm_pos : 0 < m := by
      by_contra hle; push_neg at hle
      have hme_le : m • e ≤ 0 := by
        simpa using zsmul_le_zsmul_left (le_of_lt he0) hle
      have hy_le : y ≤ y - m • e :=
        le_sub_iff_add_le.2 (by simpa using add_le_add_left hme_le y)
      exact hyL ((archLower d).convex' (le_of_lt hy0) hy_le hm)
    have hm_lt : m < (k : ℤ) := by
      by_contra hge; push_neg at hge
      have hkm : (k : ℤ) • e ≤ m • e := zsmul_le_zsmul_left (le_of_lt he0) hge
      have hdy_le : d - y ≤ (d - k • e) - (y - m • e) := by
        rw [natCast_zsmul] at hkm
        have h1 : d - m • e ≤ d - k • e := sub_le_sub_left hkm d
        have h2 : (d - k • e) - (y - m • e) = (d - y) + (m • e - k • e) := by abel
        rw [h2]
        have : 0 ≤ m • e - k • e := sub_nonneg.2 hkm
        exact le_add_of_nonneg_right this
      exact hdyL ((archLower d).convex' (le_of_lt (sub_pos.2 hyd)) hdy_le
        ((archLower d).sub_mem hdk hm))
    refine ⟨m.toNat, by omega, by omega, ?_⟩
    have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos)
    rwa [← natCast_zsmul, this]
  · rintro ⟨j, hj1, hjk, hyj⟩
    have hje_pos : 0 < j • e := nsmul_pos he0 (by omega)
    have hje_notL : j • e ∉ archLower d := fun hmem => by
      have hle : e ≤ j • e := by
        calc e = 1 • e := (one_nsmul e).symm
          _ ≤ j • e := nsmul_le_nsmul_left (le_of_lt he0) hj1
      exact heL ((archLower d).convex' (le_of_lt he0) hle hmem)
    have hy_notL : y ∉ archLower d := fun hmem =>
      hje_notL (by
        have := (archLower d).sub_mem hmem hyj
        have heq : y - (y - j • e) = j • e := by abel
        rwa [heq] at this)
    have hy_pos : 0 < y := by
      by_contra hle; push_neg at hle
      have hle' : j • e ≤ -(y - j • e) := by
        have heq : -(y - j • e) = j • e - y := by abel
        rw [heq]; exact le_sub_iff_add_le.2 (by simpa using add_le_add_right hle (j • e))
      exact hje_notL ((archLower d).convex' (le_of_lt hje_pos) hle' ((archLower d).neg_mem hyj))
    have hkj1 : 1 ≤ k - j := by omega
    have hkje_pos : 0 < (k - j) • e := nsmul_pos he0 (by omega)
    have hkje_notL : (k - j) • e ∉ archLower d := fun hmem => by
      have hle : e ≤ (k - j) • e := by
        calc e = 1 • e := (one_nsmul e).symm
          _ ≤ (k - j) • e := nsmul_le_nsmul_left (le_of_lt he0) hkj1
      exact heL ((archLower d).convex' (le_of_lt he0) hle hmem)
    have hdy_sub : (d - y) - (k - j) • e ∈ archLower d := by
      have hke : k • e = (k - j) • e + j • e := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hjk)]
      have heq : (d - y) - (k - j) • e = (d - k • e) - (y - j • e) := by
        rw [hke]; abel
      rw [heq]
      exact (archLower d).sub_mem hdk hyj
    have hdy_notL : d - y ∉ archLower d := fun hmem =>
      hkje_notL (by
        have := (archLower d).sub_mem hmem hdy_sub
        have heq : (d - y) - ((d - y) - (k - j) • e) = (k - j) • e := by abel
        rwa [heq] at this)
    have hy_lt : y < d := by
      rw [← sub_pos]
      by_contra hle; push_neg at hle
      have hle' : (k - j) • e ≤ -((d - y) - (k - j) • e) := by
        have heq : -((d - y) - (k - j) • e) = (k - j) • e - (d - y) := by abel
        rw [heq]; exact le_sub_iff_add_le.2 (by simpa using add_le_add_right hle ((k - j) • e))
      exact hkje_notL ((archLower d).convex' (le_of_lt hkje_pos) hle'
        ((archLower d).neg_mem hdy_sub))
    exact ⟨hy_pos, hy_lt, hy_notL, hdy_notL⟩

/-- Pureness of convex subgroups: if `n • a ∈ H` with `1 ≤ n`, then `a ∈ H`. -/
theorem CSub.mem_of_nsmul_mem' (H : CSub G) {n : ℕ} (hn : 1 ≤ n) {a : G} (h : n • a ∈ H) :
    a ∈ H := by
  rcases le_total 0 a with ha | ha
  · have hle : a ≤ n • a := by
      calc a = 1 • a := (one_nsmul a).symm
        _ ≤ n • a := nsmul_le_nsmul_left ha hn
    exact H.convex' ha hle h
  · have ha' : 0 ≤ -a := neg_nonneg.2 ha
    have hneg : n • (-a) ∈ H := by rw [smul_neg]; exact H.neg_mem h
    have hle : -a ≤ n • (-a) := by
      calc -a = 1 • (-a) := (one_nsmul (-a)).symm
        _ ≤ n • (-a) := nsmul_le_nsmul_left ha' hn
    have := H.convex' ha' hle hneg
    simpa using H.neg_mem this

/-- If `HasDimAtLeast p Lprev Ltop (minDimFor p 1 rs.length)`, then inside `y_base + p^e • Ltop`
    there exists `y_base + p^e • h` (`h ∈ Ltop`) avoiding every coset `r + Lprev + p^{e+1} • G`
    for `r ∈ rs`. -/
theorem exists_avoid_step_cosets {p e : ℕ} (hp : p.Prime) {Lprev Ltop : CSub G}
    (hL : Lprev ≤ Ltop) (y_base : G) (rs : List G)
    (hdim : HasDimAtLeast p Lprev Ltop (minDimFor p 1 rs.length)) :
    ∃ h ∈ Ltop, ∀ r ∈ rs, ¬ ∃ l ∈ Lprev, ∃ g : G,
      (y_base + (p ^ e) • h) - r = l + (p ^ (e + 1)) • g := by
  have hlt : rs.length < p ^ (1 * minDimFor p 1 rs.length) :=
    (minDimFor_spec hp.two_le (le_refl 1)).1
  obtain ⟨f, hfL, hfincongr⟩ := exists_incongr_prime_pow hp hdim 1
  by_contra hall
  push Not at hall
  have hex : ∀ c : Fin (minDimFor p 1 rs.length) → Fin (p ^ 1),
      ∃ j : Fin rs.length, ∃ l ∈ Lprev, ∃ g : G,
        (y_base + (p ^ e) • f c) - rs[j.val] = l + (p ^ (e + 1)) • g := by
    intro c
    obtain ⟨r, hr_mem, hr_hit⟩ := hall (f c) (hfL c)
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hr_mem
    exact ⟨⟨j, hj_lt⟩, hr_hit⟩
  choose idx hidx using hex
  have hcard : Fintype.card (Fin rs.length) < Fintype.card (Fin (minDimFor p 1 rs.length) → Fin (p ^ 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
    simpa [one_mul] using hlt
  obtain ⟨c1, c2, hne, heq_idx⟩ := exists_ne_map_eq_of_card_lt' idx hcard
  obtain ⟨l1, hl1, g1, heq1⟩ := hidx c1
  obtain ⟨l2, hl2, g2, heq2⟩ := hidx c2
  rw [heq_idx] at heq1
  have hsub : (p ^ e) • (f c1 - f c2) = (l1 - l2) + (p ^ (e + 1)) • (g1 - g2) := by
    have h1 : (p ^ e) • (f c1 - f c2) =
        ((y_base + (p ^ e) • f c1) - rs[(idx c2).val]) -
        ((y_base + (p ^ e) • f c2) - rs[(idx c2).val]) := by
      rw [smul_sub]; abel
    rw [h1, heq1, heq2, smul_sub]; abel
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  have hmem_pe : (p ^ e) • ((f c1 - f c2) - p • (g1 - g2)) ∈ Lprev := by
    have heq : (p ^ e) • ((f c1 - f c2) - p • (g1 - g2)) = l1 - l2 := by
      rw [smul_sub, ← mul_smul, ← pow_succ, hsub]; abel
    rw [heq]
    exact Lprev.sub_mem hl1 hl2
  have hmem : (f c1 - f c2) - p • (g1 - g2) ∈ Lprev := Lprev.mem_of_nsmul_mem' hpe_pos hmem_pe
  exact hfincongr c1 c2 hne ⟨(f c1 - f c2) - p • (g1 - g2), hmem, g1 - g2, by
    rw [pow_one]; abel⟩

/-- Noncomputable helper: deduplicate a list of forbidden cosets by equivalence mod `L + p^e • G`,
    keeping the first representative of each class (fuel-bounded for trivial structural recursion). -/
noncomputable def dedupCosetsGo {α : Type*} (p e : ℕ) (L : CSub G) :
    ℕ → List (G × α) → List (G × α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    x :: dedupCosetsGo p e L fuel (xs.filter (fun y =>
      !(Classical.propDecidable (∃ h ∈ L, ∃ g : G, y.1 - x.1 = h + (p ^ e) • g)).decide))

noncomputable def dedupCosets {α : Type*} (p e : ℕ) (L : CSub G) (xs : List (G × α)) :
    List (G × α) :=
  dedupCosetsGo p e L xs.length xs

private theorem dedupCosetsGo_sublist {α : Type*} (p e : ℕ) (L : CSub G) :
    ∀ (fuel : ℕ) (xs : List (G × α)), (dedupCosetsGo p e L fuel xs).Sublist xs
  | 0, _ => List.nil_sublist _
  | _ + 1, [] => List.Sublist.slnil
  | fuel + 1, x :: xs =>
    List.Sublist.cons_cons x ((dedupCosetsGo_sublist p e L fuel _).trans List.filter_sublist)

theorem dedupCosets_sublist {α : Type*} (p e : ℕ) (L : CSub G) (xs : List (G × α)) :
    (dedupCosets p e L xs).Sublist xs :=
  dedupCosetsGo_sublist p e L xs.length xs

private theorem dedupCosetsGo_covers {α : Type*} (p e : ℕ) (L : CSub G) :
    ∀ (fuel : ℕ) (xs : List (G × α)), xs.length ≤ fuel → ∀ x ∈ xs,
      ∃ r ∈ dedupCosetsGo p e L fuel xs, ∃ h ∈ L, ∃ g : G, x.1 - r.1 = h + (p ^ e) • g
  | 0, [], _, _, hx => by cases hx
  | 0, _ :: _, hle, _, _ => by simp at hle
  | _ + 1, [], _, _, hx => by cases hx
  | fuel + 1, y :: ys, hle, x, hx => by
    simp only [dedupCosetsGo, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact ⟨x, Or.inl rfl, 0, L.zero_mem, 0, by simp⟩
    · by_cases hsame : ∃ h ∈ L, ∃ g : G, x.1 - y.1 = h + (p ^ e) • g
      · exact ⟨y, Or.inl rfl, hsame⟩
      · have hfilt : x ∈ ys.filter (fun z =>
            !(Classical.propDecidable (∃ h ∈ L, ∃ g : G, z.1 - y.1 = h + (p ^ e) • g)).decide) := by
          rw [List.mem_filter]
          exact ⟨hmem, by simp [hsame]⟩
        have hlen : (ys.filter (fun z =>
            !(Classical.propDecidable (∃ h ∈ L, ∃ g : G, z.1 - y.1 = h + (p ^ e) • g)).decide)).length ≤ fuel :=
          le_trans (List.length_filter_le _ _) (by simpa using hle)
        obtain ⟨r, hr_mem, hr_eq⟩ := dedupCosetsGo_covers p e L fuel _ hlen x hfilt
        exact ⟨r, Or.inr hr_mem, hr_eq⟩

theorem dedupCosets_covers {α : Type*} (p e : ℕ) (L : CSub G)
    (xs : List (G × α)) (x : G × α) (hx : x ∈ xs) :
    ∃ r ∈ dedupCosets p e L xs, ∃ h ∈ L, ∃ g : G, x.1 - r.1 = h + (p ^ e) • g :=
  dedupCosetsGo_covers p e L xs.length xs (le_refl _) x hx

private theorem dedupCosetsGo_pairwise {α : Type*} (p e : ℕ) (L : CSub G) :
    ∀ (fuel : ℕ) (xs : List (G × α)), (dedupCosetsGo p e L fuel xs).Pairwise
      (fun a b => ¬ ∃ h ∈ L, ∃ g : G, b.1 - a.1 = h + (p ^ e) • g)
  | 0, _ => List.Pairwise.nil
  | _ + 1, [] => List.Pairwise.nil
  | fuel + 1, x :: xs => by
    simp only [dedupCosetsGo, List.pairwise_cons]
    refine ⟨fun b hb => ?_, dedupCosetsGo_pairwise p e L fuel _⟩
    have hbf := (dedupCosetsGo_sublist p e L fuel _).subset hb
    rw [List.mem_filter] at hbf
    simpa using hbf.2

theorem dedupCosets_pairwise {α : Type*} (p e : ℕ) (L : CSub G) (xs : List (G × α)) :
    (dedupCosets p e L xs).Pairwise
      (fun a b => ¬ ∃ h ∈ L, ∃ g : G, b.1 - a.1 = h + (p ^ e) • g) :=
  dedupCosetsGo_pairwise p e L xs.length xs

/-- Mutual semantic characterization of mixed-exponent positive + negative congruence systems
    over a monotone chain `L : Fin (t + 1) → CSub G`. -/
noncomputable def CongrLevelSat (p E : ℕ) (Lprev Ltop : CSub G)
    (recPrev : G → List (G × Fin t × ℕ) → List (G × Fin t × ℕ) → Prop) :
    ℕ → ℕ → G → Option G → List (G × Fin t × ℕ) → List (G × Fin t × ℕ) → Prop
  | rem, e, r0, r1, pos, forb =>
    let typeB := forb.filter (fun x => decide (x.2.2 ≤ e))
    let typeC := forb.filter (fun x =>
      decide (e < x.2.2) &&
      (Classical.propDecidable (∃ h ∈ Ltop, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g)).decide &&
      (match r1 with
       | none => true
       | some c => (Classical.propDecidable (∃ h ∈ Lprev, ∃ g : G, c - x.1 = h + (p ^ e) • g)).decide))
    let dropDown : Prop :=
      ∀ c, r1 = some c → (∃ h ∈ Ltop, ∃ g : G, r0 - c = h + (p ^ e) • g) ∧ recPrev c pos typeB
    match rem with
    | 0 => dropDown
    | rem' + 1 =>
      if typeC.isEmpty then dropDown
      else
        let reps := dedupCosets p (e + 1) Lprev typeC
        (HasDimAtLeast p Lprev Ltop (minDimFor p 1 reps.length) ∧ dropDown) ∨
        ∃ r ∈ reps,
          CongrLevelSat p E Lprev Ltop recPrev rem' (e + 1) r0 (some r.1) pos
            (typeB ++ typeC.filter (fun x =>
              (Classical.propDecidable (∃ h ∈ Lprev, ∃ g : G, x.1 - r.1 = h + (p ^ (e + 1)) • g)).decide))

/-- Find an element of `pos` with maximum exponent (returns `none` if `pos` is empty). -/
def maxExpElem {α : Type*} : List (G × α × ℕ) → Option (G × α × ℕ)
  | [] => none
  | x :: xs =>
    match maxExpElem xs with
    | none => some x
    | some y => if y.2.2 ≤ x.2.2 then some x else some y

theorem maxExpElem_none_iff {α : Type*} :
    ∀ xs : List (G × α × ℕ), maxExpElem xs = none ↔ xs = []
  | [] => by simp [maxExpElem]
  | x :: xs => by
    simp only [maxExpElem, reduceCtorEq, iff_false]
    cases maxExpElem xs with
    | none => simp
    | some y => dsimp only; split_ifs <;> simp

theorem maxExpElem_some_mem_and_max {α : Type*} :
    ∀ (xs : List (G × α × ℕ)) (m : G × α × ℕ), maxExpElem xs = some m →
      m ∈ xs ∧ ∀ x ∈ xs, x.2.2 ≤ m.2.2
  | [], _, h => by simp [maxExpElem] at h
  | x :: xs, m, h => by
    simp only [maxExpElem] at h
    cases hrec : maxExpElem xs with
    | none =>
      rw [hrec] at h; dsimp only at h
      injection h with hxm; subst hxm
      have hnil := (maxExpElem_none_iff xs).1 hrec
      subst hnil
      exact ⟨by simp, fun z hz => by simp at hz; subst hz; exact le_refl _⟩
    | some y =>
      rw [hrec] at h; dsimp only at h
      obtain ⟨hy_mem, hy_max⟩ := maxExpElem_some_mem_and_max xs y hrec
      split_ifs at h with hle
      · injection h with hxm; subst hxm
        refine ⟨by simp, fun z hz => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_refl _
        · exact le_trans (hy_max z hz') hle
      · injection h with hym; subst hym
        refine ⟨by simp [hy_mem], fun z hz => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · omega
        · exact hy_max z hz'

/-- Semantic characterization of a mixed-exponent congruence system on `r0 + L (Fin.last t)`. -/
noncomputable def CongrSysSat (p E : ℕ) :
    ∀ {t : ℕ} (_L : Fin (t + 1) → CSub G) (_r0 : G)
      (_pos _forb : List (G × Fin (t + 1) × ℕ)), Prop
  | 0, L, r0, pos, forb =>
    (∀ x ∈ pos, ∃ h ∈ L 0, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g) ∧
    (∀ x ∈ forb, ¬ ∃ h ∈ L 0, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g)
  | t + 1, L, r0, pos, forb =>
    let Ltop := L (Fin.last (t + 1))
    let Lprev := L (Fin.last t).castSucc
    let posLow : List (G × Fin (t + 1) × ℕ) := pos.filterMap fun x =>
      if h : x.2.1.val < t + 1 then some (x.1, ⟨x.2.1.val, h⟩, x.2.2) else none
    let forbLow : List (G × Fin (t + 1) × ℕ) := forb.filterMap fun x =>
      if h : x.2.1.val < t + 1 then some (x.1, ⟨x.2.1.val, h⟩, x.2.2) else none
    (∀ x ∈ pos, x.2.1 = Fin.last (t + 1) → ∃ h ∈ Ltop, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g) ∧
    (∀ x ∈ forb, x.2.1 = Fin.last (t + 1) → ¬ ∃ h ∈ Ltop, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g) ∧
    match maxExpElem posLow with
    | none =>
      CongrLevelSat p E Lprev Ltop (CongrSysSat p E (fun i : Fin (t + 1) => L i.castSucc))
        E 0 r0 none posLow forbLow
    | some m =>
      CongrLevelSat p E Lprev Ltop (CongrSysSat p E (fun i : Fin (t + 1) => L i.castSucc))
        (E - m.2.2) m.2.2 r0 (some m.1) posLow forbLow

theorem CongrLevelSat_iff {p E t : ℕ} (hp : p.Prime)
    {L : Fin (t + 2) → CSub G} (hLmono : Monotone L)
    (recPrev : G → List (G × Fin (t + 1) × ℕ) → List (G × Fin (t + 1) × ℕ) → Prop)
    (hrec : ∀ r0' pos' forb',
      (∀ x ∈ pos', 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      (∀ x ∈ forb', 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      ((∃ y : G, y - r0' ∈ L (Fin.last t).castSucc ∧
          (∀ x ∈ pos', ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ∧
          (∀ x ∈ forb', ¬ ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g)) ↔
        recPrev r0' pos' forb')) :
    ∀ (rem e : ℕ) (_he : e + rem = E) (r0 : G) (r1 : Option G) (_hr1 : r1 = none → e = 0)
      (pos forb : List (G × Fin (t + 1) × ℕ)),
      (∀ x ∈ pos, 1 ≤ x.2.2 ∧ x.2.2 ≤ e) →
      (∀ x ∈ forb, 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      ((∃ y : G, y - r0 ∈ L (Fin.last (t + 1)) ∧
          (∀ c, r1 = some c → ∃ h ∈ L (Fin.last t).castSucc, ∃ g : G, y - c = h + (p ^ e) • g) ∧
          (∀ x ∈ pos, ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ∧
          (∀ x ∈ forb, ¬ ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g)) ↔
        CongrLevelSat p E (L (Fin.last t).castSucc) (L (Fin.last (t + 1))) recPrev
          rem e r0 r1 pos forb) := by
  set Ltop := L (Fin.last (t + 1))
  set Lprev := L (Fin.last t).castSucc
  have hLle : Lprev ≤ Ltop := hLmono (Fin.le_last _)
  have hLcast_le : ∀ k : Fin (t + 1), L k.castSucc ≤ Lprev :=
    fun k => hLmono (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last k))
  intro rem
  induction rem with
  | zero =>
    intro e he r0 r1 hr1 pos forb hpos_b hforb_b
    have heE : e = E := by omega
    subst heE
    simp only [CongrLevelSat]
    have htypeB : forb.filter (fun x => decide (x.2.2 ≤ e)) = forb :=
      List.filter_eq_self.2 (fun x hx => decide_eq_true (hforb_b x hx).2)
    rw [htypeB]
    cases r1 with
    | none =>
      have he0 : e = 0 := hr1 rfl
      subst he0
      have hpos_nil : pos = [] := by
        cases pos with
        | nil => rfl
        | cons x _ => have := hpos_b x (by simp); omega
      have hforb_nil : forb = [] := by
        cases forb with
        | nil => rfl
        | cons x _ => have := hforb_b x (by simp); omega
      subst hpos_nil; subst hforb_nil
      simp only [reduceCtorEq, false_implies, implies_true, iff_true]
      exact ⟨r0, by rw [sub_self]; exact Ltop.zero_mem, trivial, by simp, by simp⟩
    | some c =>
      simp only [Option.some.injEq, forall_eq']
      rw [← hrec c pos forb
        (fun x hx => ⟨(hpos_b x hx).1, (hpos_b x hx).2⟩)
        (fun x hx => hforb_b x hx)]
      constructor
      · rintro ⟨y, hy0, ⟨hl, hhl, gl, hyc⟩, hpos, hforb⟩
        refine ⟨⟨hl - (y - r0), Ltop.sub_mem (hLle hl hhl) hy0, gl, ?_⟩, ?_⟩
        · have : r0 - c = (y - c) - (y - r0) := by abel
          rw [this, hyc]; abel
        · refine ⟨c + hl, by simpa using hhl, fun x hx => ?_, fun x hx hhit => ?_⟩
          · obtain ⟨hxL, hhx, gx, heqx⟩ := hpos x hx
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hpos_b x hx).2
            refine ⟨hxL, hhx, gx - (p ^ k) • gl, ?_⟩
            have hpe : (p ^ e) • gl = (p ^ x.2.2) • ((p ^ k) • gl) := by
              rw [← mul_smul, ← pow_add, ← hk]
            have h2 : y = c + hl + (p ^ e) • gl := by
              have := congrArg (· + c) hyc
              rw [sub_add_cancel] at this; rw [this]; abel
            have h1 : (c + hl) - x.1 = (y - x.1) - (p ^ e) • gl := by rw [h2]; abel
            rw [h1, heqx, hpe, smul_sub]; abel
          · obtain ⟨hxL, hhx, gx, heqx⟩ := hhit
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hforb_b x hx).2
            have hpe : (p ^ e) • gl = (p ^ x.2.2) • ((p ^ k) • gl) := by
              rw [← mul_smul, ← pow_add, ← hk]
            exact hforb x hx ⟨hxL, hhx, gx + (p ^ k) • gl, by
              have h3 : y = c + hl + (p ^ e) • gl := by
                have := congrArg (· + c) hyc
                rw [sub_add_cancel] at this; rw [this]; abel
              have h2 : y - x.1 = ((c + hl) - x.1) + (p ^ e) • gl := by rw [h3]; abel
              rw [h2, heqx, hpe, smul_add]; abel⟩
      · rintro ⟨⟨h0, hh0, g0, hr0c⟩, ⟨y', hy'L, hpos, hforb⟩⟩
        let y := y' + (p ^ e) • g0
        refine ⟨y, ?_, ?_, fun x hx => ?_, fun x hx hhit => ?_⟩
        · have heq : y - r0 = (y' - c) - h0 := by
            dsimp only [y]
            have h1 : r0 = c + h0 + (p ^ e) • g0 := by
              have := congrArg (· + c) hr0c
              rw [sub_add_cancel] at this; rw [this]; abel
            rw [h1]; abel
          rw [heq]; exact Ltop.sub_mem (hLle _ hy'L) hh0
        · exact ⟨y' - c, hy'L, g0, by dsimp only [y]; abel⟩
        · obtain ⟨hxL, hhx, gx, heqx⟩ := hpos x hx
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hpos_b x hx).2
          refine ⟨hxL, hhx, gx + (p ^ k) • g0, ?_⟩
          have hpe : (p ^ e) • g0 = (p ^ x.2.2) • ((p ^ k) • g0) := by
            rw [← mul_smul, ← pow_add, ← hk]
          have h1 : y - x.1 = (y' - x.1) + (p ^ e) • g0 := by dsimp only [y]; abel
          rw [h1, heqx, hpe, smul_add]; abel
        · obtain ⟨hxL, hhx, gx, heqx⟩ := hhit
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hforb_b x hx).2
          have hpe : (p ^ e) • g0 = (p ^ x.2.2) • ((p ^ k) • g0) := by
            rw [← mul_smul, ← pow_add, ← hk]
          exact hforb x hx ⟨hxL, hhx, gx - (p ^ k) • g0, by
            have h1 : y' - x.1 = (y - x.1) - (p ^ e) • g0 := by dsimp only [y]; abel
            rw [h1, heqx, hpe, smul_sub]; abel⟩
  | succ rem' ih =>
    intro e he r0 r1 hr1 pos forb hpos_b hforb_b
    simp only [CongrLevelSat]
    set typeB := forb.filter (fun x => decide (x.2.2 ≤ e))
    set typeC := forb.filter (fun x =>
      decide (e < x.2.2) &&
      (Classical.propDecidable (∃ h ∈ Ltop, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g)).decide &&
      (match r1 with
       | none => true
       | some c => (Classical.propDecidable (∃ h ∈ Lprev, ∃ g : G, c - x.1 = h + (p ^ e) • g)).decide))
    have hmemB : ∀ x, x ∈ typeB ↔ x ∈ forb ∧ x.2.2 ≤ e := by
      intro x; simp [typeB]
    have hmemC : ∀ x, x ∈ typeC ↔ x ∈ forb ∧ e < x.2.2 ∧
        (∃ h ∈ Ltop, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g) ∧
        (∀ c, r1 = some c → ∃ h ∈ Lprev, ∃ g : G, c - x.1 = h + (p ^ e) • g) := by
      intro x; simp only [typeC, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      cases r1 <;> simp [and_assoc]
    have hauto_avoid : ∀ y : G, y - r0 ∈ Ltop →
        (∀ c, r1 = some c → ∃ h ∈ Lprev, ∃ g : G, y - c = h + (p ^ e) • g) →
        ∀ x ∈ forb, x ∉ typeB → x ∉ typeC →
          ¬ ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g := by
      intro y hy0 hy1 x hx hnotB hnotC ⟨hxL, hhx, gx, heqx⟩
      have hgt : e < x.2.2 := by
        by_contra hle; exact hnotB ((hmemB x).2 ⟨hx, Nat.le_of_not_lt hle⟩)
      have htop : ∃ h ∈ Ltop, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g := by
        refine ⟨hxL - (y - r0), Ltop.sub_mem (hLle _ (hLcast_le x.2.1 _ hhx)) hy0, gx, ?_⟩
        have : r0 - x.1 = (y - x.1) - (y - r0) := by abel
        rw [this, heqx]; abel
      have hr1_hit : ∀ c, r1 = some c → ∃ h ∈ Lprev, ∃ g : G, c - x.1 = h + (p ^ e) • g := by
        intro c hc
        obtain ⟨hl, hhl, gl, hyc⟩ := hy1 c hc
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_lt hgt)
        refine ⟨hxL - hl, Lprev.sub_mem (hLcast_le x.2.1 _ hhx) hhl, (p ^ k) • gx - gl, ?_⟩
        have hpe : (p ^ x.2.2) • gx = (p ^ e) • ((p ^ k) • gx) := by
          rw [← mul_smul, ← pow_add, ← hk]
        have : c - x.1 = (y - x.1) - (y - c) := by abel
        rw [this, heqx, hyc, hpe, smul_sub]; abel
      exact hnotC ((hmemC x).2 ⟨hx, hgt, htop, hr1_hit⟩)
    set dropDown : Prop :=
      ∀ c, r1 = some c → (∃ h ∈ Ltop, ∃ g : G, r0 - c = h + (p ^ e) • g) ∧ recPrev c pos typeB
    have hdrop_of_y : ∀ y : G, y - r0 ∈ Ltop →
        (∀ c, r1 = some c → ∃ h ∈ Lprev, ∃ g : G, y - c = h + (p ^ e) • g) →
        (∀ x ∈ pos, ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) →
        (∀ x ∈ typeB, ¬ ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) →
        dropDown := by
      intro y hy0 hy1 hpos hforbB c hc
      obtain ⟨hl, hhl, gl, hyc⟩ := hy1 c hc
      refine ⟨⟨hl - (y - r0), Ltop.sub_mem (hLle hl hhl) hy0, gl, ?_⟩, ?_⟩
      · have : r0 - c = (y - c) - (y - r0) := by abel
        rw [this, hyc]; abel
      · rw [← hrec c pos typeB
          (fun x hx => ⟨(hpos_b x hx).1, le_trans (hpos_b x hx).2 (by omega)⟩)
          (fun x hx => hforb_b x ((hmemB x).1 hx).1)]
        refine ⟨c + hl, by simpa using hhl, fun x hx => ?_, fun x hx hhit => ?_⟩
        · obtain ⟨hxL, hhx, gx, heqx⟩ := hpos x hx
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hpos_b x hx).2
          refine ⟨hxL, hhx, gx - (p ^ k) • gl, ?_⟩
          have hpe : (p ^ e) • gl = (p ^ x.2.2) • ((p ^ k) • gl) := by
            rw [← mul_smul, ← pow_add, ← hk]
          have h2 : y = c + hl + (p ^ e) • gl := by
            have := congrArg (· + c) hyc
            rw [sub_add_cancel] at this; rw [this]; abel
          have h1 : (c + hl) - x.1 = (y - x.1) - (p ^ e) • gl := by rw [h2]; abel
          rw [h1, heqx, hpe, smul_sub]; abel
        · obtain ⟨hxL, hhx, gx, heqx⟩ := hhit
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((hmemB x).1 hx).2
          have hpe : (p ^ e) • gl = (p ^ x.2.2) • ((p ^ k) • gl) := by
            rw [← mul_smul, ← pow_add, ← hk]
          have h2 : y = c + hl + (p ^ e) • gl := by
            have := congrArg (· + c) hyc
            rw [sub_add_cancel] at this; rw [this]; abel
          exact hforbB x hx ⟨hxL, hhx, gx + (p ^ k) • gl, by
            have h1 : y - x.1 = ((c + hl) - x.1) + (p ^ e) • gl := by rw [h2]; abel
            rw [h1, heqx, hpe, smul_add]; abel⟩
    have hy_base_of_drop : dropDown →
        ∃ y_base : G, y_base - r0 ∈ Ltop ∧
          (∀ c, r1 = some c → ∃ h ∈ Lprev, ∃ g : G, y_base - c = h + (p ^ e) • g) ∧
          (∀ h ∈ Ltop, ∀ x ∈ pos,
            ∃ hl ∈ L x.2.1.castSucc, ∃ g : G, (y_base + (p ^ e) • h) - x.1 = hl + (p ^ x.2.2) • g) ∧
          (∀ h ∈ Ltop, ∀ x ∈ typeB,
            ¬ ∃ hl ∈ L x.2.1.castSucc, ∃ g : G, (y_base + (p ^ e) • h) - x.1 = hl + (p ^ x.2.2) • g) := by
      intro hdrop
      cases r1 with
      | none =>
        have he0 : e = 0 := hr1 rfl
        subst he0
        refine ⟨r0, by rw [sub_self]; exact Ltop.zero_mem, (fun _ h => by cases h),
          fun _ _ x hx => ?_, fun _ _ x hx => ?_⟩
        · have := hpos_b x hx; omega
        · have := hforb_b x ((hmemB x).1 hx).1; have := ((hmemB x).1 hx).2; omega
      | some c =>
        obtain ⟨⟨h0, hh0, g0, hr0c⟩, hprev⟩ := hdrop c rfl
        rw [← hrec c pos typeB
          (fun x hx => ⟨(hpos_b x hx).1, le_trans (hpos_b x hx).2 (by omega)⟩)
          (fun x hx => hforb_b x ((hmemB x).1 hx).1)] at hprev
        obtain ⟨y', hy'L, hpos, hforbB⟩ := hprev
        let y_base := y' + (p ^ e) • g0
        refine ⟨y_base, ?_,
          fun c' hc' => by
            injection hc' with hcc; subst hcc
            exact ⟨y' - c, hy'L, g0, by dsimp only [y_base]; abel⟩,
          fun h _ x hx => ?_, fun h _ x hx hhit => ?_⟩
        · have heq : y_base - r0 = (y' - c) - h0 := by
            dsimp only [y_base]
            have h1 : r0 = c + h0 + (p ^ e) • g0 := by
              have := congrArg (· + c) hr0c
              rw [sub_add_cancel] at this; rw [this]; abel
            rw [h1]; abel
          rw [heq]; exact Ltop.sub_mem (hLle _ hy'L) hh0
        · obtain ⟨hxL, hhx, gx, heqx⟩ := hpos x hx
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hpos_b x hx).2
          refine ⟨hxL, hhx, gx + (p ^ k) • (g0 + h), ?_⟩
          have hpe : (p ^ e) • (g0 + h) = (p ^ x.2.2) • ((p ^ k) • (g0 + h)) := by
            rw [← mul_smul, ← pow_add, ← hk]
          have h1 : (y_base + (p ^ e) • h) - x.1 = (y' - x.1) + (p ^ e) • (g0 + h) := by
            dsimp only [y_base]; rw [smul_add]; abel
          rw [h1, heqx, hpe, add_assoc, ← smul_add]
        · obtain ⟨hxL, hhx, gx, heqx⟩ := hhit
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((hmemB x).1 hx).2
          have hpe : (p ^ e) • (g0 + h) = (p ^ x.2.2) • ((p ^ k) • (g0 + h)) := by
            rw [← mul_smul, ← pow_add, ← hk]
          exact hforbB x hx ⟨hxL, hhx, gx - (p ^ k) • (g0 + h), by
            have h1 : y' - x.1 = ((y_base + (p ^ e) • h) - x.1) - (p ^ e) • (g0 + h) := by
              dsimp only [y_base]; rw [smul_add]; abel
            rw [h1, heqx, hpe, smul_sub]; abel⟩
    split_ifs with hempty
    · have hC_nil : typeC = [] := List.isEmpty_iff.1 hempty
      constructor
      · rintro ⟨y, hy0, hy1, hpos, hforb⟩
        exact hdrop_of_y y hy0 hy1 hpos (fun x hx => hforb x ((hmemB x).1 hx).1)
      · intro hdrop
        obtain ⟨y_base, hy0, hy1, hpos, hforbB⟩ := hy_base_of_drop hdrop
        refine ⟨y_base, hy0, hy1, fun x hx => by simpa using hpos 0 Ltop.zero_mem x hx,
          fun x hx => ?_⟩
        by_cases hB : x ∈ typeB
        · simpa using hforbB 0 Ltop.zero_mem x hB
        · exact hauto_avoid y_base hy0 hy1 x hx hB (by simp [hC_nil])
    · set reps := dedupCosets p (e + 1) Lprev typeC
      constructor
      · rintro ⟨y, hy0, hy1, hpos, hforb⟩
        by_cases hhit_rep : ∃ r ∈ reps, ∃ h ∈ Lprev, ∃ g : G, y - r.1 = h + (p ^ (e + 1)) • g
        · right
          obtain ⟨r, hr_rep, hr_hit⟩ := hhit_rep
          refine ⟨r, hr_rep, ?_⟩
          let forbNext := typeB ++ typeC.filter (fun x =>
            (Classical.propDecidable (∃ h ∈ Lprev, ∃ g : G, x.1 - r.1 = h + (p ^ (e + 1)) • g)).decide)
          rw [← ih (e + 1) (by omega) r0 (some r.1) (by simp) pos forbNext
            (fun x hx => ⟨(hpos_b x hx).1, le_trans (hpos_b x hx).2 (Nat.le_succ e)⟩)
            (fun x hx => by
              simp only [forbNext, List.mem_append, List.mem_filter] at hx
              rcases hx with hB | ⟨hC, _⟩
              · exact hforb_b x ((hmemB x).1 hB).1
              · exact hforb_b x ((hmemC x).1 hC).1)]
          refine ⟨y, hy0, fun c' hc' => by injection hc' with hcc; subst hcc; exact hr_hit,
            hpos, fun x hx => ?_⟩
          simp only [forbNext, List.mem_append, List.mem_filter] at hx
          rcases hx with hB | ⟨hC, _⟩
          · exact hforb x ((hmemB x).1 hB).1
          · exact hforb x ((hmemC x).1 hC).1
        · left
          refine ⟨?_, hdrop_of_y y hy0 hy1 hpos (fun x hx => hforb x ((hmemB x).1 hx).1)⟩
          -- Must have `HasDimAtLeast p Lprev Ltop (minDimFor p 1 reps.length)`!
          by_contra hnotdim
          have hr_not_hit : ∀ r ∈ reps, ¬ ∃ h ∈ Lprev, ∃ g : G, y - r.1 = h + (p ^ (e + 1)) • g :=
            fun r hr hhit => hhit_rep ⟨r, hr, hhit⟩
          -- All `r ∈ reps` satisfy `r - y ∈ Lprev + p^e • G` and `r - y ∈ Ltop + p^{e+1} • G`!
          -- Hence `r - y = l + p^e • h_r + p^{e+1} • g_r` with `h_r ∈ Ltop`!
          -- And `reps` are pairwise incongruent mod `Lprev + p^{e+1} • G`, so `h_r` are pairwise
          -- incongruent mod `Lprev + p • G` AND none is `∈ Lprev + p • G` (since `y - r ∉ Lprev + p^{e+1} • G`)!
          -- Together with `0 ∈ Ltop`, that gives `reps.length + 1` elements of `Ltop` pairwise
          -- incongruent mod `Lprev + p • G`!
          have hcontra : False := by
            -- Actually we use `exists_congr_of_not_hasDimAtLeast`!
            -- Construct `f : Fin (reps.length + 1) → G` with `f i ∈ Ltop` pairwise incongruent mod `Lprev + p • G`!
            have hrep_decomp : ∀ r ∈ reps, ∃ h ∈ Ltop, ∃ l ∈ Lprev, ∃ g : G,
                r.1 - y = l + (p ^ e) • h + (p ^ (e + 1)) • g := by
              intro r hr
              have hrC : r ∈ typeC := (dedupCosets_sublist p (e + 1) Lprev typeC).subset hr
              obtain ⟨_, hgt, ⟨htop, hhtop, gtop, hr0r⟩, hr1_hit⟩ := (hmemC r).1 hrC
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
              have hry_top : ∃ h1 ∈ Ltop, ∃ g1 : G, r.1 - y = h1 + (p ^ (e + 1)) • g1 := by
                refine ⟨-(htop + (y - r0)), Ltop.neg_mem (Ltop.add_mem hhtop hy0), -((p ^ k) • gtop), ?_⟩
                have hpe : (p ^ r.2.2) • gtop = (p ^ (e + 1)) • ((p ^ k) • gtop) := by
                  rw [← mul_smul, ← pow_add, ← hk]
                have h1 : r.1 - y = -(r0 - r.1) - (y - r0) := by abel
                rw [h1, hr0r, hpe, smul_neg]; abel
              obtain ⟨h1, hh1, g1, heq1⟩ := hry_top
              cases r1 with
              | none =>
                have he0 : e = 0 := hr1 rfl
                subst he0
                exact ⟨h1, hh1, 0, Lprev.zero_mem, g1, by simpa using heq1⟩
              | some c =>
                obtain ⟨hl1, hhl1, gl1, hyc⟩ := hy1 c rfl
                obtain ⟨hl2, hhl2, gl2, hcr⟩ := hr1_hit c rfl
                have hry2 : r.1 - y = (-hl1 - hl2) + (p ^ e) • (-gl1 - gl2) := by
                  have : r.1 - y = -(y - c) - (c - r.1) := by abel
                  rw [this, hyc, hcr, smul_sub, smul_neg]; abel
                have hpe_mem : (p ^ e) • ((-gl1 - gl2) - p • g1) ∈ Ltop := by
                  have heq : (p ^ e) • ((-gl1 - gl2) - p • g1) = h1 - (-hl1 - hl2) := by
                    rw [smul_sub, ← mul_smul, ← pow_succ]
                    have h2 : (-hl1 - hl2) + (p ^ e) • (-gl1 - gl2) = h1 + (p ^ (e + 1)) • g1 := by
                      rw [← hry2, heq1]
                    have h3 := congrArg (· - (-hl1 - hl2) - (p ^ (e + 1)) • g1) h2
                    have hL3 : (-hl1 - hl2) + (p ^ e) • (-gl1 - gl2) - (-hl1 - hl2) - (p ^ (e + 1)) • g1 =
                        (p ^ e) • (-gl1 - gl2) - (p ^ (e + 1)) • g1 := by abel
                    have hR3 : h1 + (p ^ (e + 1)) • g1 - (-hl1 - hl2) - (p ^ (e + 1)) • g1 =
                        h1 - (-hl1 - hl2) := by abel
                    rw [hL3, hR3] at h3; exact h3
                  rw [heq]
                  exact Ltop.sub_mem hh1 (hLle _ (Lprev.sub_mem (Lprev.neg_mem hhl1) hhl2))
                have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
                have hht : (-gl1 - gl2) - p • g1 ∈ Ltop := Ltop.mem_of_nsmul_mem' hpe_pos hpe_mem
                refine ⟨(-gl1 - gl2) - p • g1, hht, -hl1 - hl2,
                  Lprev.sub_mem (Lprev.neg_mem hhl1) hhl2, g1, ?_⟩
                rw [hry2]
                have h2 : (p ^ e) • (-gl1 - gl2 - p • g1) = (p ^ e) • (-gl1 - gl2) - (p ^ (e + 1)) • g1 := by
                  rw [smul_sub, ← mul_smul, ← pow_succ]
                rw [h2]; abel
            -- Now build `f : Fin (reps.length + 1) → G`
            have hrep_get : ∀ i : Fin reps.length,
                ∃ h ∈ Ltop, ∃ l ∈ Lprev, ∃ g : G,
                  reps[i.val].1 - y = l + (p ^ e) • h + (p ^ (e + 1)) • g :=
              fun i => hrep_decomp reps[i.val] (List.getElem_mem i.isLt)
            choose hf hhf hl hhl hg hge using hrep_get
            have hreps_pw : ∀ i j : Fin reps.length, i ≠ j →
                ¬ ∃ l ∈ Lprev, ∃ g : G, reps[i.val].1 - reps[j.val].1 = l + (p ^ (e + 1)) • g := by
              intro i j hij hsame
              have hpw := List.pairwise_iff_getElem.1 (dedupCosets_pairwise p (e + 1) Lprev typeC)
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
              · obtain ⟨l, hl', g, heq⟩ := hsame
                exact hpw i.val j.val i.isLt j.isLt hlt' ⟨-l, Lprev.neg_mem hl', -g, by
                  rw [smul_neg]; have : reps[j.val].1 - reps[i.val].1 = -(reps[i.val].1 - reps[j.val].1) := by abel
                  rw [this, heq]; abel⟩
              · exact hpw j.val i.val j.isLt i.isLt hgt' hsame
            let f : Fin (reps.length + 1) → G := Fin.lastCases 0 (fun i => hf i)
            have hfL : ∀ i, f i ∈ Ltop :=
              Fin.lastCases (motive := fun i => f i ∈ Ltop)
                (by simpa [f] using Ltop.zero_mem) (fun i => by simpa [f] using hhf i)
            have hf_inc : ∀ i j : Fin (reps.length + 1), i ≠ j →
                ¬ ∃ l ∈ Lprev, ∃ g : G, f i - f j = l + (p ^ 1) • g := by
              intro i j hne ⟨l, hl', g, heq⟩
              revert hne heq
              refine Fin.lastCases ?_ ?_ i
              · refine Fin.lastCases (fun h => absurd rfl h) ?_ j
                intro j0 _ heq
                simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, zero_sub] at heq
                have hfj : hf j0 = -l + p • (-g) := by
                  rw [pow_one] at heq; rw [smul_neg]
                  have := congrArg Neg.neg heq; simpa [sub_eq_add_neg, add_comm] using this
                have hgj := hge j0
                exact hr_not_hit reps[j0.val] (List.getElem_mem j0.isLt)
                  ⟨-(hl j0 + (p ^ e) • (-l)),
                    Lprev.neg_mem (Lprev.add_mem (hhl j0) (Lprev.nsmul_mem (Lprev.neg_mem hl') _)),
                    -(hg j0 + (-g)), by
                      have h1 : y - reps[j0.val].1 = -(reps[j0.val].1 - y) := by abel
                      have h2 : (p ^ e) • (p • (-g)) = (p ^ (e + 1)) • (-g) := by
                        rw [← mul_smul, ← pow_succ]
                      rw [h1, hgj, hfj, smul_add, h2]
                      simp only [smul_neg, smul_add]; abel⟩
              · intro i0
                refine Fin.lastCases ?_ ?_ j
                · intro _ heq
                  simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, sub_zero, pow_one] at heq
                  have hgi := hge i0
                  exact hr_not_hit reps[i0.val] (List.getElem_mem i0.isLt)
                    ⟨-(hl i0 + (p ^ e) • l),
                      Lprev.neg_mem (Lprev.add_mem (hhl i0) (Lprev.nsmul_mem hl' _)),
                      -(hg i0 + g), by
                        have h1 : y - reps[i0.val].1 = -(reps[i0.val].1 - y) := by abel
                        rw [h1, hgi, heq, smul_add, ← mul_smul, ← pow_succ, smul_neg, smul_add]; abel⟩
                · intro j0 hne heq
                  simp only [f, Fin.lastCases_castSucc, pow_one] at heq
                  have hne' : i0 ≠ j0 := fun h => hne (congrArg Fin.castSucc h)
                  exact hreps_pw i0 j0 hne'
                    ⟨(hl i0 - hl j0) + (p ^ e) • l,
                      Lprev.add_mem (Lprev.sub_mem (hhl i0) (hhl j0)) (Lprev.nsmul_mem hl' _),
                      (hg i0 - hg j0) + g, by
                        have h1 : reps[i0.val].1 - reps[j0.val].1 =
                            (reps[i0.val].1 - y) - (reps[j0.val].1 - y) := by abel
                        rw [h1, hge i0, hge j0]
                        have h2 : (p ^ e) • hf i0 - (p ^ e) • hf j0 = (p ^ e) • (hf i0 - hf j0) := by
                          rw [smul_sub]
                        have h3 : (hl i0 + (p ^ e) • hf i0 + (p ^ (e + 1)) • hg i0) -
                            (hl j0 + (p ^ e) • hf j0 + (p ^ (e + 1)) • hg j0) =
                            (hl i0 - hl j0) + ((p ^ e) • hf i0 - (p ^ e) • hf j0) +
                            (p ^ (e + 1)) • (hg i0 - hg j0) := by rw [smul_sub]; abel
                        rw [h3, h2, heq, smul_add, ← mul_smul, ← pow_succ, smul_add]; abel⟩
            have hmd_pos : 1 ≤ minDimFor p 1 reps.length := by
              by_contra h0
              have hmd0 : minDimFor p 1 reps.length = 0 := by omega
              rw [hmd0] at hnotdim
              exact hnotdim ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
            have hle_K : p ^ (1 * (minDimFor p 1 reps.length - 1)) ≤ reps.length :=
              (minDimFor_spec hp.two_le (le_refl 1)).2 (minDimFor p 1 reps.length - 1) (by omega)
            have hnot_succ' : ¬ HasDimAtLeast p Lprev Ltop ((minDimFor p 1 reps.length - 1) + 1) := by
              rwa [Nat.sub_add_cancel hmd_pos]
            let f' : Fin (p ^ (1 * (minDimFor p 1 reps.length - 1)) + 1) → G :=
              fun i => f ⟨i.val, by omega⟩
            obtain ⟨i, j, hne, hmem⟩ :=
              exists_congr_of_not_hasDimAtLeast hp hLle hnot_succ' 1 f' (fun i => hfL _)
            exact hf_inc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
              (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hmem
          exact hcontra
      · rintro (⟨hdim, hdrop⟩ | ⟨r, hr_rep, hrec_sat⟩)
        · obtain ⟨y_base, hy0, hy1, hpos, hforbB⟩ := hy_base_of_drop hdrop
          obtain ⟨h, hhL, havoid_reps⟩ :=
            exists_avoid_step_cosets hp hLle y_base (reps.map Prod.fst) (by simpa using hdim)
          let y := y_base + (p ^ e) • h
          refine ⟨y, ?_, ?_, hpos h hhL, fun x hx => ?_⟩
          · have : y - r0 = (y_base - r0) + (p ^ e) • h := by dsimp only [y]; abel
            rw [this]; exact Ltop.add_mem hy0 (Ltop.nsmul_mem hhL _)
          · intro c hc
            obtain ⟨hl, hhl, gl, hyc⟩ := hy1 c hc
            exact ⟨hl, hhl, gl + h, by
              dsimp only [y]; rw [smul_add]
              rw [show y_base + (p ^ e) • h - c = (y_base - c) + (p ^ e) • h by abel, hyc]; abel⟩
          · by_cases hB : x ∈ typeB
            · exact hforbB h hhL x hB
            · by_cases hC : x ∈ typeC
              · obtain ⟨r, hr_rep, lr, hlr, gr, hxr⟩ := dedupCosets_covers p (e + 1) Lprev typeC x hC
                intro ⟨hxL, hhx, gx, heqx⟩
                have hgt : e < x.2.2 := ((hmemC x).1 hC).2.1
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
                have hpe : (p ^ x.2.2) • gx = (p ^ (e + 1)) • ((p ^ k) • gx) := by
                  rw [← mul_smul, ← pow_add, ← hk]
                exact havoid_reps r.1 (List.mem_map.2 ⟨r, hr_rep, rfl⟩)
                  ⟨hxL + lr, Lprev.add_mem (hLcast_le x.2.1 _ hhx) hlr, (p ^ k) • gx + gr, by
                    have : y - r.1 = (y - x.1) + (x.1 - r.1) := by abel
                    rw [this, heqx, hxr, hpe, smul_add]; abel⟩
              · exact hauto_avoid y (by
                  have : y - r0 = (y_base - r0) + (p ^ e) • h := by dsimp only [y]; abel
                  rw [this]; exact Ltop.add_mem hy0 (Ltop.nsmul_mem hhL _)) (fun c hc => by
                  obtain ⟨hl, hhl, gl, hyc⟩ := hy1 c hc
                  exact ⟨hl, hhl, gl + h, by
                    dsimp only [y]; rw [smul_add]
                    rw [show y_base + (p ^ e) • h - c = (y_base - c) + (p ^ e) • h by abel, hyc]; abel⟩)
                  x hx hB hC
        · let forbNext := typeB ++ typeC.filter (fun x =>
            (Classical.propDecidable (∃ h ∈ Lprev, ∃ g : G, x.1 - r.1 = h + (p ^ (e + 1)) • g)).decide)
          rw [← ih (e + 1) (by omega) r0 (some r.1) (by simp) pos forbNext
            (fun x hx => ⟨(hpos_b x hx).1, le_trans (hpos_b x hx).2 (Nat.le_succ e)⟩)
            (fun x hx => by
              simp only [forbNext, List.mem_append, List.mem_filter] at hx
              rcases hx with hB | ⟨hC, _⟩
              · exact hforb_b x ((hmemB x).1 hB).1
              · exact hforb_b x ((hmemC x).1 hC).1)] at hrec_sat
          obtain ⟨y, hy0, hyr, hpos, hforbN⟩ := hrec_sat
          have hrC : r ∈ typeC := (dedupCosets_sublist p (e + 1) Lprev typeC).subset hr_rep
          have hy1 : ∀ c, r1 = some c → ∃ h ∈ Lprev, ∃ g : G, y - c = h + (p ^ e) • g := by
            intro c hc
            obtain ⟨hl1, hhl1, gl1, heq1⟩ := hyr r.1 rfl
            obtain ⟨hl2, hhl2, gl2, heq2⟩ := ((hmemC r).1 hrC).2.2.2 c hc
            refine ⟨hl1 - hl2, Lprev.sub_mem hhl1 hhl2, p • gl1 - gl2, ?_⟩
            have : y - c = (y - r.1) - (c - r.1) := by abel
            rw [this, heq1, heq2, pow_succ, mul_smul, smul_sub]; abel
          refine ⟨y, hy0, hy1, hpos, fun x hx => ?_⟩
          by_cases hB : x ∈ typeB
          · exact hforbN x (List.mem_append_left _ hB)
          · by_cases hC : x ∈ typeC
            · by_cases hsame : ∃ h ∈ Lprev, ∃ g : G, x.1 - r.1 = h + (p ^ (e + 1)) • g
              · exact hforbN x (List.mem_append_right _
                  (List.mem_filter.2 ⟨hC, @decide_eq_true _ (Classical.propDecidable _) hsame⟩))
              · intro ⟨hxL, hhx, gx, heqx⟩
                have hgt : e < x.2.2 := ((hmemC x).1 hC).2.1
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
                have hpe : (p ^ x.2.2) • gx = (p ^ (e + 1)) • ((p ^ k) • gx) := by
                  rw [← mul_smul, ← pow_add, ← hk]
                obtain ⟨hl1, hhl1, gl1, heq1⟩ := hyr r.1 rfl
                exact hsame ⟨hl1 - hxL, Lprev.sub_mem hhl1 (hLcast_le x.2.1 _ hhx),
                  gl1 - (p ^ k) • gx, by
                    have : x.1 - r.1 = (y - r.1) - (y - x.1) := by abel
                    rw [this, heq1, heqx, hpe, smul_sub]; abel⟩
            · exact hauto_avoid y hy0 hy1 x hx hB hC

/-- Main Mixed-Exponent Congruence-System Theorem: `∃ y ∈ r0 + L (Fin.last t)` satisfying
    all positive congruences `pos` and avoiding all negative congruences `forb` iff
    `CongrSysSat p E L r0 pos forb`. -/
theorem exists_congr_sys_iff {p E : ℕ} (hp : p.Prime) :
    ∀ {t : ℕ} (L : Fin (t + 1) → CSub G) (_ : Monotone L) (r0 : G)
      (pos forb : List (G × Fin (t + 1) × ℕ)),
      (∀ x ∈ pos, 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      (∀ x ∈ forb, 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      ((∃ y : G, y - r0 ∈ L (Fin.last t) ∧
          (∀ x ∈ pos, ∃ h ∈ L x.2.1, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ∧
          (∀ x ∈ forb, ¬ ∃ h ∈ L x.2.1, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g)) ↔
        CongrSysSat p E L r0 pos forb)
  | 0, L, _, r0, pos, forb, _, _ => by
    simp only [CongrSysSat]
    constructor
    · rintro ⟨y, hy0, hpos, hforb⟩
      refine ⟨fun x hx => ?_, fun x hx hhit => ?_⟩
      · obtain ⟨h, hh, g, heq⟩ := hpos x hx
        have hx0 : x.2.1 = 0 := Fin.ext (by omega)
        rw [hx0] at hh
        exact ⟨h - (y - r0), (L 0).sub_mem hh hy0, g, by
          have : r0 - x.1 = (y - x.1) - (y - r0) := by abel
          rw [this, heq]; abel⟩
      · obtain ⟨h, hh, g, heq⟩ := hhit
        have hx0 : x.2.1 = 0 := Fin.ext (by omega)
        exact hforb x hx ⟨h + (y - r0), hx0 ▸ (L 0).add_mem hh hy0, g, by
          have : y - x.1 = (r0 - x.1) + (y - r0) := by abel
          rw [this, heq]; abel⟩
    · rintro ⟨hpos, hforb⟩
      refine ⟨r0, by simp [(L 0).zero_mem], fun x hx => ?_, fun x hx hhit => ?_⟩
      · have hx0 : x.2.1 = 0 := Fin.ext (by omega)
        obtain ⟨h, hh, g, heq⟩ := hpos x hx
        exact ⟨h, hx0 ▸ hh, g, heq⟩
      · have hx0 : x.2.1 = 0 := Fin.ext (by omega)
        obtain ⟨h, hh, g, heq⟩ := hhit
        exact hforb x hx ⟨h, hx0 ▸ hh, g, heq⟩
  | t + 1, L, hLmono, r0, pos, forb, hpos_b, hforb_b => by
    simp only [CongrSysSat]
    let Ltop := L (Fin.last (t + 1))
    let Lprev := L (Fin.last t).castSucc
    let posLow : List (G × Fin (t + 1) × ℕ) := pos.filterMap fun x =>
      if h : x.2.1.val < t + 1 then some (x.1, ⟨x.2.1.val, h⟩, x.2.2) else none
    let forbLow : List (G × Fin (t + 1) × ℕ) := forb.filterMap fun x =>
      if h : x.2.1.val < t + 1 then some (x.1, ⟨x.2.1.val, h⟩, x.2.2) else none
    have hrec_prev : ∀ r0' pos' forb',
        (∀ x ∈ pos', 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
        (∀ x ∈ forb', 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
        ((∃ y : G, y - r0' ∈ L (Fin.last t).castSucc ∧
            (∀ x ∈ pos', ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ∧
            (∀ x ∈ forb', ¬ ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g)) ↔
          CongrSysSat p E (fun i : Fin (t + 1) => L i.castSucc) r0' pos' forb') :=
      fun r0' pos' forb' hp' hf' =>
        exists_congr_sys_iff hp (fun i : Fin (t + 1) => L i.castSucc)
          (fun i j hij => hLmono (Fin.castSucc_le_castSucc_iff.2 hij)) r0' pos' forb' hp' hf'
    have hposLow_b : ∀ x ∈ posLow, 1 ≤ x.2.2 ∧ x.2.2 ≤ E := by
      intro x hx
      rw [List.mem_filterMap] at hx
      obtain ⟨z, hz, hopt⟩ := hx
      split_ifs at hopt with hlt
      injection hopt with hxz; subst hxz
      exact hpos_b z hz
    have hforbLow_b : ∀ x ∈ forbLow, 1 ≤ x.2.2 ∧ x.2.2 ≤ E := by
      intro x hx
      rw [List.mem_filterMap] at hx
      obtain ⟨z, hz, hopt⟩ := hx
      split_ifs at hopt with hlt
      injection hopt with hxz; subst hxz
      exact hforb_b z hz
    have hlow_pos : ∀ y : G,
        (∀ x ∈ pos, x.2.1 ≠ Fin.last (t + 1) → ∃ h ∈ L x.2.1, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ↔
        (∀ x ∈ posLow, ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) := by
      intro y; constructor
      · intro h x hx
        rw [List.mem_filterMap] at hx
        obtain ⟨z, hz, hopt⟩ := hx
        split_ifs at hopt with hlt
        injection hopt with hxz; subst hxz
        have hne : z.2.1 ≠ Fin.last (t + 1) := fun heq => by rw [heq] at hlt; simp at hlt
        have hcast : (⟨z.2.1.val, hlt⟩ : Fin (t + 1)).castSucc = z.2.1 := Fin.ext rfl
        rw [hcast]; exact h z hz hne
      · intro h z hz hne
        have hlt : z.2.1.val < t + 1 := by
          have := z.2.1.isLt
          have hval : z.2.1.val ≠ t + 1 := fun heq => hne (Fin.ext heq)
          omega
        have hmem : (z.1, (⟨z.2.1.val, hlt⟩ : Fin (t + 1)), z.2.2) ∈ posLow :=
          List.mem_filterMap.2 ⟨z, hz, by simp [hlt]⟩
        have hcast : (⟨z.2.1.val, hlt⟩ : Fin (t + 1)).castSucc = z.2.1 := Fin.ext rfl
        simpa [hcast] using h _ hmem
    have hlow_forb : ∀ y : G,
        (∀ x ∈ forb, x.2.1 ≠ Fin.last (t + 1) → ¬ ∃ h ∈ L x.2.1, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ↔
        (∀ x ∈ forbLow, ¬ ∃ h ∈ L x.2.1.castSucc, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) := by
      intro y; constructor
      · intro h x hx
        rw [List.mem_filterMap] at hx
        obtain ⟨z, hz, hopt⟩ := hx
        split_ifs at hopt with hlt
        injection hopt with hxz; subst hxz
        have hne : z.2.1 ≠ Fin.last (t + 1) := fun heq => by rw [heq] at hlt; simp at hlt
        have hcast : (⟨z.2.1.val, hlt⟩ : Fin (t + 1)).castSucc = z.2.1 := Fin.ext rfl
        rw [hcast]; exact h z hz hne
      · intro h z hz hne
        have hlt : z.2.1.val < t + 1 := by
          have := z.2.1.isLt
          have hval : z.2.1.val ≠ t + 1 := fun heq => hne (Fin.ext heq)
          omega
        have hmem : (z.1, (⟨z.2.1.val, hlt⟩ : Fin (t + 1)), z.2.2) ∈ forbLow :=
          List.mem_filterMap.2 ⟨z, hz, by simp [hlt]⟩
        have hcast : (⟨z.2.1.val, hlt⟩ : Fin (t + 1)).castSucc = z.2.1 := Fin.ext rfl
        simpa [hcast] using h _ hmem
    have htop_iff : ∀ y : G, y - r0 ∈ Ltop →
        ((∀ x ∈ pos, x.2.1 = Fin.last (t + 1) → ∃ h ∈ L x.2.1, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ↔
         (∀ x ∈ pos, x.2.1 = Fin.last (t + 1) → ∃ h ∈ Ltop, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g)) ∧
        ((∀ x ∈ forb, x.2.1 = Fin.last (t + 1) → ¬ ∃ h ∈ L x.2.1, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ↔
         (∀ x ∈ forb, x.2.1 = Fin.last (t + 1) → ¬ ∃ h ∈ Ltop, ∃ g : G, r0 - x.1 = h + (p ^ x.2.2) • g)) := by
      intro y hy0
      refine ⟨⟨fun h x hx hlast => ?_, fun h x hx hlast => ?_⟩,
              ⟨fun h x hx hlast hhit => ?_, fun h x hx hlast hhit => ?_⟩⟩
      · obtain ⟨hl, hhl, g, heq⟩ := h x hx hlast
        rw [hlast] at hhl
        exact ⟨hl - (y - r0), Ltop.sub_mem hhl hy0, g, by
          have : r0 - x.1 = (y - x.1) - (y - r0) := by abel
          rw [this, heq]; abel⟩
      · obtain ⟨hl, hhl, g, heq⟩ := h x hx hlast
        exact ⟨hl + (y - r0), hlast ▸ Ltop.add_mem hhl hy0, g, by
          have : y - x.1 = (r0 - x.1) + (y - r0) := by abel
          rw [this, heq]; abel⟩
      · obtain ⟨hl, hhl, g, heq⟩ := hhit
        exact h x hx hlast ⟨hl + (y - r0), hlast ▸ Ltop.add_mem hhl hy0, g, by
          have : y - x.1 = (r0 - x.1) + (y - r0) := by abel
          rw [this, heq]; abel⟩
      · obtain ⟨hl, hhl, g, heq⟩ := hhit
        rw [hlast] at hhl
        exact h x hx hlast ⟨hl - (y - r0), Ltop.sub_mem hhl hy0, g, by
          have : r0 - x.1 = (y - x.1) - (y - r0) := by abel
          rw [this, heq]; abel⟩
    cases hmax : maxExpElem posLow with
    | none =>
      dsimp only
      have hpos_nil : posLow = [] := (maxExpElem_none_iff posLow).1 hmax
      rw [← CongrLevelSat_iff hp hLmono _ hrec_prev E 0 (by omega) r0 none (fun _ => rfl)
        posLow forbLow (by simp [hpos_nil]) hforbLow_b]
      constructor
      · rintro ⟨y, hy0, hpos, hforb⟩
        refine ⟨(htop_iff y hy0).1.1 (fun x hx _ => hpos x hx),
                (htop_iff y hy0).2.1 (fun x hx _ => hforb x hx),
                ⟨y, hy0, (fun _ h => by cases h), (hlow_pos y).1 (fun x hx _ => hpos x hx),
                  (hlow_forb y).1 (fun x hx _ => hforb x hx)⟩⟩
      · rintro ⟨htp, htf, ⟨y, hy0, _, hlp, hlf⟩⟩
        refine ⟨y, hy0, fun x hx => ?_, fun x hx => ?_⟩
        · by_cases hlast : x.2.1 = Fin.last (t + 1)
          · exact (htop_iff y hy0).1.2 htp x hx hlast
          · exact (hlow_pos y).2 hlp x hx hlast
        · by_cases hlast : x.2.1 = Fin.last (t + 1)
          · exact (htop_iff y hy0).2.2 htf x hx hlast
          · exact (hlow_forb y).2 hlf x hx hlast
    | some m =>
      dsimp only
      obtain ⟨hm_mem, hm_max⟩ := maxExpElem_some_mem_and_max posLow m hmax
      have hm_b : 1 ≤ m.2.2 ∧ m.2.2 ≤ E := hposLow_b m hm_mem
      rw [← CongrLevelSat_iff hp hLmono _ hrec_prev (E - m.2.2) m.2.2 (by omega) r0 (some m.1)
        (by simp) posLow forbLow (fun x hx => ⟨(hposLow_b x hx).1, hm_max x hx⟩) hforbLow_b]
      constructor
      · rintro ⟨y, hy0, hpos, hforb⟩
        have hlp := (hlow_pos y).1 (fun x hx _ => hpos x hx)
        obtain ⟨hl, hhl, g, heq⟩ := hlp m hm_mem
        have hm_prev : ∃ h ∈ Lprev, ∃ g : G, y - m.1 = h + (p ^ m.2.2) • g :=
          ⟨hl, hLmono (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last m.2.1)) hl hhl, g, heq⟩
        exact ⟨(htop_iff y hy0).1.1 (fun x hx _ => hpos x hx),
               (htop_iff y hy0).2.1 (fun x hx _ => hforb x hx),
               ⟨y, hy0, fun c hc => by injection hc with hcm; subst hcm; exact hm_prev,
                 hlp, (hlow_forb y).1 (fun x hx _ => hforb x hx)⟩⟩
      · rintro ⟨htp, htf, ⟨y, hy0, _, hlp, hlf⟩⟩
        refine ⟨y, hy0, fun x hx => ?_, fun x hx => ?_⟩
        · by_cases hlast : x.2.1 = Fin.last (t + 1)
          · exact (htop_iff y hy0).1.2 htp x hx hlast
          · exact (hlow_pos y).2 hlp x hx hlast
        · by_cases hlast : x.2.1 = Fin.last (t + 1)
          · exact (htop_iff y hy0).2.2 htf x hx hlast
          · exact (hlow_forb y).2 hlf x hx hlast

end ArchimedeanJumps

/-! ## Section 7: Two-Sorted OAG Formula Language (`OAGForm`) and Semantics -/

section OAGSyntax

/-- Linear combination of `n` group variables with integer coefficients. -/
abbrev LinTerm (n : ℕ) := Fin n → ℤ

namespace LinTerm

def zero (n : ℕ) : LinTerm n := fun _ => 0

def var {n : ℕ} (i : Fin n) : LinTerm n := fun j => if j = i then 1 else 0

def add {n : ℕ} (t1 t2 : LinTerm n) : LinTerm n := fun i => t1 i + t2 i

def sub {n : ℕ} (t1 t2 : LinTerm n) : LinTerm n := fun i => t1 i - t2 i

def neg {n : ℕ} (t : LinTerm n) : LinTerm n := fun i => -t i

def smul {n : ℕ} (c : ℤ) (t : LinTerm n) : LinTerm n := fun i => c * t i

/-- Head coefficient (coefficient of variable `0`) and tail term (variables `1..n`). -/
def head {n : ℕ} (t : LinTerm (n + 1)) : ℤ := t 0

def tail {n : ℕ} (t : LinTerm (n + 1)) : LinTerm n := fun i => t i.succ

/-- Embed a term over `n` variables into `n + 1` variables (coefficient 0 on var 0). -/
def shift {n : ℕ} (t : LinTerm n) : LinTerm (n + 1) := Fin.cases 0 t

/-- Substitute `u` for variable `0` (scaling the rest by `M` if needed: `t(u / M)` is handled
    by scaling `t` first; here `subst0 t u` computes `t 0 • u + tail t`). -/
def subst0 {n : ℕ} (t : LinTerm (n + 1)) (u : LinTerm n) : LinTerm n :=
  fun i => t 0 * u i + t i.succ

/-- Evaluate a linear term in an abelian group `G`. -/
def eval {G : Type*} [AddCommGroup G] : ∀ {n : ℕ}, LinTerm n → (Fin n → G) → G
  | 0, _, _ => 0
  | n + 1, t, xs => (t 0) • xs 0 + eval (tail t) (fun i => xs i.succ)

@[simp] theorem eval_zero {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (xs : Fin n → G), eval (zero n) xs = 0
  | 0, _ => rfl
  | n + 1, xs => by
    simp only [eval, zero, zero_zsmul, zero_add]
    exact eval_zero (fun i => xs i.succ)

@[simp] theorem eval_add {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (t1 t2 : LinTerm n) (xs : Fin n → G),
      eval (add t1 t2) xs = eval t1 xs + eval t2 xs
  | 0, _, _, _ => by simp [eval]
  | n + 1, t1, t2, xs => by
    simp only [eval, add, add_zsmul]
    have htail : (add t1 t2).tail = add t1.tail t2.tail := rfl
    rw [htail, eval_add]
    abel

@[simp] theorem eval_neg {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (t : LinTerm n) (xs : Fin n → G),
      eval (neg t) xs = -eval t xs
  | 0, _, _ => by simp [eval]
  | n + 1, t, xs => by
    simp only [eval, neg, neg_zsmul]
    have htail : (neg t).tail = neg t.tail := rfl
    rw [htail, eval_neg]
    abel

@[simp] theorem eval_sub {G : Type*} [AddCommGroup G] {n : ℕ} (t1 t2 : LinTerm n) (xs : Fin n → G) :
    eval (sub t1 t2) xs = eval t1 xs - eval t2 xs := by
  have : sub t1 t2 = add t1 (neg t2) := funext fun i => sub_eq_add_neg _ _
  rw [this, eval_add, eval_neg, sub_eq_add_neg]

@[simp] theorem eval_smul {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (c : ℤ) (t : LinTerm n) (xs : Fin n → G),
      eval (smul c t) xs = c • eval t xs
  | 0, _, _, _ => by simp [eval]
  | n + 1, c, t, xs => by
    simp only [eval, smul]
    have htail : (smul c t).tail = smul c t.tail := rfl
    rw [htail, eval_smul, mul_zsmul, smul_add]

@[simp] theorem eval_shift {G : Type*} [AddCommGroup G] {n : ℕ} (t : LinTerm n) (x0 : G)
    (xs : Fin n → G) :
    eval (shift t) (Fin.cons x0 xs) = eval t xs := by
  simp only [eval, shift, tail, Fin.cases_zero, zero_zsmul, zero_add, Fin.cons_zero, Fin.cons_succ]
  congr 1

@[simp] theorem eval_subst0 {G : Type*} [AddCommGroup G] {n : ℕ} (t : LinTerm (n + 1))
    (u : LinTerm n) (xs : Fin n → G) :
    eval (subst0 t u) xs = eval t (Fin.cons (eval u xs) xs) := by
  have h1 : subst0 t u = add (smul (t 0) u) (tail t) := funext fun _ => rfl
  rw [h1, eval_add, eval_smul]
  simp [eval, tail]

theorem eval_cons {G : Type*} [AddCommGroup G] {n : ℕ} (t : LinTerm (n + 1)) (x0 : G)
    (xs : Fin n → G) :
    eval t (Fin.cons x0 xs) = (t 0) • x0 + eval (tail t) xs := by
  simp [eval]

@[simp] theorem eval_var {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (i : Fin n) (xs : Fin n → G), eval (var i) xs = xs i
  | 0, i, _ => i.elim0
  | n + 1, i, xs => by
    refine Fin.cases ?_ ?_ i
    · simp only [eval, var, ↓reduceIte, one_zsmul]
      have h0 : (var (0 : Fin (n + 1))).tail = zero n :=
        funext fun j => by simp [tail, var, zero, Fin.succ_ne_zero]
      rw [h0, eval_zero, add_zero]
    · intro j
      have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [eval, var, hne, ↓reduceIte, zero_zsmul, zero_add]
      have h1 : (var j.succ).tail = var j :=
        funext fun k => by simp [tail, var, Fin.succ_inj]
      rw [h1, eval_var]

end LinTerm

/-- Subgroup terms in the 2-sorted OAG language (`m` spine variables). -/
inductive SubTerm (m : ℕ) : Type
  | bot : SubTerm m
  | top : SubTerm m
  | var (i : Fin m) : SubTerm m
  deriving DecidableEq, Repr

namespace SubTerm

def eval {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {m : ℕ} (Hs : Fin m → CSub G) : SubTerm m → CSub G
  | .bot => ⊥
  | .top => ⊤
  | .var i => Hs i

/-- Shift a `SubTerm m` into `SubTerm (m + 1)` (when binding a new spine variable at index `0`). -/
def shift {m : ℕ} : SubTerm m → SubTerm (m + 1)
  | .bot => .bot
  | .top => .top
  | .var i => .var i.succ

@[simp] theorem eval_shift {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {m : ℕ} (H0 : CSub G) (Hs : Fin m → CSub G) (s : SubTerm m) :
    (s.shift).eval (Fin.cons H0 Hs) = s.eval Hs := by
  cases s <;> rfl

end SubTerm

/-- Minimal positive step of a discrete convex subgroup `H`. -/
def IsStep {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (H : CSub G) (e : G) : Prop :=
  0 < e ∧ e ∉ H ∧ ∀ x : G, 0 < x → x ∉ H → e - x ≤ 0 ∨ e - x ∈ H

theorem isDiscreteAt_iff_exists_isStep {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (H : CSub G) :
    IsDiscreteAt H ↔ ∃ e : G, IsStep H e := Iff.rfl

/-- `H` is an Archimedean jump lower bound: `H = archLower d` for some `d ≠ 0`. -/
def IsJump {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (H : CSub G) : Prop :=
  ∃ d : G, d ≠ 0 ∧ H = archLower d

/-- `HasQuotDimAtLeast p H k1 k2 r`:
    - For `k1 ≥ 1, k2 = 0`: `dim_{𝔽_p}((PlusSub p k1 H + p • G) / (H + p • G)) ≥ r`.
    - For `k1 ≥ 1, k2 ≥ 1`: `dim_{𝔽_p}((PlusSub p k1 H + p • G) / (PlusSub p k2 H + p • G)) ≥ r`. -/
def HasQuotDimAtLeast {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (p : ℕ) (H : CSub G) (k1 k2 r : ℕ) : Prop :=
  ∃ u : Fin r → G,
    (∀ i, ∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, u i = h + (p ^ k1) • g) ∧
    ∀ c : Fin r → ℕ, (∀ i, c i < p) → (∃ i, c i ≠ 0) →
      if k2 = 0 then
        ¬ ∃ h ∈ H, ∃ g : G, (Finset.univ.sum fun i => c i • u i) = h + p • g
      else
        ¬ ∃ w : G, (∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k2) • g) ∧
          ∃ g : G, (Finset.univ.sum fun i => c i • u i) = w + p • g

/-- Atoms of the 2-sorted OAG formula language (`n` group variables, `m` spine variables). -/
inductive OAGAtom (n m : ℕ) : Type
  | eq0 (t : LinTerm n) : OAGAtom n m
  | lt0 (t : LinTerm n) : OAGAtom n m
  /-- `congr t s k p e`:
      - If `k = 0`: `t ∈ s` (for `e = 0`) or `t ∈ s + p^e • G` (for `e ≥ 1`).
      - If `k ≠ 0`: `∃ step, IsStep s step ∧ (t - k • step ∈ s [or s + p^e • G])`. -/
  | congr (t : LinTerm n) (s : SubTerm m) (k : ℤ) (p e : ℕ) : OAGAtom n m
  /-- `congrPlus t s p e`: `∀ H' > s, t ∈ H'` (for `e = 0`) or `t ∈ H' + p^e • G` (for `e ≥ 1`). -/
  | congrPlus (t : LinTerm n) (s : SubTerm m) (p e : ℕ) : OAGAtom n m
  /-- `congrPlusMod t s p k e`: `t ∈ PlusSub p k s + p^e • G` (for `k ≥ 1, e ≥ 1`). -/
  | congrPlusMod (t : LinTerm n) (s : SubTerm m) (p k e : ℕ) : OAGAtom n m
  /-- `discPos t s k`:
      - If `k = 0`: `0 < t ∧ t ∉ s`.
      - If `k ≠ 0`: `∃ step, IsStep s step ∧ 0 < t - k • step ∧ t - k • step ∉ s`. -/
  | discPos (t : LinTerm n) (s : SubTerm m) (k : ℤ) : OAGAtom n m
  | subLt (s1 s2 : SubTerm m) : OAGAtom n m
  | subEq (s1 s2 : SubTerm m) : OAGAtom n m
  | isDisc (s : SubTerm m) : OAGAtom n m
  | hasDim (p : ℕ) (s1 s2 : SubTerm m) (r : ℕ) : OAGAtom n m
  | hasJumpDim (p : ℕ) (s : SubTerm m) (r : ℕ) : OAGAtom n m
  | hasQuotDim (p : ℕ) (s : SubTerm m) (k1 k2 r : ℕ) : OAGAtom n m

namespace OAGAtom

def Realize {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) : OAGAtom n m → Prop
  | .eq0 t => LinTerm.eval t xs = 0
  | .lt0 t => 0 < LinTerm.eval t xs
  | .congr t s k p e =>
    let v := LinTerm.eval t xs
    let H := s.eval Hs
    if k = 0 then
      if e = 0 then v ∈ H
      else ∃ h ∈ H, ∃ g : G, v = h + (p ^ e) • g
    else
      ∃ step : G, IsStep H step ∧
        if e = 0 then v - k • step ∈ H
        else ∃ h ∈ H, ∃ g : G, v - k • step = h + (p ^ e) • g
  | .congrPlus t s p e =>
    let v := LinTerm.eval t xs
    let H := s.eval Hs
    ∀ H' : CSub G, H < H' →
      if e = 0 then v ∈ H'
      else ∃ h ∈ H', ∃ g : G, v = h + (p ^ e) • g
  | .congrPlusMod t s p k e =>
    let v := LinTerm.eval t xs
    let H := s.eval Hs
    if e = 0 then True
    else if k = 0 then ∃ h ∈ H, ∃ g : G, v = h + (p ^ e) • g
    else ∃ w : G, (∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k) • g) ∧
      ∃ g : G, v = w + (p ^ e) • g
  | .discPos t s k =>
    let v := LinTerm.eval t xs
    let H := s.eval Hs
    if k = 0 then 0 < v ∧ v ∉ H
    else ∃ step : G, IsStep H step ∧ 0 < v - k • step ∧ v - k • step ∉ H
  | .subLt s1 s2 => s1.eval Hs < s2.eval Hs
  | .subEq s1 s2 => s1.eval Hs = s2.eval Hs
  | .isDisc s => IsDiscreteAt (s.eval Hs)
  | .hasDim p s1 s2 r => HasDimAtLeast p (s1.eval Hs) (s2.eval Hs) r
  | .hasJumpDim p s r => HasJumpDimAtLeast p (s.eval Hs) r
  | .hasQuotDim p s k1 k2 r => HasQuotDimAtLeast p (s.eval Hs) k1 k2 r

def shiftS {n m : ℕ} : OAGAtom n m → OAGAtom n (m + 1)
  | .eq0 t => .eq0 t
  | .lt0 t => .lt0 t
  | .congr t s k p e => .congr t s.shift k p e
  | .congrPlus t s p e => .congrPlus t s.shift p e
  | .congrPlusMod t s p k e => .congrPlusMod t s.shift p k e
  | .discPos t s k => .discPos t s.shift k
  | .subLt s1 s2 => .subLt s1.shift s2.shift
  | .subEq s1 s2 => .subEq s1.shift s2.shift
  | .isDisc s => .isDisc s.shift
  | .hasDim p s1 s2 r => .hasDim p s1.shift s2.shift r
  | .hasJumpDim p s r => .hasJumpDim p s.shift r
  | .hasQuotDim p s k1 k2 r => .hasQuotDim p s.shift k1 k2 r

def shiftG {n m : ℕ} : OAGAtom n m → OAGAtom (n + 1) m
  | .eq0 t => .eq0 t.shift
  | .lt0 t => .lt0 t.shift
  | .congr t s k p e => .congr t.shift s k p e
  | .congrPlus t s p e => .congrPlus t.shift s p e
  | .congrPlusMod t s p k e => .congrPlusMod t.shift s p k e
  | .discPos t s k => .discPos t.shift s k
  | .subLt s1 s2 => .subLt s1 s2
  | .subEq s1 s2 => .subEq s1 s2
  | .isDisc s => .isDisc s
  | .hasDim p s1 s2 r => .hasDim p s1 s2 r
  | .hasJumpDim p s r => .hasJumpDim p s r
  | .hasQuotDim p s k1 k2 r => .hasQuotDim p s k1 k2 r

@[simp] theorem realize_shiftS {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G) (a : OAGAtom n m) :
    (a.shiftS).Realize xs (Fin.cons H0 Hs) ↔ a.Realize xs Hs := by
  cases a <;> simp [shiftS, Realize]

@[simp] theorem realize_shiftG {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (x0 : G) (xs : Fin n → G) (Hs : Fin m → CSub G) (a : OAGAtom n m) :
    (a.shiftG).Realize (Fin.cons x0 xs) Hs ↔ a.Realize xs Hs := by
  cases a <;> simp [shiftG, Realize]

end OAGAtom

/-- Two-sorted OAG formulas (`n` group variables, `m` spine variables). -/
inductive OAGForm : ℕ → ℕ → Type
  | atom {n m : ℕ} (a : OAGAtom n m) : OAGForm n m
  | falsum {n m : ℕ} : OAGForm n m
  | imp {n m : ℕ} (φ ψ : OAGForm n m) : OAGForm n m
  | exG {n m : ℕ} (φ : OAGForm (n + 1) m) : OAGForm n m
  | exS {n m : ℕ} (p : ℕ) (φ : OAGForm n (m + 1)) : OAGForm n m
  | exJ {n m : ℕ} (φ : OAGForm n (m + 1)) : OAGForm n m

namespace OAGForm

def Realize {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    ∀ {n m : ℕ}, (Fin n → G) → (Fin m → CSub G) → OAGForm n m → Prop
  | _, _, xs, Hs, .atom a => a.Realize xs Hs
  | _, _, _, _, .falsum => False
  | _, _, xs, Hs, .imp φ ψ => φ.Realize xs Hs → ψ.Realize xs Hs
  | _, _, xs, Hs, .exG φ => ∃ x : G, φ.Realize (Fin.cons x xs) Hs
  | _, _, xs, Hs, .exS p φ => ∃ H : CSub G, HasJumpDimAtLeast p H 1 ∧ φ.Realize xs (Fin.cons H Hs)
  | _, _, xs, Hs, .exJ φ => ∃ H : CSub G, IsJump H ∧ φ.Realize xs (Fin.cons H Hs)

/-- Propositional combinators. -/
def not {n m : ℕ} (φ : OAGForm n m) : OAGForm n m := .imp φ .falsum
def tru {n m : ℕ} : OAGForm n m := .imp .falsum .falsum
def or {n m : ℕ} (φ ψ : OAGForm n m) : OAGForm n m := .imp (.not φ) ψ
def and {n m : ℕ} (φ ψ : OAGForm n m) : OAGForm n m := .not (.imp φ (.not ψ))
def iff {n m : ℕ} (φ ψ : OAGForm n m) : OAGForm n m := .and (.imp φ ψ) (.imp ψ φ)
def allG {n m : ℕ} (φ : OAGForm (n + 1) m) : OAGForm n m := .not (.exG (.not φ))
def allS {n m : ℕ} (p : ℕ) (φ : OAGForm n (m + 1)) : OAGForm n m := .not (.exS p (.not φ))
def allJ {n m : ℕ} (φ : OAGForm n (m + 1)) : OAGForm n m := .not (.exJ (.not φ))

def bigAnd {n m : ℕ} : List (OAGForm n m) → OAGForm n m
  | [] => .tru
  | φ :: rest => .and φ (bigAnd rest)

def bigOr {n m : ℕ} : List (OAGForm n m) → OAGForm n m
  | [] => .falsum
  | φ :: rest => .or φ (bigOr rest)

@[simp] theorem realize_not {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) (φ : OAGForm n m) :
    (φ.not).Realize xs Hs ↔ ¬ φ.Realize xs Hs := Iff.rfl

@[simp] theorem realize_tru {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) :
    (OAGForm.tru (n := n) (m := m)).Realize xs Hs ↔ True := by simp [tru, Realize]

@[simp] theorem realize_or {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) (φ ψ : OAGForm n m) :
    (φ.or ψ).Realize xs Hs ↔ φ.Realize xs Hs ∨ ψ.Realize xs Hs := by
  simp only [or, not, Realize]; tauto

@[simp] theorem realize_and {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) (φ ψ : OAGForm n m) :
    (φ.and ψ).Realize xs Hs ↔ φ.Realize xs Hs ∧ ψ.Realize xs Hs := by
  simp only [and, not, Realize]; tauto

@[simp] theorem realize_iff {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) (φ ψ : OAGForm n m) :
    (φ.iff ψ).Realize xs Hs ↔ (φ.Realize xs Hs ↔ ψ.Realize xs Hs) := by
  simp only [iff, realize_and, Realize]; tauto

@[simp] theorem realize_allS {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) (p : ℕ) (φ : OAGForm n (m + 1)) :
    (OAGForm.allS p φ).Realize xs Hs ↔
      ∀ H : CSub G, HasJumpDimAtLeast p H 1 → φ.Realize xs (Fin.cons H Hs) := by
  simp only [allS, not, Realize]
  constructor
  · intro h H hH
    by_contra hnot
    exact h ⟨H, hH, fun hφ => hnot hφ⟩
  · rintro h ⟨H, hH, hnot⟩
    exact hnot (h H hH)

@[simp] theorem realize_allJ {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) (φ : OAGForm n (m + 1)) :
    (OAGForm.allJ φ).Realize xs Hs ↔
      ∀ H : CSub G, IsJump H → φ.Realize xs (Fin.cons H Hs) := by
  simp only [allJ, not, Realize]
  constructor
  · intro h H hH
    by_contra hnot
    exact h ⟨H, hH, fun hφ => hnot hφ⟩
  · rintro h ⟨H, hH, hnot⟩
    exact hnot (h H hH)

@[simp] theorem realize_bigAnd {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) :
    ∀ fs : List (OAGForm n m), (bigAnd fs).Realize xs Hs ↔ ∀ φ ∈ fs, φ.Realize xs Hs
  | [] => by simp [bigAnd]
  | φ :: rest => by simp [bigAnd, realize_bigAnd xs Hs rest]

@[simp] theorem realize_bigOr {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) :
    ∀ fs : List (OAGForm n m), (bigOr fs).Realize xs Hs ↔ ∃ φ ∈ fs, φ.Realize xs Hs
  | [] => by simp [bigOr, Realize]
  | φ :: rest => by simp [bigOr, realize_bigOr xs Hs rest]

/-- Check if a formula has no group quantifiers `exG`. -/
def isGroupQF : ∀ {n m : ℕ}, OAGForm n m → Bool
  | _, _, .atom _ => true
  | _, _, .falsum => true
  | _, _, .imp φ ψ => φ.isGroupQF && ψ.isGroupQF
  | _, _, .exG _ => false
  | _, _, .exS _ φ => φ.isGroupQF
  | _, _, .exJ φ => φ.isGroupQF

/-- Shift all spine variables at index `≥ k` by `+1`. -/
def shiftSubAt {m : ℕ} (k : ℕ) : SubTerm m → SubTerm (m + 1)
  | .bot => .bot
  | .top => .top
  | .var i => if h : i.val < k then .var ⟨i.val, by omega⟩ else .var i.succ

def shiftAtomAt {n m : ℕ} (k : ℕ) : OAGAtom n m → OAGAtom n (m + 1)
  | .eq0 t => .eq0 t
  | .lt0 t => .lt0 t
  | .congr t s c p e => .congr t (shiftSubAt k s) c p e
  | .congrPlus t s p e => .congrPlus t (shiftSubAt k s) p e
  | .congrPlusMod t s p k1 e => .congrPlusMod t (shiftSubAt k s) p k1 e
  | .discPos t s c => .discPos t (shiftSubAt k s) c
  | .subLt s1 s2 => .subLt (shiftSubAt k s1) (shiftSubAt k s2)
  | .subEq s1 s2 => .subEq (shiftSubAt k s1) (shiftSubAt k s2)
  | .isDisc s => .isDisc (shiftSubAt k s)
  | .hasDim p s1 s2 r => .hasDim p (shiftSubAt k s1) (shiftSubAt k s2) r
  | .hasJumpDim p s r => .hasJumpDim p (shiftSubAt k s) r
  | .hasQuotDim p s k1 k2 r => .hasQuotDim p (shiftSubAt k s) k1 k2 r

def shiftSAt {n m : ℕ} (k : ℕ) : OAGForm n m → OAGForm n (m + 1)
  | .atom a => .atom (shiftAtomAt k a)
  | .falsum => .falsum
  | .imp φ ψ => .imp (shiftSAt k φ) (shiftSAt k ψ)
  | .exG φ => .exG (shiftSAt k φ)
  | .exS p φ => .exS p (shiftSAt (k + 1) φ)
  | .exJ φ => .exJ (shiftSAt (k + 1) φ)

/-- Shift spine variables by +1 (for inserting a new spine variable at index `0`). -/
def shiftS {n m : ℕ} (φ : OAGForm n m) : OAGForm n (m + 1) := shiftSAt 0 φ

/-- Insert a new element `H0` at position `k` in a `Fin m → α` environment. -/
def insertEnv {α : Type*} {m : ℕ} (k : ℕ) (H0 : α) (Hs : Fin m → α) : Fin (m + 1) → α :=
  fun i =>
    if h1 : i.val < k then
      if h1' : i.val < m then Hs ⟨i.val, h1'⟩ else H0
    else if h2 : i.val = k then H0
    else Hs ⟨i.val - 1, by omega⟩

theorem eval_shiftSubAt {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {m : ℕ} (k : ℕ) (H0 : CSub G) (Hs : Fin m → CSub G) (s : SubTerm m) :
    (shiftSubAt k s).eval (insertEnv k H0 Hs) = s.eval Hs := by
  cases s with
  | bot => rfl
  | top => rfl
  | var i =>
    simp only [shiftSubAt]
    split_ifs with hlt
    · simp only [SubTerm.eval, insertEnv, hlt, i.isLt, ↓reduceDIte]
    · simp only [SubTerm.eval, insertEnv, Fin.val_succ]
      have h1 : ¬ (i.val + 1 < k) := by omega
      have h2 : ¬ (i.val + 1 = k) := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel]

theorem realize_shiftAtomAt {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (k : ℕ) (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G) (a : OAGAtom n m) :
    (shiftAtomAt k a).Realize xs (insertEnv k H0 Hs) ↔ a.Realize xs Hs := by
  cases a <;> simp [shiftAtomAt, OAGAtom.Realize, eval_shiftSubAt]

theorem insertEnv_cons {α : Type*} {m : ℕ} (k : ℕ) (H0 H1 : α) (Hs : Fin m → α) :
    Fin.cons H1 (insertEnv k H0 Hs) = insertEnv (k + 1) H0 (Fin.cons H1 Hs) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [insertEnv]
  · intro j
    simp only [Fin.cons_succ, insertEnv, Fin.val_succ]
    split_ifs <;> try omega
    · rfl
    · rfl
    · rfl
    · have hlt : j.val - 1 < m := by omega
      have hne : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 1)) = (⟨j.val - 1, hlt⟩ : Fin m).succ := by
        ext; simp; omega
      rw [hne, Fin.cons_succ]

theorem realize_shiftSAt {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    ∀ {n m : ℕ} (k : ℕ) (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G) (φ : OAGForm n m),
      (shiftSAt k φ).Realize xs (insertEnv k H0 Hs) ↔ φ.Realize xs Hs
  | _, _, k, xs, H0, Hs, .atom a => realize_shiftAtomAt k xs H0 Hs a
  | _, _, _, _, _, _, .falsum => Iff.rfl
  | _, _, k, xs, H0, Hs, .imp φ ψ => by
    simp only [shiftSAt, Realize, realize_shiftSAt k xs H0 Hs φ, realize_shiftSAt k xs H0 Hs ψ]
  | _, _, k, xs, H0, Hs, .exG φ => by
    simp only [shiftSAt, Realize]
    exact exists_congr fun x => realize_shiftSAt k (Fin.cons x xs) H0 Hs φ
  | _, _, k, xs, H0, Hs, .exS p φ => by
    simp only [shiftSAt, Realize]
    exact exists_congr fun H => and_congr_right fun _ => by
      rw [insertEnv_cons]; exact realize_shiftSAt (k + 1) xs H0 (Fin.cons H Hs) φ
  | _, _, k, xs, H0, Hs, .exJ φ => by
    simp only [shiftSAt, Realize]
    exact exists_congr fun H => and_congr_right fun _ => by
      rw [insertEnv_cons]; exact realize_shiftSAt (k + 1) xs H0 (Fin.cons H Hs) φ

theorem insertEnv_zero {α : Type*} {m : ℕ} (H0 : α) (Hs : Fin m → α) :
    insertEnv 0 H0 Hs = Fin.cons H0 Hs := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [insertEnv]
  · intro j; simp [insertEnv]

@[simp] theorem realize_shiftS {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n m : ℕ} (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G) (φ : OAGForm n m) :
    (φ.shiftS).Realize xs (Fin.cons H0 Hs) ↔ φ.Realize xs Hs := by
  rw [shiftS, ← insertEnv_zero, realize_shiftSAt]

theorem isGroupQF_shiftSAt : ∀ {n m : ℕ} (k : ℕ) (φ : OAGForm n m),
    (shiftSAt k φ).isGroupQF = φ.isGroupQF
  | _, _, _, .atom _ => rfl
  | _, _, _, .falsum => rfl
  | _, _, k, .imp φ ψ => by simp [shiftSAt, isGroupQF, isGroupQF_shiftSAt k φ, isGroupQF_shiftSAt k ψ]
  | _, _, _, .exG _ => rfl
  | _, _, k, .exS _ φ => isGroupQF_shiftSAt (k + 1) φ
  | _, _, k, .exJ φ => isGroupQF_shiftSAt (k + 1) φ

@[simp] theorem isGroupQF_shiftS {n m : ℕ} (φ : OAGForm n m) :
    φ.shiftS.isGroupQF = φ.isGroupQF :=
  isGroupQF_shiftSAt 0 φ

end OAGForm

end OAGSyntax

end FODecide.OrderedAbelianGroups
