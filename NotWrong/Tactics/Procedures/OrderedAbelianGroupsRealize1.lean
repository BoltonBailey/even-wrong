/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsTrans
public import Mathlib.Data.Real.Archimedean

/-!
# Ordered Abelian Groups — Spine Realization (Part 1)

Constructs:
1. `ArchVec`: Archimedean linearly ordered `ℚ`-vector space `Fin K → ℚ` via `ℚ`-linearly
   independent reals `v : Fin K → ℝ`, and local jump subgroups `G_j ⊆ ArchVec`.
2. Dovetailing forest on a countable colored linear order `(S, col)` satisfying
   `spineAxioms P.length E D`, giving pairwise disjoint anchor intervals `(z(κ, m), jAnc(κ, m)]`
   and finite `depth κ` for every generator key `κ`.
3. `RealizeGroup`: subgroup `G_∞` of eventual-equality germs `(ℕ → J → ArchVec K) / ~`,
   with exact tail recurrences, canonical reduced form, and Leading Term Theorem giving
   `LinearOrder` and `IsOrderedAddMonoid` on `G_∞`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

open FODecide.ColoredOrders

/-! ### Section 1: Archimedean `ℚ`-vector space `ArchVec` -/

/-- Cantor's nested-interval argument: no sequence `ℕ → ℝ` is surjective onto `ℝ`. -/
theorem exists_real_not_in_range (f : ℕ → ℝ) : ∃ x : ℝ, ∀ n : ℕ, f n ≠ x := by
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun n p =>
    let d := (p.2 - p.1) / 3
    if f n ≤ p.1 + d then (p.2 - d, p.2) else (p.1, p.1 + d)
  let seq : ℕ → ℝ × ℝ := Nat.rec (0, 1) (fun n p => step n p)
  have hlen : ∀ n, (seq n).2 - (seq n).1 = (1 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      simp only [seq, step]
      split_ifs <;> linarith [pow_succ (1 / 3 : ℝ) n]
  have hlt : ∀ n, (seq n).1 < (seq n).2 := fun n => by
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
    linarith [hlen n]
  have hmono1 : Monotone (fun n => (seq n).1) := monotone_nat_of_le_succ fun n => by
    simp only [seq, step]
    have hpos : (0 : ℝ) < (seq n).2 - (seq n).1 := sub_pos.2 (hlt n)
    split_ifs <;> linarith
  have hanti2 : Antitone (fun n => (seq n).2) := antitone_nat_of_succ_le fun n => by
    simp only [seq, step]
    have hpos : (0 : ℝ) < (seq n).2 - (seq n).1 := sub_pos.2 (hlt n)
    split_ifs <;> linarith
  have hle12 : ∀ m n, (seq m).1 ≤ (seq n).2 := fun m n => by
    rcases le_total m n with h | h
    · exact le_trans (hmono1 h) (le_of_lt (hlt n))
    · exact le_trans (le_of_lt (hlt m)) (hanti2 h)
  let x : ℝ := sSup (Set.range fun n => (seq n).1)
  have hbdd : BddAbove (Set.range fun n => (seq n).1) := ⟨(seq 0).2, by
    rintro _ ⟨n, rfl⟩; exact hle12 n 0⟩
  have hle_x : ∀ n, (seq n).1 ≤ x := fun n => le_csSup hbdd ⟨n, rfl⟩
  have hx_le : ∀ n, x ≤ (seq n).2 := fun n =>
    csSup_le ⟨(seq 0).1, 0, rfl⟩ (by rintro _ ⟨m, rfl⟩; exact hle12 m n)
  refine ⟨x, fun n hfn => ?_⟩
  have hpos : (0 : ℝ) < (seq n).2 - (seq n).1 := sub_pos.2 (hlt n)
  have h1 : (seq (n + 1)).1 ≤ x := hle_x (n + 1)
  have h2 : x ≤ (seq (n + 1)).2 := hx_le (n + 1)
  simp only [seq, step] at h1 h2
  split_ifs at h1 h2 with h
  · linarith
  · linarith

/-- For any `K : ℕ`, there exist `K` real numbers linearly independent over `ℚ`. -/
theorem exists_linIndep_rat_real (K : ℕ) :
    ∃ v : Fin K → ℝ, ∀ c : Fin K → ℚ, (∑ i, (c i : ℝ) * v i) = 0 → ∀ i, c i = 0 := by
  induction K with
  | zero => exact ⟨Fin.elim0, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    have hcnt : Countable (Fin k → ℚ) := inferInstance
    obtain ⟨e, he⟩ := exists_surjective_nat (Fin k → ℚ)
    let f : ℕ → ℝ := fun n => ∑ i, ((e n i : ℚ) : ℝ) * v i
    obtain ⟨x, hx⟩ := exists_real_not_in_range f
    refine ⟨Fin.snoc v x, fun c hsum => ?_⟩
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
    have hclast : c (Fin.last k) = 0 := by
      by_contra hne
      let c' : Fin k → ℚ := fun i => -(c i.castSucc / c (Fin.last k))
      obtain ⟨n, hn⟩ := he c'
      apply hx n
      have hneR : (c (Fin.last k) : ℝ) ≠ 0 := by exact_mod_cast hne
      have h1 : (∑ i : Fin k, (c i.castSucc : ℝ) * v i) = -((c (Fin.last k) : ℝ) * x) :=
        eq_neg_of_add_eq_zero_left hsum
      have h2 : f n = ∑ i : Fin k, -((c i.castSucc : ℝ) / (c (Fin.last k) : ℝ)) * v i := by
        simp only [f, hn, c', Rat.cast_neg, Rat.cast_div]
      rw [h2]
      have h3 : (∑ i : Fin k, -((c i.castSucc : ℝ) / (c (Fin.last k) : ℝ)) * v i) *
          (c (Fin.last k) : ℝ) = -(∑ i : Fin k, (c i.castSucc : ℝ) * v i) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        field_simp [hneR]
      rw [h1, neg_neg] at h3
      exact mul_right_cancel₀ hneR (h3.trans (mul_comm _ _))
    rw [hclast, Rat.cast_zero, zero_mul, add_zero] at hsum
    have hcast : ∀ i : Fin k, c i.castSucc = 0 := hv (fun i => c i.castSucc) hsum
    intro i
    refine Fin.lastCases hclast hcast i

/-- `ArchVec K`: `Fin K → ℚ` equipped with the Archimedean linear order pulled back from `ℝ`. -/
def ArchVec (K : ℕ) := Fin K → ℚ

namespace ArchVec

variable {K : ℕ}

instance : AddCommGroup (ArchVec K) := inferInstanceAs (AddCommGroup (Fin K → ℚ))
instance : Module ℚ (ArchVec K) := inferInstanceAs (Module ℚ (Fin K → ℚ))

/-- A `ℚ`-linearly independent embedding `Φ : ArchVec K → ℝ`. -/
noncomputable def embed (K : ℕ) (c : ArchVec K) : ℝ :=
  ∑ i : Fin K, (c i : ℝ) * (exists_linIndep_rat_real K).choose i

theorem embed_zero (K : ℕ) : embed K 0 = 0 := by
  change ∑ i : Fin K, ((0 : ℚ) : ℝ) * _ = 0; simp

theorem embed_add (K : ℕ) (a b : ArchVec K) :
    embed K (a + b) = embed K a + embed K b := by
  change ∑ i : Fin K, (((a i + b i : ℚ) : ℝ) * _) = _
  simp only [embed, Rat.cast_add, add_mul, Finset.sum_add_distrib]

theorem embed_neg (K : ℕ) (a : ArchVec K) :
    embed K (-a) = -embed K a := by
  change ∑ i : Fin K, (((-a i : ℚ) : ℝ) * _) = _
  simp only [embed, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem embed_smul (K : ℕ) (q : ℚ) (a : ArchVec K) :
    embed K (q • a) = (q : ℝ) * embed K a := by
  change ∑ i : Fin K, (((q * a i : ℚ) : ℝ) * _) = _
  simp only [embed, Rat.cast_mul, mul_assoc, Finset.mul_sum]

theorem embed_nsmul (K : ℕ) (n : ℕ) (a : ArchVec K) :
    embed K (n • a) = (n : ℝ) * embed K a := by
  have h : (n • a : ArchVec K) = (n : ℚ) • a := by
    funext i; change n • a i = (n : ℚ) * a i; simp [nsmul_eq_mul]
  rw [h, embed_smul, Rat.cast_natCast]

theorem embed_injective (K : ℕ) : Function.Injective (embed K) := by
  intro a b hab
  have hsub : embed K (a - b) = 0 := by
    rw [sub_eq_add_neg, embed_add, embed_neg, hab, add_neg_cancel]
  have h0 := (exists_linIndep_rat_real K).choose_spec (a - b) hsub
  funext i; exact sub_eq_zero.1 (h0 i)

noncomputable instance : LinearOrder (ArchVec K) :=
  LinearOrder.lift' (embed K) (embed_injective K)

noncomputable instance : IsOrderedAddMonoid (ArchVec K) where
  add_le_add_left a b hab c := by
    show embed K (a + c) ≤ embed K (b + c)
    rw [embed_add, embed_add]
    have h : embed K a ≤ embed K b := hab
    linarith

theorem lt_iff {a b : ArchVec K} : a < b ↔ embed K a < embed K b := Iff.rfl
theorem le_iff {a b : ArchVec K} : a ≤ b ↔ embed K a ≤ embed K b := Iff.rfl

/-- `ArchVec K` is Archimedean: for `0 < a` and any `b`, `∃ n : ℕ, b < n • a`. -/
theorem archimedean {a b : ArchVec K} (ha : 0 < a) : ∃ n : ℕ, b < n • a := by
  have haR : 0 < embed K a := by rwa [lt_iff, embed_zero] at ha
  obtain ⟨n, hn⟩ := exists_nat_gt (embed K b / embed K a)
  refine ⟨n, ?_⟩
  rw [lt_iff, embed_nsmul]
  exact (div_lt_iff₀ haR).1 hn

/-- Raw unit vector `e_i` (before sign orientation). -/
def unitRaw (i : Fin K) : ArchVec K := fun j => if j = i then 1 else 0

/-- Unit basis vector `e_i` (with positive orientation chosen so `0 < e_i`). -/
noncomputable def unit (i : Fin K) : ArchVec K :=
  if 0 < unitRaw i then unitRaw i else -unitRaw i

theorem unit_pos (i : Fin K) : 0 < unit i := by
  unfold unit
  have hv_ne : unitRaw i ≠ 0 := fun h => by
    have : unitRaw i i = (0 : ArchVec K) i := congrFun h i
    change (if i = i then (1 : ℚ) else 0) = 0 at this
    simp at this
  split_ifs with h
  · exact h
  · have hlt : unitRaw i < 0 := lt_of_le_of_ne (not_lt.1 h) hv_ne
    exact neg_pos.2 hlt

theorem unit_apply_self_abs (i : Fin K) : |unit i i| = 1 := by
  unfold unit
  by_cases h : 0 < unitRaw i
  · simp [h, unitRaw]
  · simp only [h, ↓reduceIte]; change |-unitRaw i i| = 1; simp [unitRaw]

theorem unit_apply_self_den (i : Fin K) : (unit i i).den = 1 := by
  unfold unit
  by_cases h : 0 < unitRaw i
  · simp [h, unitRaw]
  · simp only [h, ↓reduceIte]; change (-unitRaw i i).den = 1; simp [unitRaw]

theorem unit_apply_ne {i j : Fin K} (h : j ≠ i) : unit i j = 0 := by
  unfold unit
  by_cases hpos : 0 < unitRaw i
  · simp [hpos, unitRaw, h]
  · simp only [hpos, ↓reduceIte]; change -unitRaw i j = 0; simp [unitRaw, h]

end ArchVec

/-! ### Section 2: Local Jump Subgroups `G_j ⊆ ArchVec (1 + P.length * D)` -/

/-- Index `0` in `Fin (1 + kP * D)`. -/
def zeroCoord {kP D : ℕ} : Fin (1 + kP * D) := ⟨0, by omega⟩

/-- Coordinate index `1 + pIdx * D + i` inside `Fin (1 + kP * D)`. -/
def coordIdx {kP D : ℕ} (pIdx : Fin kP) (i : Fin D) : Fin (1 + kP * D) :=
  ⟨1 + pIdx.val * D + i.val, by
    have h1 : pIdx.val * D + i.val < kP * D := by
      calc pIdx.val * D + i.val < pIdx.val * D + D := Nat.add_lt_add_left i.isLt _
        _ = (pIdx.val + 1) * D := by ring
        _ ≤ kP * D := Nat.mul_le_mul_right D pIdx.isLt
    omega⟩

theorem coordIdx_ne_zero {kP D : ℕ} (pIdx : Fin kP) (i : Fin D) :
    coordIdx pIdx i ≠ zeroCoord := by
  intro h; have := congrArg Fin.val h; simp [coordIdx, zeroCoord] at this

theorem coordIdx_injective {kP D : ℕ} :
    Function.Injective (fun pi : Fin kP × Fin D => coordIdx pi.1 pi.2) := by
  rintro ⟨p1, i1⟩ ⟨p2, i2⟩ h
  have hv : p1.val * D + i1.val = p2.val * D + i2.val := by
    have := congrArg Fin.val h; simp [coordIdx] at this; omega
  have hp : p1.val = p2.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith [i1.isLt, i2.isLt]
  have hi : i1.val = i2.val := by rw [hp] at hv; omega
  exact Prod.ext (Fin.ext hp) (Fin.ext hi)

/-- Local subgroup `G_j ⊆ ArchVec (1 + P.length * D)` attached to a jump color spec `cs`. -/
def jumpSubgroup (P : List ℕ) (E D : ℕ) (cs : OAGColorSpec) :
    AddSubgroup (ArchVec (1 + P.length * D)) where
  carrier := { v |
    if cs.isDisc then
      (v zeroCoord).den = 1 ∧ ∀ c : Fin (1 + P.length * D), c.val ≠ 0 → v c = 0
    else
      ∀ (pIdx : Fin P.length) (i : Fin D),
        if i.val < cs.getDelta pIdx.val (E - 1) then
          Nat.Coprime (v (coordIdx pIdx i)).den (P[pIdx.val]'pIdx.isLt)
        else
          v (coordIdx pIdx i) = 0 }
  zero_mem' := by
    split_ifs with hd
    · exact ⟨by change (0 : ℚ).den = 1; simp, fun _ _ => rfl⟩
    · intro pIdx i; split_ifs with hi
      · exact Nat.coprime_one_left _
      · rfl
  add_mem' := by
    intro a b ha hb
    split_ifs with hd
    · simp only [hd, ↓reduceIte] at ha hb
      refine ⟨?_, fun c hc => by change a c + b c = 0; rw [ha.2 c hc, hb.2 c hc, add_zero]⟩
      have ha_int : ∃ m : ℤ, a zeroCoord = m := ⟨(a zeroCoord).num, by
        rw [← Rat.num_div_den (a zeroCoord), ha.1]; simp⟩
      have hb_int : ∃ n : ℤ, b zeroCoord = n := ⟨(b zeroCoord).num, by
        rw [← Rat.num_div_den (b zeroCoord), hb.1]; simp⟩
      rcases ha_int with ⟨m, hm⟩; rcases hb_int with ⟨n, hn⟩
      change (a zeroCoord + b zeroCoord).den = 1
      rw [hm, hn, ← Int.cast_add]; simp
    · simp only [hd, ↓reduceIte] at ha hb
      intro pIdx i; split_ifs with hi
      · have h1 := ha pIdx i; have h2 := hb pIdx i
        simp only [hi, ↓reduceIte] at h1 h2
        exact (h1.mul_left h2).coprime_dvd_left (Rat.add_den_dvd _ _)
      · have h1 := ha pIdx i; have h2 := hb pIdx i
        simp only [hi, ↓reduceIte] at h1 h2
        change a (coordIdx pIdx i) + b (coordIdx pIdx i) = 0
        rw [h1, h2, add_zero]
  neg_mem' := by
    intro a ha
    split_ifs with hd
    · simp only [hd, ↓reduceIte] at ha
      refine ⟨?_, fun c hc => by change -a c = 0; rw [ha.2 c hc, neg_zero]⟩
      change (-a zeroCoord).den = 1
      simpa using ha.1
    · simp only [hd, ↓reduceIte] at ha
      intro pIdx i; split_ifs with hi
      · have h1 := ha pIdx i; simp only [hi, ↓reduceIte] at h1
        change Nat.Coprime (-a (coordIdx pIdx i)).den _
        simpa using h1
      · have h1 := ha pIdx i; simp only [hi, ↓reduceIte] at h1
        change -a (coordIdx pIdx i) = 0; rw [h1, neg_zero]

theorem unit_zero_mem_jumpSubgroup (P : List ℕ) (E D : ℕ) (cs : OAGColorSpec) :
    ArchVec.unit (zeroCoord (kP := P.length) (D := D)) ∈ jumpSubgroup P E D cs := by
  change (if cs.isDisc then _ else _)
  split_ifs with hd
  · refine ⟨ArchVec.unit_apply_self_den _, fun c hc => ArchVec.unit_apply_ne (fun h => hc (congrArg Fin.val h))⟩
  · intro pIdx i
    have h0 : ArchVec.unit (zeroCoord (kP := P.length) (D := D)) (coordIdx pIdx i) = 0 :=
      ArchVec.unit_apply_ne (coordIdx_ne_zero (kP := P.length) (D := D) pIdx i)
    rw [h0]; split_ifs
    · exact Nat.coprime_one_left _
    · rfl

theorem unit_coord_mem_jumpSubgroup {P : List ℕ} {E D : ℕ} {cs : OAGColorSpec}
    (hnd : cs.isDisc = false) (pIdx : Fin P.length) (i : Fin D)
    (hi : i.val < cs.getDelta pIdx.val (E - 1)) :
    ArchVec.unit (coordIdx pIdx i) ∈ jumpSubgroup P E D cs := by
  change (if cs.isDisc then _ else _)
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  intro qIdx j
  by_cases hEq : coordIdx qIdx j = coordIdx pIdx i
  · have hpi := coordIdx_injective (kP := P.length) (D := D) (a₁ := (qIdx, j)) (a₂ := (pIdx, i)) hEq
    have hq : qIdx = pIdx := congrArg Prod.fst hpi
    have hj : j = i := congrArg Prod.snd hpi
    subst hq hj
    simp only [hi, ↓reduceIte]
    rw [ArchVec.unit_apply_self_den]; exact Nat.coprime_one_left _
  · rw [ArchVec.unit_apply_ne hEq]
    split_ifs
    · exact Nat.coprime_one_left _
    · rfl

/-- Standard `p`-local basis element `baseElem` in `jumpSubgroup P E D cs` (not divisible by `p`!). -/
noncomputable def jumpBaseElem {P : List ℕ} {E D : ℕ} (cs : OAGColorSpec)
    (pIdx : Fin P.length) (hD : 1 ≤ D) : ArchVec (1 + P.length * D) :=
  if cs.isDisc then ArchVec.unit zeroCoord
  else ArchVec.unit (coordIdx pIdx ⟨0, hD⟩)

theorem jumpBaseElem_mem {P : List ℕ} {E D : ℕ} {cs : OAGColorSpec}
    (pIdx : Fin P.length) (hD : 1 ≤ D)
    (hpos : cs.isDisc = true ∨ 1 ≤ cs.getDelta pIdx.val (E - 1)) :
    jumpBaseElem (P := P) (E := E) (D := D) cs pIdx hD ∈ jumpSubgroup P E D cs := by
  unfold jumpBaseElem
  cases hd : cs.isDisc with
  | true => simp only [↓reduceIte]; exact unit_zero_mem_jumpSubgroup P E D cs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : 1 ≤ cs.getDelta pIdx.val (E - 1) := hpos.resolve_left (by simp [hd])
    exact unit_coord_mem_jumpSubgroup hd pIdx ⟨0, hD⟩ (by dsimp only; omega)

/-- `jumpBaseElem` is NOT in `p • jumpSubgroup P E D cs` for prime `p = P[pIdx]`. -/
theorem jumpBaseElem_not_mem_nsmul {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D : ℕ} {cs : OAGColorSpec} (pIdx : Fin P.length) (hD : 1 ≤ D)
    (hpos : cs.isDisc = true ∨ 1 ≤ cs.getDelta pIdx.val (E - 1)) :
    ∀ w ∈ jumpSubgroup P E D cs,
      jumpBaseElem (P := P) (E := E) (D := D) cs pIdx hD ≠ (P[pIdx.val]'pIdx.isLt) • w := by
  have hp : (P[pIdx.val]'pIdx.isLt).Prime := hP _ (List.getElem_mem pIdx.isLt)
  intro w hw heq
  unfold jumpBaseElem at heq
  cases hd : cs.isDisc with
  | true =>
    simp only [hd, ↓reduceIte] at heq
    have hw' : (w zeroCoord).den = 1 ∧ ∀ c : Fin (1 + P.length * D), c.val ≠ 0 → w c = 0 := by
      simpa [jumpSubgroup, hd] using hw
    have hc0 : ArchVec.unit (zeroCoord (kP := P.length) (D := D)) zeroCoord =
        ((P[pIdx.val]'pIdx.isLt) • w) zeroCoord :=
      congrFun heq zeroCoord
    have habs : |ArchVec.unit (zeroCoord (kP := P.length) (D := D)) zeroCoord| = 1 :=
      ArchVec.unit_apply_self_abs _
    have hw_int : ∃ m : ℤ, w zeroCoord = m := ⟨(w zeroCoord).num, by
      rw [← Rat.num_div_den (w zeroCoord), hw'.1]; simp⟩
    rcases hw_int with ⟨m, hm⟩
    have hc0' : ArchVec.unit (zeroCoord (kP := P.length) (D := D)) zeroCoord =
        ((P[pIdx.val]'pIdx.isLt : ℕ) : ℚ) * (m : ℚ) := by
      rw [hc0]; change (P[pIdx.val]'pIdx.isLt) • w zeroCoord = _; rw [hm, nsmul_eq_mul]
    rw [hc0'] at habs
    have h1 : ((P[pIdx.val]'pIdx.isLt : ℕ) : ℚ) * (m : ℚ) = ((P[pIdx.val]'pIdx.isLt * m : ℤ) : ℚ) := by
      push_cast; ring
    rw [h1, ← Int.cast_abs (R := ℚ)] at habs
    have hint : |(P[pIdx.val]'pIdx.isLt : ℤ) * m| = 1 := by exact_mod_cast habs
    have hdvd : (P[pIdx.val]'pIdx.isLt : ℤ) ∣ 1 := by
      rw [← hint]; exact (dvd_abs _ _).2 (dvd_mul_right _ _)
    have hdvdN : P[pIdx.val]'pIdx.isLt ∣ 1 := Int.ofNat_dvd.1 (by simpa using hdvd)
    exact hp.not_dvd_one hdvdN
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at heq
    have h1 : 1 ≤ cs.getDelta pIdx.val (E - 1) := hpos.resolve_left (by simp [hd])
    have hw0 : Nat.Coprime (w (coordIdx pIdx ⟨0, hD⟩)).den (P[pIdx.val]'pIdx.isLt) := by
      have h := hw
      change (if cs.isDisc then _ else _) at h
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      have h' := h pIdx ⟨0, hD⟩
      have hlt0 : (⟨0, hD⟩ : Fin D).val < cs.getDelta pIdx.val (E - 1) := by dsimp only; omega
      simpa [hlt0] using h'
    have hc : ArchVec.unit (coordIdx pIdx ⟨0, hD⟩) (coordIdx pIdx ⟨0, hD⟩) =
        ((P[pIdx.val]'pIdx.isLt) • w) (coordIdx pIdx ⟨0, hD⟩) :=
      congrFun heq (coordIdx pIdx ⟨0, hD⟩)
    have habs := ArchVec.unit_apply_self_abs (coordIdx pIdx ⟨0, hD⟩)
    rw [hc] at habs
    set q : ℚ := w (coordIdx pIdx ⟨0, hD⟩)
    have hq_eq : |((P[pIdx.val]'pIdx.isLt : ℕ) : ℚ) * q| = 1 := by
      change |(P[pIdx.val]'pIdx.isLt) • q| = 1 at habs
      simpa [nsmul_eq_mul] using habs
    have hnum_den : (P[pIdx.val]'pIdx.isLt : ℤ) * q.num = q.den ∨
        (P[pIdx.val]'pIdx.isLt : ℤ) * q.num = -(q.den : ℤ) := by
      have hmul : ((P[pIdx.val]'pIdx.isLt : ℕ) : ℚ) * q = 1 ∨
          ((P[pIdx.val]'pIdx.isLt : ℕ) : ℚ) * q = -1 := eq_or_eq_neg_of_abs_eq hq_eq
      rcases hmul with h | h
      · left
        have h' : ((P[pIdx.val]'pIdx.isLt : ℕ) : ℚ) * (q.num : ℚ) = (q.den : ℚ) := by
          have := congrArg (· * (q.den : ℚ)) h
          rw [mul_assoc, Rat.mul_den_eq_num, one_mul] at this; exact this
        exact_mod_cast h'
      · right
        have h' : ((P[pIdx.val]'pIdx.isLt : ℕ) : ℚ) * (q.num : ℚ) = -(q.den : ℚ) := by
          have := congrArg (· * (q.den : ℚ)) h
          rw [mul_assoc, Rat.mul_den_eq_num, neg_one_mul] at this; exact this
        exact_mod_cast h'
    have hdvd : (P[pIdx.val]'pIdx.isLt : ℤ) ∣ (q.den : ℤ) := by
      rcases hnum_den with h | h
      · exact ⟨q.num, h.symm⟩
      · exact ⟨-q.num, by linarith⟩
    have hdvdN : P[pIdx.val]'pIdx.isLt ∣ q.den := Int.ofNat_dvd.1 (by simpa using hdvd)
    exact hp.not_dvd_one (hw0.symm ▸ Nat.dvd_gcd (dvd_refl _) hdvdN)

/-! ### Section 3: Countable Dovetailing Forest on `(S, col)` -/

section Forest

variable {P : List ℕ} {E D : ℕ}
variable {S : Type} [LinearOrder S] [Countable S]

/-- Extract the `OAGColorSpec` of a point `x : S`. -/
def ptSpec (col : S → Fin (numColors P.length E D)) (x : S) : OAGColorSpec :=
  colorSpecAt P.length E D (col x)

/-- Jump points of `(S, col)`. -/
def JumpPt (col : S → Fin (numColors P.length E D)) : Type :=
  { x : S // (ptSpec (P := P) (E := E) (D := D) col x).isJump = true }

/-- Limit-point generator keys `(x, pIdx, k, i)` with `¬ isJump x` and `i < δ pIdx k x`. -/
def GenKey (col : S → Fin (numColors P.length E D)) : Type :=
  { t : S × Fin P.length × Fin E × Fin D //
    (ptSpec (P := P) (E := E) (D := D) col t.1).isJump = false ∧
    t.2.2.2.val < (ptSpec (P := P) (E := E) (D := D) col t.1).getDelta t.2.1.val t.2.2.1.val }

/-- Unpack the 4 spine axioms from `(spineAxioms P.length E D).Realize col Fin.elim0`. -/
structure SpineAxiomFacts (col : S → Fin (numColors P.length E D)) : Prop where
  ex_jump : ∃ x : S, (ptSpec (P := P) (E := E) (D := D) col x).isJump = true
  jump_between : ∀ x y : S, x < y →
    ∃ z : S, (ptSpec (P := P) (E := E) (D := D) col z).isJump = true ∧ x ≤ z ∧ z < y
  no_max_nonjump : ∀ x : S, (ptSpec (P := P) (E := E) (D := D) col x).isJump = false →
    ∃ y : S, x < y
  limit_approx : ∀ (x : S) (pIdx : Fin P.length) (k : Fin E),
    (ptSpec (P := P) (E := E) (D := D) col x).isJump = false →
    k.val + 1 < E →
    1 ≤ (ptSpec (P := P) (E := E) (D := D) col x).getDelta pIdx.val k.val →
    ∀ y : S, x < y →
      ∃ z : S, x < z ∧ z < y ∧
        ∃ k' : Fin E, 1 ≤ (ptSpec (P := P) (E := E) (D := D) col z).getDelta pIdx.val k'.val

theorem spineAxiomFacts_of_realize {col : S → Fin (numColors P.length E D)}
    (hax : (spineAxioms P.length E D).Realize col Fin.elim0) :
    SpineAxiomFacts (P := P) (E := E) (D := D) col := by
  unfold spineAxioms at hax; dsimp only at hax
  rw [COFormExt.realize_bigAnd] at hax
  have h1 := hax _ (List.mem_append_left _ List.mem_cons_self)
  have h2 := hax _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h5b := hax _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hnonJ_empty_imp : (colorsWhere P.length E D fun cs => !cs.isJump).isEmpty = true →
      ∀ x : S, (ptSpec (P := P) (E := E) (D := D) col x).isJump = true := by
    intro hemp x
    by_contra hnj
    have hfalse : (ptSpec (P := P) (E := E) (D := D) col x).isJump = false := by
      cases h : (ptSpec (P := P) (E := E) (D := D) col x).isJump <;> simp_all
    have hmem : col x ∈ colorsWhere P.length E D (fun cs => !cs.isJump) := by
      rw [mem_colorsWhere_iff]; simp [ptSpec] at hfalse; simp [hfalse]
    rw [List.isEmpty_iff] at hemp; rw [hemp] at hmem; simp at hmem
  constructor
  · simp only [COForm.Realize, COFormExt.realize_colIn, mem_colorsWhere_iff] at h1
    exact h1
  · intro x y hxy
    by_cases hemp : (colorsWhere P.length E D fun cs => !cs.isJump).isEmpty = true
    · exact ⟨x, hnonJ_empty_imp hemp x, le_refl x, hxy⟩
    · simp only [hemp] at h2
      have h2' := (COFormExt.realize_all col Fin.elim0 _).1 h2 x
      have h2'' := (COFormExt.realize_all col _ _).1 h2' y
      simp only [COForm.Realize, COFormExt.realize_and, COFormExt.realize_or,
        COFormExt.realize_colIn, mem_colorsWhere_iff] at h2''
      have hxy' : Fin.snoc (α := fun _ => S) (Fin.snoc (α := fun _ => S) Fin.elim0 x) y 0 <
          Fin.snoc (α := fun _ => S) (Fin.snoc (α := fun _ => S) Fin.elim0 x) y 1 := by
        simpa [Fin.snoc] using hxy
      obtain ⟨z, hzJ, hxz, hzy⟩ := h2'' hxy'
      refine ⟨z, by simpa [ptSpec, Fin.snoc] using hzJ, ?_, ?_⟩
      · rcases hxz with heq | hlt
        · exact le_of_eq (by simpa [Fin.snoc] using heq)
        · exact le_of_lt (by simpa [Fin.snoc] using hlt)
      · simpa [Fin.snoc] using hzy
  · intro x hnj
    by_cases hemp : (colorsWhere P.length E D fun cs => !cs.isJump).isEmpty = true
    · have := hnonJ_empty_imp hemp x; rw [hnj] at this; simp at this
    · simp only [hemp] at h5b
      have h5bx := (COFormExt.realize_all col Fin.elim0 _).1 h5b x
      simp only [COForm.Realize, COFormExt.realize_colIn, mem_colorsWhere_iff] at h5bx
      obtain ⟨y, hxy⟩ := h5bx (by simp [ptSpec] at hnj; simp [Fin.snoc, hnj])
      exact ⟨y, by simpa [Fin.snoc] using hxy⟩
  · intro x pIdx k hnj hk hdel y hxy
    have hEgt : ¬ E ≤ 1 := by omega
    have h6p := hax _ (List.mem_append_right _ (by
      simp only [hEgt, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨pIdx.val, pIdx.isLt, rfl⟩))
    have h6px := (COFormExt.realize_all col Fin.elim0 _).1 h6p x
    simp only [COForm.Realize, COFormExt.realize_colIn, mem_colorsWhere_iff] at h6px
    have hx_cond : (!(colorSpecAt P.length E D (col (Fin.snoc (α := fun _ => S) Fin.elim0 x 0))).isJump &&
        (List.range (E - 1)).any (fun k' =>
          decide (1 ≤ (colorSpecAt P.length E D (col (Fin.snoc (α := fun _ => S) Fin.elim0 x 0))).getDelta pIdx.val k'))) = true := by
      simp only [Fin.snoc, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hnj, List.any_eq_true.2 ⟨k.val, List.mem_range.2 (by omega), decide_eq_true hdel⟩⟩
    have h6px' := h6px (by simpa using hx_cond)
    have h6pxy := (COFormExt.realize_all col _ _).1 h6px' y
    simp only [COForm.Realize, COFormExt.realize_and, COFormExt.realize_colIn, mem_colorsWhere_iff] at h6pxy
    obtain ⟨z, hxz, hzy, hz_any⟩ := h6pxy (by simpa [Fin.snoc] using hxy)
    simp only [Fin.snoc, List.any_eq_true] at hz_any
    obtain ⟨k', hk'_mem, hk'_del⟩ := hz_any
    refine ⟨z, by simpa [Fin.snoc] using hxz,
      by simpa [Fin.snoc] using hzy,
      ⟨k', List.mem_range.1 hk'_mem⟩, of_decide_eq_true hk'_del⟩

omit [Countable S] in
/-- Strict jump between any two elements `x < y` when `¬ isJump x` (since `x ≤ z` and `z ≠ x`). -/
theorem SpineAxiomFacts.strict_jump_between {col : S → Fin (numColors P.length E D)}
    (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col)
    {x y : S} (hnj : (ptSpec (P := P) (E := E) (D := D) col x).isJump = false) (hxy : x < y) :
    ∃ z : S, (ptSpec (P := P) (E := E) (D := D) col z).isJump = true ∧ x < z ∧ z < y := by
  obtain ⟨z, hzJ, hxz, hzy⟩ := hf.jump_between x y hxy
  have hne : x ≠ z := fun h => by rw [← h, hnj] at hzJ; simp at hzJ
  exact ⟨z, hzJ, lt_of_le_of_ne hxz hne, hzy⟩

/-- Package of dovetailing forest data on `(S, col)` satisfying `SpineAxiomFacts`. -/
structure ForestData (P : List ℕ) (E D : ℕ) (S : Type) [LinearOrder S]
    (col : S → Fin (numColors P.length E D)) where
  /-- Target node `z(κ, m) > κ.1` for each key `κ` and `m : ℕ`. -/
  z : GenKey (P := P) (E := E) (D := D) col → ℕ → S
  /-- Anchor jump `jAnc(κ, m) ∈ J` with `z(κ, m) ≤ jAnc(κ, m)` (equal if `isJump (z(κ, m))`,
      strictly greater if `¬ isJump (z(κ, m))`). -/
  jAnc : GenKey (P := P) (E := E) (D := D) col → ℕ → JumpPt (P := P) (E := E) (D := D) col
  /-- Child key when `¬ isJump (z(κ, m))`. -/
  childK : GenKey (P := P) (E := E) (D := D) col → ℕ → Fin E
  /-- Strict step index `stepIdx κ m : ℕ` (injective in `(κ, m)`!). -/
  stepIdx : GenKey (P := P) (E := E) (D := D) col → ℕ → ℕ
  /-- Depth `depth κ : ℕ` from a root in the forest. -/
  depth : GenKey (P := P) (E := E) (D := D) col → ℕ
  /-- Key-level properties. -/
  stepIdx_inj : ∀ κ1 m1 κ2 m2, stepIdx κ1 m1 = stepIdx κ2 m2 → κ1 = κ2 ∧ m1 = m2
  stepIdx_mono_m : ∀ κ m1 m2, m1 < m2 → stepIdx κ m1 < stepIdx κ m2
  z_gt : ∀ κ m, κ.1.1 < z κ m
  z_le_jAnc : ∀ κ m, z κ m ≤ (jAnc κ m).1
  z_eq_jAnc_of_jump : ∀ κ m,
    (ptSpec (P := P) (E := E) (D := D) col (z κ m)).isJump = true → z κ m = (jAnc κ m).1
  z_lt_jAnc_of_not_jump : ∀ κ m,
    (ptSpec (P := P) (E := E) (D := D) col (z κ m)).isJump = false → z κ m < (jAnc κ m).1
  z_isJump_of_top : ∀ κ m, κ.1.2.2.1.val + 1 = E →
    (ptSpec (P := P) (E := E) (D := D) col (z κ m)).isJump = true
  z_delta_pos : ∀ κ m, κ.1.2.2.1.val + 1 < E →
    1 ≤ (ptSpec (P := P) (E := E) (D := D) col (z κ m)).getDelta κ.1.2.1.val (childK κ m).val
  /-- Cofinality: for every `y > κ.1.1`, `jAnc κ m < y` for all sufficiently large `m`. -/
  cofinal : ∀ κ (y : S), κ.1.1 < y → ∃ M : ℕ, ∀ m ≥ M, (jAnc κ m).1 < y
  /-- Strict ordering by `stepIdx` for pairs sharing the same lower bound, and global disjointness
      of intervals `[z(κ, m), jAnc(κ, m)]`! -/
  disjoint_intervals : ∀ κ1 m1 κ2 m2, (κ1 ≠ κ2 ∨ m1 ≠ m2) →
    (stepIdx κ1 m1 < stepIdx κ2 m2 →
      κ2.1.1 < z κ1 m1 → (jAnc κ2 m2).1 < z κ1 m1)
  disjoint_intervals_same_or_above : ∀ κ1 m1 κ2 m2, (κ1 ≠ κ2 ∨ m1 ≠ m2) →
    (stepIdx κ1 m1 < stepIdx κ2 m2 →
      κ2.1.1 < (jAnc κ1 m1).1 → (jAnc κ2 m2).1 < (jAnc κ1 m1).1)
  /-- Child key has strictly larger `stepIdx` and `depth = depth κ + 1`. -/
  child_step_gt : ∀ κ m (hnj : (ptSpec (P := P) (E := E) (D := D) col (z κ m)).isJump = false)
    (hD : 1 ≤ D) (hdel : 1 ≤ (ptSpec (P := P) (E := E) (D := D) col (z κ m)).getDelta κ.1.2.1.val (childK κ m).val)
    (m' : ℕ),
    let κ' : GenKey (P := P) (E := E) (D := D) col :=
      ⟨(z κ m, κ.1.2.1, childK κ m, ⟨0, hD⟩), hnj, by dsimp only; omega⟩
    stepIdx κ m < stepIdx κ' m'
  child_depth : ∀ κ m (hnj : (ptSpec (P := P) (E := E) (D := D) col (z κ m)).isJump = false)
    (hD : 1 ≤ D) (hdel : 1 ≤ (ptSpec (P := P) (E := E) (D := D) col (z κ m)).getDelta κ.1.2.1.val (childK κ m).val),
    let κ' : GenKey (P := P) (E := E) (D := D) col :=
      ⟨(z κ m, κ.1.2.1, childK κ m, ⟨0, hD⟩), hnj, by dsimp only; omega⟩
    depth κ' = depth κ + 1

theorem mul_add_eq_imp {a b c d M : ℕ} (hb : b < M) (hd : d < M)
    (h : a * M + b = c * M + d) : a = c ∧ b = d := by
  have hac : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (a + 1) * M ≤ c * M := Nat.mul_le_mul_right M hlt
      nlinarith
    · have : (c + 1) * M ≤ a * M := Nat.mul_le_mul_right M hlt
      nlinarith
  exact ⟨hac, by rw [hac] at h; omega⟩

/-- Helper: given `x` with `¬ isJump x` and any finite set `U : Finset S`, pick `y > x` strictly
    below all `u ∈ U` with `x < u`. -/
theorem exists_below_finset {P : List ℕ} {E D : ℕ} {S : Type} [LinearOrder S]
    {col : S → Fin (numColors P.length E D)}
    (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col)
    (x : S) (hnj : (ptSpec (P := P) (E := E) (D := D) col x).isJump = false)
    (U : Finset S) : ∃ y : S, x < y ∧ ∀ u ∈ U, x < u → y < u := by
  classical
  let Uabove := U.filter (fun u => x < u)
  by_cases hne : Uabove.Nonempty
  · let m := Uabove.min' hne
    have hm_gt : x < m := (Finset.mem_filter.1 (Finset.min'_mem Uabove hne)).2
    obtain ⟨j, _, hxj, hjm⟩ := hf.strict_jump_between hnj hm_gt
    refine ⟨j, hxj, fun u hu hxu => lt_of_lt_of_le hjm (Finset.min'_le Uabove u (Finset.mem_filter.2 ⟨hu, hxu⟩))⟩
  · obtain ⟨y, hxy⟩ := hf.no_max_nonjump x hnj
    exact ⟨y, hxy, fun u hu hxu => absurd ⟨u, Finset.mem_filter.2 ⟨hu, hxu⟩⟩ hne⟩

/-- One step of the dovetailing recursion. -/
noncomputable def forestStepF {P : List ℕ} {E D : ℕ} (hE : 1 ≤ E)
    {S : Type} [LinearOrder S] {col : S → Fin (numColors P.length E D)}
    (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col)
    (enumS : ℕ → S)
    (decodeStep : ℕ → Option (GenKey (P := P) (E := E) (D := D) col × ℕ))
    (t : ℕ)
    (ih : (s : ℕ) → s < t → Option (S × JumpPt (P := P) (E := E) (D := D) col × Fin E)) :
    Option (S × JumpPt (P := P) (E := E) (D := D) col × Fin E) := by
  classical
  exact match decodeStep t with
  | none => none
  | some (κ, _) =>
    let prevPts : Finset S :=
      (Finset.range (t + 1)).image enumS ∪
      (Finset.range t).biUnion (fun s =>
        if hs : s < t then
          match ih s hs with
          | none => ∅
          | some (z', j', _) => {z', j'.1}
        else ∅)
    let x := κ.1.1
    let pIdx := κ.1.2.1
    let k := κ.1.2.2.1
    let hi : S := (exists_below_finset hf x κ.2.1 prevPts).choose
    have hhi_gt : x < hi := (exists_below_finset hf x κ.2.1 prevPts).choose_spec.1
    if hk : k.val + 1 = E then
      let hJ := hf.strict_jump_between κ.2.1 hhi_gt
      let z0 : S := hJ.choose
      some (z0, ⟨z0, hJ.choose_spec.1⟩, ⟨0, hE⟩)
    else
      have hk_lt : k.val + 1 < E := by have := k.isLt; omega
      have hdel1 : 1 ≤ (ptSpec (P := P) (E := E) (D := D) col x).getDelta pIdx.val k.val :=
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) κ.2.2)
      let hA := hf.limit_approx x pIdx k κ.2.1 hk_lt hdel1 hi hhi_gt
      let z0 : S := hA.choose
      let k' : Fin E := hA.choose_spec.2.2.choose
      if hzJ : (ptSpec (P := P) (E := E) (D := D) col z0).isJump = true then
        some (z0, ⟨z0, hzJ⟩, k')
      else
        have hznj : (ptSpec (P := P) (E := E) (D := D) col z0).isJump = false := by
          cases h : (ptSpec (P := P) (E := E) (D := D) col z0).isJump
          · rfl
          · exact absurd h hzJ
        let hJ2 := hf.strict_jump_between hznj hA.choose_spec.2.1
        some (z0, ⟨hJ2.choose, hJ2.choose_spec.1⟩, k')

/-- Construct `ForestData` on any countable `(S, col)` satisfying `SpineAxiomFacts`! -/
noncomputable def buildForestData {P : List ℕ} {E D : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D)
    {S : Type} [LinearOrder S] [Countable S]
    {col : S → Fin (numColors P.length E D)}
    (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col) :
    ForestData P E D S col := by
  classical
  haveI : Nonempty S := ⟨hf.ex_jump.choose⟩
  let enumS : ℕ → S := (exists_surjective_nat S).choose
  have henumS : Function.Surjective enumS := (exists_surjective_nat S).choose_spec
  let minIdx : S → ℕ := fun x => Nat.find (henumS x)
  have hminIdx_spec : ∀ x, enumS (minIdx x) = x := fun x => Nat.find_spec (henumS x)
  let B : ℕ := P.length * E * D + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  let keyCode : GenKey (P := P) (E := E) (D := D) col → ℕ := fun κ =>
    (minIdx κ.1.1 + 2) * B + (κ.1.2.1.val * E * D + κ.1.2.2.1.val * D + κ.1.2.2.2.val)
  have hkeyCode_ge : ∀ κ, minIdx κ.1.1 + 2 ≤ keyCode κ := fun κ => by
    have h1 : (minIdx κ.1.1 + 2) * 1 ≤ (minIdx κ.1.1 + 2) * B := Nat.mul_le_mul_left _ hB_pos
    change minIdx κ.1.1 + 2 ≤ (minIdx κ.1.1 + 2) * B + _
    omega
  have hkeyCode_inj : Function.Injective keyCode := by
    intro κ1 κ2 heq
    have h1' : κ1.1.2.2.1.val * D + κ1.1.2.2.2.val < E * D := by
      calc κ1.1.2.2.1.val * D + κ1.1.2.2.2.val
          < κ1.1.2.2.1.val * D + D := Nat.add_lt_add_left κ1.1.2.2.2.isLt _
        _ = (κ1.1.2.2.1.val + 1) * D := by ring
        _ ≤ E * D := Nat.mul_le_mul_right D κ1.1.2.2.1.isLt
    have h2' : κ2.1.2.2.1.val * D + κ2.1.2.2.2.val < E * D := by
      calc κ2.1.2.2.1.val * D + κ2.1.2.2.2.val
          < κ2.1.2.2.1.val * D + D := Nat.add_lt_add_left κ2.1.2.2.2.isLt _
        _ = (κ2.1.2.2.1.val + 1) * D := by ring
        _ ≤ E * D := Nat.mul_le_mul_right D κ2.1.2.2.1.isLt
    have hrem1 : κ1.1.2.1.val * E * D + κ1.1.2.2.1.val * D + κ1.1.2.2.2.val < B := by
      have : κ1.1.2.1.val * E * D + (κ1.1.2.2.1.val * D + κ1.1.2.2.2.val) < P.length * E * D := by
        calc κ1.1.2.1.val * E * D + (κ1.1.2.2.1.val * D + κ1.1.2.2.2.val)
            < κ1.1.2.1.val * E * D + E * D := Nat.add_lt_add_left h1' _
          _ = (κ1.1.2.1.val + 1) * (E * D) := by ring
          _ ≤ P.length * (E * D) := Nat.mul_le_mul_right (E * D) κ1.1.2.1.isLt
          _ = P.length * E * D := by ring
      omega
    have hrem2 : κ2.1.2.1.val * E * D + κ2.1.2.2.1.val * D + κ2.1.2.2.2.val < B := by
      have : κ2.1.2.1.val * E * D + (κ2.1.2.2.1.val * D + κ2.1.2.2.2.val) < P.length * E * D := by
        calc κ2.1.2.1.val * E * D + (κ2.1.2.2.1.val * D + κ2.1.2.2.2.val)
            < κ2.1.2.1.val * E * D + E * D := Nat.add_lt_add_left h2' _
          _ = (κ2.1.2.1.val + 1) * (E * D) := by ring
          _ ≤ P.length * (E * D) := Nat.mul_le_mul_right (E * D) κ2.1.2.1.isLt
          _ = P.length * E * D := by ring
      omega
    obtain ⟨hmin2, hrem⟩ := mul_add_eq_imp hrem1 hrem2 heq
    have hmin : minIdx κ1.1.1 = minIdx κ2.1.1 := by omega
    have hx : κ1.1.1 = κ2.1.1 := by rw [← hminIdx_spec κ1.1.1, hmin, hminIdx_spec κ2.1.1]
    have hrem_assoc : κ1.1.2.1.val * (E * D) + (κ1.1.2.2.1.val * D + κ1.1.2.2.2.val) =
        κ2.1.2.1.val * (E * D) + (κ2.1.2.2.1.val * D + κ2.1.2.2.2.val) := by linarith
    obtain ⟨hp1, hrem'⟩ := mul_add_eq_imp h1' h2' hrem_assoc
    obtain ⟨hk1, hi1⟩ := mul_add_eq_imp κ1.1.2.2.2.isLt κ2.1.2.2.2.isLt hrem'
    apply Subtype.ext
    exact Prod.ext hx (Prod.ext (Fin.ext hp1) (Prod.ext (Fin.ext hk1) (Fin.ext hi1)))
  let stepIdx : GenKey (P := P) (E := E) (D := D) col → ℕ → ℕ := fun κ m => Nat.pair (keyCode κ) m
  have hstepIdx_inj : ∀ κ1 m1 κ2 m2, stepIdx κ1 m1 = stepIdx κ2 m2 → κ1 = κ2 ∧ m1 = m2 := by
    intro κ1 m1 κ2 m2 heq
    have hp := Nat.pair_eq_pair.1 heq
    exact ⟨hkeyCode_inj hp.1, hp.2⟩
  let decodeStep : ℕ → Option (GenKey (P := P) (E := E) (D := D) col × ℕ) := fun t =>
    if h : ∃ κ, keyCode κ = (Nat.unpair t).1 then some (h.choose, (Nat.unpair t).2) else none
  have hdecode_stepIdx : ∀ κ m, decodeStep (stepIdx κ m) = some (κ, m) := by
    intro κ m
    simp only [decodeStep, stepIdx, Nat.unpair_pair]
    have hex : ∃ κ', keyCode κ' = keyCode κ := ⟨κ, rfl⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
    exact hkeyCode_inj hex.choose_spec
  let stepVal : ℕ → Option (S × JumpPt (P := P) (E := E) (D := D) col × Fin E) :=
    Nat.lt_wfRel.wf.fix (forestStepF hE hf enumS decodeStep)
  have hstepVal_spec : ∀ t κ m, decodeStep t = some (κ, m) →
      ∃ z0 j0 k',
        stepVal t = some (z0, j0, k') ∧
        κ.1.1 < z0 ∧ z0 ≤ j0.1 ∧
        ((ptSpec (P := P) (E := E) (D := D) col z0).isJump = true → z0 = j0.1) ∧
        ((ptSpec (P := P) (E := E) (D := D) col z0).isJump = false → z0 < j0.1) ∧
        (κ.1.2.2.1.val + 1 = E → (ptSpec (P := P) (E := E) (D := D) col z0).isJump = true) ∧
        (κ.1.2.2.1.val + 1 < E → 1 ≤ (ptSpec (P := P) (E := E) (D := D) col z0).getDelta κ.1.2.1.val k'.val) ∧
        (∀ i ≤ t, κ.1.1 < enumS i → j0.1 < enumS i) ∧
        (∀ s < t, ∀ z' j' k'', stepVal s = some (z', j', k'') →
          (κ.1.1 < z' → j0.1 < z') ∧ (κ.1.1 < j'.1 → j0.1 < j'.1)) := by
    intro t κ m hdec
    have hunf : stepVal t = forestStepF hE hf enumS decodeStep t (fun s _ => stepVal s) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf (forestStepF hE hf enumS decodeStep) t
    unfold forestStepF at hunf
    rw [hdec] at hunf
    dsimp only at hunf
    set prevPts : Finset S :=
      (Finset.range (t + 1)).image enumS ∪
      (Finset.range t).biUnion (fun s =>
        if _ : s < t then
          match stepVal s with
          | none => ∅
          | some (z', j', _) => {z', j'.1}
        else ∅)
    set hi : S := (exists_below_finset hf κ.1.1 κ.2.1 prevPts).choose
    have hhi_gt : κ.1.1 < hi := (exists_below_finset hf κ.1.1 κ.2.1 prevPts).choose_spec.1
    have hhi_lt : ∀ u ∈ prevPts, κ.1.1 < u → hi < u :=
      (exists_below_finset hf κ.1.1 κ.2.1 prevPts).choose_spec.2
    have hbelow_of_lt_hi : ∀ a : S, a < hi →
        (∀ i ≤ t, κ.1.1 < enumS i → a < enumS i) ∧
        (∀ s < t, ∀ z' j' k'', stepVal s = some (z', j', k'') →
          (κ.1.1 < z' → a < z') ∧ (κ.1.1 < j'.1 → a < j'.1)) := by
      intro a ha
      refine ⟨fun i hi_le hlt => lt_trans ha (hhi_lt _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)) hlt),
        fun s hs z' j' k'' hvs => ⟨fun hlt => lt_trans ha (hhi_lt _ (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, by simp [hs, hvs]⟩)) hlt),
          fun hlt => lt_trans ha (hhi_lt _ (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, by simp [hs, hvs]⟩)) hlt)⟩⟩
    split_ifs at hunf with hk hzJ
    · set hJ := hf.strict_jump_between κ.2.1 hhi_gt
      have hspec := hJ.choose_spec
      refine ⟨hJ.choose, ⟨hJ.choose, hspec.1⟩, ⟨0, hE⟩, hunf,
        hspec.2.1, le_refl _, fun _ => rfl, fun hnj => by rw [hspec.1] at hnj; simp at hnj,
        fun _ => hspec.1, fun hlt => by omega, ?_, ?_⟩
      · exact (hbelow_of_lt_hi hJ.choose hspec.2.2).1
      · exact (hbelow_of_lt_hi hJ.choose hspec.2.2).2
    · have hk_lt : κ.1.2.2.1.val + 1 < E := by have := κ.1.2.2.1.isLt; omega
      have hdel1 : 1 ≤ (ptSpec (P := P) (E := E) (D := D) col κ.1.1).getDelta κ.1.2.1.val κ.1.2.2.1.val := by
        have := κ.2.2; omega
      set hA := hf.limit_approx κ.1.1 κ.1.2.1 κ.1.2.2.1 κ.2.1 hk_lt hdel1 hi hhi_gt
      have hAspec := hA.choose_spec
      set k' := hAspec.2.2.choose
      refine ⟨hA.choose, ⟨hA.choose, hzJ⟩, k', hunf,
        hAspec.1, le_refl _, fun _ => rfl, fun hnj => by rw [hzJ] at hnj; simp at hnj,
        fun h => absurd h hk, fun _ => hAspec.2.2.choose_spec, ?_, ?_⟩
      · exact (hbelow_of_lt_hi hA.choose hAspec.2.1).1
      · exact (hbelow_of_lt_hi hA.choose hAspec.2.1).2
    · have hk_lt : κ.1.2.2.1.val + 1 < E := by have := κ.1.2.2.1.isLt; omega
      have hdel1 : 1 ≤ (ptSpec (P := P) (E := E) (D := D) col κ.1.1).getDelta κ.1.2.1.val κ.1.2.2.1.val := by
        have := κ.2.2; omega
      set hA := hf.limit_approx κ.1.1 κ.1.2.1 κ.1.2.2.1 κ.2.1 hk_lt hdel1 hi hhi_gt
      have hAspec := hA.choose_spec
      set k' := hAspec.2.2.choose
      have hznj : (ptSpec (P := P) (E := E) (D := D) col hA.choose).isJump = false := by
        cases h : (ptSpec (P := P) (E := E) (D := D) col hA.choose).isJump
        · rfl
        · exact absurd h hzJ
      set hJ2 := hf.strict_jump_between hznj hAspec.2.1
      have hJ2spec := hJ2.choose_spec
      refine ⟨hA.choose, ⟨hJ2.choose, hJ2spec.1⟩, k', hunf,
        hAspec.1, le_of_lt hJ2spec.2.1, fun h => absurd h hzJ, fun _ => hJ2spec.2.1,
        fun h => absurd h hk, fun _ => hAspec.2.2.choose_spec, ?_, ?_⟩
      · exact (hbelow_of_lt_hi hJ2.choose hJ2spec.2.2).1
      · exact (hbelow_of_lt_hi hJ2.choose hJ2spec.2.2).2
  -- Extract `z`, `jAnc`, `childK`
  let zFun : GenKey (P := P) (E := E) (D := D) col → ℕ → S := fun κ m =>
    (hstepVal_spec (stepIdx κ m) κ m (hdecode_stepIdx κ m)).choose
  let jAncFun : GenKey (P := P) (E := E) (D := D) col → ℕ → JumpPt (P := P) (E := E) (D := D) col := fun κ m =>
    (hstepVal_spec (stepIdx κ m) κ m (hdecode_stepIdx κ m)).choose_spec.choose
  let childKFun : GenKey (P := P) (E := E) (D := D) col → ℕ → Fin E := fun κ m =>
    (hstepVal_spec (stepIdx κ m) κ m (hdecode_stepIdx κ m)).choose_spec.choose_spec.choose
  have hspec : ∀ κ m,
      stepVal (stepIdx κ m) = some (zFun κ m, jAncFun κ m, childKFun κ m) ∧
      κ.1.1 < zFun κ m ∧ zFun κ m ≤ (jAncFun κ m).1 ∧
      ((ptSpec (P := P) (E := E) (D := D) col (zFun κ m)).isJump = true → zFun κ m = (jAncFun κ m).1) ∧
      ((ptSpec (P := P) (E := E) (D := D) col (zFun κ m)).isJump = false → zFun κ m < (jAncFun κ m).1) ∧
      (κ.1.2.2.1.val + 1 = E → (ptSpec (P := P) (E := E) (D := D) col (zFun κ m)).isJump = true) ∧
      (κ.1.2.2.1.val + 1 < E → 1 ≤ (ptSpec (P := P) (E := E) (D := D) col (zFun κ m)).getDelta κ.1.2.1.val (childKFun κ m).val) ∧
      (∀ i ≤ stepIdx κ m, κ.1.1 < enumS i → (jAncFun κ m).1 < enumS i) ∧
      (∀ s < stepIdx κ m, ∀ z' j' k'', stepVal s = some (z', j', k'') →
        (κ.1.1 < z' → (jAncFun κ m).1 < z') ∧ (κ.1.1 < j'.1 → (jAncFun κ m).1 < j'.1)) :=
    fun κ m => (hstepVal_spec (stepIdx κ m) κ m (hdecode_stepIdx κ m)).choose_spec.choose_spec.choose_spec
  -- Key lemma: `minIdx (zFun κ m) > stepIdx κ m`!
  have hminIdx_z_gt : ∀ κ m, stepIdx κ m < minIdx (zFun κ m) := by
    intro κ m
    by_contra hle; push Not at hle
    have hlt := (hspec κ m).2.2.2.2.2.2.2.1 (minIdx (zFun κ m)) hle (by rw [hminIdx_spec]; exact (hspec κ m).2.1)
    rw [hminIdx_spec] at hlt
    exact not_lt_of_ge (hspec κ m).2.2.1 hlt
  -- Key lemma: `keyCode κ' > stepIdx κ m` for any child key `κ'` at `zFun κ m`!
  have hchild_code_gt : ∀ κ m (κ' : GenKey (P := P) (E := E) (D := D) col),
      κ'.1.1 = zFun κ m → stepIdx κ m < keyCode κ' := by
    intro κ m κ' hEq
    have h1 := hminIdx_z_gt κ m
    have h2 := hkeyCode_ge κ'
    rw [hEq] at h2; omega
  -- Key lemma: `stepIdx κ m < stepIdx κ' m'` for any child key `κ'` at `zFun κ m`!
  have hchild_step_gt : ∀ κ m (κ' : GenKey (P := P) (E := E) (D := D) col) (m' : ℕ),
      κ'.1.1 = zFun κ m → stepIdx κ m < stepIdx κ' m' := by
    intro κ m κ' m' hEq
    have h1 := hchild_code_gt κ m κ' hEq
    have h2 : keyCode κ' ≤ Nat.pair (keyCode κ') m' := Nat.left_le_pair _ _
    exact lt_of_lt_of_le h1 h2
  -- Uniqueness of parent: `zFun` is injective in `(κ, m)`!
  have hz_inj : ∀ κ1 m1 κ2 m2, zFun κ1 m1 = zFun κ2 m2 → κ1 = κ2 ∧ m1 = m2 := by
    intro κ1 m1 κ2 m2 hEq
    by_contra hne
    have hne_step : stepIdx κ1 m1 ≠ stepIdx κ2 m2 := fun h => hne (hstepIdx_inj κ1 m1 κ2 m2 h)
    rcases lt_or_gt_of_ne hne_step with hlt | hlt
    · have h2 := ((hspec κ2 m2).2.2.2.2.2.2.2.2 (stepIdx κ1 m1) hlt _ _ _ (hspec κ1 m1).1).1
        (by rw [hEq]; exact (hspec κ2 m2).2.1)
      have := lt_of_le_of_lt (hspec κ2 m2).2.2.1 h2
      rw [hEq] at this; exact lt_irrefl _ this
    · have h1 := ((hspec κ1 m1).2.2.2.2.2.2.2.2 (stepIdx κ2 m2) hlt _ _ _ (hspec κ2 m2).1).1
        (by rw [← hEq]; exact (hspec κ1 m1).2.1)
      have := lt_of_le_of_lt (hspec κ1 m1).2.2.1 h1
      rw [hEq] at this; exact lt_irrefl _ this
  -- Define `depth κ` by well-founded recursion on `keyCode κ`!
  let depthF : (c : ℕ) → ((c' : ℕ) → c' < c → ℕ) → ℕ := fun c ih =>
    if h : ∃ κ : GenKey (P := P) (E := E) (D := D) col, keyCode κ = c ∧
        ∃ (κp : GenKey (P := P) (E := E) (D := D) col) (mp : ℕ),
          κ.1.1 = zFun κp mp ∧ κ.1.2.1 = κp.1.2.1 ∧ κ.1.2.2.1 = childKFun κp mp ∧ κ.1.2.2.2.val = 0 then
      let κp := h.choose_spec.2.choose
      have hlt : keyCode κp < c := by
        have h1 : keyCode κp ≤ stepIdx κp (h.choose_spec.2.choose_spec.choose) := Nat.left_le_pair _ _
        have h2 := hchild_code_gt κp (h.choose_spec.2.choose_spec.choose) h.choose h.choose_spec.2.choose_spec.choose_spec.1
        have h3 : keyCode h.choose = c := h.choose_spec.1
        omega
      ih (keyCode κp) hlt + 1
    else 0
  let depthOfCode : ℕ → ℕ := Nat.lt_wfRel.wf.fix depthF
  let depthFun : GenKey (P := P) (E := E) (D := D) col → ℕ := fun κ => depthOfCode (keyCode κ)
  have hchild_depth : ∀ κ m (hnj : (ptSpec (P := P) (E := E) (D := D) col (zFun κ m)).isJump = false)
      (hdel : 1 ≤ (ptSpec (P := P) (E := E) (D := D) col (zFun κ m)).getDelta κ.1.2.1.val (childKFun κ m).val),
      let κ' : GenKey (P := P) (E := E) (D := D) col :=
        ⟨(zFun κ m, κ.1.2.1, childKFun κ m, ⟨0, hD⟩), hnj, by dsimp only; omega⟩
      depthFun κ' = depthFun κ + 1 := by
    intro κ m hnj hdel
    dsimp only [depthFun]
    set κ' : GenKey (P := P) (E := E) (D := D) col :=
      ⟨(zFun κ m, κ.1.2.1, childKFun κ m, ⟨0, hD⟩), hnj, by dsimp only; omega⟩
    have hunf : depthOfCode (keyCode κ') = depthF (keyCode κ') (fun c' _ => depthOfCode c') :=
      WellFounded.fix_eq Nat.lt_wfRel.wf depthF (keyCode κ')
    rw [hunf]; dsimp only [depthF]
    have hex : ∃ κ0 : GenKey (P := P) (E := E) (D := D) col, keyCode κ0 = keyCode κ' ∧
        ∃ (κp : GenKey (P := P) (E := E) (D := D) col) (mp : ℕ),
          κ0.1.1 = zFun κp mp ∧ κ0.1.2.1 = κp.1.2.1 ∧ κ0.1.2.2.1 = childKFun κp mp ∧ κ0.1.2.2.2.val = 0 :=
      ⟨κ', rfl, κ, m, rfl, rfl, rfl, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hκ0 : hex.choose = κ' := hkeyCode_inj hex.choose_spec.1
    have hzeq : zFun κ m = zFun hex.choose_spec.2.choose hex.choose_spec.2.choose_spec.choose := by
      have h1 : hex.choose.1.1 = zFun hex.choose_spec.2.choose hex.choose_spec.2.choose_spec.choose :=
        hex.choose_spec.2.choose_spec.choose_spec.1
      exact (congrArg (fun a : GenKey (P := P) (E := E) (D := D) col => a.1.1) hκ0).symm.trans h1
    have hκp : hex.choose_spec.2.choose = κ := (hz_inj _ _ _ _ hzeq).1.symm
    exact congrArg (fun a => depthOfCode (keyCode a) + 1) hκp
  exact
    { z := zFun
      jAnc := jAncFun
      childK := childKFun
      stepIdx := stepIdx
      depth := depthFun
      stepIdx_inj := hstepIdx_inj
      stepIdx_mono_m := fun κ m1 m2 hlt => Nat.pair_lt_pair_right (keyCode κ) hlt
      z_gt := fun κ m => (hspec κ m).2.1
      z_le_jAnc := fun κ m => (hspec κ m).2.2.1
      z_eq_jAnc_of_jump := fun κ m => (hspec κ m).2.2.2.1
      z_lt_jAnc_of_not_jump := fun κ m => (hspec κ m).2.2.2.2.1
      z_isJump_of_top := fun κ m => (hspec κ m).2.2.2.2.2.1
      z_delta_pos := fun κ m => (hspec κ m).2.2.2.2.2.2.1
      cofinal := fun κ y hxy => by
        refine ⟨minIdx y, fun m hm => ?_⟩
        have hle : minIdx y ≤ stepIdx κ m := le_trans hm (Nat.right_le_pair _ _)
        have := (hspec κ m).2.2.2.2.2.2.2.1 (minIdx y) hle (by rwa [hminIdx_spec])
        rwa [hminIdx_spec] at this
      disjoint_intervals := fun κ1 m1 κ2 m2 _ hlt hgt =>
        ((hspec κ2 m2).2.2.2.2.2.2.2.2 (stepIdx κ1 m1) hlt _ _ _ (hspec κ1 m1).1).1 hgt
      disjoint_intervals_same_or_above := fun κ1 m1 κ2 m2 _ hlt hgt =>
        ((hspec κ2 m2).2.2.2.2.2.2.2.2 (stepIdx κ1 m1) hlt _ _ _ (hspec κ1 m1).1).2 hgt
      child_step_gt := fun κ m hnj _ hdel m' => hchild_step_gt κ m _ m' rfl
      child_depth := fun κ m hnj _ hdel => hchild_depth κ m hnj hdel }

end Forest

end FODecide.OrderedAbelianGroups

