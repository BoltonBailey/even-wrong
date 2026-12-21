module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsQE
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Limit-Point `PlusSub` Congruence Systems and `elimOneG`

This file extends the mixed-exponent congruence system solver of `OrderedAbelianGroupsQE.lean`
to handle limit-point `PlusSub p k H + p^e • G` constraints (via a 1D `𝔽_p`-subspace chain
solver `ChainSubSat`), and then implements computable single-variable and full group quantifier
elimination (`elimOneG`, `elimAllG`) for `OAGForm`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

section PlusSubAlgebra

private theorem exists_ne_map_eq_of_card_lt' {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (h : Fintype.card β < Fintype.card α) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  have h1 : (Finset.univ : Finset β).card < (Finset.univ : Finset α).card := h
  obtain ⟨a, _, b, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to h1 (fun _ _ => Finset.mem_univ _)
  exact ⟨a, b, hne, heq⟩

private theorem addSubgroup_sum_mem {G ι : Type*} [AddCommGroup G] (A : AddSubgroup G)
    (s : Finset ι) (f : ι → G) (hf : ∀ i ∈ s, f i ∈ A) : s.sum f ∈ A := by
  induction s using Finset.cons_induction with
  | empty => simp [A.zero_mem]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact A.add_mem (hf a (Finset.mem_cons_self a s)) (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The `AddSubgroup G` of elements `v` that lie in `H' + p^k • G` for all `H' > H`
    (when `k ≥ 1`), and `⊤` when `k = 0`. -/
def PlusSub (p : ℕ) : ℕ → CSub G → AddSubgroup G
  | 0, _ => ⊤
  | k + 1, H =>
    { carrier := { v | ∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, v = h + (p ^ (k + 1)) • g }
      zero_mem' := fun H' _ => ⟨0, H'.zero_mem, 0, by simp⟩
      add_mem' := by
        intro a b ha hb H' hH'
        obtain ⟨ha1, hha1, ga, rfl⟩ := ha H' hH'
        obtain ⟨hb1, hhb1, gb, rfl⟩ := hb H' hH'
        exact ⟨ha1 + hb1, H'.add_mem hha1 hhb1, ga + gb, by rw [smul_add]; abel⟩
      neg_mem' := by
        intro a ha H' hH'
        obtain ⟨ha1, hha1, ga, rfl⟩ := ha H' hH'
        exact ⟨-ha1, H'.neg_mem hha1, -ga, by rw [smul_neg]; abel⟩ }

theorem mem_PlusSub_succ {p k : ℕ} {H : CSub G} {v : G} :
    v ∈ PlusSub p (k + 1) H ↔
    ∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, v = h + (p ^ (k + 1)) • g :=
  Iff.rfl

theorem PlusSub_anti {p : ℕ} {H : CSub G} {k1 k2 : ℕ} (hle : k1 ≤ k2) :
    PlusSub p k2 H ≤ PlusSub p k1 H := by
  cases k1 with
  | zero => intro _ _; trivial
  | succ k1' =>
    cases k2 with
    | zero => omega
    | succ k2' =>
      intro v hv H' hH'
      obtain ⟨h, hh, g, rfl⟩ := hv H' hH'
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨h, hh, (p ^ d) • g, ?_⟩
      rw [← mul_smul, ← pow_add, ← hd]

theorem CSub_le_PlusSub {p k : ℕ} (H : CSub G) : H.toAddSubgroup ≤ PlusSub p k H := by
  cases k with
  | zero => intro _ _; trivial
  | succ k' =>
    intro v hv H' hH'
    exact ⟨v, le_of_lt hH' v hv, 0, by simp⟩

theorem psmul_mem_PlusSub {p k : ℕ} (H : CSub G) (g : G) :
    (p ^ k) • g ∈ PlusSub p k H := by
  cases k with
  | zero => trivial
  | succ k' =>
    intro H' _
    exact ⟨0, H'.zero_mem, g, by simp⟩

/-- Fundamental divisibility identity for `PlusSub`:
    for `p` prime and `e ≤ k`,
    `v ∈ PlusSub p k H ∧ v ∈ H + p^e • G ↔ ∃ h ∈ H, ∃ z ∈ PlusSub p (k - e) H, v = h + p^e • z`. -/
theorem mem_PlusSub_inter_psmul {p k e : ℕ} (hp : p.Prime) (hek : e ≤ k) (H : CSub G) (v : G) :
    (v ∈ PlusSub p k H ∧ ∃ h ∈ H, ∃ g : G, v = h + (p ^ e) • g) ↔
    ∃ h ∈ H, ∃ z ∈ PlusSub p (k - e) H, v = h + (p ^ e) • z := by
  constructor
  · rintro ⟨hv, h, hh, g, rfl⟩
    refine ⟨h, hh, g, ?_, rfl⟩
    cases hke : k - e with
    | zero => trivial
    | succ d =>
      have hk_eq : k = e + (d + 1) := by omega
      intro H' hH'
      have hv' : h + (p ^ e) • g ∈ PlusSub p (e + (d + 1)) H := hk_eq ▸ hv
      obtain ⟨h', hh', g', heq⟩ := hv' H' hH'
      have hsub : (p ^ e) • (g - (p ^ (d + 1)) • g') = h' - h := by
        rw [smul_sub, ← mul_smul, ← pow_add]
        have h1 : (p ^ e) • g = h' + (p ^ (e + (d + 1))) • g' - h := by
          have := congrArg (· - h) heq
          rwa [add_sub_cancel_left] at this
        rw [h1]; abel
      have hmem : (p ^ e) • (g - (p ^ (d + 1)) • g') ∈ H' := by
        rw [hsub]
        exact H'.sub_mem hh' (le_of_lt hH' h hh)
      have hmem' : g - (p ^ (d + 1)) • g' ∈ H' :=
        H'.mem_of_nsmul_mem' (Nat.one_le_pow e p hp.pos) hmem
      exact ⟨g - (p ^ (d + 1)) • g', hmem', g', by abel⟩
  · rintro ⟨h, hh, z, hz, rfl⟩
    refine ⟨?_, h, hh, z, rfl⟩
    cases hk : k with
    | zero => trivial
    | succ k' =>
      intro H' hH'
      by_cases hlt : e < k' + 1
      · have hsub_eq : k' + 1 - e = (k' - e) + 1 := by omega
        have hz' : z ∈ PlusSub p ((k' - e) + 1) H := by rwa [hk, hsub_eq] at hz
        obtain ⟨h', hh', g', rfl⟩ := hz' H' hH'
        refine ⟨h + (p ^ e) • h', H'.add_mem (le_of_lt hH' h hh) (H'.nsmul_mem hh' _), g', ?_⟩
        rw [smul_add, ← mul_smul, ← pow_add, show e + (k' - e + 1) = k' + 1 by omega]; abel
      · have heq_ek : e = k' + 1 := by omega
        rw [heq_ek]
        exact ⟨h, le_of_lt hH' h hh, z, rfl⟩

/-- `HasSubDim p A B r`: `dim_{𝔽_p}(B / A) ≥ r` for `AddSubgroup G`s `A ≤ B` with `p • G ≤ A`. -/
def HasSubDim (p : ℕ) (A B : AddSubgroup G) (r : ℕ) : Prop :=
  ∃ u : Fin r → G,
    (∀ i, u i ∈ B) ∧
    ∀ c : Fin r → ℕ, (∀ i, c i < p) → (∃ i, c i ≠ 0) →
      (Finset.univ.sum fun i => c i • u i) ∉ A

theorem hasSubDim_mono {p : ℕ} {A B : AddSubgroup G} {r1 r2 : ℕ} (hle : r1 ≤ r2)
    (h : HasSubDim p A B r2) : HasSubDim p A B r1 := by
  obtain ⟨u, huB, hind⟩ := h
  refine ⟨fun i => u ⟨i.val, by omega⟩, fun i => huB _, fun c hcp ⟨j, hj⟩ hmem => ?_⟩
  let c' : Fin r2 → ℕ := fun i => if hi : i.val < r1 then c ⟨i.val, hi⟩ else 0
  have hc'p : ∀ i, c' i < p := fun i => by
    dsimp only [c']; split_ifs with hi
    · exact hcp ⟨i.val, hi⟩
    · have := hcp j; omega
  have hc'ne : ∃ i, c' i ≠ 0 := ⟨⟨j.val, by omega⟩, by simp [c', j.isLt, hj]⟩
  apply hind c' hc'p hc'ne
  have hsum : (Finset.univ.sum fun i : Fin r2 => c' i • u i) =
      (Finset.univ.sum fun i : Fin r1 => c i • u ⟨i.val, by omega⟩) := by
    have hsplit : (Finset.univ : Finset (Fin r2)) =
        (Finset.univ.filter fun i : Fin r2 => i.val < r1) ∪
        (Finset.univ.filter fun i : Fin r2 => ¬ i.val < r1) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em _
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
    have hzero : (Finset.univ.filter fun i : Fin r2 => ¬ i.val < r1).sum (fun i => c' i • u i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ i.val < r1 := (Finset.mem_filter.1 hi).2
        simp [c', hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    · intro a ha; have hlt : a.val < r1 := (Finset.mem_filter.1 ha).2; simp [c', hlt]
  rwa [hsum]

/-- Linear combinations of `u : Fin r → G` produce `p^r` pairwise `A`-incongruent elements of `B`. -/
theorem exists_incongr_of_hasSubDim {p r : ℕ} (hp : p.Prime) {A B : AddSubgroup G}
    (hpA : ∀ g : G, p • g ∈ A) (hdim : HasSubDim p A B r) :
    ∃ f : (Fin r → Fin p) → G,
      (∀ c, f c ∈ B) ∧
      ∀ c1 c2, c1 ≠ c2 → f c1 - f c2 ∉ A := by
  obtain ⟨u, huB, hind⟩ := hdim
  refine ⟨fun c => Finset.univ.sum fun i => (c i).val • u i,
    fun c => addSubgroup_sum_mem B _ _ fun i _ => B.nsmul_mem (huB i) _,
    fun c1 c2 hne hmem => ?_⟩
  have hex_ne : ∃ i, c1 i ≠ c2 i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let d : Fin r → ℕ := fun i =>
    if (c2 i).val ≤ (c1 i).val then (c1 i).val - (c2 i).val
    else p + (c1 i).val - (c2 i).val
  have hdp : ∀ i, d i < p := fun i => by
    dsimp only [d]; split_ifs
    · have := (c1 i).isLt; omega
    · have := (c1 i).isLt; have := (c2 i).isLt; omega
  have hdne : ∃ i, d i ≠ 0 := by
    obtain ⟨i, hi⟩ := hex_ne
    refine ⟨i, ?_⟩
    dsimp only [d]; split_ifs with hle
    · have : (c1 i).val ≠ (c2 i).val := fun h => hi (Fin.ext h)
      omega
    · have := (c2 i).isLt; omega
  have hdiff : (Finset.univ.sum fun i => d i • u i) -
      ((Finset.univ.sum fun i => (c1 i).val • u i) -
       (Finset.univ.sum fun i => (c2 i).val • u i)) ∈ A := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine addSubgroup_sum_mem A _ _ fun i _ => ?_
    dsimp only [d]; split_ifs with hle
    · have heq : ((c1 i).val - (c2 i).val) • u i - ((c1 i).val • u i - (c2 i).val • u i) = 0 := by
        have h1 : (c1 i).val • u i = ((c1 i).val - (c2 i).val) • u i + (c2 i).val • u i := by
          rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [h1]; abel
      rw [heq]; exact A.zero_mem
    · have heq : (p + (c1 i).val - (c2 i).val) • u i - ((c1 i).val • u i - (c2 i).val • u i) =
          p • u i := by
        have hle' : (c2 i).val ≤ p + (c1 i).val := by have := (c2 i).isLt; omega
        have h1 : (p + (c1 i).val) • u i = (p + (c1 i).val - (c2 i).val) • u i + (c2 i).val • u i := by
          rw [← add_nsmul, Nat.sub_add_cancel hle']
        rw [add_nsmul] at h1
        have h2 : (p + (c1 i).val - (c2 i).val) • u i = p • u i + (c1 i).val • u i - (c2 i).val • u i := by
          rw [h1]; abel
        rw [h2]; abel
      rw [heq]; exact hpA (u i)
  have hmem_d : (Finset.univ.sum fun i => d i • u i) ∈ A := by
    have := A.add_mem hdiff hmem
    simpa using this
  exact hind d hdp hdne hmem_d

/-- Pigeonhole for `HasSubDim`: if `¬ HasSubDim p A B r` (`A ≤ B`, `p • G ≤ A`), then
    every list of `p^r` elements of `B` contains two congruent mod `A` — equivalently,
    for any `rs : List G`, if `rs` does NOT cover `B` mod `A` and `HasSubDim` fails for
    `minDimFor p 1 rs.length`, then wait — we want the exact avoidance iff!
    Even better: `∃ w ∈ B, ∀ r ∈ rs, w - r ∉ A` iff `HasSubDim p A B (minDimFor p 1 rs.length)`
    when `rs` are pairwise `A`-incongruent elements of `B`! -/
theorem exists_avoid_sub_cosets_of_hasSubDim {p : ℕ} (hp : p.Prime) {A B : AddSubgroup G}
    (hpA : ∀ g : G, p • g ∈ A) (rs : List G)
    (hdim : HasSubDim p A B (minDimFor p 1 rs.length)) :
    ∃ w ∈ B, ∀ r ∈ rs, w - r ∉ A := by
  have hlt : rs.length < p ^ (1 * minDimFor p 1 rs.length) :=
    (minDimFor_spec hp.two_le (le_refl 1)).1
  obtain ⟨f, hfB, hfincongr⟩ := exists_incongr_of_hasSubDim hp hpA hdim
  by_contra hall; push Not at hall
  have hex : ∀ c : Fin (minDimFor p 1 rs.length) → Fin p,
      ∃ j : Fin rs.length, f c - rs[j.val] ∈ A := by
    intro c
    obtain ⟨r, hr_mem, hr_hit⟩ := hall (f c) (hfB c)
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hr_mem
    exact ⟨⟨j, hj_lt⟩, hr_hit⟩
  choose idx hidx using hex
  have hcard : Fintype.card (Fin rs.length) <
      Fintype.card (Fin (minDimFor p 1 rs.length) → Fin p) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    simpa [one_mul] using hlt
  obtain ⟨c1, c2, hne, heq_idx⟩ := exists_ne_map_eq_of_card_lt' idx hcard
  have h1 := hidx c1
  have h2 := hidx c2
  rw [heq_idx] at h1
  have hsub : f c1 - f c2 ∈ A := by
    have := A.sub_mem h1 h2
    simpa [sub_sub_sub_cancel_right] using this
  exact hfincongr c1 c2 hne hsub

/-- Conversely, if `w ∈ B` avoids a pairwise `A`-incongruent list `rs` of elements of `B`,
    then `HasSubDim p A B (minDimFor p 1 rs.length)`. -/
theorem hasSubDim_of_exists_avoid_sub_cosets {p : ℕ} (hp : p.Prime) {A B : AddSubgroup G}
    (hAB : A ≤ B) (hpA : ∀ g : G, p • g ∈ A)
    (rs : List G) (hrsB : ∀ r ∈ rs, r ∈ B)
    (hpw : rs.Pairwise fun x y => x - y ∉ A)
    (havoid : ∃ w ∈ B, ∀ r ∈ rs, w - r ∉ A) :
    HasSubDim p A B (minDimFor p 1 rs.length) := by
  by_contra hnot
  obtain ⟨w, hwB, hw_av⟩ := havoid
  -- Wait: by maximal `𝔽_p`-independent subset of `B / A` of size `d < minDimFor p 1 rs.length`:
  -- every element of `B` is in `A + span(u_0, ..., u_{d-1})`, which has only `p^d ≤ rs.length` cosets!
  -- Since `w :: rs` has `rs.length + 1` pairwise `A`-incongruent elements of `B`, pigeonhole gives a contradiction!
  let m := minDimFor p 1 rs.length
  have hge_dim : ∃ d < m, HasSubDim p A B d ∧ ¬ HasSubDim p A B (d + 1) := by
    have h0 : HasSubDim p A B 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
    suffices ∀ k, HasSubDim p A B k → ¬ HasSubDim p A B m →
        ∃ d, k ≤ d ∧ d < m ∧ HasSubDim p A B d ∧ ¬ HasSubDim p A B (d + 1) by
      obtain ⟨d, _, hlt, hd, hnd⟩ := this 0 h0 hnot
      exact ⟨d, hlt, hd, hnd⟩
    intro k hk hnm
    induction hdiff : m - k generalizing k with
    | zero =>
      exfalso; exact hnm (hasSubDim_mono (by omega) hk)
    | succ r ih =>
      by_cases hk1 : HasSubDim p A B (k + 1)
      · obtain ⟨d, hkd, hdm, hd, hnd⟩ := ih (k + 1) hk1 (by omega)
        exact ⟨d, by omega, hdm, hd, hnd⟩
      · exact ⟨k, le_refl k, by omega, hk, hk1⟩
  obtain ⟨d, hdm, ⟨u, huB, hind⟩, hnd⟩ := hge_dim
  -- Every `x ∈ B` lies in `A + ∑ c_i • u_i` for some `c : Fin d → Fin p`!
  have hspan : ∀ x ∈ B, ∃ c : Fin d → Fin p,
      x - (Finset.univ.sum fun i => (c i).val • u i) ∈ A := by
    intro x hxB
    -- Otherwise `Fin.cons x u` witnesses `HasSubDim p A B (d + 1)`!
    by_contra hno; push Not at hno
    apply hnd
    refine ⟨Fin.cons x u, fun i => Fin.cases hxB huB i, fun c hcp hcne hmem => ?_⟩
    rw [Fin.sum_univ_succ] at hmem
    by_cases hc0 : c 0 = 0
    · rw [hc0, zero_nsmul, zero_add] at hmem
      have hne' : ∃ i : Fin d, c i.succ ≠ 0 := by
        obtain ⟨j, hj⟩ := hcne
        refine Fin.cases ?_ (fun j' hj' => ⟨j', hj'⟩) j hj
        intro h0; exact absurd hc0 h0
      exact hind (fun i => c i.succ) (fun i => hcp i.succ) hne' hmem
    · -- `0 < c 0 < p`, so `c 0` is invertible mod `p`!
      have hcop : Nat.Coprime (c 0) p :=
        (hp.coprime_iff_not_dvd.2 fun hdvd =>
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdvd
          by have := hcp 0; omega).symm
      have hbez := Nat.gcd_eq_gcd_ab (c 0) p
      rw [hcop.gcd_eq_one] at hbez
      let inv : ℕ := ((Nat.gcdA (c 0) p % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat
      have hinv_lt : inv < p := by
        have hp_pos : (0 : ℤ) < (p : ℤ) := by have := hp.pos; omega
        have hlt := Int.emod_lt_of_pos (Nat.gcdA (c 0) p % (p : ℤ) + (p : ℤ)) hp_pos
        omega
      have hinv_mul : (p : ℤ) ∣ ((inv : ℤ) * (c 0 : ℤ) - 1) := by
        have hp_pos : (0 : ℤ) < (p : ℤ) := by have := hp.pos; omega
        have hmod_nn : 0 ≤ (Nat.gcdA (c 0) p % (p : ℤ) + (p : ℤ)) % (p : ℤ) :=
          Int.emod_nonneg _ (ne_of_gt hp_pos)
        have hinv_z : (inv : ℤ) = (Nat.gcdA (c 0) p % (p : ℤ) + (p : ℤ)) % (p : ℤ) :=
          Int.toNat_of_nonneg hmod_nn
        have hcongr : (inv : ℤ) % (p : ℤ) = Nat.gcdA (c 0) p % (p : ℤ) := by
          rw [hinv_z, Int.emod_emod, Int.add_emod_right, Int.emod_emod]
        rw [Int.dvd_iff_emod_eq_zero]
        have h1 : ((inv : ℤ) * (c 0 : ℤ)) % (p : ℤ) = (Nat.gcdA (c 0) p * (c 0 : ℤ)) % (p : ℤ) := by
          rw [Int.mul_emod, hcongr, ← Int.mul_emod]
        have h2 : (Nat.gcdA (c 0) p * (c 0 : ℤ)) % (p : ℤ) = 1 % (p : ℤ) := by
          have : Nat.gcdA (c 0) p * (c 0 : ℤ) = 1 - (p : ℤ) * Nat.gcdB (c 0) p := by
            push_cast at hbez; linarith
          rw [this, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
        rw [Int.sub_emod, h1, h2, sub_self, Int.zero_emod]
      obtain ⟨q, hq⟩ := hinv_mul
      -- Multiply `hmem` by `inv`!
      have hinv_mem : inv • (c 0 • x + Finset.univ.sum fun i : Fin d => c i.succ • u i) ∈ A :=
        A.nsmul_mem hmem inv
      have hsmul_sum : ∀ (S : Finset (Fin d)),
          inv • S.sum (fun i => c i.succ • u i) = S.sum (fun i => inv • (c i.succ • u i)) := fun S => by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, smul_add, ih]
      rw [smul_add, ← mul_smul, hsmul_sum] at hinv_mem
      -- Reduce each coefficient mod `p`!
      let c_neg : Fin d → Fin p := fun i =>
        ⟨(p - (inv * c i.succ) % p) % p, Nat.mod_lt _ hp.pos⟩
      apply hno c_neg
      have hdiff_x : (inv * c 0) • x - x ∈ A := by
        have h1 : ((inv * c 0) • x) - x = q • (p • x) := by
          have hcast : ((inv * c 0) • x) - x = ((((inv * c 0 : ℕ) : ℤ) - 1) : ℤ) • x := by
            rw [sub_zsmul, one_zsmul, natCast_zsmul]
            abel
          rw [hcast]
          have : (((inv * c 0 : ℕ) : ℤ) - 1) = q * (p : ℤ) := by push_cast; linarith
          rw [this, mul_zsmul, natCast_zsmul]
        rw [h1]; exact A.zsmul_mem (hpA x) q
      have hdiff_u : (Finset.univ.sum fun i : Fin d => inv • (c i.succ • u i)) +
          (Finset.univ.sum fun i : Fin d => (c_neg i).val • u i) ∈ A := by
        rw [← Finset.sum_add_distrib]
        refine addSubgroup_sum_mem A _ _ fun i _ => ?_
        rw [← mul_smul, ← add_nsmul]
        have hdvd : p ∣ inv * c i.succ + (c_neg i).val := by
          dsimp only [c_neg]
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
          by_cases h0 : (inv * c i.succ) % p = 0
          · simp [h0]
          · have hlt : (inv * c i.succ) % p < p := Nat.mod_lt _ hp.pos
            rw [Nat.mod_eq_of_lt (by omega : p - (inv * c i.succ) % p < p),
                Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_self]
        obtain ⟨k, hk⟩ := hdvd
        rw [hk, mul_comm, mul_smul]
        exact A.nsmul_mem (hpA (u i)) k
      have hcomb := A.sub_mem (A.add_mem hinv_mem hdiff_u) (A.add_mem hdiff_x (A.zero_mem))
      have heq : (inv * c 0) • x + (Finset.univ.sum fun i : Fin d => inv • (c i.succ • u i)) +
          ((Finset.univ.sum fun i : Fin d => inv • (c i.succ • u i)) +
            Finset.univ.sum fun i : Fin d => (c_neg i).val • u i) -
          ((inv * c 0) • x - x + 0) =
          x + 2 • (Finset.univ.sum fun i : Fin d => inv • (c i.succ • u i)) +
          Finset.univ.sum fun i : Fin d => (c_neg i).val • u i := by abel
      -- Wait: subtract instead of add!
      have hcomb2 := A.sub_mem (A.sub_mem hinv_mem hdiff_x) hdiff_u
      have heq2 : (inv * c 0) • x + (Finset.univ.sum fun i : Fin d => inv • (c i.succ • u i)) -
          ((inv * c 0) • x - x) -
          ((Finset.univ.sum fun i : Fin d => inv • (c i.succ • u i)) +
            Finset.univ.sum fun i : Fin d => (c_neg i).val • u i) =
          x - Finset.univ.sum fun i : Fin d => (c_neg i).val • u i := by abel
      rwa [heq2] at hcomb2
  -- Now pigeonhole on `w :: rs` (length `rs.length + 1`) into `Fin d → Fin p` (card `p^d ≤ rs.length`)!
  let all := w :: rs
  have hallB : ∀ x ∈ all, x ∈ B := by
    intro x hx; simp only [all, List.mem_cons] at hx
    rcases hx with rfl | hx'; exact hwB; exact hrsB x hx'
  have hall_pw : all.Pairwise fun x y => x - y ∉ A :=
    List.pairwise_cons.2 ⟨fun r hr => hw_av r hr, hpw⟩
  have hcode : ∀ i : Fin all.length, ∃ c : Fin d → Fin p,
      all[i.val] - (Finset.univ.sum fun j => (c j).val • u j) ∈ A :=
    fun i => hspan all[i.val] (hallB _ (List.getElem_mem i.isLt))
  choose code hcode using hcode
  have hpd_le : p ^ d ≤ rs.length := by
    have hspec := (minDimFor_spec hp.two_le (le_refl 1)).2 d hdm
    simpa [one_mul] using hspec
  have hcard : Fintype.card (Fin d → Fin p) < Fintype.card (Fin all.length) := by
    simp only [Fintype.card_fun, Fintype.card_fin, all, List.length_cons]
    omega
  obtain ⟨i1, i2, hne, heq_c⟩ := exists_ne_map_eq_of_card_lt' code hcard
  have h1 := hcode i1
  have h2 := hcode i2
  rw [heq_c] at h1
  have hsub : all[i1.val] - all[i2.val] ∈ A := by
    have := A.sub_mem h1 h2
    simpa [sub_sub_sub_cancel_right] using this
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact (List.pairwise_iff_getElem.1 hall_pw i1.val i2.val i1.isLt i2.isLt hlt) hsub
  · exact (List.pairwise_iff_getElem.1 hall_pw i2.val i1.val i2.isLt i1.isLt hgt) (by
      have := A.neg_mem hsub; simpa using this)

end PlusSubAlgebra

section ChainSubSolver

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Noncomputable deduplication of a list of `(G × α)` modulo an `AddSubgroup G`. -/
noncomputable def dedupSubGo {α : Type*} (A : AddSubgroup G) :
    ℕ → List (G × α) → List (G × α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, x :: xs =>
    x :: dedupSubGo A fuel (xs.filter fun y =>
      !(Classical.propDecidable (y.1 - x.1 ∈ A)).decide)

noncomputable def dedupSub {α : Type*} (A : AddSubgroup G) (xs : List (G × α)) :
    List (G × α) :=
  dedupSubGo A xs.length xs

theorem dedupSubGo_sublist {α : Type*} (A : AddSubgroup G) :
    ∀ (fuel : ℕ) (xs : List (G × α)), xs.length ≤ fuel →
      (dedupSubGo A fuel xs).Sublist xs
  | 0, [], _ => .slnil
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => .slnil
  | fuel + 1, x :: xs, hlen => by
    simp only [dedupSubGo]
    have hfl : (xs.filter fun y => !(Classical.propDecidable (y.1 - x.1 ∈ A)).decide).length ≤ fuel := by
      have := List.length_filter_le (fun y : G × α => !(Classical.propDecidable (y.1 - x.1 ∈ A)).decide) xs
      simp at hlen; omega
    exact .cons_cons x ((dedupSubGo_sublist A fuel _ hfl).trans (List.filter_sublist))

theorem dedupSub_sublist {α : Type*} (A : AddSubgroup G) (xs : List (G × α)) :
    (dedupSub A xs).Sublist xs :=
  dedupSubGo_sublist A xs.length xs (le_refl _)

theorem dedupSubGo_covers {α : Type*} (A : AddSubgroup G) :
    ∀ (fuel : ℕ) (xs : List (G × α)), xs.length ≤ fuel →
      ∀ y ∈ xs, ∃ r ∈ dedupSubGo A fuel xs, y.1 - r.1 ∈ A
  | 0, [], _, _, hy => by simp at hy
  | 0, _ :: _, h, _, _ => by simp at h
  | _ + 1, [], _, _, hy => by simp at hy
  | fuel + 1, x :: xs, hlen, y, hy => by
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact ⟨y, by simp [dedupSubGo], by simp⟩
    · by_cases hsame : y.1 - x.1 ∈ A
      · exact ⟨x, by simp [dedupSubGo], hsame⟩
      · have hfl : (xs.filter fun z => !(Classical.propDecidable (z.1 - x.1 ∈ A)).decide).length ≤ fuel := by
          have := List.length_filter_le (fun z : G × α => !(Classical.propDecidable (z.1 - x.1 ∈ A)).decide) xs
          simp at hlen; omega
        have hyf : y ∈ xs.filter fun z => !(Classical.propDecidable (z.1 - x.1 ∈ A)).decide := by
          refine List.mem_filter.2 ⟨hy', ?_⟩
          simp [hsame]
        obtain ⟨r, hr, hdiff⟩ := dedupSubGo_covers A fuel _ hfl y hyf
        exact ⟨r, by simp [dedupSubGo, hr], hdiff⟩

theorem dedupSub_covers {α : Type*} (A : AddSubgroup G) (xs : List (G × α))
    (y : G × α) (hy : y ∈ xs) :
    ∃ r ∈ dedupSub A xs, y.1 - r.1 ∈ A :=
  dedupSubGo_covers A xs.length xs (le_refl _) y hy

theorem dedupSubGo_pairwise {α : Type*} (A : AddSubgroup G) :
    ∀ (fuel : ℕ) (xs : List (G × α)), xs.length ≤ fuel →
      (dedupSubGo A fuel xs).Pairwise fun x y => x.1 - y.1 ∉ A
  | 0, [], _ => .nil
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => .nil
  | fuel + 1, x :: xs, hlen => by
    simp only [dedupSubGo]
    have hfl : (xs.filter fun z => !(Classical.propDecidable (z.1 - x.1 ∈ A)).decide).length ≤ fuel := by
      have := List.length_filter_le (fun z : G × α => !(Classical.propDecidable (z.1 - x.1 ∈ A)).decide) xs
      simp at hlen; omega
    refine List.pairwise_cons.2 ⟨?_, dedupSubGo_pairwise A fuel _ hfl⟩
    intro y hy hmem
    have hyf := (dedupSubGo_sublist A fuel _ hfl).subset hy
    have hnot : ¬ (y.1 - x.1 ∈ A) := by
      have := (List.mem_filter.1 hyf).2
      simpa using this
    exact hnot (by have := A.neg_mem hmem; simpa using this)

theorem dedupSub_pairwise {α : Type*} (A : AddSubgroup G) (xs : List (G × α)) :
    (dedupSub A xs).Pairwise fun x y => x.1 - y.1 ∉ A :=
  dedupSubGo_pairwise A xs.length xs (le_refl _)

/-- Semantic characterization of solvability of a finite positive+negative coset system
    in a monotone chain `W 0 ≤ W 1 ≤ ... ≤ W s` of `AddSubgroup G`s containing `p • G`. -/
noncomputable def ChainSubSat (p : ℕ) :
    ∀ {s : ℕ} (_W : Fin (s + 1) → AddSubgroup G) (_r0 : G)
      (_pos _forb : List (G × Fin (s + 1))), Prop
  | 0, W, r0, pos, forb =>
    (∀ x ∈ pos, r0 - x.1 ∈ W 0) ∧
    (∀ x ∈ forb, r0 - x.1 ∉ W 0)
  | s + 1, W, r0, pos, forb =>
    let Wtop := W (Fin.last (s + 1))
    let Wprev := W (Fin.last s).castSucc
    let posLow : List (G × Fin (s + 1)) := pos.filterMap fun x =>
      if h : x.2.val < s + 1 then some (x.1, ⟨x.2.val, h⟩) else none
    let forbLow : List (G × Fin (s + 1)) := forb.filterMap fun x =>
      if h : x.2.val < s + 1 then some (x.1, ⟨x.2.val, h⟩) else none
    (∀ x ∈ pos, x.2 = Fin.last (s + 1) → r0 - x.1 ∈ Wtop) ∧
    (∀ x ∈ forb, x.2 = Fin.last (s + 1) → r0 - x.1 ∉ Wtop) ∧
    match posLow with
    | a :: _ =>
      r0 - a.1 ∈ Wtop ∧
      ChainSubSat p (fun i : Fin (s + 1) => W i.castSucc) a.1 posLow
        (forbLow.filter fun x => (Classical.propDecidable (x.1 - a.1 ∈ Wprev)).decide)
    | [] =>
      let active := forbLow.filter fun x => (Classical.propDecidable (r0 - x.1 ∈ Wtop)).decide
      let reps := dedupSub Wprev active
      HasSubDim p Wprev Wtop (minDimFor p 1 reps.length) ∨
      ∃ r ∈ active,
        ChainSubSat p (fun i : Fin (s + 1) => W i.castSucc) r.1 []
          (forbLow.filter fun x => (Classical.propDecidable (x.1 - r.1 ∈ Wprev)).decide)

theorem exists_in_subgroup_chain_iff {p : ℕ} (hp : p.Prime) :
    ∀ {s : ℕ} (W : Fin (s + 1) → AddSubgroup G) (_ : Monotone W) (_ : ∀ g : G, p • g ∈ W 0)
      (r0 : G) (pos forb : List (G × Fin (s + 1))),
      ((∃ h : G, h - r0 ∈ W (Fin.last s) ∧
          (∀ x ∈ pos, h - x.1 ∈ W x.2) ∧
          (∀ x ∈ forb, h - x.1 ∉ W x.2)) ↔
        ChainSubSat p W r0 pos forb)
  | 0, W, _, _, r0, pos, forb => by
    simp only [ChainSubSat]
    constructor
    · rintro ⟨h, hh0, hpos, hforb⟩
      refine ⟨fun x hx => ?_, fun x hx hhit => ?_⟩
      · have hx0 : x.2 = 0 := Fin.ext (by omega)
        have h1 : h - x.1 ∈ W 0 := hx0 ▸ hpos x hx
        have := (W 0).sub_mem h1 hh0
        simpa [sub_sub_sub_cancel_left] using this
      · have hx0 : x.2 = 0 := Fin.ext (by omega)
        apply hforb x hx
        rw [hx0]
        have := (W 0).add_mem hh0 hhit
        simpa [sub_add_sub_cancel] using this
    · rintro ⟨hpos, hforb⟩
      refine ⟨r0, by simp [(W 0).zero_mem], fun x hx => ?_, fun x hx => ?_⟩
      · have hx0 : x.2 = 0 := Fin.ext (by omega); rw [hx0]; exact hpos x hx
      · have hx0 : x.2 = 0 := Fin.ext (by omega); rw [hx0]; exact hforb x hx
  | s + 1, W, hWmono, hpW0, r0, pos, forb => by
    simp only [ChainSubSat]
    let Wtop := W (Fin.last (s + 1))
    let Wprev := W (Fin.last s).castSucc
    let Wsub : Fin (s + 1) → AddSubgroup G := fun i => W i.castSucc
    have hWsub_mono : Monotone Wsub := fun i j hij => hWmono (Fin.castSucc_le_castSucc_iff.2 hij)
    have hWprev_le_top : Wprev ≤ Wtop := hWmono (Fin.le_last _)
    have hpWprev : ∀ g : G, p • g ∈ Wprev := fun g => hWmono (Fin.zero_le _) (hpW0 g)
    set posLow : List (G × Fin (s + 1)) := pos.filterMap fun x =>
      if h : x.2.val < s + 1 then some (x.1, ⟨x.2.val, h⟩) else none
    set forbLow : List (G × Fin (s + 1)) := forb.filterMap fun x =>
      if h : x.2.val < s + 1 then some (x.1, ⟨x.2.val, h⟩) else none
    have hposLow_mem : ∀ y, y ∈ posLow ↔ (y.1, y.2.castSucc) ∈ pos := fun y => by
      simp only [posLow, List.mem_filterMap]
      constructor
      · rintro ⟨x, hx, hsome⟩
        split_ifs at hsome with hlt
        · injection hsome with hxy; subst hxy
          have : (⟨x.2.val, hlt⟩ : Fin (s + 1)).castSucc = x.2 := Fin.ext rfl
          rwa [this]
      · intro hy
        exact ⟨(y.1, y.2.castSucc), hy, by simp [y.2.isLt]⟩
    have hforbLow_mem : ∀ y, y ∈ forbLow ↔ (y.1, y.2.castSucc) ∈ forb := fun y => by
      simp only [forbLow, List.mem_filterMap]
      constructor
      · rintro ⟨x, hx, hsome⟩
        split_ifs at hsome with hlt
        · injection hsome with hxy; subst hxy
          have : (⟨x.2.val, hlt⟩ : Fin (s + 1)).castSucc = x.2 := Fin.ext rfl
          rwa [this]
      · intro hy
        exact ⟨(y.1, y.2.castSucc), hy, by simp [y.2.isLt]⟩
    cases hpl : posLow with
    | cons a rest =>
      dsimp only
      have ha_in : (a.1, a.2.castSucc) ∈ pos := (hposLow_mem a).1 (by simp [hpl])
      have ha_le : W a.2.castSucc ≤ Wprev := hWmono (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a.2))
      rw [← exists_in_subgroup_chain_iff hp (fun i : Fin (s + 1) => W i.castSucc) hWsub_mono hpW0 a.1 (a :: rest) _]
      constructor
      · rintro ⟨h, htop, hpos, hforb⟩
        have hha : h - a.1 ∈ Wprev := ha_le (hpos _ ha_in)
        refine ⟨fun x hx hlast => ?_, fun x hx hlast hhit => ?_, ?_, h, hha, ?_, ?_⟩
        · have := Wtop.sub_mem (hlast ▸ hpos x hx) htop
          simpa [sub_sub_sub_cancel_left] using this
        · apply hforb x hx; rw [hlast]
          have := Wtop.add_mem htop hhit
          simpa [sub_add_sub_cancel] using this
        · have := Wtop.sub_mem (hWprev_le_top hha) htop
          simpa [sub_sub_sub_cancel_left] using this
        · intro x hx
          exact hpos (x.1, x.2.castSucc) ((hposLow_mem x).1 (hpl ▸ hx))
        · intro x hx
          have hx' := (List.mem_filter.1 hx).1
          exact hforb (x.1, x.2.castSucc) ((hforbLow_mem x).1 hx')
      · rintro ⟨hposT, hforbT, hra, h, hha, hposL, hforbL⟩
        have htop : h - r0 ∈ Wtop := by
          have := Wtop.sub_mem (hWprev_le_top hha) hra
          simpa [sub_sub_sub_cancel_right] using this
        refine ⟨h, htop, fun x hx => ?_, fun x hx hhit => ?_⟩
        · by_cases hlast : x.2 = Fin.last (s + 1)
          · rw [hlast]
            have := Wtop.add_mem htop (hposT x hx hlast)
            simpa [sub_add_sub_cancel] using this
          · have hlt : x.2.val < s + 1 := by
              have := x.2.isLt
              have hne : x.2.val ≠ s + 1 := fun heq => hlast (Fin.ext heq)
              omega
            let x' : G × Fin (s + 1) := (x.1, ⟨x.2.val, hlt⟩)
            have hx'_mem : x' ∈ a :: rest := by
              rw [← hpl, hposLow_mem]
              exact hx
            exact hposL x' hx'_mem
        · by_cases hlast : x.2 = Fin.last (s + 1)
          · apply hforbT x hx hlast
            have := Wtop.sub_mem (hlast ▸ hhit) htop
            simpa [sub_sub_sub_cancel_left] using this
          · have hlt : x.2.val < s + 1 := by
              have := x.2.isLt
              have hne : x.2.val ≠ s + 1 := fun heq => hlast (Fin.ext heq)
              omega
            let x' : G × Fin (s + 1) := (x.1, ⟨x.2.val, hlt⟩)
            have hx'_mem : x' ∈ forbLow := (hforbLow_mem x').2 hx
            have hxa : x.1 - a.1 ∈ Wprev := by
              have hx_prev : h - x.1 ∈ Wprev :=
                hWmono (show x.2 ≤ (Fin.last s).castSucc by
                  exact Fin.le_iff_val_le_val.2 (by simp only [Fin.val_castSucc, Fin.val_last]; omega)) hhit
              have := Wprev.sub_mem hha hx_prev
              simpa [sub_sub_sub_cancel_left] using this
            have hx'_f : x' ∈ forbLow.filter fun z => (Classical.propDecidable (z.1 - a.1 ∈ Wprev)).decide :=
              List.mem_filter.2 ⟨hx'_mem, by simp [x', hxa]⟩
            exact hforbL x' hx'_f hhit
    | nil =>
      let active := forbLow.filter fun x => (Classical.propDecidable (r0 - x.1 ∈ Wtop)).decide
      let reps := dedupSub Wprev active
      constructor
      · rintro ⟨h, htop, hpos, hforb⟩
        refine ⟨fun x hx hlast => ?_, fun x hx hlast hhit => ?_, ?_⟩
        · have := Wtop.sub_mem (hlast ▸ hpos x hx) htop
          simpa [sub_sub_sub_cancel_left] using this
        · apply hforb x hx; rw [hlast]
          have := Wtop.add_mem htop hhit
          simpa [sub_add_sub_cancel] using this
        · by_cases hhit_act : ∃ r ∈ active, h - r.1 ∈ Wprev
          · right
            obtain ⟨r, hr_act, hhr⟩ := hhit_act
            refine ⟨r, hr_act, ?_⟩
            rw [← exists_in_subgroup_chain_iff hp Wsub hWsub_mono hpW0 r.1 [] _]
            refine ⟨h, hhr, by simp, fun x hx => ?_⟩
            have hx' := (List.mem_filter.1 hx).1
            exact hforb (x.1, x.2.castSucc) ((hforbLow_mem x).1 hx')
          · left
            push Not at hhit_act
            -- `h - r0 ∈ Wtop` avoids every coset `(r.1 - r0) + Wprev` for `r ∈ reps`!
            have hrsB : ∀ z ∈ reps.map (fun r => r.1 - r0), z ∈ Wtop := by
              intro z hz
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
              have hr_act := (dedupSub_sublist Wprev active).subset hr
              have hmem : r0 - r.1 ∈ Wtop := by
                have := (List.mem_filter.1 hr_act).2
                simpa using this
              have := Wtop.neg_mem hmem; simpa using this
            have hpw : (reps.map (fun r => r.1 - r0)).Pairwise fun x y => x - y ∉ Wprev := by
              have hpw0 := dedupSub_pairwise Wprev active
              rw [List.pairwise_map]
              refine hpw0.imp fun {a b} hab hmem => hab ?_
              simpa [sub_sub_sub_cancel_right] using hmem
            have havoid : ∃ w ∈ Wtop, ∀ z ∈ reps.map (fun r => r.1 - r0), w - z ∉ Wprev := by
              refine ⟨h - r0, htop, fun z hz hmem => ?_⟩
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
              have hr_act := (dedupSub_sublist Wprev active).subset hr
              exact hhit_act r hr_act (by simpa [sub_sub_sub_cancel_right] using hmem)
            have hdim := hasSubDim_of_exists_avoid_sub_cosets hp hWprev_le_top hpWprev
              (reps.map (fun r => r.1 - r0)) hrsB hpw havoid
            simpa [List.length_map] using hdim
      · rintro ⟨hposT, hforbT, hdim | ⟨r, hr_act, hrec⟩⟩
        · -- Avoidance branch!
          have hdim' : HasSubDim p Wprev Wtop (minDimFor p 1 (reps.map (fun r => r.1 - r0)).length) := by
            simpa [List.length_map] using hdim
          obtain ⟨w, hwT, hw_av⟩ :=
            exists_avoid_sub_cosets_of_hasSubDim hp hpWprev (reps.map (fun r => r.1 - r0)) hdim'
          refine ⟨r0 + w, by simpa using hwT, fun x hx => ?_, fun x hx hhit => ?_⟩
          · by_cases hlast : x.2 = Fin.last (s + 1)
            · rw [hlast]
              have := Wtop.add_mem hwT (hposT x hx hlast)
              have heq : (r0 + w) - x.1 = w + (r0 - x.1) := by abel
              rwa [heq]
            · exfalso
              have hlt : x.2.val < s + 1 := by
                have := x.2.isLt
                have hne : x.2.val ≠ s + 1 := fun heq => hlast (Fin.ext heq)
                omega
              have : (x.1, ⟨x.2.val, hlt⟩) ∈ posLow := (hposLow_mem _).2 hx
              rw [hpl] at this; simp at this
          · by_cases hlast : x.2 = Fin.last (s + 1)
            · apply hforbT x hx hlast
              have h1 : r0 + w - x.1 ∈ Wtop := by rwa [hlast] at hhit
              have := Wtop.sub_mem h1 hwT
              have heq : (r0 + w - x.1) - w = r0 - x.1 := by abel
              rwa [heq] at this
            · have hlt : x.2.val < s + 1 := by
                have := x.2.isLt
                have hne : x.2.val ≠ s + 1 := fun heq => hlast (Fin.ext heq)
                omega
              let x' : G × Fin (s + 1) := (x.1, ⟨x.2.val, hlt⟩)
              have hx'_low : x' ∈ forbLow := (hforbLow_mem x').2 hx
              have hx_prev : r0 + w - x.1 ∈ Wprev :=
                hWmono (Fin.le_iff_val_le_val.2 (by omega : x.2.val ≤ s)) hhit
              have hx_top : r0 - x.1 ∈ Wtop := by
                have := Wtop.sub_mem (hWprev_le_top hx_prev) hwT
                have heq : (r0 + w - x.1) - w = r0 - x.1 := by abel
                rwa [heq] at this
              have hx'_act : x' ∈ active := List.mem_filter.2 ⟨hx'_low, by simp [x', hx_top]⟩
              obtain ⟨r, hr_rep, hdiff⟩ := dedupSub_covers Wprev active x' hx'_act
              apply hw_av (r.1 - r0) (List.mem_map.2 ⟨r, hr_rep, rfl⟩)
              have := Wprev.add_mem hx_prev hdiff
              have heq : (r0 + w - x.1) + (x.1 - r.1) = w - (r.1 - r0) := by abel
              rwa [heq] at this
        · -- Recursive branch: land in `r.1 + Wprev`!
          rw [← exists_in_subgroup_chain_iff hp Wsub hWsub_mono hpW0 r.1 [] _] at hrec
          obtain ⟨h, hhr, _, hforbL⟩ := hrec
          have hr_top : r0 - r.1 ∈ Wtop := by
            have := (List.mem_filter.1 hr_act).2
            simpa using this
          have htop : h - r0 ∈ Wtop := by
            have := Wtop.sub_mem (hWprev_le_top hhr) hr_top
            simpa [sub_sub_sub_cancel_right] using this
          refine ⟨h, htop, fun x hx => ?_, fun x hx hhit => ?_⟩
          · by_cases hlast : x.2 = Fin.last (s + 1)
            · rw [hlast]
              have := Wtop.add_mem htop (hposT x hx hlast)
              simpa [sub_add_sub_cancel] using this
            · exfalso
              have hlt : x.2.val < s + 1 := by
                have := x.2.isLt
                have hne : x.2.val ≠ s + 1 := fun heq => hlast (Fin.ext heq)
                omega
              have : (x.1, ⟨x.2.val, hlt⟩) ∈ posLow := (hposLow_mem _).2 hx
              rw [hpl] at this; simp at this
          · by_cases hlast : x.2 = Fin.last (s + 1)
            · apply hforbT x hx hlast
              have := Wtop.sub_mem (hlast ▸ hhit) htop
              simpa [sub_sub_sub_cancel_left] using this
            · have hlt : x.2.val < s + 1 := by
                have := x.2.isLt
                have hne : x.2.val ≠ s + 1 := fun heq => hlast (Fin.ext heq)
                omega
              let x' : G × Fin (s + 1) := (x.1, ⟨x.2.val, hlt⟩)
              have hx'_low : x' ∈ forbLow := (hforbLow_mem x').2 hx
              have hx_prev : h - x.1 ∈ Wprev :=
                hWmono (Fin.le_iff_val_le_val.2 (by omega : x.2.val ≤ s)) hhit
              have hxr : x.1 - r.1 ∈ Wprev := by
                have := Wprev.sub_mem hhr hx_prev
                simpa [sub_sub_sub_cancel_left] using this
              have hx'_f : x' ∈ forbLow.filter fun z => (Classical.propDecidable (z.1 - r.1 ∈ Wprev)).decide :=
                List.mem_filter.2 ⟨hx'_low, by simp [x', hxr]⟩
              exact hforbL x' hx'_f hhit

end ChainSubSolver

section TwoChainCRT

variable {G : Type*} [AddCommGroup G]

/-- Helper: membership in the supremum `A ⊔ B` of two `AddSubgroup G`s. -/
theorem mem_sup_iff_exists {A B : AddSubgroup G} {x : G} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a + b := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

/-- **2-Chain Chinese Remainder Theorem**:
    Given a monotone chain `B : Fin (M + 1) → AddSubgroup G` (`B 0 ≤ B 1 ≤ ... ≤ B M`) and
    an antitone chain `P : Fin (E + 1) → AddSubgroup G` (`P 0 ≥ P 1 ≥ ... ≥ P E`),
    a finite system of coset constraints `y - a ∈ B k ⊔ P e` is solvable iff it is
    pairwise consistent: `a1 - a2 ∈ B (max k1 k2) ⊔ P (min e1 e2)`. -/
theorem exists_two_chain_crt_iff {M E : ℕ}
    (B : Fin (M + 1) → AddSubgroup G) (hB : Monotone B)
    (P : Fin (E + 1) → AddSubgroup G) (hP : Antitone P) :
    ∀ (pos : List (G × Fin (M + 1) × Fin (E + 1))),
      (∃ y : G, ∀ x ∈ pos, y - x.1 ∈ B x.2.1 ⊔ P x.2.2) ↔
      (∀ x ∈ pos, ∀ z ∈ pos, x.1 - z.1 ∈ B (max x.2.1 z.2.1) ⊔ P (min x.2.2 z.2.2)) := by
  classical
  intro pos
  constructor
  · rintro ⟨y, hy⟩ x hx z hz
    have h1 := hy x hx
    have h2 := hy z hz
    have h1' : y - x.1 ∈ B (max x.2.1 z.2.1) ⊔ P (min x.2.2 z.2.2) :=
      sup_le_sup (hB (le_max_left _ _)) (hP (min_le_left _ _)) h1
    have h2' : y - z.1 ∈ B (max x.2.1 z.2.1) ⊔ P (min x.2.2 z.2.2) :=
      sup_le_sup (hB (le_max_right _ _)) (hP (min_le_right _ _)) h2
    have hsub := (B (max x.2.1 z.2.1) ⊔ P (min x.2.2 z.2.2)).sub_mem h2' h1'
    simpa [sub_sub_sub_cancel_left] using hsub
  · -- Induction on `pos.length`!
    suffices ∀ n (l : List (G × Fin (M + 1) × Fin (E + 1))), l.length ≤ n →
        (∀ x ∈ l, ∀ z ∈ l, x.1 - z.1 ∈ B (max x.2.1 z.2.1) ⊔ P (min x.2.2 z.2.2)) →
        ∃ y : G, ∀ x ∈ l, y - x.1 ∈ B x.2.1 ⊔ P x.2.2 from
      this pos.length pos (le_refl _)
    intro n
    induction n with
    | zero =>
      intro l hlen _
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl; exact ⟨0, by simp⟩
    | succ n ih =>
      intro l hlen hpw
      cases l with
      | nil => exact ⟨0, by simp⟩
      | cons hd tl =>
        -- Pick an element `m ∈ hd :: tl` with MINIMUM `k = m.2.1`!
        -- (Wait: minimum `k` means `B m.2.1` is the SMALLEST `B` in the list,
        -- so if we solve `rest` first, we can adjust `y'` by an element of `P`?
        -- Even better: pick `m` with MINIMUM `k = m.2.1`, and among those, MAXIMUM `e = m.2.2`!)
        have hne : (hd :: tl).length ≠ 0 := by simp
        -- Find index `i0` minimizing `x.2.1` (and breaking ties by maximizing `x.2.2`, or just minimizing `x.2.1`!).
        -- Actually, let's check: if `m` has MINIMUM `k` (so `∀ x ∈ l, B m.2.1 ≤ B x.2.1`):
        -- Solve `rest := (hd :: tl).eraseIdx i0` first to get `y'`.
        -- Wait: we need `y' - m.1 ∈ (⋂_{x ∈ rest} (B x.2.1 ⊔ P x.2.2)) ⊔ (B m.2.1 ⊔ P m.2.2)`!
        -- If `m` has MINIMUM `k` AND we adjust `y'` by `-b` (`b ∈ B x_min.2.1`?), no:
        -- In our 4-line proof earlier, we solved the LARGER `B`s (`k_1 ≥ k_2 ≥ ... ≥ k_s`, i.e., `e_1 ≤ e_2 ≤ ... ≤ e_s`) first,
        -- and added the element with SMALLEST `B` (`k_{s+1}`) and SMALLEST `e` (`e_{s+1}`)?
        -- Let's check! If `m` has MINIMUM `k` (so `B m.2.1 ≤ B x.2.1` for all `x`):
        --   Can `m` have `e` LARGER than some `x`?
        --   If `∃ x ∈ rest, m.2.2 ≤ x.2.2`: then `B m.2.1 ≤ B x.2.1` AND `P x.2.2 ≤ P m.2.2`? No, if `m.2.2 ≤ x.2.2`, `P x.2.2 ≤ P m.2.2`,
        --   so `x` has LARGER `B` and SMALLER `P`!
        --   What if `∃ x ∈ rest, x.2.2 ≤ m.2.2`? Then `B m.2.1 ≤ B x.2.1` AND `P m.2.2 ≤ P x.2.2`, so `B m.2.1 ⊔ P m.2.2 ≤ B x.2.1 ⊔ P x.2.2`!
        --   THAT MEANS `x` IS **REDUNDANT** (IMPLIED BY `m` AND PAIRWISE CONSISTENCY)!!
        -- OH!! YES!!
        -- If `m` has MINIMUM `k = m.2.1`:
        -- - Any `x ∈ rest` with `x.2.2 ≤ m.2.2` satisfies `B m.2.1 ⊔ P m.2.2 ≤ B x.2.1 ⊔ P x.2.2`,
        --   so `y - m.1 ∈ B m.2.1 ⊔ P m.2.2` AUTOMATICALLY implies `y - x.1 ∈ B x.2.1 ⊔ P x.2.2`!!
        -- - If NO `x ∈ rest` has `x.2.2 ≤ m.2.2`: then EVERY `x ∈ rest` has `m.2.2 < x.2.2`, so `P x.2.2 ≤ P m.2.2`!
        --   Then let `x0 ∈ rest` have MINIMUM `k` among `rest` (or ANY `x0`? No, minimum `k` among `rest`, so `B x0.2.1 ≤ B x.2.1` for all `x ∈ rest`!)
        --   By IH on `rest`, get `y'` solving `rest`!
        --   In particular, `y' - x0.1 ∈ B x0.2.1 ⊔ P x0.2.2 ≤ B x0.2.1 ⊔ P m.2.2`!
        --   And by pairwise consistency, `x0.1 - m.1 ∈ B (max x0.2.1 m.2.1) ⊔ P (min x0.2.2 m.2.2) = B x0.2.1 ⊔ P m.2.2`!
        --   So `y' - m.1 ∈ B x0.2.1 ⊔ P m.2.2`!
        --   Write `y' - m.1 = b + p'` with `b ∈ B x0.2.1` and `p' ∈ P m.2.2`!
        --   Set `y := y' - b = m.1 + p'`!!
        --   - `y - m.1 = p' ∈ P m.2.2 ≤ B m.2.1 ⊔ P m.2.2`!
        --   - For EVERY `x ∈ rest`: `b ∈ B x0.2.1 ≤ B x.2.1`, so `y - x.1 = (y' - x.1) - b ∈ B x.2.1 ⊔ P x.2.2`!!
        -- THAT PROOF IS 100% AIRTIGHT AND WORKS FOR ANY LIST!!
        have hmin : ∃ m ∈ (hd :: tl), ∀ x ∈ (hd :: tl), m.2.1 ≤ x.2.1 := by
          have hfin : (hd :: tl).toFinset.Nonempty := ⟨hd, by simp⟩
          let S := ((hd :: tl).toFinset).image (fun x => x.2.1)
          have hSne : S.Nonempty := hfin.image _
          obtain ⟨m, hm_mem, hm_eq⟩ := Finset.mem_image.1 (Finset.min'_mem S hSne)
          refine ⟨m, List.mem_toFinset.1 hm_mem, fun x hx => ?_⟩
          rw [hm_eq]
          exact Finset.min'_le S x.2.1 (Finset.mem_image.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩)
        obtain ⟨m, hm_mem, hm_min⟩ := hmin
        -- Split `(hd :: tl)` into `m` and `rest` (removing one occurrence of `m`? Even simpler: filter `x ≠ m`? No, use `List.mem_iff_append`!).
        obtain ⟨l1, l2, hl_eq⟩ := List.append_of_mem hm_mem
        let rest := l1 ++ l2
        have hrest_len : rest.length ≤ n := by
          have h1 : (hd :: tl).length = l1.length + 1 + l2.length := by
            rw [hl_eq]; simp [List.length_append]; omega
          simp only [List.length_cons] at hlen h1
          simp only [rest, List.length_append]; omega
        have hrest_sub : ∀ x ∈ rest, x ∈ hd :: tl := fun x hx => by
          rw [hl_eq]; simp only [rest, List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        have hmem_iff : ∀ x, x ∈ hd :: tl ↔ x = m ∨ x ∈ rest := fun x => by
          rw [hl_eq]; simp [rest, or_left_comm]
        -- Case 1: there is some `x_red ∈ rest` with `x_red.2.2 ≤ m.2.2` (so `x_red` is redundant!).
        by_cases hred : ∃ x ∈ rest, x.2.2 ≤ m.2.2
        · obtain ⟨x_red, hx_red_mem, hx_red_le⟩ := hred
          obtain ⟨r1, r2, hr_eq⟩ := List.append_of_mem hx_red_mem
          let l' := m :: (r1 ++ r2)
          have hl'_len : l'.length ≤ n := by
            have : rest.length = r1.length + 1 + r2.length := by
              rw [hr_eq]; simp [List.length_append]; omega
            simp only [l', List.length_cons, List.length_append]; omega
          have hl'_sub : ∀ x ∈ l', x ∈ hd :: tl := fun x hx => by
            simp only [l', List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | h1 | h2
            · exact hm_mem
            · exact hrest_sub x (by rw [hr_eq]; simp [h1])
            · exact hrest_sub x (by rw [hr_eq]; simp [h2])
          obtain ⟨y, hy⟩ := ih l' hl'_len (fun x hx z hz => hpw x (hl'_sub x hx) z (hl'_sub z hz))
          refine ⟨y, fun x hx => ?_⟩
          rcases (hmem_iff x).1 hx with hxm | hx_rest
          · rw [hxm]; exact hy m (by simp [l'])
          · rw [hr_eq] at hx_rest
            simp only [List.mem_append, List.mem_cons] at hx_rest
            rcases hx_rest with h1 | hxr | h2
            · exact hy x (by simp [l', h1])
            · rw [hxr]
              have hym : y - m.1 ∈ B m.2.1 ⊔ P m.2.2 := hy m (by simp [l'])
              have hmx : m.1 - x_red.1 ∈ B (max m.2.1 x_red.2.1) ⊔ P (min m.2.2 x_red.2.2) :=
                hpw m hm_mem x_red (hrest_sub x_red hx_red_mem)
              have hmax : max m.2.1 x_red.2.1 = x_red.2.1 := max_eq_right (hm_min x_red (hrest_sub x_red hx_red_mem))
              have hmin_e : min m.2.2 x_red.2.2 = x_red.2.2 := min_eq_right hx_red_le
              rw [hmax, hmin_e] at hmx
              have hym' : y - m.1 ∈ B x_red.2.1 ⊔ P x_red.2.2 :=
                sup_le_sup (hB (hm_min x_red (hrest_sub x_red hx_red_mem))) (hP hx_red_le) hym
              have hadd := (B x_red.2.1 ⊔ P x_red.2.2).add_mem hym' hmx
              simpa [sub_add_sub_cancel] using hadd
            · exact hy x (by simp [l', h2])
        · -- Case 2: EVERY `x ∈ rest` has `m.2.2 < x.2.2`!
          push Not at hred
          cases hrest_eq : rest with
          | nil =>
            refine ⟨m.1, fun x hx => ?_⟩
            rcases (hmem_iff x).1 hx with hxm | hx_rest
            · rw [hxm]; simp [(B m.2.1 ⊔ P m.2.2).zero_mem]
            · rw [hrest_eq] at hx_rest; simp at hx_rest
          | cons rhd rtl =>
            -- Pick `x0 ∈ rest` with MINIMUM `k = x0.2.1` among `rest`!
            have hmin_r : ∃ x0 ∈ rest, ∀ x ∈ rest, x0.2.1 ≤ x.2.1 := by
              have hfin : rest.toFinset.Nonempty := ⟨rhd, by simp [hrest_eq]⟩
              let S := rest.toFinset.image (fun x => x.2.1)
              have hSne : S.Nonempty := hfin.image _
              obtain ⟨x0, hx0_mem, hx0_eq⟩ := Finset.mem_image.1 (Finset.min'_mem S hSne)
              refine ⟨x0, List.mem_toFinset.1 hx0_mem, fun x hx => ?_⟩
              rw [hx0_eq]
              exact Finset.min'_le S x.2.1 (Finset.mem_image.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩)
            obtain ⟨x0, hx0_mem, hx0_min⟩ := hmin_r
            obtain ⟨y', hy'⟩ := ih rest hrest_len (fun x hx z hz => hpw x (hrest_sub x hx) z (hrest_sub z hz))
            have hy'x0 : y' - x0.1 ∈ B x0.2.1 ⊔ P x0.2.2 := hy' x0 hx0_mem
            have hx0_gt : m.2.2 < x0.2.2 := hred x0 hx0_mem
            have hy'x0' : y' - x0.1 ∈ B x0.2.1 ⊔ P m.2.2 :=
              sup_le_sup (le_refl _) (hP (le_of_lt hx0_gt)) hy'x0
            have hx0m : x0.1 - m.1 ∈ B (max x0.2.1 m.2.1) ⊔ P (min x0.2.2 m.2.2) :=
              hpw x0 (hrest_sub x0 hx0_mem) m hm_mem
            rw [max_eq_left (hm_min x0 (hrest_sub x0 hx0_mem)), min_eq_right (le_of_lt hx0_gt)] at hx0m
            have hy'm : y' - m.1 ∈ B x0.2.1 ⊔ P m.2.2 := by
              have := (B x0.2.1 ⊔ P m.2.2).add_mem hy'x0' hx0m
              simpa [sub_add_sub_cancel] using this
            obtain ⟨b, hbB, p', hp'P, hbp⟩ := mem_sup_iff_exists.1 hy'm
            refine ⟨y' - b, fun x hx => ?_⟩
            rcases (hmem_iff x).1 hx with hxm | hx_rest
            · rw [hxm]
              have heq : (y' - b) - m.1 = p' := by
                have := congrArg (· - b) hbp
                have h1 : (y' - m.1) - b = (y' - b) - m.1 := by abel
                rw [h1, add_sub_cancel_left] at this; exact this
              rw [heq]
              exact mem_sup_iff_exists.2 ⟨0, (B m.2.1).zero_mem, p', hp'P, by simp⟩
            · have hb_le : b ∈ B x.2.1 ⊔ P x.2.2 :=
                mem_sup_iff_exists.2 ⟨b, hB (hx0_min x hx_rest) hbB, 0, (P x.2.2).zero_mem, by simp⟩
              have hsub := (B x.2.1 ⊔ P x.2.2).sub_mem (hy' x hx_rest) hb_le
              have heq : (y' - x.1) - b = (y' - b) - x.1 := by abel
              rwa [heq] at hsub

end TwoChainCRT

section NeumannCovering

variable {G : Type*} [AddCommGroup G]

/-- Relative index `[N : N ⊓ M]` as a `Nat` (`0` iff infinite). -/
noncomputable def relIdx (N M : AddSubgroup G) : ℕ :=
  @dite _ (Finite (N ⧸ M.addSubgroupOf N)) (Classical.propDecidable _)
    (fun h => @Fintype.card (N ⧸ M.addSubgroupOf N) (@Fintype.ofFinite _ h)) (fun _ => 0)

theorem relIdx_eq_zero_iff_infinite (N M : AddSubgroup G) :
    relIdx N M = 0 ↔ Infinite (N ⧸ M.addSubgroupOf N) := by
  unfold relIdx
  split_ifs with h
  · letI : Fintype (N ⧸ M.addSubgroupOf N) := @Fintype.ofFinite _ h
    have hpos : 0 < @Fintype.card (N ⧸ M.addSubgroupOf N) (@Fintype.ofFinite _ h) :=
      Fintype.card_pos_iff.2 ⟨0⟩
    exact ⟨fun h0 => by omega, fun _ => False.elim (not_finite (N ⧸ M.addSubgroupOf N))⟩
  · exact ⟨fun _ => not_finite_iff_infinite.1 h, fun _ => rfl⟩

theorem relIdx_pos_iff_finite (N M : AddSubgroup G) :
    0 < relIdx N M ↔ Finite (N ⧸ M.addSubgroupOf N) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, relIdx_eq_zero_iff_infinite, not_infinite_iff_finite]

/-- If `K ≤ N` has finite index in `N` and `M` has infinite index in `N`, then `M` has
    infinite index in `K`. -/
theorem infinite_quot_of_finite_index_le {K N M : AddSubgroup G} (hKN : K ≤ N)
    (hfin : Finite (N ⧸ K.addSubgroupOf N))
    (hinf : Infinite (N ⧸ M.addSubgroupOf N)) :
    Infinite (K ⧸ M.addSubgroupOf K) := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  -- Pick a finite set of coset representatives of `K` in `N` and of `M ⊓ K` in `K`!
  -- Their sums cover `N` modulo `M ⊓ N`, contradicting `Infinite (N ⧸ M.addSubgroupOf N)`!
  have hsurj_K : Function.Surjective (QuotientAddGroup.mk : N → N ⧸ K.addSubgroupOf N) :=
    QuotientAddGroup.mk_surjective
  choose repK hrepK using hsurj_K
  have hsurj_M : Function.Surjective (QuotientAddGroup.mk : K → K ⧸ M.addSubgroupOf K) :=
    QuotientAddGroup.mk_surjective
  choose repM hrepM using hsurj_M
  let f : (N ⧸ K.addSubgroupOf N) × (K ⧸ M.addSubgroupOf K) → (N ⧸ M.addSubgroupOf N) :=
    fun p => QuotientAddGroup.mk (repK p.1 + ⟨(repM p.2).1, hKN (repM p.2).2⟩)
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let qK : N ⧸ K.addSubgroupOf N := QuotientAddGroup.mk x
    have hdiffK : x - repK qK ∈ K.addSubgroupOf N := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact (hrepK qK).symm
    have hdiffK' : (x : G) - (repK qK : G) ∈ K := hdiffK
    let kElem : K := ⟨(x : G) - (repK qK : G), hdiffK'⟩
    let qM : K ⧸ M.addSubgroupOf K := QuotientAddGroup.mk kElem
    have hdiffM : kElem - repM qM ∈ M.addSubgroupOf K := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact (hrepM qM).symm
    refine ⟨(qK, qM), ?_⟩
    dsimp only [f]
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change ((repK qK : G) + (repM qM : G)) - (x : G) ∈ M
    have h1 : (kElem : G) - (repM qM : G) ∈ M := hdiffM
    have h2 := M.neg_mem h1
    have heq : -((kElem : G) - (repM qM : G)) = ((repK qK : G) + (repM qM : G)) - (x : G) := by
      dsimp only [kElem]; abel
    rwa [heq] at h2
  haveI : Finite ((N ⧸ K.addSubgroupOf N) × (K ⧸ M.addSubgroupOf K)) := inferInstance
  haveI : Finite (N ⧸ M.addSubgroupOf N) := Finite.of_surjective f hf_surj
  exact not_finite (N ⧸ M.addSubgroupOf N)

/-- If `K` is a subgroup and `M1, ..., Mn` are subgroups of finite index in `K`, then their
    intersection has finite index in `K`. -/
theorem finite_quot_iInf_list (N : AddSubgroup G) :
    ∀ (l : List (G × AddSubgroup G)),
      (∀ x ∈ l, Finite (N ⧸ x.2.addSubgroupOf N)) →
      Finite (N ⧸ (l.foldr (fun x acc => x.2 ⊓ acc) N).addSubgroupOf N)
  | [], _ => by
    simp only [List.foldr_nil]
    have : Subsingleton (N ⧸ N.addSubgroupOf N) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact N.sub_mem x.2 y.2⟩
    infer_instance
  | x :: xs, hfin => by
    simp only [List.foldr_cons]
    have hx : Finite (N ⧸ x.2.addSubgroupOf N) := hfin x (by simp)
    have hxs : Finite (N ⧸ (xs.foldr (fun y acc => y.2 ⊓ acc) N).addSubgroupOf N) :=
      finite_quot_iInf_list N xs (fun y hy => hfin y (by simp [hy]))
    let L := xs.foldr (fun y acc => y.2 ⊓ acc) N
    let φ : N ⧸ (x.2 ⊓ L).addSubgroupOf N → (N ⧸ x.2.addSubgroupOf N) × (N ⧸ L.addSubgroupOf N) :=
      QuotientAddGroup.lift ((x.2 ⊓ L).addSubgroupOf N)
        (AddMonoidHom.prod (QuotientAddGroup.mk' (x.2.addSubgroupOf N))
          (QuotientAddGroup.mk' (L.addSubgroupOf N)))
        (by
          intro a ha
          exact Prod.ext ((QuotientAddGroup.eq_zero_iff a).2 ha.1)
            ((QuotientAddGroup.eq_zero_iff a).2 ha.2))
    have hinj : Function.Injective φ := by
      intro a b hab
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
      have h1 : (QuotientAddGroup.mk u : N ⧸ x.2.addSubgroupOf N) = QuotientAddGroup.mk v :=
        congrArg Prod.fst hab
      have h2 : (QuotientAddGroup.mk u : N ⧸ L.addSubgroupOf N) = QuotientAddGroup.mk v :=
        congrArg Prod.snd hab
      have h1' : u - v ∈ x.2.addSubgroupOf N := QuotientAddGroup.eq_iff_sub_mem.1 h1
      have h2' : u - v ∈ L.addSubgroupOf N := QuotientAddGroup.eq_iff_sub_mem.1 h2
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨h1', h2'⟩
    exact Finite.of_injective φ hinj

/-- **Neumann's Infinite-Index Lemma**: A coset `y0 + K` cannot be covered by finitely many
    cosets of subgroups `M_i` that ALL have infinite index in `K`. -/
theorem exists_avoid_infinite_index_cosets (K : AddSubgroup G) :
    ∀ (m : ℕ) (subs : List (AddSubgroup G)), subs.length ≤ m →
      (∀ M ∈ subs, Infinite (K ⧸ M.addSubgroupOf K)) →
      ∀ (y0 : G) (forb : List (G × AddSubgroup G)),
        (∀ x ∈ forb, x.2 ∈ subs) →
        ∃ y : G, y - y0 ∈ K ∧ ∀ x ∈ forb, y - x.1 ∉ x.2
  | 0, subs, hlen, _, y0, forb, hsub => by
    have hnil : subs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨y0, by simp [K.zero_mem], fun x hx => ?_⟩
    exact absurd (hsub x hx) (by simp)
  | m + 1, subs, hlen, hinf, y0, forb, hsub => by
    classical
    cases subs with
    | nil =>
      refine ⟨y0, by simp [K.zero_mem], fun x hx => ?_⟩
      exact absurd (hsub x hx) (by simp)
    | cons M0 rest =>
      have hM0_inf : Infinite (K ⧸ M0.addSubgroupOf K) := hinf M0 (by simp)
      have hrest_len : rest.length ≤ m := by simp at hlen; omega
      have hrest_inf : ∀ M ∈ rest, Infinite (K ⧸ M.addSubgroupOf K) := fun M hM => hinf M (by simp [hM])
      by_contra hcov
      push Not at hcov
      -- Split `forb` into `same` (`x.2 = M0`) and `other` (`x.2 ≠ M0`, so `x.2 ∈ rest`).
      let same := forb.filter fun x => decide (x.2 = M0)
      let other := forb.filter fun x => decide (x.2 ≠ M0)
      -- Since `K ⧸ M0.addSubgroupOf K` is infinite, pick `z ∈ K` avoiding all `same` cosets!
      have hex_z : ∃ z : K, ∀ x ∈ same, (y0 + (z : G)) - x.1 ∉ M0 := by
        -- For each `x ∈ same` that hits `y0 + K`, it hits a single coset in `K ⧸ M0.addSubgroupOf K`.
        let hitQ : Finset (K ⧸ M0.addSubgroupOf K) :=
          (same.filterMap fun x =>
            if h : ∃ w : K, (y0 + (w : G)) - x.1 ∈ M0 then
              some (QuotientAddGroup.mk h.choose)
            else none).toFinset
        obtain ⟨q, hq_not⟩ := Infinite.exists_notMem_finset hitQ
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
        refine ⟨z, fun x hx hmem => hq_not ?_⟩
        refine List.mem_toFinset.2 (List.mem_filterMap.2 ⟨x, hx, ?_⟩)
        have hexw : ∃ w : K, (y0 + (w : G)) - x.1 ∈ M0 := ⟨z, hmem⟩
        simp only [hexw, ↓reduceDIte, Option.some.injEq]
        rw [QuotientAddGroup.eq_iff_sub_mem]
        change (hexw.choose : G) - (z : G) ∈ M0
        have h1 : (y0 + (hexw.choose : G)) - x.1 ∈ M0 := hexw.choose_spec
        have hsub' := M0.sub_mem h1 hmem
        have heq : ((y0 + (hexw.choose : G)) - x.1) - ((y0 + (z : G)) - x.1) =
            (hexw.choose : G) - (z : G) := by abel
        rwa [heq] at hsub'
      obtain ⟨z, hz_av⟩ := hex_z
      let a : G := y0 + (z : G)
      -- Every element of `a + (K ⊓ M0)` is in `y0 + K` and avoids all `same`, so must be covered by `other`!
      have hcov_a : ∀ u : G, u ∈ K ⊓ M0 → ∃ x ∈ other, (a + u) - x.1 ∈ x.2 := by
        intro u hu
        have hau_K : (a + u) - y0 ∈ K := by
          have : (a + u) - y0 = (z : G) + u := by dsimp only [a]; abel
          rw [this]; exact K.add_mem z.2 hu.1
        obtain ⟨x, hx_mem, hx_hit⟩ := hcov (a + u) hau_K
        by_cases hM : x.2 = M0
        · exfalso
          have hx_same : x ∈ same := List.mem_filter.2 ⟨hx_mem, by simp [hM]⟩
          apply hz_av x hx_same
          have h1 : (a + u) - x.1 ∈ M0 := hM ▸ hx_hit
          have h2 := M0.sub_mem h1 hu.2
          have heq : (a + u) - x.1 - u = (y0 + (z : G)) - x.1 := by dsimp only [a]; abel
          rwa [heq] at h2
        · exact ⟨x, List.mem_filter.2 ⟨hx_mem, by simp [hM]⟩, hx_hit⟩
      -- Now replace every `x ∈ same` that intersects `y0 + K` by translates of `other`!
      let extra : List (G × AddSubgroup G) :=
        same.flatMap fun x =>
          if h : ∃ b : G, b - y0 ∈ K ∧ b - x.1 ∈ M0 then
            other.map fun c => (c.1 + h.choose - a, c.2)
          else []
      let forb' := other ++ extra
      have hforb'_sub : ∀ x ∈ forb', x.2 ∈ rest := by
        intro x hx
        simp only [forb', List.mem_append] at hx
        rcases hx with ho | he
        · have hx_in := (List.mem_filter.1 ho).1
          have hx_ne : x.2 ≠ M0 := by simpa using (List.mem_filter.1 ho).2
          rcases List.mem_cons.1 (hsub x hx_in) with heq | hrest
          · exact absurd heq hx_ne
          · exact hrest
        · simp only [extra, List.mem_flatMap] at he
          obtain ⟨s, _, hs⟩ := he
          split_ifs at hs with hex
          · obtain ⟨c, hc_o, rfl⟩ := List.mem_map.1 hs
            have hc_in := (List.mem_filter.1 hc_o).1
            have hc_ne : c.2 ≠ M0 := by simpa using (List.mem_filter.1 hc_o).2
            rcases List.mem_cons.1 (hsub c hc_in) with heq | hrest
            · exact absurd heq hc_ne
            · exact hrest
          · simp at hs
      -- By IH on `rest`, there is `y ∈ y0 + K` avoiding `forb'`!
      obtain ⟨y, hyK, hy_av⟩ := exists_avoid_infinite_index_cosets K m rest hrest_len hrest_inf y0 forb' hforb'_sub
      obtain ⟨x, hx_mem, hx_hit⟩ := hcov y hyK
      by_cases hM : x.2 = M0
      · have hx_same : x ∈ same := List.mem_filter.2 ⟨hx_mem, by simp [hM]⟩
        have hex_b : ∃ b : G, b - y0 ∈ K ∧ b - x.1 ∈ M0 := ⟨y, hyK, hM ▸ hx_hit⟩
        let b := hex_b.choose
        have hbK : b - y0 ∈ K := hex_b.choose_spec.1
        have hbM : b - x.1 ∈ M0 := hex_b.choose_spec.2
        have hyb_KM : y - b ∈ K ⊓ M0 := by
          refine ⟨?_, ?_⟩
          · have := K.sub_mem hyK hbK; simpa [sub_sub_sub_cancel_right] using this
          · have := M0.sub_mem (hM ▸ hx_hit) hbM; simpa [sub_sub_sub_cancel_right] using this
        obtain ⟨c, hc_o, hc_hit⟩ := hcov_a (y - b) hyb_KM
        have hc_in_forb' : (c.1 + b - a, c.2) ∈ forb' := by
          refine List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx_same, ?_⟩)
          simp only [hex_b, ↓reduceDIte]
          exact List.mem_map.2 ⟨c, hc_o, rfl⟩
        apply hy_av (c.1 + b - a, c.2) hc_in_forb'
        have heq : y - (c.1 + b - a) = (a + (y - b)) - c.1 := by abel
        rwa [heq]
      · exact hy_av x (List.mem_append_left _ (List.mem_filter.2 ⟨hx_mem, by simp [hM]⟩)) hx_hit

/-- **Neumann's Covering Theorem (Dropping Infinite-Index Cosets)**:
    If `y0 + N` has an element avoiding all finite-index cosets in `forb`, then it has an
    element avoiding ALL cosets in `forb` (including all infinite-index ones). -/
theorem neumann_drop_infinite (N : AddSubgroup G) (y0 : G)
    (forb : List (G × AddSubgroup G))
    (hfin_av : ∃ y : G, y - y0 ∈ N ∧ ∀ x ∈ forb, 0 < relIdx N x.2 → y - x.1 ∉ x.2) :
    ∃ y : G, y - y0 ∈ N ∧ ∀ x ∈ forb, y - x.1 ∉ x.2 := by
  classical
  let finL := forb.filter fun x => decide (0 < relIdx N x.2)
  let infL := forb.filter fun x => decide (relIdx N x.2 = 0)
  let K := finL.foldr (fun x acc => x.2 ⊓ acc) N
  have hKN : K ≤ N := by
    dsimp only [K]
    induction finL with
    | nil => exact le_refl N
    | cons _ _ ih => exact le_trans inf_le_right ih
  have hK_le : ∀ x ∈ finL, K ≤ x.2 := by
    suffices ∀ l : List (G × AddSubgroup G), ∀ x ∈ l, l.foldr (fun y acc => y.2 ⊓ acc) N ≤ x.2 from
      this finL
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons hd tl ih =>
      intro x hx
      simp only [List.mem_cons, List.foldr_cons] at hx ⊢
      rcases hx with rfl | htl
      · exact inf_le_left
      · exact le_trans inf_le_right (ih x htl)
  have hfin_K : Finite (N ⧸ K.addSubgroupOf N) :=
    finite_quot_iInf_list N finL fun x hx =>
      (relIdx_pos_iff_finite N x.2).1 (by simpa using (List.mem_filter.1 hx).2)
  obtain ⟨y1, hy1N, hy1_av⟩ := hfin_av
  have hinf_K : ∀ M ∈ infL.map Prod.snd, Infinite (K ⧸ M.addSubgroupOf K) := by
    intro M hM
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hM
    have hinf_N : Infinite (N ⧸ x.2.addSubgroupOf N) :=
      (relIdx_eq_zero_iff_infinite N x.2).1 (by simpa using (List.mem_filter.1 hx).2)
    exact infinite_quot_of_finite_index_le hKN hfin_K hinf_N
  obtain ⟨y, hyK, hy_inf⟩ :=
    exists_avoid_infinite_index_cosets K (infL.map Prod.snd).length (infL.map Prod.snd) (le_refl _)
      hinf_K y1 infL (fun x hx => List.mem_map.2 ⟨x, hx, rfl⟩)
  refine ⟨y, ?_, fun x hx hhit => ?_⟩
  · have := N.add_mem (hKN hyK) hy1N; simpa [sub_add_sub_cancel] using this
  · by_cases hpos : 0 < relIdx N x.2
    · have hx_fin : x ∈ finL := List.mem_filter.2 ⟨hx, by simp [hpos]⟩
      apply hy1_av x hx hpos
      have h1 := x.2.sub_mem hhit (hK_le x hx_fin hyK)
      have heq : (y - x.1) - (y - y1) = y1 - x.1 := by abel
      rwa [heq] at h1
    · have h0 : relIdx N x.2 = 0 := by omega
      exact hy_inf x (List.mem_filter.2 ⟨hx, by simp [h0]⟩) hhit

/-- Multiplicativity of finite relative index: if `K ≤ M ≤ N` and `N / K` is finite,
    then `relIdx N K = relIdx N M * relIdx M K`. -/
theorem relIdx_mul_of_le {K M N : AddSubgroup G} (hKM : K ≤ M) (hMN : M ≤ N)
    (hfin : Finite (N ⧸ K.addSubgroupOf N)) :
    relIdx N K = relIdx N M * relIdx M K := by
  -- Map `N ⧸ K` onto `N ⧸ M`, every fiber has cardinality `relIdx M K`!
  have hfin_NM : Finite (N ⧸ M.addSubgroupOf N) := by
    let π : N ⧸ K.addSubgroupOf N → N ⧸ M.addSubgroupOf N :=
      QuotientAddGroup.lift (K.addSubgroupOf N) (QuotientAddGroup.mk' (M.addSubgroupOf N))
        (fun a ha => (QuotientAddGroup.eq_zero_iff a).2 (hKM ha))
    have hsurj : Function.Surjective π := fun q => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    exact Finite.of_surjective π hsurj
  have hfin_MK : Finite (M ⧸ K.addSubgroupOf M) := by
    let ι : M ⧸ K.addSubgroupOf M → N ⧸ K.addSubgroupOf N :=
      QuotientAddGroup.lift (K.addSubgroupOf M)
        ((QuotientAddGroup.mk' (K.addSubgroupOf N)).comp (AddSubgroup.inclusion hMN))
        (fun a ha => (QuotientAddGroup.eq_zero_iff _).2 ha)
    have hinj : Function.Injective ι := fun a b hab => by
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
      have h1 : (QuotientAddGroup.mk ⟨u.1, hMN u.2⟩ : N ⧸ K.addSubgroupOf N) =
          QuotientAddGroup.mk ⟨v.1, hMN v.2⟩ := hab
      have h2 : (⟨u.1, hMN u.2⟩ : N) - ⟨v.1, hMN v.2⟩ ∈ K.addSubgroupOf N :=
        QuotientAddGroup.eq_iff_sub_mem.1 h1
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact h2
    exact Finite.of_injective ι hinj
  -- Bijection `(N ⧸ M) × (M ⧸ K) → N ⧸ K` via a section `rep : N ⧸ M → N`!
  have hsurj_M : Function.Surjective (QuotientAddGroup.mk : N → N ⧸ M.addSubgroupOf N) :=
    QuotientAddGroup.mk_surjective
  choose rep hrep using hsurj_M
  let ι : M ⧸ K.addSubgroupOf M → N ⧸ K.addSubgroupOf N :=
    QuotientAddGroup.lift (K.addSubgroupOf M)
      ((QuotientAddGroup.mk' (K.addSubgroupOf N)).comp (AddSubgroup.inclusion hMN))
      (fun a ha => (QuotientAddGroup.eq_zero_iff _).2 ha)
  let f : (N ⧸ M.addSubgroupOf N) × (M ⧸ K.addSubgroupOf M) → (N ⧸ K.addSubgroupOf N) :=
    fun p => QuotientAddGroup.mk (rep p.1) + ι p.2
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨q1, r1⟩ ⟨q2, r2⟩ heq
      obtain ⟨m1, rfl⟩ := QuotientAddGroup.mk_surjective r1
      obtain ⟨m2, rfl⟩ := QuotientAddGroup.mk_surjective r2
      have hsub : ((rep q1 : G) + (m1 : G)) - ((rep q2 : G) + (m2 : G)) ∈ K := by
        have h1 : (QuotientAddGroup.mk (rep q1 + ⟨m1.1, hMN m1.2⟩) : N ⧸ K.addSubgroupOf N) =
            QuotientAddGroup.mk (rep q2 + ⟨m2.1, hMN m2.2⟩) := heq
        have h1' : (rep q1 + ⟨m1.1, hMN m1.2⟩ : N) - (rep q2 + ⟨m2.1, hMN m2.2⟩) ∈ K.addSubgroupOf N :=
          QuotientAddGroup.eq_iff_sub_mem.1 h1
        exact h1'
      have hq : q1 = q2 := by
        rw [← hrep q1, ← hrep q2, QuotientAddGroup.eq_iff_sub_mem]
        change (rep q1 : G) - (rep q2 : G) ∈ M
        have h1 := M.sub_mem (hKM hsub) (M.sub_mem m1.2 m2.2)
        have heq1 : ((rep q1 : G) + (m1 : G)) - ((rep q2 : G) + (m2 : G)) - ((m1 : G) - (m2 : G)) =
            (rep q1 : G) - (rep q2 : G) := by abel
        rwa [heq1] at h1
      subst hq
      congr 1
      rw [QuotientAddGroup.eq_iff_sub_mem]
      change (m1 : G) - (m2 : G) ∈ K
      have heq2 : ((rep q1 : G) + (m1 : G)) - ((rep q1 : G) + (m2 : G)) = (m1 : G) - (m2 : G) := by abel
      rwa [heq2] at hsub
    · intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      let qM : N ⧸ M.addSubgroupOf N := QuotientAddGroup.mk x
      have hxM : (x : G) - (rep qM : G) ∈ M := by
        have : x - rep qM ∈ M.addSubgroupOf N :=
          QuotientAddGroup.eq_iff_sub_mem.1 (hrep qM).symm
        exact this
      refine ⟨(qM, QuotientAddGroup.mk ⟨(x : G) - (rep qM : G), hxM⟩), ?_⟩
      change (QuotientAddGroup.mk (rep qM + ⟨(x : G) - (rep qM : G), hMN hxM⟩) : N ⧸ K.addSubgroupOf N) =
          QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq_iff_sub_mem]
      change ((rep qM : G) + ((x : G) - (rep qM : G))) - (x : G) ∈ K
      have : ((rep qM : G) + ((x : G) - (rep qM : G))) - (x : G) = 0 := by abel
      rw [this]; exact K.zero_mem
  unfold relIdx
  simp only [hfin, hfin_NM, hfin_MK, ↓reduceDIte]
  letI : Fintype (N ⧸ K.addSubgroupOf N) := @Fintype.ofFinite _ hfin
  letI : Fintype (N ⧸ M.addSubgroupOf N) := @Fintype.ofFinite _ hfin_NM
  letI : Fintype (M ⧸ K.addSubgroupOf M) := @Fintype.ofFinite _ hfin_MK
  have hcard := Fintype.card_of_bijective hf_bij
  rw [Fintype.card_prod] at hcard
  exact hcard.symm

/-- `relIdx N (M1 ⊓ M2) ≤ relIdx N M1 * relIdx N M2` when both are finite. -/
theorem relIdx_inf_le (N M1 M2 : AddSubgroup G)
    (h1 : Finite (N ⧸ M1.addSubgroupOf N)) (h2 : Finite (N ⧸ M2.addSubgroupOf N)) :
    relIdx N (M1 ⊓ M2) ≤ relIdx N M1 * relIdx N M2 := by
  let φ : N ⧸ (M1 ⊓ M2).addSubgroupOf N → (N ⧸ M1.addSubgroupOf N) × (N ⧸ M2.addSubgroupOf N) :=
    QuotientAddGroup.lift ((M1 ⊓ M2).addSubgroupOf N)
      (AddMonoidHom.prod (QuotientAddGroup.mk' (M1.addSubgroupOf N))
        (QuotientAddGroup.mk' (M2.addSubgroupOf N)))
      (fun a ha => Prod.ext ((QuotientAddGroup.eq_zero_iff a).2 ha.1)
        ((QuotientAddGroup.eq_zero_iff a).2 ha.2))
  have hinj : Function.Injective φ := fun a b hab => by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    have h1' : u - v ∈ M1.addSubgroupOf N := QuotientAddGroup.eq_iff_sub_mem.1 (congrArg Prod.fst hab)
    have h2' : u - v ∈ M2.addSubgroupOf N := QuotientAddGroup.eq_iff_sub_mem.1 (congrArg Prod.snd hab)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨h1', h2'⟩
  have hfin12 : Finite (N ⧸ (M1 ⊓ M2).addSubgroupOf N) := Finite.of_injective φ hinj
  unfold relIdx
  simp only [h1, h2, hfin12, ↓reduceDIte]
  letI : Fintype (N ⧸ M1.addSubgroupOf N) := @Fintype.ofFinite _ h1
  letI : Fintype (N ⧸ M2.addSubgroupOf N) := @Fintype.ofFinite _ h2
  letI : Fintype (N ⧸ (M1 ⊓ M2).addSubgroupOf N) := @Fintype.ofFinite _ hfin12
  have hle := Fintype.card_le_of_injective φ hinj
  rwa [Fintype.card_prod] at hle

/-- `relIdx K M` is at least `relIdx N M / relIdx N K` when `K ≤ N` and `N / K` and `N / M` are finite. -/
theorem relIdx_le_mul_of_le {K N M : AddSubgroup G} (hKN : K ≤ N)
    (hfinK : Finite (N ⧸ K.addSubgroupOf N)) (hfinM : Finite (N ⧸ M.addSubgroupOf N)) :
    relIdx N M ≤ relIdx N K * relIdx K M := by
  have hfinKM : Finite (N ⧸ (K ⊓ M).addSubgroupOf N) := by
    have h := relIdx_inf_le N K M hfinK hfinM
    have hpos : 0 < relIdx N K := (relIdx_pos_iff_finite N K).2 hfinK
    have hposM : 0 < relIdx N M := (relIdx_pos_iff_finite N M).2 hfinM
    -- Direct injection into `(N ⧸ K) × (N ⧸ M)`:
    let φ : N ⧸ (K ⊓ M).addSubgroupOf N → (N ⧸ K.addSubgroupOf N) × (N ⧸ M.addSubgroupOf N) :=
      QuotientAddGroup.lift ((K ⊓ M).addSubgroupOf N)
        (AddMonoidHom.prod (QuotientAddGroup.mk' (K.addSubgroupOf N))
          (QuotientAddGroup.mk' (M.addSubgroupOf N)))
        (fun a ha => Prod.ext ((QuotientAddGroup.eq_zero_iff a).2 ha.1)
          ((QuotientAddGroup.eq_zero_iff a).2 ha.2))
    have hinj : Function.Injective φ := fun a b hab => by
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
      have h1' : u - v ∈ K.addSubgroupOf N := QuotientAddGroup.eq_iff_sub_mem.1 (congrArg Prod.fst hab)
      have h2' : u - v ∈ M.addSubgroupOf N := QuotientAddGroup.eq_iff_sub_mem.1 (congrArg Prod.snd hab)
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨h1', h2'⟩
    exact Finite.of_injective φ hinj
  have h1 : relIdx N (K ⊓ M) = relIdx N K * relIdx K (K ⊓ M) :=
    relIdx_mul_of_le inf_le_left hKN hfinKM
  have h2 : relIdx N (K ⊓ M) = relIdx N (N ⊓ M) * relIdx (N ⊓ M) (K ⊓ M) :=
    relIdx_mul_of_le (inf_le_inf_right M hKN) inf_le_left hfinKM
  -- Notice `relIdx K (K ⊓ M) = relIdx K M` and `relIdx N (N ⊓ M) = relIdx N M`!
  have hKM_eq : (K ⊓ M).addSubgroupOf K = M.addSubgroupOf K := by
    ext x; simp [AddSubgroup.mem_addSubgroupOf, x.2]
  have hNM_eq : (N ⊓ M).addSubgroupOf N = M.addSubgroupOf N := by
    ext x; simp [AddSubgroup.mem_addSubgroupOf, x.2]
  have hrelKM : relIdx K (K ⊓ M) = relIdx K M := by unfold relIdx; rw [hKM_eq]
  have hrelNM : relIdx N (N ⊓ M) = relIdx N M := by unfold relIdx; rw [hNM_eq]
  have hpos_last : 0 < relIdx (N ⊓ M) (K ⊓ M) := by
    rw [relIdx_pos_iff_finite]
    have hmul := relIdx_mul_of_le (inf_le_inf_right M hKN) inf_le_left hfinKM
    by_contra hnot
    have hzero : relIdx (N ⊓ M) (K ⊓ M) = 0 :=
      (relIdx_eq_zero_iff_infinite _ _).2 (not_finite_iff_infinite.1 hnot)
    rw [hzero, mul_zero] at hmul
    have hposKM : 0 < relIdx N (K ⊓ M) := (relIdx_pos_iff_finite _ _).2 hfinKM
    omega
  rw [hrelKM] at h1
  rw [hrelNM] at h2
  calc relIdx N M = relIdx N M * 1 := (mul_one _).symm
    _ ≤ relIdx N M * relIdx (N ⊓ M) (K ⊓ M) := Nat.mul_le_mul_left _ hpos_last
    _ = relIdx N K * relIdx K M := by omega

/-- **3-Line Finite Counting Lemma**: If `y0 + K` is a coset and `forb` is a list of `r`
    finite-index cosets in `K` each of index `> r`, then `y0 + K` has an element avoiding `forb`. -/
theorem exists_avoid_large_finite_cosets (K : AddSubgroup G) (y0 : G)
    (forb : List (G × AddSubgroup G))
    (hfin : ∀ x ∈ forb, Finite (K ⧸ x.2.addSubgroupOf K))
    (hlarge : ∀ x ∈ forb, forb.length < relIdx K x.2) :
    ∃ y : G, y - y0 ∈ K ∧ ∀ x ∈ forb, y - x.1 ∉ x.2 := by
  classical
  let L := forb.foldr (fun x acc => x.2 ⊓ acc) K
  have hLK : L ≤ K := by
    suffices ∀ l : List (G × AddSubgroup G), l.foldr (fun x acc => x.2 ⊓ acc) K ≤ K from this forb
    intro l; induction l with | nil => exact le_refl K | cons _ _ ih => exact le_trans inf_le_right ih
  have hL_le : ∀ x ∈ forb, L ≤ x.2 := by
    suffices ∀ l : List (G × AddSubgroup G), ∀ x ∈ l, l.foldr (fun y acc => y.2 ⊓ acc) K ≤ x.2 from
      this forb
    intro l; induction l with
    | nil => intro x hx; simp at hx
    | cons hd tl ih =>
      intro x hx; simp only [List.mem_cons, List.foldr_cons] at hx ⊢
      rcases hx with rfl | htl; exact inf_le_left; exact le_trans inf_le_right (ih x htl)
  have hfinL : Finite (K ⧸ L.addSubgroupOf K) := finite_quot_iInf_list K forb hfin
  letI : Fintype (K ⧸ L.addSubgroupOf K) := @Fintype.ofFinite _ hfinL
  -- For each `x ∈ forb`, let `S x : Finset (K ⧸ L)` be the set of cosets of `L` in `K` hitting `x.1 + x.2`.
  let hit (x : G × AddSubgroup G) : Finset (K ⧸ L.addSubgroupOf K) :=
    Finset.univ.filter fun q =>
      ∃ u : K, QuotientAddGroup.mk u = q ∧ (y0 + (u : G)) - x.1 ∈ x.2
  have hhit_card : ∀ x ∈ forb, (hit x).card * relIdx K x.2 ≤ Fintype.card (K ⧸ L.addSubgroupOf K) := by
    intro x hx
    have hmul : relIdx K L = relIdx K (K ⊓ x.2) * relIdx (K ⊓ x.2) L :=
      relIdx_mul_of_le (le_inf hLK (hL_le x hx)) inf_le_left hfinL
    have hKeq : (K ⊓ x.2).addSubgroupOf K = x.2.addSubgroupOf K := by
      ext u; simp [AddSubgroup.mem_addSubgroupOf, u.2]
    have hrel_eq : relIdx K (K ⊓ x.2) = relIdx K x.2 := by unfold relIdx; rw [hKeq]
    rw [hrel_eq] at hmul
    have hKL_eq : relIdx K L = Fintype.card (K ⧸ L.addSubgroupOf K) := by
      unfold relIdx; simp only [hfinL, ↓reduceDIte]
    -- Show `(hit x).card ≤ relIdx (K ⊓ x.2) L`!
    by_cases hemp : (hit x).Nonempty
    · obtain ⟨q0, hq0⟩ := hemp
      obtain ⟨u0, hqu0, hu0_hit⟩ := (Finset.mem_filter.1 hq0).2
      have hfin_KxL : Finite ((K ⊓ x.2 : AddSubgroup G) ⧸ L.addSubgroupOf (K ⊓ x.2)) := by
        rw [← relIdx_pos_iff_finite]
        have hposL : 0 < relIdx K L := (relIdx_pos_iff_finite K L).2 hfinL
        by_contra h0; push Not at h0
        have : relIdx (K ⊓ x.2) L = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      letI : Fintype ((K ⊓ x.2 : AddSubgroup G) ⧸ L.addSubgroupOf (K ⊓ x.2)) := @Fintype.ofFinite _ hfin_KxL
      -- Inject `hit x` into `(K ⊓ x.2) ⧸ L` by subtracting `u0`!
      have hmap : ∀ q : hit x, ∃ d : (K ⊓ x.2 : AddSubgroup G),
          QuotientAddGroup.mk (⟨(u0 : G) + (d : G), K.add_mem u0.2 d.2.1⟩ : K) = q.1 := by
        intro ⟨q, hq⟩
        obtain ⟨u, hqu, hu_hit⟩ := (Finset.mem_filter.1 hq).2
        have hd_mem : (u : G) - (u0 : G) ∈ K ⊓ x.2 := by
          refine ⟨K.sub_mem u.2 u0.2, ?_⟩
          have := x.2.sub_mem hu_hit hu0_hit
          have heq : ((y0 + (u : G)) - x.1) - ((y0 + (u0 : G)) - x.1) = (u : G) - (u0 : G) := by abel
          rwa [heq] at this
        refine ⟨⟨(u : G) - (u0 : G), hd_mem⟩, ?_⟩
        dsimp only
        rw [← hqu]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (by dsimp only; abel))
      choose d hd using hmap
      let g : hit x → (K ⊓ x.2 : AddSubgroup G) ⧸ L.addSubgroupOf (K ⊓ x.2) :=
        fun q => QuotientAddGroup.mk (d q)
      have hginj : Function.Injective g := fun q1 q2 heq => by
        have hL_diff' : d q1 - d q2 ∈ L.addSubgroupOf (K ⊓ x.2) := QuotientAddGroup.eq_iff_sub_mem.1 heq
        have hL_diff : (d q1 : G) - (d q2 : G) ∈ L := hL_diff'
        apply Subtype.ext
        rw [← hd q1, ← hd q2, QuotientAddGroup.eq_iff_sub_mem]
        change ((u0 : G) + (d q1 : G)) - ((u0 : G) + (d q2 : G)) ∈ L
        have : ((u0 : G) + (d q1 : G)) - ((u0 : G) + (d q2 : G)) = (d q1 : G) - (d q2 : G) := by abel
        rwa [this]
      have hle_card : (hit x).card ≤ relIdx (K ⊓ x.2) L := by
        have h1 := Fintype.card_le_of_injective g hginj
        simp only [Fintype.card_coe] at h1
        unfold relIdx; simp only [hfin_KxL, ↓reduceDIte]
        exact h1
      calc (hit x).card * relIdx K x.2 ≤ relIdx (K ⊓ x.2) L * relIdx K x.2 :=
            Nat.mul_le_mul_right _ hle_card
        _ = relIdx K L := by rw [mul_comm, hmul]
        _ = Fintype.card (K ⧸ L.addSubgroupOf K) := hKL_eq
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp]
  -- Now sum `(hit x).card` over `x ∈ forb`!
  have hsum_lt : (forb.map fun x => (hit x).card).sum < Fintype.card (K ⧸ L.addSubgroupOf K) := by
    have hmul_sum : (forb.map fun x => (hit x).card).sum * (forb.length + 1) ≤
        forb.length * Fintype.card (K ⧸ L.addSubgroupOf K) := by
      suffices ∀ l : List (G × AddSubgroup G),
          (∀ x ∈ l, (hit x).card * (forb.length + 1) ≤ Fintype.card (K ⧸ L.addSubgroupOf K)) →
          (l.map fun x => (hit x).card).sum * (forb.length + 1) ≤
          l.length * Fintype.card (K ⧸ L.addSubgroupOf K) by
        apply this forb
        intro x hx
        calc (hit x).card * (forb.length + 1)
            ≤ (hit x).card * relIdx K x.2 := Nat.mul_le_mul_left _ (hlarge x hx)
          _ ≤ Fintype.card (K ⧸ L.addSubgroupOf K) := hhit_card x hx
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ha := hl a (by simp)
        have htl := ih (fun x hx => hl x (by simp [hx]))
        omega
    have hpos : 0 < Fintype.card (K ⧸ L.addSubgroupOf K) := Fintype.card_pos_iff.2 ⟨0⟩
    by_contra hge; push Not at hge
    have h1 : Fintype.card (K ⧸ L.addSubgroupOf K) * (forb.length + 1) ≤
        (forb.map fun x => (hit x).card).sum * (forb.length + 1) :=
      Nat.mul_le_mul_right _ hge
    have h2 : Fintype.card (K ⧸ L.addSubgroupOf K) * (forb.length + 1) ≤
        forb.length * Fintype.card (K ⧸ L.addSubgroupOf K) := le_trans h1 hmul_sum
    have h3 : Fintype.card (K ⧸ L.addSubgroupOf K) * (forb.length + 1) =
        forb.length * Fintype.card (K ⧸ L.addSubgroupOf K) + Fintype.card (K ⧸ L.addSubgroupOf K) := by
      ring
    omega
  -- Therefore the union of `hit x` over `x ∈ forb` does NOT cover `Finset.univ`!
  let covered : Finset (K ⧸ L.addSubgroupOf K) := forb.foldr (fun x acc => hit x ∪ acc) ∅
  have hcov_le : covered.card ≤ (forb.map fun x => (hit x).card).sum := by
    suffices ∀ l : List (G × AddSubgroup G),
        (l.foldr (fun x acc => hit x ∪ acc) ∅).card ≤ (l.map fun x => (hit x).card).sum from this forb
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
  have hne_univ : covered ≠ Finset.univ := fun heq => by
    have := hcov_le; rw [heq, Finset.card_univ] at this; omega
  have hex_q : ∃ q : K ⧸ L.addSubgroupOf K, q ∉ covered := by
    by_contra hall; push Not at hall
    exact hne_univ (Finset.eq_univ_of_forall hall)
  obtain ⟨q, hq_not⟩ := hex_q
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨y0 + (u : G), by simpa using u.2, fun x hx hmem => hq_not ?_⟩
  have hmem_cov : ∀ l : List (G × AddSubgroup G), x ∈ l →
      (QuotientAddGroup.mk u : K ⧸ L.addSubgroupOf K) ∈ hit x →
      (QuotientAddGroup.mk u : K ⧸ L.addSubgroupOf K) ∈ l.foldr (fun y acc => hit y ∪ acc) ∅ := by
    intro l hl hhit_u
    induction l with
    | nil => simp at hl
    | cons a tl ih =>
      simp only [List.mem_cons, List.foldr_cons, Finset.mem_union] at hl ⊢
      rcases hl with rfl | htl; exact Or.inl hhit_u; exact Or.inr (ih htl)
  exact hmem_cov forb hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, rfl, hmem⟩)

/-- **Neumann + Greedy Drop Theorem**:
    Given `J : Finset (Fin forb.length)` such that every `j ∈ J` has finite index in `N`,
    and every `j ∉ J` either has infinite index OR has `forb.length * (∏ i ∈ J, relIdx N (forb[i].2)) < relIdx N (forb[j].2)`,
    avoiding ALL of `forb` on `y0 + N` is equivalent to avoiding ONLY `J`! -/
theorem neumann_drop_large (N : AddSubgroup G) (y0 : G)
    (forb : List (G × AddSubgroup G)) (J : Finset (Fin forb.length))
    (hJ_fin : ∀ j ∈ J, 0 < relIdx N forb[j.val].2)
    (hJ_large : ∀ j : Fin forb.length, j ∉ J →
      relIdx N forb[j.val].2 = 0 ∨
      forb.length * (J.prod fun i => relIdx N forb[i.val].2) < relIdx N forb[j.val].2) :
    (∃ y : G, y - y0 ∈ N ∧ ∀ j : Fin forb.length, y - forb[j.val].1 ∉ forb[j.val].2) ↔
    (∃ y : G, y - y0 ∈ N ∧ ∀ j ∈ J, y - forb[j.val].1 ∉ forb[j.val].2) := by
  classical
  constructor
  · rintro ⟨y, hyN, hav⟩; exact ⟨y, hyN, fun j _ => hav j⟩
  · rintro ⟨y1, hy1N, hy1_av⟩
    -- First drop infinite-index cosets using `neumann_drop_infinite`!
    suffices hfin_only : ∃ y : G, y - y0 ∈ N ∧ ∀ x ∈ forb, 0 < relIdx N x.2 → y - x.1 ∉ x.2 by
      obtain ⟨y, hyN, hav⟩ := neumann_drop_infinite N y0 forb hfin_only
      exact ⟨y, hyN, fun j => hav _ (List.getElem_mem j.isLt)⟩
    -- Let `K := N ⊓ ⨅ i ∈ J, forb[i].2`!
    let Jlist : List (G × AddSubgroup G) := J.toList.map fun i => forb[i.val]
    let K := Jlist.foldr (fun x acc => x.2 ⊓ acc) N
    have hKN : K ≤ N := by
      suffices ∀ l : List (G × AddSubgroup G), l.foldr (fun x acc => x.2 ⊓ acc) N ≤ N from this Jlist
      intro l; induction l with | nil => exact le_refl N | cons _ _ ih => exact le_trans inf_le_right ih
    have hK_le : ∀ j ∈ J, K ≤ forb[j.val].2 := by
      intro j hj
      have hj_mem : forb[j.val] ∈ Jlist := List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩
      suffices ∀ l : List (G × AddSubgroup G), ∀ x ∈ l, l.foldr (fun y acc => y.2 ⊓ acc) N ≤ x.2 from
        this Jlist _ hj_mem
      intro l; induction l with
      | nil => intro x hx; simp at hx
      | cons a tl ih =>
        intro x hx; simp only [List.mem_cons, List.foldr_cons] at hx ⊢
        rcases hx with rfl | htl; exact inf_le_left; exact le_trans inf_le_right (ih x htl)
    have hfinK : Finite (N ⧸ K.addSubgroupOf N) :=
      finite_quot_iInf_list N Jlist fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (relIdx_pos_iff_finite N _).1 (hJ_fin i (Finset.mem_toList.1 hi))
    have hrelK_le : relIdx N K ≤ J.prod fun i => relIdx N forb[i.val].2 := by
      have hprod_eq : (Jlist.map fun x => relIdx N x.2).prod = J.prod fun i => relIdx N forb[i.val].2 := by
        simp only [Jlist, List.map_map, Function.comp_def]
        rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList J]
        simp [Multiset.prod_coe]
      rw [← hprod_eq]
      suffices ∀ l : List (G × AddSubgroup G),
          (∀ x ∈ l, Finite (N ⧸ x.2.addSubgroupOf N)) →
          relIdx N (l.foldr (fun x acc => x.2 ⊓ acc) N) ≤ (l.map fun x => relIdx N x.2).prod by
        apply this Jlist
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (relIdx_pos_iff_finite N _).1 (hJ_fin i (Finset.mem_toList.1 hi))
      intro l hl
      induction l with
      | nil =>
        simp only [List.foldr_nil, List.map_nil, List.prod_nil]
        have hsub : Subsingleton (N ⧸ N.addSubgroupOf N) := ⟨fun a b => by
          obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
          obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
          rw [QuotientAddGroup.eq_iff_sub_mem]; exact N.sub_mem u.2 v.2⟩
        have hfinN : Finite (N ⧸ N.addSubgroupOf N) := inferInstance
        unfold relIdx; simp only [hfinN, ↓reduceDIte]
        letI : Fintype (N ⧸ N.addSubgroupOf N) := @Fintype.ofFinite _ hfinN
        exact Fintype.card_le_one_iff_subsingleton.2 hsub
      | cons a tl ih =>
        simp only [List.foldr_cons, List.map_cons, List.prod_cons]
        have ha : Finite (N ⧸ a.2.addSubgroupOf N) := hl a (by simp)
        have htl : Finite (N ⧸ (tl.foldr (fun x acc => x.2 ⊓ acc) N).addSubgroupOf N) :=
          finite_quot_iInf_list N tl (fun x hx => hl x (by simp [hx]))
        exact le_trans (relIdx_inf_le N a.2 _ ha htl)
          (Nat.mul_le_mul_left _ (ih fun x hx => hl x (by simp [hx])))
    -- Collect the remaining finite-index cosets `restFin` outside `J`!
    let restIdx : List (Fin forb.length) :=
      (List.finRange forb.length).filter fun j => decide (j ∉ J ∧ 0 < relIdx N forb[j.val].2)
    let restFin : List (G × AddSubgroup G) := restIdx.map fun j => forb[j.val]
    have hrest_len : restFin.length ≤ forb.length := by
      simp only [restFin, List.length_map]
      calc restIdx.length ≤ (List.finRange forb.length).length := List.length_filter_le _ _
        _ = forb.length := List.length_finRange
    have hrest_fin : ∀ x ∈ restFin, Finite (K ⧸ x.2.addSubgroupOf K) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have hj_pos : 0 < relIdx N forb[j.val].2 := (by simpa using (List.mem_filter.1 hj).2 : _ ∧ _).2
      have hfinM : Finite (N ⧸ forb[j.val].2.addSubgroupOf N) := (relIdx_pos_iff_finite _ _).1 hj_pos
      let ι : K ⧸ forb[j.val].2.addSubgroupOf K → N ⧸ forb[j.val].2.addSubgroupOf N :=
        QuotientAddGroup.lift (forb[j.val].2.addSubgroupOf K)
          ((QuotientAddGroup.mk' (forb[j.val].2.addSubgroupOf N)).comp (AddSubgroup.inclusion hKN))
          (fun a ha => (QuotientAddGroup.eq_zero_iff _).2 ha)
      have hinj : Function.Injective ι := fun a b hab => by
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
        have h1 : (⟨u.1, hKN u.2⟩ : N) - ⟨v.1, hKN v.2⟩ ∈ forb[j.val].2.addSubgroupOf N :=
          QuotientAddGroup.eq_iff_sub_mem.1 hab
        rw [QuotientAddGroup.eq_iff_sub_mem]; exact h1
      exact Finite.of_injective ι hinj
    have hrest_large : ∀ x ∈ restFin, restFin.length < relIdx K x.2 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have ⟨hj_notJ, hj_pos⟩ : j ∉ J ∧ 0 < relIdx N forb[j.val].2 := by
        simpa using (List.mem_filter.1 hj).2
      have hfinM : Finite (N ⧸ forb[j.val].2.addSubgroupOf N) := (relIdx_pos_iff_finite _ _).1 hj_pos
      have hbig : forb.length * (J.prod fun i => relIdx N forb[i.val].2) < relIdx N forb[j.val].2 := by
        rcases hJ_large j hj_notJ with h0 | hlt
        · omega
        · exact hlt
      have hmul := relIdx_le_mul_of_le hKN hfinK hfinM
      have h1 : forb.length * relIdx N K < relIdx N K * relIdx K forb[j.val].2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hrelK_le) (lt_of_lt_of_le hbig hmul)
      have hposK : 0 < relIdx N K := (relIdx_pos_iff_finite N K).2 hfinK
      rw [mul_comm (relIdx N K)] at h1
      have h2 : forb.length < relIdx K forb[j.val].2 := Nat.lt_of_mul_lt_mul_right h1
      omega
    obtain ⟨y, hyK, hy_rest⟩ := exists_avoid_large_finite_cosets K y1 restFin hrest_fin hrest_large
    refine ⟨y, ?_, fun x hx hx_pos => ?_⟩
    · have := N.add_mem (hKN hyK) hy1N; simpa [sub_add_sub_cancel] using this
    · obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hx
      let j : Fin forb.length := ⟨i, hi_lt⟩
      by_cases hj : j ∈ J
      · intro hhit
        apply hy1_av j hj
        have h1 := forb[i].2.sub_mem hhit (hK_le j hj hyK)
        have heq : (y - forb[i].1) - (y - y1) = y1 - forb[i].1 := by abel
        rwa [heq] at h1
      · apply hy_rest forb[i]
        exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, by simp [j, hj, hx_pos]⟩, rfl⟩

/-- Alternating sum over `A.powerset` is `1` if `A = ∅` and `0` otherwise. -/
theorem sum_powerset_neg_one {α : Type*} [DecidableEq α] (A : Finset α) :
    A.powerset.sum (fun S => (-1 : ℤ) ^ S.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : (s.powerset.image (insert a)).sum (fun S => (-1 : ℤ) ^ S.card) =
          -(s.powerset.sum fun S => (-1 : ℤ) ^ S.card) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
          rw [Finset.card_insert_of_notMem haS, pow_succ]; ring
        · intro S1 hS1 S2 hS2 heq
          have ha1 : a ∉ S1 := fun h => ha (Finset.mem_powerset.1 hS1 h)
          have ha2 : a ∉ S2 := fun h => ha (Finset.mem_powerset.1 hS2 h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [himg, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.1 hT2
      exact ha (Finset.mem_powerset.1 hT1 (Finset.mem_insert_self a S))

/-- Helper: subgroup intersection over a `Finset (Fin r)`. -/
noncomputable def finsetSubInf {r : ℕ} (N : AddSubgroup G) (forb : List (G × AddSubgroup G))
    (hr : forb.length = r) (S : Finset (Fin r)) : AddSubgroup G :=
  (S.toList.map fun i => forb[i.val]'(by omega)).foldr (fun x acc => x.2 ⊓ acc) N

theorem finsetSubInf_mem_iff {r : ℕ} (N : AddSubgroup G) (forb : List (G × AddSubgroup G))
    (hr : forb.length = r) (S : Finset (Fin r)) (x : G) :
    x ∈ finsetSubInf N forb hr S ↔ x ∈ N ∧ ∀ j ∈ S, x ∈ (forb[j.val]'(by omega)).2 := by
  unfold finsetSubInf
  have hfold : ∀ (l : List (Fin r)),
      x ∈ (l.map fun i => forb[i.val]'(by omega)).foldr (fun y acc => y.2 ⊓ acc) N ↔
      x ∈ N ∧ ∀ j ∈ l, x ∈ (forb[j.val]'(by omega)).2 := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.foldr_cons, AddSubgroup.mem_inf, ih, List.mem_cons, forall_eq_or_imp]
      tauto
  rw [hfold]
  simp only [Finset.mem_toList]

theorem finsetSubInf_le_N {r : ℕ} (N : AddSubgroup G) (forb : List (G × AddSubgroup G))
    (hr : forb.length = r) (S : Finset (Fin r)) :
    finsetSubInf N forb hr S ≤ N := fun x hx => ((finsetSubInf_mem_iff N forb hr S x).1 hx).1

theorem finsetSubInf_anti {r : ℕ} (N : AddSubgroup G) (forb : List (G × AddSubgroup G))
    (hr : forb.length = r) {S1 S2 : Finset (Fin r)} (hsub : S1 ⊆ S2) :
    finsetSubInf N forb hr S2 ≤ finsetSubInf N forb hr S1 := fun x hx => by
  rw [finsetSubInf_mem_iff] at hx ⊢
  exact ⟨hx.1, fun j hj => hx.2 j (hsub hj)⟩

/-- **Inclusion–Exclusion Characterization for Finite-Index Coset Avoidance**:
    For any `J : Finset (Fin forb.length)` whose cosets all have finite index in `N`,
    there exists `y ∈ y0 + N` avoiding all `j ∈ J` iff the alternating sum over `S ⊆ J`
    of `(-1)^|S| * [M_S : K_J]` (restricted to consistent `S`) is strictly positive. -/
theorem exists_avoid_fin_iff_ie (N : AddSubgroup G) (y0 : G)
    (forb : List (G × AddSubgroup G)) (J : Finset (Fin forb.length))
    (hJ_fin : ∀ j ∈ J, 0 < relIdx N forb[j.val].2) :
    (∃ y : G, y - y0 ∈ N ∧ ∀ j ∈ J, y - forb[j.val].1 ∉ forb[j.val].2) ↔
    (0 : ℤ) < J.powerset.sum fun S =>
      (-1 : ℤ) ^ S.card *
        @ite ℤ (∃ y : G, y - y0 ∈ N ∧ ∀ j ∈ S, y - forb[j.val].1 ∈ forb[j.val].2)
          (Classical.propDecidable _)
          ((relIdx N (finsetSubInf N forb rfl J) / relIdx N (finsetSubInf N forb rfl S) : ℕ) : ℤ)
          0 := by
  classical
  let KJ := finsetSubInf N forb rfl J
  have hKJN : KJ ≤ N := finsetSubInf_le_N N forb rfl J
  have hfinKJ : Finite (N ⧸ KJ.addSubgroupOf N) := by
    unfold KJ finsetSubInf
    exact finite_quot_iInf_list N _ fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (relIdx_pos_iff_finite N _).1 (hJ_fin i (Finset.mem_toList.1 hi))
  letI : Fintype (N ⧸ KJ.addSubgroupOf N) := @Fintype.ofFinite _ hfinKJ
  let hit (j : Fin forb.length) : Finset (N ⧸ KJ.addSubgroupOf N) :=
    Finset.univ.filter fun q =>
      ∃ u : N, QuotientAddGroup.mk u = q ∧ (y0 + (u : G)) - forb[j.val].1 ∈ forb[j.val].2
  let inter (S : Finset (Fin forb.length)) : Finset (N ⧸ KJ.addSubgroupOf N) :=
    Finset.univ.filter fun q => ∀ j ∈ S, q ∈ hit j
  -- Key 1: `q ∈ hit j` is independent of the representative `u` of `q` (for `j ∈ J`)!
  have hhit_rep : ∀ j ∈ J, ∀ u : N,
      (QuotientAddGroup.mk u : N ⧸ KJ.addSubgroupOf N) ∈ hit j ↔
      (y0 + (u : G)) - forb[j.val].1 ∈ forb[j.val].2 := by
    intro j hj u
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hqv, hv⟩
      have hdiff' : v - u ∈ KJ.addSubgroupOf N := QuotientAddGroup.eq_iff_sub_mem.1 hqv
      have hdiff : (v : G) - (u : G) ∈ KJ := hdiff'
      have hdiff_j : (v : G) - (u : G) ∈ forb[j.val].2 :=
        ((finsetSubInf_mem_iff N forb rfl J _).1 hdiff).2 j hj
      have hsub := forb[j.val].2.sub_mem hv hdiff_j
      have heq : ((y0 + (v : G)) - forb[j.val].1) - ((v : G) - (u : G)) =
          (y0 + (u : G)) - forb[j.val].1 := by abel
      rwa [heq] at hsub
    · intro hu; exact ⟨u, rfl, hu⟩
  -- Key 2: For every `S ⊆ J`, `(inter S).card` equals the IE term!
  have hinter_card : ∀ S ∈ J.powerset,
      ((inter S).card : ℤ) =
        @ite ℤ (∃ y : G, y - y0 ∈ N ∧ ∀ j ∈ S, y - forb[j.val].1 ∈ forb[j.val].2)
          (Classical.propDecidable _)
          ((relIdx N KJ / relIdx N (finsetSubInf N forb rfl S) : ℕ) : ℤ)
          0 := by
    intro S hS
    have hSJ : S ⊆ J := Finset.mem_powerset.1 hS
    let MS := finsetSubInf N forb rfl S
    have hKJ_MS : KJ ≤ MS := finsetSubInf_anti N forb rfl hSJ
    have hMS_N : MS ≤ N := finsetSubInf_le_N N forb rfl S
    split_ifs with hex
    · obtain ⟨y1, hy1N, hy1S⟩ := hex
      have hmul : relIdx N KJ = relIdx N MS * relIdx MS KJ :=
        relIdx_mul_of_le hKJ_MS hMS_N hfinKJ
      have hposMS : 0 < relIdx N MS := by
        have hposKJ : 0 < relIdx N KJ := (relIdx_pos_iff_finite N KJ).2 hfinKJ
        by_contra h0; push Not at h0
        have : relIdx N MS = 0 := by omega
        rw [this, zero_mul] at hmul; omega
      have hdiv : relIdx N KJ / relIdx N MS = relIdx MS KJ := by
        rw [hmul, Nat.mul_div_right _ hposMS]
      have hfin_MSKJ : Finite (MS ⧸ KJ.addSubgroupOf MS) := by
        rw [← relIdx_pos_iff_finite]
        have hposKJ : 0 < relIdx N KJ := (relIdx_pos_iff_finite N KJ).2 hfinKJ
        by_contra h0; push Not at h0
        have : relIdx MS KJ = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      letI : Fintype (MS ⧸ KJ.addSubgroupOf MS) := @Fintype.ofFinite _ hfin_MSKJ
      -- Bijection `MS ⧸ KJ ≃ inter S` via `d ↦ QuotientAddGroup.mk ((y1 - y0) + d)`!
      let u1 : N := ⟨y1 - y0, hy1N⟩
      let f : MS ⧸ KJ.addSubgroupOf MS → inter S :=
        fun r =>
          let d := (QuotientAddGroup.mk_surjective r).choose
          ⟨QuotientAddGroup.mk (u1 + ⟨d.1, hMS_N d.2⟩), by
            simp only [inter, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj
            rw [hhit_rep j (hSJ hj)]
            have hd_j : (d : G) ∈ forb[j.val].2 := ((finsetSubInf_mem_iff N forb rfl S _).1 d.2).2 j hj
            have hadd := forb[j.val].2.add_mem (hy1S j hj) hd_j
            have heq : (y1 - forb[j.val].1) + (d : G) =
                (y0 + ((u1 : G) + (d : G))) - forb[j.val].1 := by dsimp only [u1]; abel
            rwa [heq] at hadd⟩
      have hf_bij : Function.Bijective f := by
        constructor
        · intro r1 r2 heq
          have h1 := congrArg Subtype.val heq
          dsimp only [f] at h1
          have hsub0 : (u1 + ⟨((QuotientAddGroup.mk_surjective r1).choose : G),
                hMS_N (QuotientAddGroup.mk_surjective r1).choose.2⟩ : N) -
              (u1 + ⟨((QuotientAddGroup.mk_surjective r2).choose : G),
                hMS_N (QuotientAddGroup.mk_surjective r2).choose.2⟩) ∈ KJ.addSubgroupOf N :=
            QuotientAddGroup.eq_iff_sub_mem.1 h1
          have hsub : ((u1 : G) + ((QuotientAddGroup.mk_surjective r1).choose : G)) -
              ((u1 : G) + ((QuotientAddGroup.mk_surjective r2).choose : G)) ∈ KJ := hsub0
          have hsub' : ((QuotientAddGroup.mk_surjective r1).choose : G) -
              ((QuotientAddGroup.mk_surjective r2).choose : G) ∈ KJ := by
            have heq' : ((u1 : G) + ((QuotientAddGroup.mk_surjective r1).choose : G)) -
                ((u1 : G) + ((QuotientAddGroup.mk_surjective r2).choose : G)) =
                ((QuotientAddGroup.mk_surjective r1).choose : G) -
                ((QuotientAddGroup.mk_surjective r2).choose : G) := by abel
            rwa [heq'] at hsub
          rw [← (QuotientAddGroup.mk_surjective r1).choose_spec,
              ← (QuotientAddGroup.mk_surjective r2).choose_spec,
              QuotientAddGroup.eq_iff_sub_mem]
          exact hsub'
        · rintro ⟨q, hq⟩
          obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
          have huS : ∀ j ∈ S, (y0 + (u : G)) - forb[j.val].1 ∈ forb[j.val].2 := fun j hj =>
            (hhit_rep j (hSJ hj) u).1 ((Finset.mem_filter.1 hq).2 j hj)
          have hd_MS : (u : G) - (u1 : G) ∈ MS := by
            rw [finsetSubInf_mem_iff]
            refine ⟨N.sub_mem u.2 u1.2, fun j hj => ?_⟩
            have h1 := forb[j.val].2.sub_mem (huS j hj) (hy1S j hj)
            have heq : ((y0 + (u : G)) - forb[j.val].1) - (y1 - forb[j.val].1) =
                (u : G) - (u1 : G) := by dsimp only [u1]; abel
            rwa [heq] at h1
          let d0 : MS := ⟨(u : G) - (u1 : G), hd_MS⟩
          refine ⟨QuotientAddGroup.mk d0, ?_⟩
          apply Subtype.ext
          dsimp only [f]
          have hdiff0 : (QuotientAddGroup.mk_surjective (QuotientAddGroup.mk d0 : MS ⧸ KJ.addSubgroupOf MS)).choose -
              d0 ∈ KJ.addSubgroupOf MS :=
            QuotientAddGroup.eq_iff_sub_mem.1
              (QuotientAddGroup.mk_surjective (QuotientAddGroup.mk d0 : MS ⧸ KJ.addSubgroupOf MS)).choose_spec
          have hdiff : ((QuotientAddGroup.mk_surjective (QuotientAddGroup.mk d0 : MS ⧸ KJ.addSubgroupOf MS)).choose : G) -
              (d0 : G) ∈ KJ := hdiff0
          rw [QuotientAddGroup.eq_iff_sub_mem]
          change ((u1 : G) + ((QuotientAddGroup.mk_surjective (QuotientAddGroup.mk d0 : MS ⧸ KJ.addSubgroupOf MS)).choose : G)) -
              (u : G) ∈ KJ
          have heq : ((u1 : G) + ((QuotientAddGroup.mk_surjective (QuotientAddGroup.mk d0 : MS ⧸ KJ.addSubgroupOf MS)).choose : G)) -
              (u : G) =
              ((QuotientAddGroup.mk_surjective (QuotientAddGroup.mk d0 : MS ⧸ KJ.addSubgroupOf MS)).choose : G) -
              (d0 : G) := by dsimp only [d0]; abel
          rwa [heq]
      have hcard := Fintype.card_of_bijective hf_bij
      simp only [Fintype.card_coe] at hcard
      have hrel_eq : relIdx MS KJ = Fintype.card (MS ⧸ KJ.addSubgroupOf MS) := by
        unfold relIdx; simp only [hfin_MSKJ, ↓reduceDIte]
      rw [hdiv, hrel_eq, hcard]
    · have hemp : inter S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
        apply hex
        refine ⟨y0 + (u : G), by simpa using u.2, fun j hj => ?_⟩
        exact (hhit_rep j (hSJ hj) u).1 ((Finset.mem_filter.1 hq).2 j hj)
      simp [hemp]
  -- Key 3: Inclusion–Exclusion identity!
  have hie : J.powerset.sum (fun S => (-1 : ℤ) ^ S.card * ((inter S).card : ℤ)) =
      ((Finset.univ.filter fun q : N ⧸ KJ.addSubgroupOf N => ∀ j ∈ J, q ∉ hit j).card : ℤ) := by
    have h1 : ∀ S ∈ J.powerset,
        (-1 : ℤ) ^ S.card * ((inter S).card : ℤ) =
        Finset.univ.sum fun q : N ⧸ KJ.addSubgroupOf N =>
          if ∀ j ∈ S, q ∈ hit j then (-1 : ℤ) ^ S.card else 0 := by
      intro S _
      simp only [inter, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ q : N ⧸ KJ.addSubgroupOf N,
        J.powerset.sum (fun S => if ∀ j ∈ S, q ∈ hit j then (-1 : ℤ) ^ S.card else 0) =
        if ∀ j ∈ J, q ∉ hit j then (1 : ℤ) else 0 := by
      intro q
      let A := J.filter fun j => q ∈ hit j
      have hfilt : J.powerset.filter (fun S => ∀ j ∈ S, q ∈ hit j) = A.powerset := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, A]
        constructor
        · rintro ⟨hSJ, hall⟩ j hj; exact Finset.mem_filter.2 ⟨hSJ hj, hall j hj⟩
        · intro hSA; exact ⟨fun j hj => (Finset.mem_filter.1 (hSA hj)).1,
                            fun j hj => (Finset.mem_filter.1 (hSA hj)).2⟩
      rw [← Finset.sum_filter, hfilt, sum_powerset_neg_one A]
      have hA_emp : A = ∅ ↔ ∀ j ∈ J, q ∉ hit j := by
        simp only [A, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, not_and]
      by_cases h : A = ∅
      · rw [if_pos h, if_pos (hA_emp.1 h)]
      · rw [if_neg h, if_neg (fun hall => h (hA_emp.2 hall))]
    rw [Finset.sum_congr rfl fun q _ => h2 q]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Combine Key 2 and Key 3!
  have hsum_eq : J.powerset.sum (fun S =>
      (-1 : ℤ) ^ S.card *
        @ite ℤ (∃ y : G, y - y0 ∈ N ∧ ∀ j ∈ S, y - forb[j.val].1 ∈ forb[j.val].2)
          (Classical.propDecidable _)
          ((relIdx N KJ / relIdx N (finsetSubInf N forb rfl S) : ℕ) : ℤ)
          0) =
      ((Finset.univ.filter fun q : N ⧸ KJ.addSubgroupOf N => ∀ j ∈ J, q ∉ hit j).card : ℤ) := by
    rw [← hie]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [hinter_card S hS]
  rw [hsum_eq]
  simp only [Nat.cast_pos, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hyN, hy_av⟩
    let u : N := ⟨y - y0, hyN⟩
    refine ⟨QuotientAddGroup.mk u, fun j hj => ?_⟩
    rw [hhit_rep j hj u]
    have heq : (y0 + (u : G)) - forb[j.val].1 = y - forb[j.val].1 := by dsimp only [u]; abel
    rw [heq]; exact hy_av j hj
  · rintro ⟨q, hq⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨y0 + (u : G), by simp [u.2], fun j hj => ?_⟩
    exact (hhit_rep j hj u).not.1 (hq j hj)

end NeumannCovering

end FODecide.OrderedAbelianGroups
