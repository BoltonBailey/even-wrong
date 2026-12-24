module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsElim

/-!
# Group Quantifier Elimination for Ordered Abelian Groups (`elimOneG` / `elimAllG`)

This file builds full group-variable quantifier elimination (`elimOneG` and `elimAllG`)
on top of the single-prime 2-chain congruence solver `twoChainCongrForm` in
`OrderedAbelianGroupsElim.lean`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

/-! ## Section 1: Multi-Prime CRT in Subgroups & Atom Characterization Lemmas -/

section QE2Foundations

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Multi-prime CRT inside any additive subgroup `H`:
    for pairwise coprime moduli `m_i` and `m_i`-invariant predicates `P_i`,
    a joint solution in `c + H` exists iff each `P_i` has a solution in `c + H`. -/
theorem exists_multi_prime_congr_in_sub_iff (H : AddSubgroup G) (c : G)
    (sys : List (ℕ × (G → Prop)))
    (hcop : sys.Pairwise fun a b => Nat.Coprime a.1 b.1)
    (hinv : ∀ s ∈ sys, ∀ x y : G, (∃ g : G, x - y = s.1 • g) → (s.2 x ↔ s.2 y)) :
    (∃ y : G, y - c ∈ H ∧ ∀ s ∈ sys, s.2 y) ↔
    ∀ s ∈ sys, ∃ y : G, y - c ∈ H ∧ s.2 y := by
  constructor
  · rintro ⟨y, hyH, hall⟩ s hs; exact ⟨y, hyH, hall s hs⟩
  · intro hex
    induction sys with
    | nil => exact ⟨c, by simp [H.zero_mem], fun _ h => by simp at h⟩
    | cons a tl ih =>
      rw [List.pairwise_cons] at hcop
      obtain ⟨y1, hy1H, ha1⟩ := hex a (by simp)
      obtain ⟨y2, hy2H, htl2⟩ := ih hcop.2 (fun s hs => hinv s (by simp [hs]))
        (fun s hs => hex s (by simp [hs]))
      let M2 : ℕ := (tl.map Prod.fst).prod
      have hcop12 : Nat.Coprime a.1 M2 := by
        dsimp only [M2]
        have hall_cop : ∀ s ∈ tl, Nat.Coprime a.1 s.1 := hcop.1
        clear ih hcop htl2 hex hinv
        induction tl with
        | nil => simp
        | cons b rest ih2 =>
          simp only [List.map_cons, List.prod_cons]
          exact (hall_cop b (by simp)).mul_right (ih2 fun s hs => hall_cop s (by simp [hs]))
      let u : ℤ := Nat.gcdA a.1 M2
      let v : ℤ := Nat.gcdB a.1 M2
      have hbez : (a.1 : ℤ) * u + (M2 : ℤ) * v = 1 := by
        have h := Nat.gcd_eq_gcd_ab a.1 M2
        rw [hcop12.gcd_eq_one, Nat.cast_one] at h
        exact h.symm
      let y : G := c + ((M2 : ℤ) * v) • (y1 - c) + ((a.1 : ℤ) * u) • (y2 - c)
      refine ⟨y, ?_, ?_⟩
      · have heq : y - c = ((M2 : ℤ) * v) • (y1 - c) + ((a.1 : ℤ) * u) • (y2 - c) := by
          dsimp only [y]; abel
        rw [heq]
        exact H.add_mem (H.zsmul_mem hy1H _) (H.zsmul_mem hy2H _)
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hstl
        · refine (hinv s (by simp) y y1 ?_).2 ha1
          refine ⟨u • (y2 - y1), ?_⟩
          have hmv : (M2 : ℤ) * v = 1 - (s.1 : ℤ) * u := by linarith
          have hcalc : y - y1 = ((s.1 : ℤ) * u) • (y2 - y1) := by
            dsimp only [y]
            rw [hmv, sub_zsmul, one_zsmul, smul_sub, smul_sub, smul_sub]
            abel
          rw [hcalc, mul_zsmul, natCast_zsmul]
        · refine (hinv s (by simp [hstl]) y y2 ?_).2 (htl2 s hstl)
          have hdvd : s.1 ∣ M2 := List.dvd_prod (List.mem_map.2 ⟨s, hstl, rfl⟩)
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨((q : ℤ) * v) • (y1 - y2), ?_⟩
          have hau : (a.1 : ℤ) * u = 1 - (M2 : ℤ) * v := by linarith
          have hcalc : y - y2 = ((M2 : ℤ) * v) • (y1 - y2) := by
            dsimp only [y]
            rw [hau, sub_zsmul, one_zsmul, smul_sub, smul_sub, smul_sub]
            abel
          rw [hcalc, hq, Nat.cast_mul, mul_assoc, mul_zsmul, natCast_zsmul]

/-- For any subgroup `H` and `M ≥ 1`, `v ∈ H + M • G` iff `v ∈ H + p^e • G` for all
    `(p, e) ∈ primeFactorsPow M`. -/
theorem mem_add_nsmul_iff_primeFactorsPow (H : AddSubgroup G) {M : ℕ} (hM : 1 ≤ M) (v : G) :
    (∃ h ∈ H, ∃ g : G, v = h + M • g) ↔
    ∀ pe ∈ primeFactorsPow M, ∃ h ∈ H, ∃ g : G, v = h + (pe.1 ^ pe.2) • g := by
  obtain ⟨hpr, hlt_pair, hprod⟩ := primeFactorsPow_spec hM
  have hcop : (primeFactorsPow M).Pairwise fun a b => Nat.Coprime (a.1 ^ a.2) (b.1 ^ b.2) := by
    clear hprod
    generalize primeFactorsPow M = l at hpr hlt_pair ⊢
    induction hlt_pair with
    | nil => exact List.Pairwise.nil
    | @cons a tl ha _ ih =>
      refine List.Pairwise.cons (fun b hb => ?_) (ih fun pe hpe => hpr pe (by simp [hpe]))
      have hp1 : a.1.Prime := (hpr a (by simp)).1
      have hp2 : b.1.Prime := (hpr b (by simp [hb])).1
      have hne : a.1 ≠ b.1 := ne_of_lt (ha b hb)
      exact ((Nat.coprime_primes hp1 hp2).2 hne).pow a.2 b.2
  constructor
  · rintro ⟨h, hh, g, rfl⟩ pe hpe
    have hdvd : pe.1 ^ pe.2 ∣ M := by
      rw [← hprod]; exact List.dvd_prod (List.mem_map.2 ⟨pe, hpe, rfl⟩)
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨h, hh, q • g, by rw [hq, mul_smul]⟩
  · intro hall
    suffices ∀ (l : List (ℕ × ℕ)),
        (l.Pairwise fun a b => Nat.Coprime (a.1 ^ a.2) (b.1 ^ b.2)) →
        (∀ pe ∈ l, ∃ h ∈ H, ∃ g : G, v = h + (pe.1 ^ pe.2) • g) →
        ∃ h ∈ H, ∃ g : G, v = h + (l.map fun pe => pe.1 ^ pe.2).prod • g by
      rw [← hprod]; exact this (primeFactorsPow M) hcop hall
    intro l
    induction l with
    | nil => intro _ _; exact ⟨0, H.zero_mem, v, by simp⟩
    | cons a tl ih =>
      intro hcp hl
      rw [List.pairwise_cons] at hcp
      obtain ⟨h1, hh1, g1, hv1⟩ := hl a (by simp)
      obtain ⟨h2, hh2, g2, hv2⟩ := ih hcp.2 (fun pe hpe => hl pe (by simp [hpe]))
      let m1 := a.1 ^ a.2
      let m2 := (tl.map fun pe => pe.1 ^ pe.2).prod
      have hcop12 : Nat.Coprime m1 m2 := by
        dsimp only [m1, m2]
        have hc := hcp.1
        clear ih hcp hl hv1 hv2
        induction tl with
        | nil => simp
        | cons b rest ih2 =>
          simp only [List.map_cons, List.prod_cons]
          exact (hc b (by simp)).mul_right (ih2 fun pe hpe => hc pe (by simp [hpe]))
      let u : ℤ := Nat.gcdA m1 m2
      let w : ℤ := Nat.gcdB m1 m2
      have hbez : (m1 : ℤ) * u + (m2 : ℤ) * w = 1 := by
        have h := Nat.gcd_eq_gcd_ab m1 m2
        rw [hcop12.gcd_eq_one, Nat.cast_one] at h
        exact h.symm
      refine ⟨((m2 : ℤ) * w) • h1 + ((m1 : ℤ) * u) • h2,
        H.add_mem (H.zsmul_mem hh1 _) (H.zsmul_mem hh2 _),
        w • g1 + u • g2, ?_⟩
      simp only [List.map_cons, List.prod_cons]
      have hv_split : v = ((m2 : ℤ) * w) • v + ((m1 : ℤ) * u) • v := by
        rw [← add_zsmul, add_comm, hbez, one_zsmul]
      have h1' : ((m2 : ℤ) * w) • (m1 • g1) = (m1 * m2) • (w • g1) := by
        rw [← natCast_zsmul g1 m1, ← mul_zsmul, ← natCast_zsmul (w • g1) (m1 * m2),
            ← mul_zsmul, Nat.cast_mul]; congr 1; ring
      have h2' : ((m1 : ℤ) * u) • (m2 • g2) = (m1 * m2) • (u • g2) := by
        rw [← natCast_zsmul g2 m2, ← mul_zsmul, ← natCast_zsmul (u • g2) (m1 * m2),
            ← mul_zsmul, Nat.cast_mul]; congr 1; ring
      calc v = ((m2 : ℤ) * w) • v + ((m1 : ℤ) * u) • v := hv_split
        _ = ((m2 : ℤ) * w) • (h1 + m1 • g1) + ((m1 : ℤ) * u) • (h2 + m2 • g2) := by
          conv_lhs => lhs; rw [hv1]
          conv_lhs => rhs; rw [hv2]
        _ = (((m2 : ℤ) * w) • h1 + ((m1 : ℤ) * u) • h2) + (m1 * m2) • (w • g1 + u • g2) := by
          rw [smul_add, smul_add, h1', h2', smul_add]; abel

/-- `archLower v = H` iff `v ∉ H` and `∀ H' > H, v ∈ H'` (for `v ≠ 0`). -/
theorem archLower_eq_iff {v : G} (hv : v ≠ 0) (H : CSub G) :
    archLower v = H ↔ v ∉ H ∧ ∀ H' : CSub G, H < H' → v ∈ H' := by
  constructor
  · rintro rfl
    refine ⟨not_mem_archLower hv, fun H' hH' => ?_⟩
    by_contra hnot
    exact not_le_of_gt hH' (le_archLower_of_not_mem hnot)
  · rintro ⟨hnot, hall⟩
    apply le_antisymm
    · by_contra hgt
      exact not_mem_archLower hv (hall (archLower v) (lt_of_not_ge hgt))
    · exact le_archLower_of_not_mem hnot

/-- `v ∈ H` iff `archLower v < H` (for `v ≠ 0`). -/
theorem mem_csub_iff_archLower_lt {v : G} (hv : v ≠ 0) (H : CSub G) :
    v ∈ H ↔ archLower v < H := by
  constructor
  · intro hvH
    by_contra hle
    exact not_mem_archLower hv (le_of_not_gt hle _ hvH)
  · intro hlt
    by_contra hnot
    exact not_le_of_gt hlt (le_archLower_of_not_mem hnot)

theorem archLower_neg' (d : G) : archLower (-d) = archLower d := by
  by_cases hd : d = 0
  · simp [hd]
  · refine (archLower_eq_iff (neg_ne_zero.2 hd) (archLower d)).2 ⟨?_, fun H' hH' => ?_⟩
    · intro hmem; exact not_mem_archLower hd (by simpa using (archLower d).neg_mem hmem)
    · exact H'.neg_mem ((mem_csub_iff_archLower_lt hd H').2 hH')

theorem archLower_nsmul_eq' {d : G} (hd : d ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    archLower (k • d) = archLower d := by
  have hkd : k • d ≠ 0 := fun h => hd (by
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · exact absurd h (ne_of_lt (by
        have := nsmul_pos (neg_pos.2 hlt) (by omega : k ≠ 0)
        rw [smul_neg, neg_pos] at this; exact this))
    · exact absurd h (ne_of_gt (nsmul_pos hgt (by omega))))
  refine (archLower_eq_iff hkd (archLower d)).2 ⟨?_, fun H' hH' => ?_⟩
  · intro hmem; exact not_mem_archLower hd ((archLower d).mem_of_nsmul_mem' (by omega) hmem)
  · exact H'.nsmul_mem ((mem_csub_iff_archLower_lt hd H').2 hH') k

theorem archUpper_nsmul_eq' {d : G} {k : ℕ} (hk : 1 ≤ k) :
    archUpper (k • d) = archUpper d := by
  apply le_antisymm
  · exact archUpper_le_of_mem ((archUpper d).nsmul_mem (mem_archUpper d) k)
  · exact archUpper_le_of_mem ((archUpper (k • d)).mem_of_nsmul_mem' (by omega) (mem_archUpper (k • d)))

theorem archLower_eq_of_isStep {H : CSub G} {e : G} (he : IsStep H e) :
    archLower e = H :=
  (archLower_eq_iff (ne_of_gt he.1) H).2 ⟨he.2.1, fun _ hH' => step_mem_of_lt he hH'⟩

/-- For a jump `H`, `PlusSub p k H = H^+ + p^k • G` (for `k ≥ 1`). -/
theorem plusSub_eq_archUpper_sup_pPowSub {d : G} (hd : d ≠ 0) (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    PlusSub p k (archLower d) = (archUpper d).toAddSubgroup ⊔ pPowSub p k := by
  ext v
  rw [mem_PlusSub_iff_of_pos hk, mem_sup_iff_exists]
  constructor
  · intro hall
    have hlt : archLower d < archUpper d := archLower_lt_archUpper hd
    obtain ⟨h, hh, g, heq⟩ := hall (archUpper d) hlt
    exact ⟨h, hh, (p ^ k) • g, ⟨g, rfl⟩, heq⟩
  · rintro ⟨h, hh, _, ⟨g, rfl⟩, rfl⟩ H' hH'
    have hU_le : archUpper d ≤ H' := archUpper_le_of_mem ((mem_csub_iff_archLower_lt hd H').2 hH')
    exact ⟨h, hU_le _ hh, g, rfl⟩

/-- `H_n (p^e) v = S` iff `v ∉ S + p^e • G` and `v ∈ PlusSub p e S + p^e • G`
    (for `p.Prime`, `e ≥ 1`, `v ∉ p^e • G`). -/
theorem H_n_eq_iff_plusSub {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {v : G}
    (hv : ¬ ∃ g : G, v = (p ^ e) • g) (S : CSub G) :
    H_n (p ^ e) v = S ↔
    (¬ ∃ h ∈ S, ∃ g : G, v = h + (p ^ e) • g) ∧
    v ∈ PlusSub p e S ⊔ pPowSub p e := by
  have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hS_iff : ∀ H : CSub G, (∃ h ∈ H, ∃ g : G, v = h + (p ^ e) • g) ↔ H_n (p ^ e) v < H :=
    fun H => mem_add_nsmul_iff_H_n_lt hpe2 hv H
  have hplus_iff : v ∈ PlusSub p e S ⊔ pPowSub p e ↔
      ∀ H' : CSub G, S < H' → ∃ h ∈ H', ∃ g : G, v = h + (p ^ e) • g := by
    rw [mem_sup_iff_exists]
    constructor
    · rintro ⟨w, hw, _, ⟨g, rfl⟩, rfl⟩ H' hH'
      obtain ⟨h, hh, g', hw_eq⟩ := (mem_PlusSub_iff_of_pos he S w).1 hw H' hH'
      exact ⟨h, hh, g' + g, by rw [hw_eq, smul_add]; abel⟩
    · intro hall
      exact ⟨v, (mem_PlusSub_iff_of_pos he S v).2 hall, 0, (pPowSub p e).zero_mem, by simp⟩
  rw [hplus_iff]
  constructor
  · rintro rfl
    exact ⟨fun h => lt_irrefl _ ((hS_iff _).1 h), fun H' hH' => (hS_iff H').2 hH'⟩
  · rintro ⟨hnot, hall⟩
    apply le_antisymm
    · by_contra hgt
      have hlt : S < H_n (p ^ e) v := lt_of_not_ge hgt
      exact lt_irrefl _ ((hS_iff _).1 (hall _ hlt))
    · by_contra hlt
      exact hnot ((hS_iff S).2 (lt_of_not_ge hlt))

/-- For `1 ≤ e ≤ k`, `v ∈ PlusSub p k H + p^e • G` is determined by `H` vs `H_n (p^e) v`. -/
theorem mem_plusSub_sup_pPowSub_iff {p k e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hek : e ≤ k)
    (v : G) (H : CSub G) :
    v ∈ PlusSub p k H ⊔ pPowSub p e ↔
    (∃ g : G, v = (p ^ e) • g) ∨ H_n (p ^ e) v < H ∨
      (H = H_n (p ^ e) v ∧ v ∈ PlusSub p k H ⊔ pPowSub p e) := by
  have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  constructor
  · intro hv
    by_cases hdiv : ∃ g : G, v = (p ^ e) • g
    · exact Or.inl hdiv
    · rcases lt_trichotomy (H_n (p ^ e) v) H with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr ⟨heq.symm, hv⟩)
      · exfalso
        obtain ⟨w, hw, _, ⟨g, rfl⟩, hv_eq⟩ := mem_sup_iff_exists.1 hv
        obtain ⟨h, hh, g', hw_eq⟩ :=
          (mem_PlusSub_iff_of_pos (by omega : 1 ≤ k) H w).1 hw (H_n (p ^ e) v) hgt
        have hmem : v ∈ (H_n (p ^ e) v).toAddSubgroup ⊔ pPowSub p e := by
          rw [mem_sup_iff_exists]
          refine ⟨h, hh, (p ^ k) • g' + (p ^ e) • g, ?_, by rw [hv_eq, hw_eq]; abel⟩
          refine ⟨(p ^ (k - e)) • g' + g, ?_⟩
          rw [smul_add, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hek]
        obtain ⟨h', hh', _, ⟨g'', rfl⟩, hveq⟩ := mem_sup_iff_exists.1 hmem
        exact lt_irrefl _ ((mem_add_nsmul_iff_H_n_lt hpe2 hdiv (H_n (p ^ e) v)).1 ⟨h', hh', g'', hveq⟩)
  · rintro (⟨g, rfl⟩ | hlt | ⟨_, hv⟩)
    · exact AddSubgroup.mem_sup_right ⟨g, rfl⟩
    · by_cases hdiv : ∃ g : G, v = (p ^ e) • g
      · exact AddSubgroup.mem_sup_right hdiv
      · obtain ⟨h, hh, g, rfl⟩ := (mem_add_nsmul_iff_H_n_lt hpe2 hdiv H).2 hlt
        exact mem_sup_iff_exists.2 ⟨h, CSub_le_PlusSub H hh, (p ^ e) • g, ⟨g, rfl⟩, rfl⟩
    · exact hv

/-- For `k ≠ 0` and `e = 0`, `∃ step, IsStep H step ∧ v - k • step ∈ H` implies `v ≠ 0` and `H = archLower v`. -/
theorem eq_archLower_of_step_congr0 {v : G} {H : CSub G} {k : ℤ} (hk : k ≠ 0)
    (h : ∃ step : G, IsStep H step ∧ v - k • step ∈ H) :
    v ≠ 0 ∧ H = archLower v := by
  obtain ⟨step, hst, hmem⟩ := h
  have hv_notH : v ∉ H := by
    intro hvH
    have hkstep : k • step ∈ H := by
      have := H.sub_mem hvH hmem; simpa using this
    have hstep_in : step ∈ H := H.mem_of_nsmul_mem' (Int.natAbs_pos.2 hk) (by
      rcases Int.natAbs_eq k with heq | heq
      · rwa [← natCast_zsmul, ← heq]
      · have hneg := H.neg_mem hkstep
        rw [← neg_zsmul] at hneg
        rwa [← natCast_zsmul, ← show (-k) = (k.natAbs : ℤ) by omega])
    exact hst.2.1 hstep_in
  have hv_ne : v ≠ 0 := fun h0 => hv_notH (h0 ▸ H.zero_mem)
  refine ⟨hv_ne, ((archLower_eq_iff hv_ne H).2 ⟨hv_notH, fun H' hH' => ?_⟩).symm⟩
  have hstep_H' : step ∈ H' := step_mem_of_lt hst hH'
  have h1 := H'.add_mem (le_of_lt hH' _ hmem) (H'.zsmul_mem hstep_H' k)
  simpa using h1

/-- For `p.Prime`, `e ≥ 1`, and `¬ (p^e : ℤ) ∣ k`, a nonzero step congruence `v - k • step ∈ H + p^e • G`
    forces `v ∉ p^e • G` and `H = H_n (p^e) v`! -/
theorem eq_H_n_of_step_congr {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {v : G} {H : CSub G} {k : ℤ}
    (hndvd : ¬ ((p ^ e : ℕ) : ℤ) ∣ k)
    (h : ∃ step : G, IsStep H step ∧ ∃ h' ∈ H, ∃ g : G, v - k • step = h' + (p ^ e) • g) :
    (¬ ∃ g : G, v = (p ^ e) • g) ∧ H = H_n (p ^ e) v := by
  obtain ⟨step, hst, h', hh', g, heq⟩ := h
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hL_eq : archLower step = H := archLower_eq_of_isStep hst
  have hkstep_not : ¬ ∃ h0 ∈ H, ∃ g0 : G, k • step = h0 + (p ^ e) • g0 := by
    rintro ⟨h0, hh0, g0, hkeq⟩
    have hg0_U : g0 ∈ archUpper step := by
      have hpe_g0_U : (p ^ e) • g0 ∈ archUpper step := by
        have h1 : (p ^ e) • g0 = k • step - h0 := by rw [hkeq]; abel
        rw [h1]
        have hH_le_U : H ≤ archUpper step :=
          hL_eq ▸ le_of_lt (archLower_lt_archUpper (ne_of_gt hst.1))
        exact (archUpper step).sub_mem ((archUpper step).zsmul_mem (mem_archUpper step) k) (hH_le_U _ hh0)
      exact (archUpper step).mem_of_nsmul_mem' hpe_pos hpe_g0_U
    obtain ⟨m, hm⟩ := exists_zsmul_sub_mem_archLower_of_discrete hst.1 (mem_archUpper step)
      hst.1 (not_mem_archLower (ne_of_gt hst.1))
      (fun x _ hx0 hxL => by
        rw [hL_eq] at hxL ⊢
        exact hst.2.2 x hx0 hxL)
      g0 hg0_U
    rw [hL_eq] at hm
    have hdiff_in : (k - ((p ^ e : ℕ) : ℤ) * m) • step ∈ H := by
      have h1 : (k - ((p ^ e : ℕ) : ℤ) * m) • step = h0 + (p ^ e) • (g0 - m • step) := by
        rw [sub_zsmul, mul_zsmul, natCast_zsmul, smul_sub, hkeq]; abel
      rw [h1]; exact H.add_mem hh0 (H.nsmul_mem hm (p ^ e))
    have hcoeff0 : k - ((p ^ e : ℕ) : ℤ) * m = 0 := by
      by_contra hne
      have hstep_in : step ∈ H := H.mem_of_nsmul_mem' (Int.natAbs_pos.2 hne) (by
        rcases Int.natAbs_eq (k - ((p ^ e : ℕ) : ℤ) * m) with heq1 | heq1
        · rwa [← natCast_zsmul, ← heq1]
        · have hneg := H.neg_mem hdiff_in
          rw [← neg_zsmul] at hneg
          rwa [← natCast_zsmul, ← show -(k - ((p ^ e : ℕ) : ℤ) * m) =
            ((k - ((p ^ e : ℕ) : ℤ) * m).natAbs : ℤ) by omega])
      exact hst.2.1 hstep_in
    exact hndvd ⟨m, by linarith⟩
  have hv_notH : ¬ ∃ h0 ∈ H, ∃ g0 : G, v = h0 + (p ^ e) • g0 := by
    rintro ⟨h0, hh0, g0, hveq⟩
    apply hkstep_not
    refine ⟨h0 - h', H.sub_mem hh0 hh', g0 - g, ?_⟩
    have h1 : k • step = v - (v - k • step) := by abel
    rw [h1, heq, hveq, smul_sub]; abel
  have hv_not_pe : ¬ ∃ g0 : G, v = (p ^ e) • g0 := fun ⟨g0, hg0⟩ =>
    hv_notH ⟨0, H.zero_mem, g0, by simpa using hg0⟩
  refine ⟨hv_not_pe, ((H_n_eq_iff_plusSub hp he hv_not_pe H).2 ⟨hv_notH, ?_⟩).symm⟩
  refine mem_sup_iff_exists.2 ⟨v, (mem_PlusSub_iff_of_pos he H v).2 fun H' hH' => ?_, 0, (pPowSub p e).zero_mem, by simp⟩
  have hstep_H' : step ∈ H' := step_mem_of_lt hst hH'
  refine ⟨h' + k • step, H'.add_mem (le_of_lt hH' _ hh') (H'.zsmul_mem hstep_H' k), g, ?_⟩
  have h1 : v = (v - k • step) + k • step := by abel
  rw [h1, heq]; abel

/-- Unified ray existence lemma (upper ray `a < y`, `archLower (y - a) = H0`). -/
theorem exists_in_upper_ray_of_jump {a r : G} {H0 : CSub G} (hJ : IsJump H0)
    (K : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hr : ∀ H' : CSub G, H0 < H' → ∃ h ∈ H', ∃ g : G, r - a = h + M • g) :
    ∃ y : G, a < y ∧ archLower (y - a) = H0 ∧
      (∀ step : G, IsStep H0 step → 0 < (y - a) - (K : ℤ) • step ∧ (y - a) - (K : ℤ) • step ∉ H0) ∧
      ∃ g : G, y - r = M • g := by
  obtain ⟨d0, hd0_ne, hd0_eq⟩ := hJ
  let d : G := if 0 < d0 then d0 else -d0
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with h
    · exact h
    · exact neg_pos.2 (lt_of_le_of_ne (le_of_not_gt h) hd0_ne)
  have hd_L : archLower d = H0 := by
    dsimp only [d]; split_ifs with h
    · exact hd0_eq.symm
    · rw [archLower_neg']; exact hd0_eq.symm
  have hrU : ∃ w ∈ archUpper d, ∃ g : G, r - a = w + M • g := by
    have hlt : H0 < archUpper d := by rw [← hd_L]; exact archLower_lt_archUpper (ne_of_gt hd_pos)
    exact hr (archUpper d) hlt
  by_cases hdisc : IsDiscreteAt H0
  · obtain ⟨e, he⟩ := hdisc
    have he_L : archLower e = H0 := archLower_eq_of_isStep he
    have he_U : archUpper e = archUpper d := by
      have he_in_U : e ∈ archUpper d := by
        have hlt : archLower d < archUpper d := archLower_lt_archUpper (ne_of_gt hd_pos)
        rw [hd_L] at hlt; exact step_mem_of_lt he hlt
      apply le_antisymm (archUpper_le_of_mem he_in_U)
      by_contra hgt
      have hnot : d ∉ archUpper e := fun h => not_le_of_gt (lt_of_not_ge hgt) (archUpper_le_of_mem h)
      have hle : archUpper e ≤ archLower d := le_archLower_of_not_mem hnot
      rw [hd_L, ← he_L] at hle
      exact not_lt_of_ge hle (archLower_lt_archUpper (ne_of_gt he.1))
    let d' : G := (M + 2) • e
    have hd'_pos : 0 < d' := nsmul_pos he.1 (by omega)
    have hd'_L : archLower d' = H0 := by
      rw [← he_L]; exact archLower_nsmul_eq' (ne_of_gt he.1) (by omega)
    have hd'_U : archUpper d' = archUpper d := by
      rw [← he_U]; exact archUpper_nsmul_eq' (by omega)
    have hr' : ∃ w ∈ archUpper d', ∃ g : G, (r - a) - K • e = w + M • g := by
      obtain ⟨w, hw, g, heq⟩ := hrU
      refine ⟨w - K • e, (archUpper d').sub_mem (hd'_U ▸ hw)
        ((archUpper d').nsmul_mem (hd'_U ▸ he_U ▸ mem_archUpper e) K), g, ?_⟩
      rw [heq]; abel
    have hsub_d' : d' - (M + 1) • e = e := by
      dsimp only [d']
      rw [show M + 2 = (M + 1) + 1 from rfl, add_nsmul, one_nsmul]; abel
    have hwide_pos : 0 < d' - (M + 1) • e := by rw [hsub_d']; exact he.1
    have hwide_notL : d' - (M + 1) • e ∉ archLower d' := by rw [hsub_d', hd'_L]; exact he.2.1
    obtain ⟨z, hz0, hz_lt, hz_notL, _, g, hzg⟩ :=
      exists_strict_in_interval_of_discrete_jump_wide hd'_pos
        (hd'_U ▸ he_U ▸ mem_archUpper e) he.1 (hd'_L ▸ he.2.1)
        (fun x _ hx0 hxL => by rw [hd'_L] at hxL ⊢; exact he.2.2 x hx0 hxL)
        hM hwide_pos hwide_notL hr'
    rw [hd'_L] at hz_notL
    let y : G := a + K • e + z
    have hKe0 : 0 ≤ K • e := nsmul_nonneg (le_of_lt he.1) K
    have hKez_pos : 0 < K • e + z := add_pos_of_nonneg_of_pos hKe0 hz0
    refine ⟨y, ?_, ?_, ?_, g, ?_⟩
    · have : y = a + (K • e + z) := by dsimp only [y]; abel
      rw [this]; exact lt_add_of_pos_right a hKez_pos
    · have hsub : y - a = K • e + z := by dsimp only [y]; abel
      rw [hsub]
      refine (archLower_eq_iff (ne_of_gt hKez_pos) H0).2 ⟨?_, fun H' hH' => ?_⟩
      · intro hmem
        exact hz_notL (H0.convex' (le_of_lt hz0) (le_add_of_nonneg_left hKe0) hmem)
      · have he_H' : e ∈ H' := step_mem_of_lt he hH'
        have hz_H' : z ∈ H' := H'.convex' (le_of_lt hz0) (le_of_lt hz_lt) (H'.nsmul_mem he_H' (M + 2))
        exact H'.add_mem (H'.nsmul_mem he_H' K) hz_H'
    · intro step hst
      have huniq : step - e ∈ H0 := isDiscreteAt_unique_step hst he
      have hsub : (y - a) - (K : ℤ) • step = z - (K : ℤ) • (step - e) := by
        dsimp only [y]; rw [smul_sub, natCast_zsmul, natCast_zsmul]; abel
      rw [hsub]
      have hdiff_H0 : (K : ℤ) • (step - e) ∈ H0 := H0.zsmul_mem huniq K
      constructor
      · by_contra hle; push Not at hle
        exact hz_notL (H0.convex' (le_of_lt hz0) (sub_nonpos.1 hle) hdiff_H0)
      · intro hmem
        exact hz_notL (by simpa using H0.add_mem hmem hdiff_H0)
    · have heq : y - r = z - ((r - a) - K • e) := by dsimp only [y]; abel
      rw [heq]; exact hzg
  · have hdense : ¬ JumpDiscrete d := fun hjd =>
      hdisc (hd_L ▸ (isDiscreteAt_archLower_iff_jumpDiscrete hd_pos).2 hjd)
    obtain ⟨z, hz0, hz_lt, hz_notL, _, g, hzg⟩ :=
      exists_strict_in_interval_of_dense_jump hd_pos hdense hM hrU
    rw [hd_L] at hz_notL
    refine ⟨a + z, lt_add_of_pos_right a hz0, ?_, fun step hst => absurd ⟨step, hst⟩ hdisc, g, ?_⟩
    · simp only [add_sub_cancel_left]
      refine (archLower_eq_iff (ne_of_gt hz0) H0).2 ⟨hz_notL, fun H' hH' => ?_⟩
      have hd_H' : d ∈ H' := (mem_csub_iff_archLower_lt (ne_of_gt hd_pos) H').2 (hd_L ▸ hH')
      exact H'.convex' (le_of_lt hz0) (le_of_lt hz_lt) hd_H'
    · have heq : (a + z) - r = z - (r - a) := by abel
      rw [heq]; exact hzg

/-- Symmetric lower ray existence lemma (`y < a`, `archLower (a - y) = H0`). -/
theorem exists_in_lower_ray_of_jump {a r : G} {H0 : CSub G} (hJ : IsJump H0)
    (K : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hr : ∀ H' : CSub G, H0 < H' → ∃ h ∈ H', ∃ g : G, r - a = h + M • g) :
    ∃ y : G, y < a ∧ archLower (a - y) = H0 ∧
      (∀ step : G, IsStep H0 step → 0 < (a - y) - (K : ℤ) • step ∧ (a - y) - (K : ℤ) • step ∉ H0) ∧
      ∃ g : G, y - r = M • g := by
  have hr' : ∀ H' : CSub G, H0 < H' → ∃ h ∈ H', ∃ g : G, (-r) - (-a) = h + M • g := by
    intro H' hH'
    obtain ⟨h, hh, g, heq⟩ := hr H' hH'
    refine ⟨-h, H'.neg_mem hh, -g, ?_⟩
    have h1 : (-r) - (-a) = -(r - a) := by abel
    rw [h1, heq, neg_add, smul_neg]
  obtain ⟨y', hy'_gt, hy'_L, hy'_disc, g, hy'g⟩ :=
    exists_in_upper_ray_of_jump (a := -a) (r := -r) hJ K hM hr'
  refine ⟨-y', neg_lt.1 hy'_gt, ?_, ?_, -g, ?_⟩
  · have h1 : a - (-y') = y' - (-a) := by abel
    rw [h1]; exact hy'_L
  · intro step hst
    have h1 : a - (-y') = y' - (-a) := by abel
    rw [h1]; exact hy'_disc step hst
  · have h1 : (-y') - r = -(y' - (-r)) := by abel
    rw [h1, hy'g, smul_neg]

/-- Middle open-interval existence lemma (`a_lo < y < a_hi` with `archLower (y - a_lo) = H_gap = archLower (a_hi - y)`,
    more than `K` steps from both ends when `H_gap` is discrete and wide). -/
theorem exists_in_middle_interval {a_lo a_hi r : G} (hlt : a_lo < a_hi)
    (K : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hwide : ∀ step : G, IsStep (archLower (a_hi - a_lo)) step →
      0 < (a_hi - a_lo) - ((2 * K + M + 1 : ℕ) : ℤ) • step ∧
      (a_hi - a_lo) - ((2 * K + M + 1 : ℕ) : ℤ) • step ∉ archLower (a_hi - a_lo))
    (hr : ∀ H' : CSub G, archLower (a_hi - a_lo) < H' → ∃ h ∈ H', ∃ g : G, r - a_lo = h + M • g) :
    ∃ y : G, a_lo < y ∧ y < a_hi ∧
      archLower (y - a_lo) = archLower (a_hi - a_lo) ∧
      archLower (a_hi - y) = archLower (a_hi - a_lo) ∧
      (∀ step : G, IsStep (archLower (a_hi - a_lo)) step →
        0 < (y - a_lo) - (K : ℤ) • step ∧ (y - a_lo) - (K : ℤ) • step ∉ archLower (a_hi - a_lo) ∧
        0 < (a_hi - y) - (K : ℤ) • step ∧ (a_hi - y) - (K : ℤ) • step ∉ archLower (a_hi - a_lo)) ∧
      ∃ g : G, y - r = M • g := by
  let d : G := a_hi - a_lo
  have hd_pos : 0 < d := sub_pos.2 hlt
  let H0 : CSub G := archLower d
  have hrU : ∃ w ∈ archUpper d, ∃ g : G, r - a_lo = w + M • g :=
    hr (archUpper d) (archLower_lt_archUpper (ne_of_gt hd_pos))
  by_cases hdisc : IsDiscreteAt H0
  · obtain ⟨e, he⟩ := hdisc
    have ⟨hw_pos, hw_notL⟩ := hwide e he
    let d' : G := d - (2 * K) • e
    have he_pos : 0 < e := he.1
    have hM1_pos : 0 < (M + 1) • e := nsmul_pos he_pos (by omega)
    have hsub_eq : d' - (M + 1) • e = d - ((2 * K + M + 1 : ℕ) : ℤ) • e := by
      dsimp only [d']
      rw [natCast_zsmul, add_assoc (2 * K), add_nsmul e (2 * K)]
      abel
    have hd'_wide_pos : 0 < d' - (M + 1) • e := hsub_eq ▸ hw_pos
    have hd'_wide_notL : d' - (M + 1) • e ∉ H0 := hsub_eq ▸ hw_notL
    have hd'_pos : 0 < d' := by
      have : d' = (d' - (M + 1) • e) + (M + 1) • e := by abel
      rw [this]; exact add_pos hd'_wide_pos hM1_pos
    have he_in_U : e ∈ archUpper d := step_mem_of_lt he (archLower_lt_archUpper (ne_of_gt hd_pos))
    have hd'_L : archLower d' = H0 := by
      refine (archLower_eq_iff (ne_of_gt hd'_pos) H0).2 ⟨?_, fun H' hH' => ?_⟩
      · intro hmem
        have hle : d' - (M + 1) • e ≤ d' := sub_le_self d' (le_of_lt hM1_pos)
        exact hd'_wide_notL (H0.convex' (le_of_lt hd'_wide_pos) hle hmem)
      · have hd_H' : d ∈ H' := (mem_csub_iff_archLower_lt (ne_of_gt hd_pos) H').2 hH'
        have he_H' : e ∈ H' := step_mem_of_lt he hH'
        exact H'.sub_mem hd_H' (H'.nsmul_mem he_H' (2 * K))
    have hd'_U : archUpper d' = archUpper d := by
      apply le_antisymm
      · exact archUpper_le_of_mem ((archUpper d).sub_mem (mem_archUpper d)
          ((archUpper d).nsmul_mem he_in_U (2 * K)))
      · by_contra hgt
        have hnot : d ∉ archUpper d' := fun h => not_le_of_gt (lt_of_not_ge hgt) (archUpper_le_of_mem h)
        have hle : archUpper d' ≤ H0 := le_archLower_of_not_mem hnot
        rw [← hd'_L] at hle
        exact not_lt_of_ge hle (archLower_lt_archUpper (ne_of_gt hd'_pos))
    have hr' : ∃ w ∈ archUpper d', ∃ g : G, (r - a_lo) - K • e = w + M • g := by
      obtain ⟨w, hw, g, heq⟩ := hrU
      refine ⟨w - K • e, (archUpper d').sub_mem (hd'_U ▸ hw)
        ((archUpper d').nsmul_mem (hd'_U ▸ he_in_U) K), g, ?_⟩
      rw [heq]; abel
    obtain ⟨z, hz0, hz_lt, hz_notL, hdz_notL, g, hzg⟩ :=
      exists_strict_in_interval_of_discrete_jump_wide hd'_pos
        (hd'_U ▸ he_in_U) he.1 (hd'_L ▸ he.2.1)
        (fun x _ hx0 hxL => by rw [hd'_L] at hxL ⊢; exact he.2.2 x hx0 hxL)
        hM hd'_wide_pos (hd'_L ▸ hd'_wide_notL) hr'
    rw [hd'_L] at hz_notL hdz_notL
    let y : G := a_lo + K • e + z
    have hylo : y - a_lo = K • e + z := by dsimp only [y]; abel
    have hhiy : a_hi - y = K • e + (d' - z) := by
      dsimp only [y, d', d]; rw [two_mul, add_nsmul]; abel
    have hKe0 : 0 ≤ K • e := nsmul_nonneg (le_of_lt he_pos) K
    have hdz0 : 0 < d' - z := sub_pos.2 hz_lt
    have hylo_pos : 0 < K • e + z := add_pos_of_nonneg_of_pos hKe0 hz0
    have hhiy_pos : 0 < K • e + (d' - z) := add_pos_of_nonneg_of_pos hKe0 hdz0
    have hylo_le_d : K • e + z ≤ d := by
      have : d - (K • e + z) = K • e + (d' - z) := by
        dsimp only [d']; rw [two_mul, add_nsmul]; abel
      exact sub_nonneg.1 (this ▸ le_of_lt hhiy_pos)
    have hhiy_le_d : K • e + (d' - z) ≤ d := by
      have : d - (K • e + (d' - z)) = K • e + z := by
        dsimp only [d']; rw [two_mul, add_nsmul]; abel
      exact sub_nonneg.1 (this ▸ le_of_lt hylo_pos)
    refine ⟨y, sub_pos.1 (hylo ▸ hylo_pos), sub_pos.1 (hhiy ▸ hhiy_pos), ?_, ?_, ?_, g, ?_⟩
    · rw [hylo]
      refine (archLower_eq_iff (ne_of_gt hylo_pos) H0).2 ⟨?_, fun H' hH' => ?_⟩
      · intro hmem; exact hz_notL (H0.convex' (le_of_lt hz0) (le_add_of_nonneg_left hKe0) hmem)
      · have hd_H' : d ∈ H' := (mem_csub_iff_archLower_lt (ne_of_gt hd_pos) H').2 hH'
        exact H'.convex' (le_of_lt hylo_pos) hylo_le_d hd_H'
    · rw [hhiy]
      refine (archLower_eq_iff (ne_of_gt hhiy_pos) H0).2 ⟨?_, fun H' hH' => ?_⟩
      · intro hmem; exact hdz_notL (H0.convex' (le_of_lt hdz0) (le_add_of_nonneg_left hKe0) hmem)
      · have hd_H' : d ∈ H' := (mem_csub_iff_archLower_lt (ne_of_gt hd_pos) H').2 hH'
        exact H'.convex' (le_of_lt hhiy_pos) hhiy_le_d hd_H'
    · intro step hst
      have huniq : step - e ∈ H0 := isDiscreteAt_unique_step hst he
      have hdiff_H0 : (K : ℤ) • (step - e) ∈ H0 := H0.zsmul_mem huniq K
      have h1 : (y - a_lo) - (K : ℤ) • step = z - (K : ℤ) • (step - e) := by
        rw [hylo, smul_sub, natCast_zsmul, natCast_zsmul]; abel
      have h2 : (a_hi - y) - (K : ℤ) • step = (d' - z) - (K : ℤ) • (step - e) := by
        rw [hhiy, smul_sub, natCast_zsmul, natCast_zsmul]; abel
      rw [h1, h2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_contra hle; push Not at hle
        exact hz_notL (H0.convex' (le_of_lt hz0) (sub_nonpos.1 hle) hdiff_H0)
      · intro hmem; exact hz_notL (by simpa using H0.add_mem hmem hdiff_H0)
      · by_contra hle; push Not at hle
        exact hdz_notL (H0.convex' (le_of_lt hdz0) (sub_nonpos.1 hle) hdiff_H0)
      · intro hmem; exact hdz_notL (by simpa using H0.add_mem hmem hdiff_H0)
    · have heq : y - r = z - ((r - a_lo) - K • e) := by dsimp only [y]; abel
      rw [heq]; exact hzg
  · have hdense : ¬ JumpDiscrete d := fun hjd =>
      hdisc ((isDiscreteAt_archLower_iff_jumpDiscrete hd_pos).2 hjd)
    obtain ⟨z, hz0, hz_lt, hz_notL, hdz_notL, g, hzg⟩ :=
      exists_strict_in_interval_of_dense_jump hd_pos hdense hM hrU
    have hdz0 : 0 < d - z := sub_pos.2 hz_lt
    have hsub : a_hi - (a_lo + z) = d - z := by dsimp only [d]; abel
    refine ⟨a_lo + z, lt_add_of_pos_right a_lo hz0, sub_pos.1 (hsub ▸ hdz0), ?_, ?_,
      fun step hst => absurd ⟨step, hst⟩ hdisc, g, ?_⟩
    · simp only [add_sub_cancel_left]
      refine (archLower_eq_iff (ne_of_gt hz0) H0).2 ⟨hz_notL, fun H' hH' => ?_⟩
      exact H'.convex' (le_of_lt hz0) (le_of_lt hz_lt)
        ((mem_csub_iff_archLower_lt (ne_of_gt hd_pos) H').2 hH')
    · rw [hsub]
      refine (archLower_eq_iff (ne_of_gt hdz0) H0).2 ⟨hdz_notL, fun H' hH' => ?_⟩
      exact H'.convex' (le_of_lt hdz0) (sub_le_self d (le_of_lt hz0))
        ((mem_csub_iff_archLower_lt (ne_of_gt hd_pos) H').2 hH')
    · have heq : (a_lo + z) - r = z - (r - a_lo) := by abel
      rw [heq]; exact hzg

end QE2Foundations

/-! ## Section 2: `congrPlusModValid` and Weak-Order Wrapper `twoChainCongrUnsorted` -/

section UnsortedCongr

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Well-formedness of `congrPlusMod` atoms: `e ≠ 0 → 1 ≤ e ∧ e ≤ k`. -/
def OAGAtom.congrPlusModValid {n m : ℕ} : OAGAtom n m → Prop
  | .congrPlusMod _ _ _ k e => e ≠ 0 → e ≤ k
  | _ => True

def OAGForm.congrPlusModValid : ∀ {n m : ℕ}, OAGForm n m → Prop
  | _, _, .atom a => a.congrPlusModValid
  | _, _, .falsum => True
  | _, _, .imp φ ψ => φ.congrPlusModValid ∧ ψ.congrPlusModValid
  | _, _, .exG φ => φ.congrPlusModValid
  | _, _, .exS _ φ => φ.congrPlusModValid
  | _, _, .exJ φ => φ.congrPlusModValid

theorem OAGForm.primesValid_bigAnd {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.primesValid) : (OAGForm.bigAnd l).primesValid := by
  induction l with
  | nil => simp [bigAnd, tru, primesValid]
  | cons a tl ih =>
    simp only [bigAnd, and, not, primesValid]
    exact ⟨⟨h a (by simp), ⟨ih (fun φ hφ => h φ (by simp [hφ])), trivial⟩⟩, trivial⟩

theorem OAGForm.primesValid_bigOr {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.primesValid) : (OAGForm.bigOr l).primesValid := by
  induction l with
  | nil => simp [bigOr, primesValid]
  | cons a tl ih =>
    simp only [bigOr, or, not, primesValid]
    exact ⟨⟨h a (by simp), trivial⟩, ih (fun φ hφ => h φ (by simp [hφ]))⟩

theorem OAGForm.congrPlusModValid_bigAnd {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.congrPlusModValid) : (OAGForm.bigAnd l).congrPlusModValid := by
  induction l with
  | nil => simp [bigAnd, tru, congrPlusModValid]
  | cons a tl ih =>
    simp only [bigAnd, and, not, congrPlusModValid]
    exact ⟨⟨h a (by simp), ⟨ih (fun φ hφ => h φ (by simp [hφ])), trivial⟩⟩, trivial⟩

theorem OAGForm.congrPlusModValid_bigOr {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.congrPlusModValid) : (OAGForm.bigOr l).congrPlusModValid := by
  induction l with
  | nil => simp [bigOr, congrPlusModValid]
  | cons a tl ih =>
    simp only [bigOr, or, not, congrPlusModValid]
    exact ⟨⟨h a (by simp), trivial⟩, ih (fun φ hφ => h φ (by simp [hφ]))⟩

theorem primesValid_oagStepDimForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) {p : ℕ}
    (hp : p.Prime) (u : Fin (t * (E + 1))) (r : ℕ) :
    (oagStepDimForm (n := n) Hs p E u r).primesValid := by
  unfold oagStepDimForm; dsimp only
  split_ifs
  · simp [OAGForm.primesValid, OAGAtom.primesValid, hp]
  · simp [OAGForm.primesValid, OAGAtom.primesValid, hp]
  · unfold strictDimForm; split_ifs <;>
      simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.and, OAGForm.not, OAGForm.tru, hp]
  · simp [OAGForm.primesValid, OAGAtom.primesValid, hp]

theorem congrPlusModValid_oagStepDimForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (u : Fin (t * (E + 1))) (r : ℕ) :
    (oagStepDimForm (n := n) Hs p E u r).congrPlusModValid := by
  unfold oagStepDimForm; dsimp only
  split_ifs
  · simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
  · simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
  · unfold strictDimForm; split_ifs <;>
      simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.and, OAGForm.not, OAGForm.tru]
  · simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]

theorem primesValid_oagTwoChainPairForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) {p : ℕ}
    (hp : p.Prime) (x1 x2 : TwoChainItem n t E) :
    (oagTwoChainPairForm Hs p x1 x2).primesValid := by
  unfold oagTwoChainPairForm
  dsimp only
  split_ifs <;> simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.tru, hp]

theorem congrPlusModValid_oagTwoChainPairForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (x1 x2 : TwoChainItem n t E) (hv1 : x1.Valid) (hv2 : x2.Valid) :
    (oagTwoChainPairForm Hs p x1 x2).congrPlusModValid := by
  unfold oagTwoChainPairForm
  dsimp only
  by_cases hr0 : (max x1.2.1 x2.2.1).val % (E + 1) = 0
  · simp only [hr0, ↓reduceIte]
    split_ifs <;> simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
  · simp only [hr0, ↓reduceIte]
    split_ifs with heE
    · simp only [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
      intro _
      rcases le_total x1.2.1 x2.2.1 with hle | hge
      · rw [max_eq_right hle] at hr0 ⊢
        have h2 := (hv2.1 hr0).2
        exact le_trans (min_le_right _ _) h2
      · rw [max_eq_left hge] at hr0 ⊢
        have h1 := (hv1.1 hr0).2
        exact le_trans (min_le_left _ _) h1
    · simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]

theorem primesValid_crtConsistentForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) {p : ℕ}
    (hp : p.Prime) (L : List (TwoChainItem n t E)) :
    (crtConsistentForm Hs p L).primesValid := by
  unfold crtConsistentForm
  refine OAGForm.primesValid_bigAnd _ fun φ hφ => ?_
  obtain ⟨x, _, hmap⟩ := List.mem_flatMap.1 hφ
  obtain ⟨z, _, rfl⟩ := List.mem_map.1 hmap
  exact primesValid_oagTwoChainPairForm Hs hp x z

theorem congrPlusModValid_crtConsistentForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (L : List (TwoChainItem n t E)) (hval : ∀ x ∈ L, x.Valid) :
    (crtConsistentForm Hs p L).congrPlusModValid := by
  unfold crtConsistentForm
  refine OAGForm.congrPlusModValid_bigAnd _ fun φ hφ => ?_
  obtain ⟨x, hx, hmap⟩ := List.mem_flatMap.1 hφ
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hmap
  exact congrPlusModValid_oagTwoChainPairForm Hs p x z (hval x hx) (hval z hz)

theorem primesValid_twoChainCongrForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) {p : ℕ}
    (hp : p.Prime) (pos forb : List (TwoChainItem n t E)) :
    (twoChainCongrForm Hs p pos forb).primesValid := by
  unfold twoChainCongrForm
  split_ifs
  · exact primesValid_crtConsistentForm Hs hp pos
  · simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid]
    refine ⟨⟨primesValid_crtConsistentForm Hs hp pos, ⟨?_, trivial⟩⟩, trivial⟩
    refine OAGForm.primesValid_bigOr _ fun φ hφ => ?_
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hφ
    simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid]
    refine ⟨⟨?_, ⟨?_, trivial⟩⟩, trivial⟩
    · unfold dimTupleForm
      refine OAGForm.primesValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hχ
      split_ifs
      · simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid]
        exact ⟨⟨primesValid_oagStepDimForm Hs hp u _,
          ⟨⟨primesValid_oagStepDimForm Hs hp u _, trivial⟩, trivial⟩⟩, trivial⟩
      · exact primesValid_oagStepDimForm Hs hp u _
    · unfold twoChainCongrBranch; dsimp only
      refine OAGForm.primesValid_bigOr _ fun ψ hψ => ?_
      obtain ⟨bs, _, hbs⟩ := List.mem_filterMap.1 hψ
      split_ifs at hbs
      injection hbs with hψ_e; subst hψ_e
      refine OAGForm.primesValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨Sb, _, rfl⟩ := List.mem_map.1 hχ
      split_ifs
      · exact primesValid_crtConsistentForm Hs hp _
      · simp [OAGForm.not, OAGForm.primesValid, primesValid_crtConsistentForm Hs hp]

theorem congrPlusModValid_twoChainCongrForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (pos forb : List (TwoChainItem n t E))
    (hvp : ∀ x ∈ pos, x.Valid) (hvf : ∀ z ∈ forb, z.Valid) :
    (twoChainCongrForm Hs p pos forb).congrPlusModValid := by
  unfold twoChainCongrForm
  split_ifs
  · exact congrPlusModValid_crtConsistentForm Hs p pos hvp
  · simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
    refine ⟨⟨congrPlusModValid_crtConsistentForm Hs p pos hvp, ⟨?_, trivial⟩⟩, trivial⟩
    refine OAGForm.congrPlusModValid_bigOr _ fun φ hφ => ?_
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hφ
    simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
    refine ⟨⟨?_, ⟨?_, trivial⟩⟩, trivial⟩
    · unfold dimTupleForm
      refine OAGForm.congrPlusModValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hχ
      split_ifs
      · simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
        exact ⟨⟨congrPlusModValid_oagStepDimForm Hs p u _,
          ⟨⟨congrPlusModValid_oagStepDimForm Hs p u _, trivial⟩, trivial⟩⟩, trivial⟩
      · exact congrPlusModValid_oagStepDimForm Hs p u _
    · unfold twoChainCongrBranch; dsimp only
      refine OAGForm.congrPlusModValid_bigOr _ fun ψ hψ => ?_
      obtain ⟨bs, _, hbs⟩ := List.mem_filterMap.1 hψ
      split_ifs at hbs
      injection hbs with hψ_e; subst hψ_e
      refine OAGForm.congrPlusModValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨Sb, _, rfl⟩ := List.mem_map.1 hχ
      have hval_S : ∀ x ∈ pos ++ Sb.1.map fun j => forb[j.val], x.Valid := fun x hx => by
        rcases List.mem_append.1 hx with hp1 | hs1
        · exact hvp x hp1
        · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hs1
          exact hvf _ (List.getElem_mem j.isLt)
      split_ifs
      · exact congrPlusModValid_crtConsistentForm Hs p _ hval_S
      · simp [OAGForm.not, OAGForm.congrPlusModValid, congrPlusModValid_crtConsistentForm Hs p _ hval_S]

/-- Unsorted single-prime 2-chain congruence item:
    - `plusK = none`: `y - (center + stepOff • step(sub)) ∈ sub + p^exp • G` (or `sub` if `exp > E`)
    - `plusK = some k`: `y - center ∈ PlusSub p k sub + p^exp • G` (requires `1 ≤ exp ≤ k ≤ E`, `stepOff = 0`). -/
structure RawCongrItem (n m : ℕ) where
  center : LinTerm n
  sub : SubTerm m
  plusK : Option ℕ
  exp : ℕ
  stepOff : ℤ

def RawCongrItem.Valid {n m : ℕ} (E : ℕ) (it : RawCongrItem n m) : Prop :=
  1 ≤ it.exp ∧ it.exp ≤ E + 1 ∧
  match it.plusK with
  | none => True
  | some k => 1 ≤ k ∧ k ≤ E ∧ it.exp ≤ k ∧ it.stepOff = 0

/-- Semantic predicate of a `RawCongrItem` at `y : G`. -/
def RawCongrItem.Holds {n m : ℕ} (p E : ℕ) (xs : Fin n → G) (env : Fin m → CSub G)
    (it : RawCongrItem n m) (y : G) : Prop :=
  let H := it.sub.eval env
  let P : AddSubgroup G := if it.exp ≤ E then pPowSub p it.exp else ⊥
  match it.plusK with
  | none =>
    if it.stepOff = 0 then
      y - it.center.eval xs ∈ H.toAddSubgroup ⊔ P
    else
      ∃ step : G, IsStep H step ∧ y - (it.center.eval xs + it.stepOff • step) ∈ H.toAddSubgroup ⊔ P
  | some k =>
    y - it.center.eval xs ∈ PlusSub p k H ⊔ P

/-- Convert a `RawCongrItem` into a `TwoChainItem` given its index `q : Fin (t + 1)` in `Hs`. -/
def RawCongrItem.toTwoChain {n m t E : ℕ} (it : RawCongrItem n m) (q : Fin (t + 1)) :
    TwoChainItem n t E :=
  let e : Fin (E + 2) := ⟨min it.exp (E + 1), by omega⟩
  match it.plusK with
  | none =>
    (it.center, ⟨q.val * (E + 1), by have := q.isLt; nlinarith⟩, e, it.stepOff)
  | some k =>
    if hq : q.val < t then
      let r : ℕ := if 1 ≤ k ∧ k ≤ E then E + 1 - k else 0
      (it.center, ⟨q.val * (E + 1) + r, by
        have hr : r ≤ E := by dsimp only [r]; split_ifs <;> omega
        nlinarith⟩, e, 0)
    else
      (it.center, Fin.last (t * (E + 1)), e, 0)

theorem RawCongrItem.toTwoChain_valid {n m t E : ℕ} (it : RawCongrItem n m) (q : Fin (t + 1))
    (hv : it.Valid E) : (it.toTwoChain (t := t) (E := E) q).Valid := by
  rcases hv with ⟨he1, heE1, hpk⟩
  unfold toTwoChain TwoChainItem.Valid
  cases h : it.plusK with
  | none =>
    dsimp only
    have hmod : (q.val * (E + 1)) % (E + 1) = 0 := Nat.mul_mod_left q.val (E + 1)
    exact ⟨fun hne => absurd hmod hne, by simp [Nat.min_eq_left heE1]; omega⟩
  | some k =>
    rw [h] at hpk
    rcases hpk with ⟨hk1, hkE, hek, _⟩
    dsimp only
    by_cases hq : q.val < t
    · simp only [hq, ↓reduceDIte, hk1, hkE, and_self, ↓reduceIte]
      have hr_pos : 1 ≤ E + 1 - k := by omega
      have hr_lt : E + 1 - k < E + 1 := by omega
      have hmod : (q.val * (E + 1) + (E + 1 - k)) % (E + 1) = E + 1 - k := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      refine ⟨fun _ => ⟨trivial, ?_⟩, by simp [Nat.min_eq_left heE1]; omega⟩
      simp only [hmod, Nat.min_eq_left heE1]
      omega
    · simp only [hq, ↓reduceDIte]
      have hmod : (Fin.last (t * (E + 1))).val % (E + 1) = 0 := by simp
      exact ⟨fun hne => absurd hmod hne, by simp [Nat.min_eq_left heE1]; omega⟩

/-- Lookup index of `s` in `subs`, falling back to `Fin.last t` if not found. -/
def lookupSubIdx {m t : ℕ} (subs : List (SubTerm m)) (idx : Fin subs.length → Fin (t + 1))
    (s : SubTerm m) : Fin (t + 1) :=
  match (List.finRange subs.length).find? fun i => decide (subs[i.val] = s) with
  | some i => idx i
  | none => Fin.last t

theorem lookupSubIdx_spec {m t : ℕ} (subs : List (SubTerm m)) (idx : Fin subs.length → Fin (t + 1))
    {s : SubTerm m} (hs : s ∈ subs) :
    ∃ i : Fin subs.length, subs[i.val] = s ∧ lookupSubIdx subs idx s = idx i := by
  unfold lookupSubIdx
  cases h : (List.finRange subs.length).find? fun i => decide (subs[i.val] = s) with
  | some i =>
    have hp := List.find?_some h
    exact ⟨i, of_decide_eq_true hp, rfl⟩
  | none =>
    exfalso
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have hall := List.find?_eq_none.1 h ⟨j, hj⟩ (List.mem_finRange _)
    simp at hall

/-- Computable weak-order wrapper around `twoChainCongrForm`:
    eliminates the requirement that the `SubTerm`s in `pos` and `forb` be pre-sorted!
    Also handles `IsDiscreteAt` check for nonzero `stepOff` items. -/
def twoChainCongrUnsorted {n m : ℕ} (p E : ℕ)
    (pos forb : List (RawCongrItem n m)) : OAGForm n m :=
  let subs : List (SubTerm m) := (pos.map RawCongrItem.sub) ++ (forb.map RawCongrItem.sub)
  let N := subs.length
  OAGForm.bigOr ((List.finRange (N + 1)).flatMap fun (t : Fin (N + 1)) =>
    if hN : N = 0 then
      if ht0 : t.val = 0 then
        let Hs : Fin (t.val + 1) → SubTerm m := fun _ => SubTerm.top
        [twoChainCongrForm (E := E) Hs p [] []]
      else []
    else
      (allFinFuns t.val (N - 1)).flatMap fun pick =>
        let Hs : Fin (t.val + 1) → SubTerm m := fun j =>
          if hj : j.val < t.val then
            subs[(pick ⟨j.val, hj⟩).val]'(by have := (pick ⟨j.val, hj⟩).isLt; omega)
          else SubTerm.top
        let hStrict : OAGForm n m := OAGForm.bigAnd ((List.finRange t.val).map fun j =>
          OAGForm.atom (.subLt (Hs j.castSucc) (Hs j.succ)))
        (allFinFuns N t.val).map fun idx =>
          let hEqs : OAGForm n m := OAGForm.bigAnd ((List.finRange N).map fun i =>
            OAGForm.atom (.subEq subs[i.val] (Hs (idx i))))
          let pos' := pos.map fun it => it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)
          let forb' := forb.map fun it => it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)
          OAGForm.and hStrict (OAGForm.and hEqs (twoChainCongrForm Hs p pos' forb')))

theorem isGroupQF_twoChainCongrUnsorted {n m : ℕ} (p E : ℕ)
    (pos forb : List (RawCongrItem n m)) :
    (twoChainCongrUnsorted p E pos forb).isGroupQF = true := by
  unfold twoChainCongrUnsorted; dsimp only
  refine isGroupQF_bigOr' _ fun φ hφ => ?_
  obtain ⟨t, _, hmem⟩ := List.mem_flatMap.1 hφ
  split_ifs at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem
    exact isGroupQF_twoChainCongrForm _ p [] []
  · simp at hmem
  · obtain ⟨pick, _, hmem2⟩ := List.mem_flatMap.1 hmem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hmem2
    simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true]
    refine ⟨⟨?_, ⟨⟨⟨?_, ⟨isGroupQF_twoChainCongrForm _ p _ _, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩
    · refine isGroupQF_bigAnd' _ fun χ hχ => ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hχ; rfl
    · refine isGroupQF_bigAnd' _ fun χ hχ => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hχ; rfl

theorem primesValid_twoChainCongrUnsorted {n m : ℕ} {p : ℕ} (hp : p.Prime) (E : ℕ)
    (pos forb : List (RawCongrItem n m)) :
    (twoChainCongrUnsorted p E pos forb).primesValid := by
  unfold twoChainCongrUnsorted; dsimp only
  refine OAGForm.primesValid_bigOr _ fun φ hφ => ?_
  obtain ⟨t, _, hmem⟩ := List.mem_flatMap.1 hφ
  split_ifs at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem
    exact primesValid_twoChainCongrForm _ hp [] []
  · simp at hmem
  · obtain ⟨pick, _, hmem2⟩ := List.mem_flatMap.1 hmem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hmem2
    simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid]
    refine ⟨⟨?_, ⟨⟨⟨?_, ⟨primesValid_twoChainCongrForm _ hp _ _, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩
    · refine OAGForm.primesValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hχ; trivial
    · refine OAGForm.primesValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hχ; trivial

theorem congrPlusModValid_twoChainCongrUnsorted {n m : ℕ} (p E : ℕ)
    (pos forb : List (RawCongrItem n m))
    (hvp : ∀ x ∈ pos, x.Valid E) (hvf : ∀ z ∈ forb, z.Valid E) :
    (twoChainCongrUnsorted p E pos forb).congrPlusModValid := by
  unfold twoChainCongrUnsorted; dsimp only
  refine OAGForm.congrPlusModValid_bigOr _ fun φ hφ => ?_
  obtain ⟨t, _, hmem⟩ := List.mem_flatMap.1 hφ
  split_ifs at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem
    exact congrPlusModValid_twoChainCongrForm _ p [] [] (by simp) (by simp)
  · simp at hmem
  · obtain ⟨pick, _, hmem2⟩ := List.mem_flatMap.1 hmem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hmem2
    simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
    refine ⟨⟨?_, ⟨⟨⟨?_, ⟨congrPlusModValid_twoChainCongrForm _ p _ _
      (fun x hx => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx; exact it.toTwoChain_valid _ (hvp it hit))
      (fun z hz => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hz; exact it.toTwoChain_valid _ (hvf it hit)),
      trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩
    · refine OAGForm.congrPlusModValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hχ; trivial
    · refine OAGForm.congrPlusModValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hχ; trivial

/-- Helper: every finite list of `CSub G` values (excluding `⊤`) can be sorted into a
    strictly increasing list of distinct representatives from `Fin N`. -/
theorem exists_strictMono_reps {m N : ℕ} (subs : Fin N → SubTerm m) (env : Fin m → CSub G) :
    ∃ (t : ℕ) (ht : t ≤ N) (pick : Fin t → Fin N) (idx : Fin N → Fin (t + 1)),
      let Hs : Fin (t + 1) → SubTerm m := fun j =>
        if hj : j.val < t then subs (pick ⟨j.val, hj⟩) else SubTerm.top
      StrictMono (fun j => (Hs j).eval env) ∧
      ∀ i : Fin N, (subs i).eval env = (Hs (idx i)).eval env := by
  classical
  let S : Finset (CSub G) := (Finset.univ.image fun i : Fin N => (subs i).eval env).erase ⊤
  let t : ℕ := S.card
  have ht : t ≤ N := by
    calc t = S.card := rfl
      _ ≤ (Finset.univ.image fun i : Fin N => (subs i).eval env).card := Finset.card_erase_le
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = N := Fintype.card_fin N
  -- Prove any `Finset (CSub G)` is the range of a `StrictMono` function `Fin S.card → CSub G`!
  have hsort_ex : ∀ T : Finset (CSub G),
      ∃ f : Fin T.card → CSub G, StrictMono f ∧ ∀ x, (∃ j, f j = x) ↔ x ∈ T := by
    intro T
    induction hn : T.card generalizing T with
    | zero =>
      have hTe : T = ∅ := Finset.card_eq_zero.1 hn
      subst hTe
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun x => by simp⟩
    | succ k ih =>
      have hne : T.Nonempty := Finset.card_pos.1 (by omega)
      let m0 := T.min' hne
      have hm0 : m0 ∈ T := Finset.min'_mem T hne
      let T' := T.erase m0
      have hT'_card : T'.card = k := by rw [Finset.card_erase_of_mem hm0, hn]; simp
      obtain ⟨f', hf'_mono, hf'_mem⟩ := ih T' hT'_card
      refine ⟨Fin.cons m0 f', ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hj_mem : f' j' ∈ T' := (hf'_mem _).1 ⟨j', rfl⟩
          have ⟨hne', hmem'⟩ := Finset.mem_erase.1 hj_mem
          exact lt_of_le_of_ne (Finset.min'_le T _ hmem') hne'.symm
        · refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun j' hij => ?_) j
          simp only [Fin.cons_succ]
          exact hf'_mono (Fin.succ_lt_succ_iff.1 hij)
      · intro x
        constructor
        · rintro ⟨j, rfl⟩
          refine Fin.cases hm0 (fun j' => ?_) j
          exact Finset.mem_of_mem_erase ((hf'_mem _).1 ⟨j', rfl⟩)
        · intro hx
          by_cases hxm : x = m0
          · exact ⟨0, hxm.symm⟩
          · obtain ⟨j', hj'⟩ := (hf'_mem x).2 (Finset.mem_erase.2 ⟨hxm, hx⟩)
            exact ⟨j'.succ, hj'⟩
  obtain ⟨fS, hfS_mono, hfS_mem⟩ := hsort_ex S
  have hpick_ex : ∀ j : Fin t, ∃ i : Fin N, (subs i).eval env = fS j := by
    intro j
    have hmem : fS j ∈ Finset.univ.image (fun i : Fin N => (subs i).eval env) :=
      Finset.mem_of_mem_erase ((hfS_mem _).1 ⟨j, rfl⟩)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem
    exact ⟨i, hi⟩
  choose pick hpick using hpick_ex
  have hidx_ex : ∀ i : Fin N, ∃ q : Fin (t + 1),
      (subs i).eval env = (if hq : q.val < t then subs (pick ⟨q.val, hq⟩) else SubTerm.top).eval env := by
    intro i
    by_cases htop : (subs i).eval env = ⊤
    · refine ⟨Fin.last t, ?_⟩
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      exact htop
    · have hmem : (subs i).eval env ∈ S :=
        Finset.mem_erase.2 ⟨htop, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
      obtain ⟨j, hj⟩ := (hfS_mem _).2 hmem
      refine ⟨j.castSucc, ?_⟩
      have hj_lt : j.castSucc.val < t := j.isLt
      simp only [hj_lt, ↓reduceDIte]
      have hj_eq : (⟨j.castSucc.val, hj_lt⟩ : Fin t) = j := Fin.ext rfl
      rw [hj_eq, hpick j, hj]
  choose idx hidx using hidx_ex
  refine ⟨t, ht, pick, idx, ?_, hidx⟩
  intro j1 j2 hlt
  dsimp only
  split_ifs with h1 h2
  · rw [hpick ⟨j1.val, h1⟩, hpick ⟨j2.val, h2⟩]
    exact hfS_mono (show (⟨j1.val, h1⟩ : Fin t) < ⟨j2.val, h2⟩ from hlt)
  · rw [hpick ⟨j1.val, h1⟩]
    have hne : fS ⟨j1.val, h1⟩ ≠ ⊤ :=
      (Finset.mem_erase.1 ((hfS_mem _).1 ⟨⟨j1.val, h1⟩, rfl⟩)).1
    exact lt_top_iff_ne_top.2 hne
  · exfalso; have : j1.val < j2.val := hlt; have := j2.isLt; omega
  · exfalso; have : j1.val < j2.val := hlt; have := j1.isLt; have := j2.isLt; omega

/-- Realization theorem for `twoChainCongrUnsorted`! -/
theorem realize_twoChainCongrUnsorted {n m : ℕ} {p : ℕ} (hp : p.Prime) (E : ℕ)
    (xs : Fin n → G) (env : Fin m → CSub G)
    (pos forb : List (RawCongrItem n m))
    (hvp : ∀ x ∈ pos, x.Valid E) (hvf : ∀ z ∈ forb, z.Valid E)
    (hforb_le : ∀ z ∈ forb, z.exp ≤ E)
    (hdisc_pos : ∀ x ∈ pos, x.stepOff ≠ 0 → IsDiscreteAt (x.sub.eval env))
    (hdisc_forb : ∀ z ∈ forb, z.stepOff ≠ 0 → IsDiscreteAt (z.sub.eval env)) :
    (twoChainCongrUnsorted p E pos forb).Realize xs env ↔
    ∃ y : G, (∀ x ∈ pos, x.Holds p E xs env y) ∧ (∀ z ∈ forb, ¬ z.Holds p E xs env y) := by
  classical
  let subs : List (SubTerm m) := (pos.map RawCongrItem.sub) ++ (forb.map RawCongrItem.sub)
  -- Helper: given a `StrictMono` `Hs` with `Hs (Fin.last t) = ⊤` and `steps` witnessing `IsDiscreteAt`,
  -- `it.Holds p E xs env y` matches `TwoChainItem` membership for `it.toTwoChain q`!
  have hitem_iff : ∀ {t : ℕ} (Hs : Fin (t + 1) → SubTerm m)
      (hH : StrictMono fun j => (Hs j).eval env)
      (hHtop : (Hs (Fin.last t)).eval env = ⊤)
      (steps : Fin (t + 1) → G)
      (hsteps_all : ∀ j : Fin (t + 1), IsDiscreteAt ((Hs j).eval env) → IsStep ((Hs j).eval env) (steps j))
      (it : RawCongrItem n m) (q : Fin (t + 1))
      (hq_eq : it.sub.eval env = (Hs q).eval env)
      (hvit : it.Valid E)
      (hdit : it.stepOff ≠ 0 → IsDiscreteAt (it.sub.eval env)) (y : G),
      let tc := it.toTwoChain (t := t) (E := E) q
      (y - tc.center Hs xs env steps ∈
        oagBChain (fun j => (Hs j).eval env) p E tc.2.1 ⊔ pChain p E tc.2.2.1) ↔
      it.Holds p E xs env y := by
    intro t Hs hH hHtop steps hsteps_all it q hq_eq hvit hdit y
    rcases hvit with ⟨he1, heE1, hpk⟩
    have hPe_eq : pChain (G := G) p E ⟨min it.exp (E + 1), by omega⟩ =
        if it.exp ≤ E then pPowSub p it.exp else ⊥ := by
      dsimp only [pChain]
      simp only [Nat.min_eq_left heE1]
    unfold RawCongrItem.toTwoChain RawCongrItem.Holds
    cases hpk_eq : it.plusK with
    | none =>
      dsimp only
      have hmod0 : (q.val * (E + 1)) % (E + 1) = 0 := Nat.mul_mod_left q.val (E + 1)
      have hdiv0 : (q.val * (E + 1)) / (E + 1) = q.val := Nat.mul_div_cancel q.val (Nat.succ_pos E)
      have hq_lt_mul : q.val * (E + 1) < t * (E + 1) + 1 := by have := q.isLt; nlinarith
      have hBu : oagBChain (fun j => (Hs j).eval env) p E ⟨q.val * (E + 1), hq_lt_mul⟩ =
          ((Hs q).eval env).toAddSubgroup := by
        unfold oagBChain; simp only [hmod0, ↓reduceDIte]
        have hq_fin : (⟨(q.val * (E + 1)) / (E + 1), by rw [hdiv0]; exact q.isLt⟩ : Fin (t + 1)) = q :=
          Fin.ext hdiv0
        rw [hq_fin]
      rw [hBu, hPe_eq, ← hq_eq]
      unfold TwoChainItem.center
      simp only [hmod0, ↓reduceDIte]
      have hq_fin : (⟨(q.val * (E + 1)) / (E + 1), by rw [hdiv0]; exact q.isLt⟩ : Fin (t + 1)) = q :=
        Fin.ext hdiv0
      rw [hq_fin]
      by_cases hst0 : it.stepOff = 0
      · simp [hst0]
      · simp only [hst0, ↓reduceIte]
        have hst_q : IsStep (it.sub.eval env) (steps q) := by
          rw [hq_eq]; exact hsteps_all q (hq_eq ▸ hdit hst0)
        constructor
        · intro hmem; exact ⟨steps q, hst_q, hmem⟩
        · rintro ⟨step', hst', hmem⟩
          have huniq : step' - steps q ∈ it.sub.eval env := isDiscreteAt_unique_step hst' hst_q
          have hsub := ((it.sub.eval env).toAddSubgroup ⊔
            if it.exp ≤ E then pPowSub p it.exp else ⊥).add_mem hmem
            (AddSubgroup.mem_sup_left ((it.sub.eval env).zsmul_mem huniq it.stepOff))
          have heq : y - (it.center.eval xs + it.stepOff • step') + it.stepOff • (step' - steps q) =
              y - (it.center.eval xs + it.stepOff • steps q) := by rw [smul_sub]; abel
          rwa [heq] at hsub
    | some k =>
      rw [hpk_eq] at hpk
      rcases hpk with ⟨hk1, hkE, hek, hst0⟩
      dsimp only
      have heE : it.exp ≤ E := by omega
      by_cases hq : q.val < t
      · simp only [hq, ↓reduceDIte]
        rw [hPe_eq]; simp only [heE, ↓reduceIte]
        have hr_lt : E + 1 - k < E + 1 := by omega
        have hr_ne : E + 1 - k ≠ 0 := by omega
        have hmod : (q.val * (E + 1) + (E + 1 - k)) % (E + 1) = E + 1 - k := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        have hdiv : (q.val * (E + 1) + (E + 1 - k)) / (E + 1) = q.val := by
          rw [Nat.add_comm, Nat.mul_comm q.val, Nat.add_mul_div_left _ _ (Nat.succ_pos E),
              Nat.div_eq_of_lt hr_lt, zero_add]
        have hBu : oagBChain (fun j => (Hs j).eval env) p E
            ⟨q.val * (E + 1) + (if 1 ≤ k ∧ k ≤ E then E + 1 - k else 0), by
              have : (if 1 ≤ k ∧ k ≤ E then E + 1 - k else 0) ≤ E := by split_ifs <;> omega
              nlinarith⟩ =
            PlusSub p k ((Hs q).eval env) ⊓ ((Hs ⟨q.val + 1, by omega⟩).eval env).toAddSubgroup := by
          simp only [hk1, hkE, and_self, ↓reduceIte]
          unfold oagBChain; simp only [hmod, hr_ne, ↓reduceDIte]
          have hk_back : E + 1 - (E + 1 - k) = k := by omega
          rw [hk_back]
          have hq1 : (⟨(q.val * (E + 1) + (E + 1 - k)) / (E + 1), by rw [hdiv]; omega⟩ : Fin (t + 1)) = q :=
            Fin.ext hdiv
          have hq2 : (⟨(q.val * (E + 1) + (E + 1 - k)) / (E + 1) + 1, by rw [hdiv]; omega⟩ : Fin (t + 1)) =
              ⟨q.val + 1, by omega⟩ := Fin.ext (by simp [hdiv])
          rw [hq1, hq2]
        have hcen : TwoChainItem.center Hs xs env steps
            (it.center, ⟨q.val * (E + 1) + (if 1 ≤ k ∧ k ≤ E then E + 1 - k else 0), by
              have : (if 1 ≤ k ∧ k ≤ E then E + 1 - k else 0) ≤ E := by split_ifs <;> omega
              nlinarith⟩, ⟨min it.exp (E + 1), by omega⟩, 0) =
            it.center.eval xs := by
          unfold TwoChainItem.center; simp
        rw [hcen, hBu, plusSub_inf_sup_pPowSub hek hk1
          (hH (show q < ⟨q.val + 1, by omega⟩ by simp [Fin.lt_def]))]
        dsimp only; rw [← hq_eq]
      · simp only [hq, ↓reduceDIte]
        rw [hPe_eq]; simp only [heE, ↓reduceIte]
        have hq_last : q = Fin.last t := Fin.ext (by simp; have := q.isLt; omega)
        have hsub_top : it.sub.eval env = ⊤ := by rw [hq_eq, hq_last, hHtop]
        have hBtop : oagBChain (fun j => (Hs j).eval env) p E (Fin.last (t * (E + 1))) = ⊤ := by
          unfold oagBChain
          have hm0 : (Fin.last (t * (E + 1))).val % (E + 1) = 0 := by simp
          simp only [hm0, ↓reduceDIte]
          have hql : (⟨(Fin.last (t * (E + 1))).val / (E + 1), by
              simp [Nat.mul_div_cancel _ (Nat.succ_pos E)]⟩ : Fin (t + 1)) = Fin.last t := by
            ext; simp [Nat.mul_div_cancel _ (Nat.succ_pos E)]
          rw [hql]; change ((Hs (Fin.last t)).eval env).toAddSubgroup = ⊤
          rw [hHtop]; rfl
        have hPtop : PlusSub (G := G) p k ⊤ = ⊤ := by
          ext v; simp [mem_PlusSub_iff_of_pos hk1]
        have hcen : TwoChainItem.center Hs xs env steps
            (it.center, Fin.last (t * (E + 1)), ⟨min it.exp (E + 1), by omega⟩, 0) = it.center.eval xs := by
          unfold TwoChainItem.center; simp
        rw [hcen, hBtop, hsub_top, hPtop, top_sup_eq]
  -- Now prove both directions of `realize_twoChainCongrUnsorted`!
  unfold twoChainCongrUnsorted; dsimp only
  rw [OAGForm.realize_bigOr]
  by_cases hN0 : subs.length = 0
  · have hpos_nil : pos = [] := by
      have : pos.length + forb.length = 0 := by simpa [subs] using hN0
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hforb_nil : forb = [] := by
      have : pos.length + forb.length = 0 := by simpa [subs] using hN0
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hpos_nil hforb_nil
    simp only [List.not_mem_nil, false_implies, implies_true, and_true, exists_const, iff_true]
    refine ⟨twoChainCongrForm (E := E) (fun _ : Fin 1 => SubTerm.top) p [] [], ?_, ?_⟩
    · refine List.mem_flatMap.2 ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
      simp [subs]
    · change (crtConsistentForm (E := E) (fun _ : Fin 1 => SubTerm.top) p []).Realize xs env
      exact (OAGForm.realize_tru xs env).2 trivial
  · have hN0' : (pos.map RawCongrItem.sub ++ forb.map RawCongrItem.sub).length ≠ 0 := hN0
    constructor
    · rintro ⟨φ, hφ, hφ_real⟩
      obtain ⟨t, _, hmem⟩ := List.mem_flatMap.1 hφ
      simp only [hN0', ↓reduceDIte] at hmem
      obtain ⟨pick, _, hmem2⟩ := List.mem_flatMap.1 hmem
      obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hmem2
      rw [OAGForm.realize_and, OAGForm.realize_and] at hφ_real
      rcases hφ_real with ⟨hstr, heqs, htc⟩
      let Hs : Fin (t.val + 1) → SubTerm m := fun j =>
        if hj : j.val < t.val then
          subs[(pick ⟨j.val, hj⟩).val]'(by
            have h1 := (pick ⟨j.val, hj⟩).isLt
            have h2 : subs.length ≠ 0 := hN0
            dsimp only [subs] at h2 ⊢; omega)
        else SubTerm.top
      have hH : StrictMono fun j => (Hs j).eval env := by
        rw [OAGForm.realize_bigAnd] at hstr
        have hstep : ∀ j : Fin t.val, (Hs j.castSucc).eval env < (Hs j.succ).eval env := fun j =>
          hstr _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
        exact Fin.strictMono_iff_lt_succ.2 hstep
      have hHtop : (Hs (Fin.last t.val)).eval env = ⊤ := by simp [Hs, SubTerm.eval]
      have hsub_eq : ∀ i : Fin subs.length, subs[i.val].eval env = (Hs (idx i)).eval env := by
        rw [OAGForm.realize_bigAnd] at heqs
        intro i; exact heqs _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
      let steps : Fin (t.val + 1) → G := fun j =>
        if h : IsDiscreteAt ((Hs j).eval env) then h.choose else 0
      have hsteps_all : ∀ j : Fin (t.val + 1), IsDiscreteAt ((Hs j).eval env) →
          IsStep ((Hs j).eval env) (steps j) := fun j hj => by
        dsimp only [steps]; simp only [hj, ↓reduceDIte]; exact hj.choose_spec
      have htc_real := (realize_twoChainCongrForm hp Hs xs env hH hHtop steps
        (pos.map fun it => it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub))
        (forb.map fun it => it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub))
        (fun x hx => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx; exact it.toTwoChain_valid _ (hvp it hit))
        (fun z hz => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hz; exact it.toTwoChain_valid _ (hvf it hit))
        (fun z hz => by
          obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hz
          have hle := hforb_le it hit
          unfold RawCongrItem.toTwoChain
          cases it.plusK <;> dsimp only
          · simp [Nat.min_eq_left (by omega : it.exp ≤ E + 1), hle]
          · split_ifs <;> simp [Nat.min_eq_left (by omega : it.exp ≤ E + 1), hle])
        (fun x hx hxne h0 => by
          obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
          obtain ⟨i, hi_eq, hlu⟩ := lookupSubIdx_spec subs idx (by
            simp only [subs, List.mem_append, List.mem_map]; left; exact ⟨it, hit, rfl⟩)
          have hpk_none : it.plusK = none := by
            cases hpk : it.plusK with
            | none => rfl
            | some k =>
              exfalso; unfold RawCongrItem.toTwoChain at hxne; rw [hpk] at hxne
              dsimp only at hxne; split_ifs at hxne <;> exact hxne rfl
          have hq_div : (it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)).2.1.val / (E + 1) =
              (lookupSubIdx subs idx it.sub).val := by
            unfold RawCongrItem.toTwoChain; rw [hpk_none]; dsimp only
            exact Nat.mul_div_cancel _ (Nat.succ_pos E)
          have hq_fin : ∀ h, (⟨(it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)).2.1.val / (E + 1), h⟩ :
              Fin (t.val + 1)) = lookupSubIdx subs idx it.sub := fun _ => Fin.ext hq_div
          rw [hq_fin]; apply hsteps_all
          rw [hlu, ← hsub_eq i, hi_eq]
          apply hdisc_pos it hit
          unfold RawCongrItem.toTwoChain at hxne; rw [hpk_none] at hxne; exact hxne)
        (fun z hz hzne h0 => by
          obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hz
          obtain ⟨i, hi_eq, hlu⟩ := lookupSubIdx_spec subs idx (by
            simp only [subs, List.mem_append, List.mem_map]; right; exact ⟨it, hit, rfl⟩)
          have hpk_none : it.plusK = none := by
            cases hpk : it.plusK with
            | none => rfl
            | some k =>
              exfalso; unfold RawCongrItem.toTwoChain at hzne; rw [hpk] at hzne
              dsimp only at hzne; split_ifs at hzne <;> exact hzne rfl
          have hq_div : (it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)).2.1.val / (E + 1) =
              (lookupSubIdx subs idx it.sub).val := by
            unfold RawCongrItem.toTwoChain; rw [hpk_none]; dsimp only
            exact Nat.mul_div_cancel _ (Nat.succ_pos E)
          have hq_fin : ∀ h, (⟨(it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)).2.1.val / (E + 1), h⟩ :
              Fin (t.val + 1)) = lookupSubIdx subs idx it.sub := fun _ => Fin.ext hq_div
          rw [hq_fin]; apply hsteps_all
          rw [hlu, ← hsub_eq i, hi_eq]
          apply hdisc_forb it hit
          unfold RawCongrItem.toTwoChain at hzne; rw [hpk_none] at hzne; exact hzne)).1 htc
      obtain ⟨y, hy_pos, hy_forb⟩ := htc_real
      refine ⟨y, fun it hit => ?_, fun it hit => ?_⟩
      · obtain ⟨i, hi_eq, hlu⟩ := lookupSubIdx_spec subs idx (by
          simp only [subs, List.mem_append, List.mem_map]; left; exact ⟨it, hit, rfl⟩)
        have hq_eq : it.sub.eval env = (Hs (lookupSubIdx subs idx it.sub)).eval env := by
          rw [hlu, ← hsub_eq i, hi_eq]
        exact (hitem_iff Hs hH hHtop steps hsteps_all it _ hq_eq (hvp it hit) (hdisc_pos it hit) y).1
          (hy_pos _ (List.mem_map.2 ⟨it, hit, rfl⟩))
      · obtain ⟨i, hi_eq, hlu⟩ := lookupSubIdx_spec subs idx (by
          simp only [subs, List.mem_append, List.mem_map]; right; exact ⟨it, hit, rfl⟩)
        have hq_eq : it.sub.eval env = (Hs (lookupSubIdx subs idx it.sub)).eval env := by
          rw [hlu, ← hsub_eq i, hi_eq]
        intro hholds
        exact hy_forb _ (List.mem_map.2 ⟨it, hit, rfl⟩)
          ((hitem_iff Hs hH hHtop steps hsteps_all it _ hq_eq (hvf it hit) (hdisc_forb it hit) y).2 hholds)
    · rintro ⟨y, hy_pos, hy_forb⟩
      obtain ⟨t, ht_le, pick0, idx, hH0, hsub_eq0⟩ :=
        exists_strictMono_reps (fun i : Fin subs.length => subs[i.val]) env
      let pick : Fin t → Fin (subs.length - 1 + 1) := fun j =>
        ⟨(pick0 j).val, by have := (pick0 j).isLt; omega⟩
      let tFin : Fin (subs.length + 1) := ⟨t, by omega⟩
      let Hs : Fin (t + 1) → SubTerm m := fun j =>
        if hj : j.val < t then
          subs[(pick ⟨j.val, hj⟩).val]'(by have := (pick ⟨j.val, hj⟩).isLt; omega)
        else SubTerm.top
      have hHs_eq : ∀ j, Hs j = (if hj : j.val < t then subs[(pick0 ⟨j.val, hj⟩).val] else SubTerm.top) :=
        fun _ => rfl
      have hH : StrictMono fun j => (Hs j).eval env := hH0
      have hHtop : (Hs (Fin.last t)).eval env = ⊤ := by simp [Hs, SubTerm.eval]
      let steps : Fin (t + 1) → G := fun j =>
        if h : IsDiscreteAt ((Hs j).eval env) then h.choose else 0
      have hsteps_all : ∀ j : Fin (t + 1), IsDiscreteAt ((Hs j).eval env) →
          IsStep ((Hs j).eval env) (steps j) := fun j hj => by
        dsimp only [steps]; simp only [hj, ↓reduceDIte]; exact hj.choose_spec
      refine ⟨OAGForm.and
          (OAGForm.bigAnd ((List.finRange t).map fun j => OAGForm.atom (.subLt (Hs j.castSucc) (Hs j.succ))))
          (OAGForm.and
            (OAGForm.bigAnd ((List.finRange subs.length).map fun i => OAGForm.atom (.subEq subs[i.val] (Hs (idx i)))))
            (twoChainCongrForm Hs p
              (pos.map fun it => it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub))
              (forb.map fun it => it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)))),
        List.mem_flatMap.2 ⟨tFin, List.mem_finRange tFin, ?_⟩, ?_⟩
      · simp only [hN0', ↓reduceDIte]
        exact List.mem_flatMap.2 ⟨pick, mem_allFinFuns pick,
          List.mem_map.2 ⟨idx, mem_allFinFuns idx, rfl⟩⟩
      · rw [OAGForm.realize_and, OAGForm.realize_and]
        refine ⟨?_, ?_, ?_⟩
        · rw [OAGForm.realize_bigAnd]
          intro χ hχ; obtain ⟨j, _, rfl⟩ := List.mem_map.1 hχ
          exact hH Fin.castSucc_lt_succ
        · rw [OAGForm.realize_bigAnd]
          intro χ hχ; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hχ
          exact hsub_eq0 i
        · rw [realize_twoChainCongrForm hp Hs xs env hH hHtop steps _ _
            (fun x hx => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx; exact it.toTwoChain_valid _ (hvp it hit))
            (fun z hz => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hz; exact it.toTwoChain_valid _ (hvf it hit))
            (fun z hz => by
              obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hz
              have hle := hforb_le it hit
              unfold RawCongrItem.toTwoChain
              cases it.plusK <;> dsimp only
              · simp [Nat.min_eq_left (by omega : it.exp ≤ E + 1), hle]
              · split_ifs <;> simp [Nat.min_eq_left (by omega : it.exp ≤ E + 1), hle])
            (fun x hx hxne h0 => by
              obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
              obtain ⟨i, hi_eq, hlu⟩ := lookupSubIdx_spec subs idx (by
                simp only [subs, List.mem_append, List.mem_map]; left; exact ⟨it, hit, rfl⟩)
              have hpk_none : it.plusK = none := by
                cases hpk : it.plusK with
                | none => rfl
                | some k =>
                  exfalso; unfold RawCongrItem.toTwoChain at hxne; rw [hpk] at hxne
                  dsimp only at hxne; split_ifs at hxne <;> exact hxne rfl
              have hq_div : (it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)).2.1.val / (E + 1) =
                  (lookupSubIdx subs idx it.sub).val := by
                unfold RawCongrItem.toTwoChain; rw [hpk_none]; dsimp only
                exact Nat.mul_div_cancel _ (Nat.succ_pos E)
              have hq_fin : ∀ h, (⟨(it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)).2.1.val / (E + 1), h⟩ :
                  Fin (t + 1)) = lookupSubIdx subs idx it.sub := fun _ => Fin.ext hq_div
              rw [hq_fin]; apply hsteps_all
              rw [hlu, ← hsub_eq0 i, hi_eq]
              apply hdisc_pos it hit
              unfold RawCongrItem.toTwoChain at hxne; rw [hpk_none] at hxne; exact hxne)
            (fun z hz hzne h0 => by
              obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hz
              obtain ⟨i, hi_eq, hlu⟩ := lookupSubIdx_spec subs idx (by
                simp only [subs, List.mem_append, List.mem_map]; right; exact ⟨it, hit, rfl⟩)
              have hpk_none : it.plusK = none := by
                cases hpk : it.plusK with
                | none => rfl
                | some k =>
                  exfalso; unfold RawCongrItem.toTwoChain at hzne; rw [hpk] at hzne
                  dsimp only at hzne; split_ifs at hzne <;> exact hzne rfl
              have hq_div : (it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)).2.1.val / (E + 1) =
                  (lookupSubIdx subs idx it.sub).val := by
                unfold RawCongrItem.toTwoChain; rw [hpk_none]; dsimp only
                exact Nat.mul_div_cancel _ (Nat.succ_pos E)
              have hq_fin : ∀ h, (⟨(it.toTwoChain (E := E) (lookupSubIdx subs idx it.sub)).2.1.val / (E + 1), h⟩ :
                  Fin (t + 1)) = lookupSubIdx subs idx it.sub := fun _ => Fin.ext hq_div
              rw [hq_fin]; apply hsteps_all
              rw [hlu, ← hsub_eq0 i, hi_eq]
              apply hdisc_forb it hit
              unfold RawCongrItem.toTwoChain at hzne; rw [hpk_none] at hzne; exact hzne)]
          refine ⟨y, fun x hx => ?_, fun z hz => ?_⟩
          · obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
            obtain ⟨i, hi_eq, hlu⟩ := lookupSubIdx_spec subs idx (by
              simp only [subs, List.mem_append, List.mem_map]; left; exact ⟨it, hit, rfl⟩)
            have hq_eq : it.sub.eval env = (Hs (lookupSubIdx subs idx it.sub)).eval env := by
              rw [hlu, ← hsub_eq0 i, hi_eq]
            exact (hitem_iff Hs hH hHtop steps hsteps_all it _ hq_eq (hvp it hit) (hdisc_pos it hit) y).2
              (hy_pos it hit)
          · obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hz
            obtain ⟨i, hi_eq, hlu⟩ := lookupSubIdx_spec subs idx (by
              simp only [subs, List.mem_append, List.mem_map]; right; exact ⟨it, hit, rfl⟩)
            have hq_eq : it.sub.eval env = (Hs (lookupSubIdx subs idx it.sub)).eval env := by
              rw [hlu, ← hsub_eq0 i, hi_eq]
            intro hmem
            exact hy_forb it hit
              ((hitem_iff Hs hH hHtop steps hsteps_all it _ hq_eq (hvf it hit) (hdisc_forb it hit) y).1 hmem)

end UnsortedCongr

end FODecide.OrderedAbelianGroups
