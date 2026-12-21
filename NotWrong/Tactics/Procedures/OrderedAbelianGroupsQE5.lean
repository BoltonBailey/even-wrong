module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsQE4

/-!
# Complete Group Quantifier Elimination (`elimOneG` and `elimAllG`)

This file completes group-variable quantifier elimination for Ordered Abelian Groups:
1. Multi-prime combiner lemmas (`combine_exact`, `combine_wide_lower`, `combine_wide_upper`,
   `combine_wide_middle`) plugging into `realize_solveCongrSys`;
2. `branchZeroModes`: unified `ZeroMode` classification across all centers;
3. `elimOneG` and `elimAllG` with full semantic and validity theorems.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

/-! ## Section 1: Multi-Prime Combiners and `branchZeroModes` -/

section QE5Helpers

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Product of `p ^ e` over a list of `(p, e)` pairs. -/
def primeExpsProd (primeExps : List (ℕ × ℕ)) : ℕ :=
  (primeExps.map fun pe => pe.1 ^ pe.2).prod

theorem primeExpsProd_pos {primeExps : List (ℕ × ℕ)}
    (hpe : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2) :
    1 ≤ primeExpsProd primeExps := by
  induction primeExps with
  | nil => simp [primeExpsProd]
  | cons a tl ih =>
    simp only [primeExpsProd, List.map_cons, List.prod_cons]
    have ha : 1 ≤ a.1 ^ a.2 := pow_pos (hpe a (by simp)).1.pos _
    have htl : 1 ≤ primeExpsProd tl := ih fun pe h => hpe pe (by simp [h])
    exact Nat.mul_pos ha htl

theorem dvd_primeExpsProd {primeExps : List (ℕ × ℕ)} {pe : ℕ × ℕ} (hpe : pe ∈ primeExps) :
    pe.1 ^ pe.2 ∣ primeExpsProd primeExps :=
  List.dvd_prod (List.mem_map.2 ⟨pe, hpe, rfl⟩)

/-- If `primeExps` has pairwise distinct primes, `p ^ e` are pairwise coprime. -/
theorem pairwise_coprime_primeExps {primeExps : List (ℕ × ℕ)}
    (hpe : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hnodup : primeExps.Pairwise fun a b => a.1 ≠ b.1) :
    primeExps.Pairwise fun a b => Nat.Coprime (a.1 ^ a.2) (b.1 ^ b.2) := by
  induction primeExps with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    rw [List.pairwise_cons] at hnodup ⊢
    refine ⟨fun b hb => ?_, ih (fun x hx => hpe x (by simp [hx])) hnodup.2⟩
    have ha := (hpe a (by simp)).1
    have hb' := (hpe b (by simp [hb])).1
    exact ((Nat.coprime_primes ha hb').2 (hnodup.1 b hb)).pow a.2 b.2

/-- CRT for `v ∈ H + M_all • G`: if `v ∈ H + (p^E) • G` for all `(p, E) ∈ primeExps`,
    then `v ∈ H + (primeExpsProd primeExps) • G`. -/
theorem mem_add_primeExpsProd_nsmul {H : AddSubgroup G} {primeExps : List (ℕ × ℕ)}
    (hpe : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hnodup : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    {v : G}
    (hall : ∀ pe ∈ primeExps, ∃ h ∈ H, ∃ g : G, v = h + (pe.1 ^ pe.2) • g) :
    ∃ h ∈ H, ∃ g : G, v = h + (primeExpsProd primeExps) • g := by
  have hcop := pairwise_coprime_primeExps hpe hnodup
  -- Use `exists_multi_prime_congr_in_sub_iff` in `H` around `0`:
  -- find `h ∈ H` such that `h ≡ v (mod p^E • G)` for all `(p, E) ∈ primeExps`!
  let sys : List (ℕ × (G → Prop)) :=
    primeExps.map fun pe => (pe.1 ^ pe.2, fun h => ∃ g : G, v - h = (pe.1 ^ pe.2) • g)
  have hsys_cop : sys.Pairwise fun a b => Nat.Coprime a.1 b.1 := by
    dsimp only [sys]; rw [List.pairwise_map]; exact hcop
  have hsys_inv : ∀ s ∈ sys, ∀ x y : G, (∃ g : G, x - y = s.1 • g) → (s.2 x ↔ s.2 y) := by
    intro s hs x y ⟨g0, hg0⟩
    obtain ⟨pe, _, rfl⟩ := List.mem_map.1 hs
    dsimp only
    constructor
    · rintro ⟨g, hg⟩; exact ⟨g + g0, by rw [smul_add, ← hg, ← hg0]; abel⟩
    · rintro ⟨g, hg⟩; exact ⟨g - g0, by rw [smul_sub, ← hg, ← hg0]; abel⟩
  have hsys_ex : ∀ s ∈ sys, ∃ h : G, h - 0 ∈ H ∧ s.2 h := by
    intro s hs
    obtain ⟨pe, hpe_mem, rfl⟩ := List.mem_map.1 hs
    obtain ⟨h, hh, g, hv⟩ := hall pe hpe_mem
    exact ⟨h, by simpa using hh, g, by rw [hv]; abel⟩
  obtain ⟨h, hh0, hh_all⟩ := (exists_multi_prime_congr_in_sub_iff H 0 sys hsys_cop hsys_inv).2 hsys_ex
  have hh : h ∈ H := by simpa using hh0
  -- Now `v - h ∈ (p^E) • G` for every `(p, E) ∈ primeExps`, so `v - h ∈ M_all • G`!
  have hdiv_all : ∀ pe ∈ primeExps, ∃ g : G, v - h = (pe.1 ^ pe.2) • g :=
    fun pe hpe_mem => hh_all _ (List.mem_map.2 ⟨pe, hpe_mem, rfl⟩)
  -- By induction on `primeExps`, pairwise coprime `m_i` with `u ∈ m_i • G` implies `u ∈ (∏ m_i) • G`:
  have hprod_div : ∀ (l : List ℕ) (u : G),
      l.Pairwise Nat.Coprime → (∀ m ∈ l, ∃ g : G, u = m • g) → ∃ g : G, u = l.prod • g := by
    intro l u hlp hu
    induction l with
    | nil => exact ⟨u, by simp⟩
    | cons a tl ih =>
      rw [List.pairwise_cons] at hlp
      obtain ⟨g1, hg1⟩ := hu a (by simp)
      obtain ⟨g2, hg2⟩ := ih hlp.2 (fun m hm => hu m (by simp [hm]))
      have hcop12 : Nat.Coprime a tl.prod := by
        have h1 := hlp.1
        clear ih hlp hu hg1 hg2
        induction tl with
        | nil => simp
        | cons b rest ih2 =>
          simp only [List.prod_cons]
          exact (h1 b (by simp)).mul_right (ih2 fun m hm => h1 m (by simp [hm]))
      let x : ℤ := Nat.gcdA a tl.prod
      let y : ℤ := Nat.gcdB a tl.prod
      have hbez : (a : ℤ) * x + (tl.prod : ℤ) * y = 1 := by
        have := Nat.gcd_eq_gcd_ab a tl.prod
        rw [hcop12.gcd_eq_one, Nat.cast_one] at this; exact this.symm
      refine ⟨x • g2 + y • g1, ?_⟩
      simp only [List.prod_cons]
      have h1 : u = ((a : ℤ) * x + (tl.prod : ℤ) * y) • u := by rw [hbez, one_zsmul]
      have hax : ((a : ℤ) * x) • u = (a * tl.prod) • (x • g2) := by
        rw [hg2, ← natCast_zsmul g2, ← natCast_zsmul (x • g2), ← mul_zsmul, ← mul_zsmul, Nat.cast_mul]
        congr 1; ring
      have hty : ((tl.prod : ℤ) * y) • u = (a * tl.prod) • (y • g1) := by
        rw [hg1, ← natCast_zsmul g1, ← natCast_zsmul (y • g1), ← mul_zsmul, ← mul_zsmul, Nat.cast_mul]
        congr 1; ring
      rw [add_zsmul, hax, hty, ← smul_add] at h1
      exact h1
  obtain ⟨g, hg⟩ := hprod_div (primeExps.map fun pe => pe.1 ^ pe.2) (v - h)
    (by rw [List.pairwise_map]; exact hcop)
    (fun m hm => by obtain ⟨pe, hpe_mem, rfl⟩ := List.mem_map.1 hm; exact hdiv_all pe hpe_mem)
  exact ⟨h, hh, g, by dsimp only [primeExpsProd]; rw [← hg]; abel⟩

/-- Base `RawCongrItem` for `y ∈ M • G` restricted to prime `p`. -/
def mPrimeItems {n m : ℕ} (mPrimes : List (ℕ × ℕ)) (p : ℕ) : List (RawCongrItem n m) :=
  mPrimes.filterMap fun pe =>
    if pe.1 = p then some { sub := .bot, plusK := none, exp := pe.2, center := .zero n, stepOff := 0 }
    else none

theorem mPrimeItems_valid {n m : ℕ} {mPrimes primeExps : List (ℕ × ℕ)}
    (hmP : ∀ pe ∈ mPrimes, pe.1.Prime ∧ 1 ≤ pe.2 ∧ ∃ E, (pe.1, E) ∈ primeExps ∧ pe.2 ≤ E)
    (hnodup : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    {pe : ℕ × ℕ} (hpe : pe ∈ primeExps) :
    ∀ x ∈ mPrimeItems (n := n) (m := m) mPrimes pe.1,
      x.Valid pe.2 ∧ x.exp ≤ pe.2 ∧ x.stepOff = 0 := by
  intro x hx
  obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_filterMap.1 hx
  split_ifs at hq_eq with hqp
  injection hq_eq with hq_eq'; subst hq_eq'
  obtain ⟨_, hq1, E, hE_mem, hqE⟩ := hmP q hq_mem
  have hEeq : E = pe.2 := pairwise_snd_eq_of_fst_eq hnodup hE_mem hpe hqp
  subst hEeq
  exact ⟨⟨hq1, Nat.le_succ_of_le hqE, trivial⟩, hqE, rfl⟩

theorem mPrimeItems_holds_iff {n m : ℕ} {M : ℕ} (hM : 1 ≤ M)
    {primeExps : List (ℕ × ℕ)}
    (hmP : ∀ pe ∈ primeFactorsPow M, ∃ E, (pe.1, E) ∈ primeExps ∧ pe.2 ≤ E)
    (hnodup : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (xs : Fin n → G) (Hs : Fin m → CSub G) (y : G) :
    (∀ pe ∈ primeExps, ∀ x ∈ mPrimeItems (n := n) (m := m) (primeFactorsPow M) pe.1,
      x.Holds pe.1 pe.2 xs Hs y) ↔ ∃ z : G, y = M • z := by
  rw [mem_nsmul_iff_primeFactorsPow hM y]
  constructor
  · intro hall q hq
    obtain ⟨E, hE_mem, hqE⟩ := hmP q hq
    have h1 := hall (q.1, E) hE_mem
      { sub := .bot, plusK := none, exp := q.2, center := .zero n, stepOff := 0 }
      (List.mem_filterMap.2 ⟨q, hq, by simp⟩)
    unfold RawCongrItem.Holds at h1
    simp only [hqE, ↓reduceIte, SubTerm.eval, LinTerm.eval_zero, sub_zero] at h1
    have hbot : (⊥ : CSub G).toAddSubgroup = ⊥ := rfl
    rw [hbot, bot_sup_eq] at h1
    exact h1
  · intro hall pe hpe x hx
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_filterMap.1 hx
    split_ifs at hq_eq with hqp
    injection hq_eq with hq_eq'; subst hq_eq'
    obtain ⟨E, hE_mem, hqE⟩ := hmP q hq_mem
    have hEeq : E = pe.2 := pairwise_snd_eq_of_fst_eq hnodup hE_mem hpe hqp
    subst hEeq
    unfold RawCongrItem.Holds
    simp only [hqE, ↓reduceIte, SubTerm.eval, LinTerm.eval_zero, sub_zero]
    have hbot : (⊥ : CSub G).toAddSubgroup = ⊥ := rfl
    rw [hbot, bot_sup_eq, ← hqp]
    exact hall q hq_mem

/-- Multi-prime combiner for exact discrete coset `y - (a + j • step0) ∈ H0` with `M ∣ y`. -/
theorem combine_exact {n m : ℕ} {M : ℕ} (hM : 1 ≤ M)
    {primeExps : List (ℕ × ℕ)}
    (hpe_prime : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hnodup : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (hmP : ∀ pe ∈ primeFactorsPow M, ∃ E, (pe.1, E) ∈ primeExps ∧ pe.2 ≤ E)
    (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G)
    {step0 : G} (hstep0 : IsStep H0 step0)
    (a : LinTerm n) {j : ℤ} (hj : j ≠ 0) :
    let basePos : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p E =>
      { sub := .var 0, plusK := none, exp := E + 1, center := a, stepOff := j } ::
        mPrimeItems (primeFactorsPow M) p
    ∀ (P : ℕ → ℕ → G → Prop),
      (∀ pe ∈ primeExps, ∀ x y : G, (∃ g : G, x - y = (pe.1 ^ pe.2) • g) → (P pe.1 pe.2 x ↔ P pe.1 pe.2 y)) →
      (∀ pe ∈ primeExps, ∃ y_p : G,
        (∀ x ∈ basePos pe.1 pe.2, x.Holds pe.1 pe.2 xs (Fin.cons H0 Hs) y_p) ∧ P pe.1 pe.2 y_p) →
      ∃ y : G, (y - (a.eval xs + j • step0) ∈ H0 ∧ ∃ z : G, y = M • z) ∧
        ∀ pe ∈ primeExps, P pe.1 pe.2 y := by
  intro basePos P hPinv hPex
  let c : G := a.eval xs + j • step0
  let sys : List (ℕ × (G → Prop)) :=
    primeExps.map fun pe =>
      (pe.1 ^ pe.2, fun y =>
        (∀ x ∈ mPrimeItems (n := n) (m := m + 1) (primeFactorsPow M) pe.1,
          x.Holds pe.1 pe.2 xs (Fin.cons H0 Hs) y) ∧ P pe.1 pe.2 y)
  have hcop : sys.Pairwise fun a b => Nat.Coprime a.1 b.1 := by
    dsimp only [sys]; rw [List.pairwise_map]; exact pairwise_coprime_primeExps hpe_prime hnodup
  have hmP_full : ∀ q ∈ primeFactorsPow M, q.1.Prime ∧ 1 ≤ q.2 ∧ ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E := by
    intro q hq
    have hspec := (primeFactorsPow_spec hM).1 q hq
    exact ⟨hspec.1, hspec.2, hmP q hq⟩
  have hinv : ∀ s ∈ sys, ∀ x y : G, (∃ g : G, x - y = s.1 • g) → (s.2 x ↔ s.2 y) := by
    intro s hs x y hxy
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hs
    dsimp only
    constructor
    · rintro ⟨hm, hp⟩
      refine ⟨fun it hit => ?_, (hPinv pe hpe x y hxy).1 hp⟩
      have hle := (mPrimeItems_valid hmP_full hnodup hpe it hit).2.1
      exact (RawCongrItem.holds_invariant xs (Fin.cons H0 Hs) it hle hxy).1 (hm it hit)
    · rintro ⟨hm, hp⟩
      refine ⟨fun it hit => ?_, (hPinv pe hpe x y hxy).2 hp⟩
      have hle := (mPrimeItems_valid hmP_full hnodup hpe it hit).2.1
      exact (RawCongrItem.holds_invariant xs (Fin.cons H0 Hs) it hle hxy).2 (hm it hit)
  have hex : ∀ s ∈ sys, ∃ y : G, y - c ∈ H0.toAddSubgroup ∧ s.2 y := by
    intro s hs
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hs
    obtain ⟨yp, hyp_b, hyp_P⟩ := hPex pe hpe
    have hcoset := hyp_b _ List.mem_cons_self
    unfold RawCongrItem.Holds at hcoset
    simp only [Nat.not_succ_le_self, ↓reduceIte, SubTerm.eval, Fin.cons_zero, hj, sup_bot_eq] at hcoset
    obtain ⟨step', hst', hmem'⟩ := hcoset
    have huniq : step' - step0 ∈ H0 := isStep_diff_mem hst' hstep0
    have hyp_c : yp - c ∈ H0 := by
      have heq : yp - c = (yp - (a.eval xs + j • step')) + j • (step' - step0) := by
        dsimp only [c]; rw [zsmul_sub]; abel
      rw [heq]; exact H0.add_mem hmem' (H0.zsmul_mem huniq j)
    exact ⟨yp, hyp_c, fun x hx => hyp_b x (List.mem_cons_of_mem _ hx), hyp_P⟩
  obtain ⟨y, hy_c, hy_sys⟩ :=
    (exists_multi_prime_congr_in_sub_iff H0.toAddSubgroup c sys hcop hinv).2 hex
  have hy_M : ∃ z : G, y = M • z := by
    rw [← mPrimeItems_holds_iff hM hmP hnodup xs (Fin.cons H0 Hs) y]
    intro pe hpe
    exact (hy_sys _ (List.mem_map.2 ⟨pe, hpe, rfl⟩)).1
  exact ⟨y, ⟨hy_c, hy_M⟩, fun pe hpe => (hy_sys _ (List.mem_map.2 ⟨pe, hpe, rfl⟩)).2⟩

/-- Multi-prime combiner for any wide/dense jump predicate `P_geom_raw` that produces `y` from
    any `r` with `r - a ∈ H' + M_all • G` (for all `H' > H0`) and `y - r ∈ M_all • G`. -/
theorem combine_wide {n m : ℕ} {M : ℕ} (hM : 1 ≤ M)
    {primeExps : List (ℕ × ℕ)}
    (hpe_prime : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hnodup : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (hmP : ∀ pe ∈ primeFactorsPow M, ∃ E, (pe.1, E) ∈ primeExps ∧ pe.2 ≤ E)
    (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G)
    (a : LinTerm n) (P_geom_raw : G → Prop)
    (hwitness : ∀ r : G,
      (∀ H' : CSub G, H0 < H' → ∃ h ∈ H', ∃ g : G, r - a.eval xs = h + (primeExpsProd primeExps) • g) →
      ∃ y : G, P_geom_raw y ∧ ∃ g : G, y - r = (primeExpsProd primeExps) • g) :
    let basePos : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p E =>
      { sub := .var 0, plusK := some E, exp := E, center := a, stepOff := 0 } ::
        mPrimeItems (primeFactorsPow M) p
    ∀ (P : ℕ → ℕ → G → Prop),
      (∀ pe ∈ primeExps, ∀ x y : G, (∃ g : G, x - y = (pe.1 ^ pe.2) • g) → (P pe.1 pe.2 x ↔ P pe.1 pe.2 y)) →
      (∀ pe ∈ primeExps, ∃ y_p : G,
        (∀ x ∈ basePos pe.1 pe.2, x.Holds pe.1 pe.2 xs (Fin.cons H0 Hs) y_p) ∧ P pe.1 pe.2 y_p) →
      ∃ y : G, (P_geom_raw y ∧ ∃ z : G, y = M • z) ∧
        ∀ pe ∈ primeExps, P pe.1 pe.2 y := by
  intro basePos P hPinv hPex
  let M_all := primeExpsProd primeExps
  let sys : List (ℕ × (G → Prop)) :=
    primeExps.map fun pe =>
      (pe.1 ^ pe.2, fun y =>
        (∀ x ∈ basePos pe.1 pe.2, x.Holds pe.1 pe.2 xs (Fin.cons H0 Hs) y) ∧ P pe.1 pe.2 y)
  have hcop : sys.Pairwise fun a b => Nat.Coprime a.1 b.1 := by
    dsimp only [sys]; rw [List.pairwise_map]; exact pairwise_coprime_primeExps hpe_prime hnodup
  have hmP_full : ∀ q ∈ primeFactorsPow M, q.1.Prime ∧ 1 ≤ q.2 ∧ ∃ E, (q.1, E) ∈ primeExps ∧ q.2 ≤ E := by
    intro q hq
    have hspec := (primeFactorsPow_spec hM).1 q hq
    exact ⟨hspec.1, hspec.2, hmP q hq⟩
  have hinv : ∀ s ∈ sys, ∀ x y : G, (∃ g : G, x - y = s.1 • g) → (s.2 x ↔ s.2 y) := by
    intro s hs x y hxy
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hs
    dsimp only
    have hle_b : ∀ it ∈ basePos pe.1 pe.2, it.exp ≤ pe.2 := by
      intro it hit
      rcases List.mem_cons.1 hit with rfl | hit'
      · exact le_refl pe.2
      · exact (mPrimeItems_valid hmP_full hnodup hpe it hit').2.1
    constructor
    · rintro ⟨hb, hp⟩
      exact ⟨fun it hit => (RawCongrItem.holds_invariant xs (Fin.cons H0 Hs) it (hle_b it hit) hxy).1 (hb it hit),
             (hPinv pe hpe x y hxy).1 hp⟩
    · rintro ⟨hb, hp⟩
      exact ⟨fun it hit => (RawCongrItem.holds_invariant xs (Fin.cons H0 Hs) it (hle_b it hit) hxy).2 (hb it hit),
             (hPinv pe hpe x y hxy).2 hp⟩
  have hex : ∀ s ∈ sys, ∃ y : G, y - a.eval xs ∈ (⊤ : AddSubgroup G) ∧ s.2 y := by
    intro s hs
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hs
    obtain ⟨yp, hyp_b, hyp_P⟩ := hPex pe hpe
    exact ⟨yp, trivial, hyp_b, hyp_P⟩
  obtain ⟨r, _, hr_sys⟩ :=
    (exists_multi_prime_congr_in_sub_iff (⊤ : AddSubgroup G) (a.eval xs) sys hcop hinv).2 hex
  -- Show `r - a.eval xs ∈ H' + M_all • G` for every `H' > H0`:
  have hr_plus : ∀ H' : CSub G, H0 < H' → ∃ h ∈ H', ∃ g : G, r - a.eval xs = h + M_all • g := by
    intro H' hH'
    apply mem_add_primeExpsProd_nsmul (H := H'.toAddSubgroup) hpe_prime hnodup
    intro pe hpe
    have h1 := (hr_sys _ (List.mem_map.2 ⟨pe, hpe, rfl⟩)).1 _ List.mem_cons_self
    unfold RawCongrItem.Holds at h1
    simp only [le_refl, ↓reduceIte, SubTerm.eval, Fin.cons_zero] at h1
    rw [AddSubgroup.mem_sup] at h1
    obtain ⟨w, hw, _, ⟨g1, rfl⟩, heq⟩ := h1
    obtain ⟨h, hh, g2, hwg⟩ := (mem_PlusSub_of_pos (hpe_prime pe hpe).2).1 hw H' hH'
    exact ⟨h, hh, g2 + g1, by rw [← heq, hwg, smul_add]; abel⟩
  obtain ⟨y, hy_geom, g0, hyg⟩ := hwitness r hr_plus
  -- Since `y - r = M_all • g0`, `y` inherits all `p^E`-invariant constraints from `r`!
  have hy_pe_diff : ∀ pe ∈ primeExps, ∃ g : G, y - r = (pe.1 ^ pe.2) • g := by
    intro pe hpe
    obtain ⟨q, hq⟩ := dvd_primeExpsProd hpe
    exact ⟨q • g0, by rw [hyg, hq, mul_nsmul']⟩
  have hy_M : ∃ z : G, y = M • z := by
    rw [← mPrimeItems_holds_iff hM hmP hnodup xs (Fin.cons H0 Hs) y]
    intro pe hpe it hit
    have hle := (mPrimeItems_valid hmP_full hnodup hpe it hit).2.1
    have hr_it := (hr_sys _ (List.mem_map.2 ⟨pe, hpe, rfl⟩)).1 it (List.mem_cons_of_mem _ hit)
    exact (RawCongrItem.holds_invariant xs (Fin.cons H0 Hs) it hle (hy_pe_diff pe hpe)).2 hr_it
  refine ⟨y, ⟨hy_geom, hy_M⟩, fun pe hpe => ?_⟩
  have hr_P := (hr_sys _ (List.mem_map.2 ⟨pe, hpe, rfl⟩)).2
  exact (hPinv pe hpe y r (hy_pe_diff pe hpe)).2 hr_P

/-- Unified center-classification branching: for each center `c ∈ cs`, branch over
    `(guard, mode) ∈ modesOf c`, accumulating `zm : LinTerm n → ZeroMode n m` and calling `cont zm`. -/
def branchZeroModes {n m : ℕ}
    (modesOf : LinTerm n → List (OAGForm n m × ZeroMode n m)) :
    List (LinTerm n) →
    (LinTerm n → ZeroMode n m) →
    ((LinTerm n → ZeroMode n m) → OAGForm n m) →
    OAGForm n m
  | [], zm, cont => cont zm
  | c :: tl, zm, cont =>
      OAGForm.bigOr ((modesOf c).map fun gm =>
        .and gm.1 (branchZeroModes modesOf tl (fun c' => if c' = c then gm.2 else zm c') cont))

theorem isGroupQF_branchZeroModes {n m : ℕ}
    (modesOf : LinTerm n → List (OAGForm n m × ZeroMode n m))
    (hgm : ∀ c, ∀ gm ∈ modesOf c, gm.1.isGroupQF = true)
    (cs : List (LinTerm n)) (zm : LinTerm n → ZeroMode n m)
    (cont : (LinTerm n → ZeroMode n m) → OAGForm n m)
    (hcont : ∀ zm', (cont zm').isGroupQF = true) :
    (branchZeroModes modesOf cs zm cont).isGroupQF = true := by
  induction cs generalizing zm with
  | nil => exact hcont zm
  | cons c tl ih =>
    apply isGroupQF_bigOr
    intro χ hχ
    obtain ⟨gm, hgm_mem, rfl⟩ := List.mem_map.1 hχ
    simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true, and_true, true_and]
    exact ⟨hgm c gm hgm_mem, ih _⟩

theorem primesValid_branchZeroModes {n m : ℕ}
    (modesOf : LinTerm n → List (OAGForm n m × ZeroMode n m))
    (hgm : ∀ c, ∀ gm ∈ modesOf c, gm.1.primesValid)
    (cs : List (LinTerm n)) (zm : LinTerm n → ZeroMode n m)
    (cont : (LinTerm n → ZeroMode n m) → OAGForm n m)
    (hcont : ∀ zm', (cont zm').primesValid) :
    (branchZeroModes modesOf cs zm cont).primesValid := by
  induction cs generalizing zm with
  | nil => exact hcont zm
  | cons c tl ih =>
    apply primesValid_bigOr
    intro χ hχ
    obtain ⟨gm, hgm_mem, rfl⟩ := List.mem_map.1 hχ
    simp only [OAGForm.and, OAGForm.not, OAGForm.primesValid]
    exact ⟨⟨hgm c gm hgm_mem, ⟨ih _, trivial⟩⟩, trivial⟩

theorem congrPlusModValid_branchZeroModes {n m : ℕ}
    (modesOf : LinTerm n → List (OAGForm n m × ZeroMode n m))
    (hgm : ∀ c, ∀ gm ∈ modesOf c, gm.1.congrPlusModValid)
    (cs : List (LinTerm n)) (zm : LinTerm n → ZeroMode n m)
    (cont : (LinTerm n → ZeroMode n m) → OAGForm n m)
    (hcont : ∀ zm', (cont zm').congrPlusModValid) :
    (branchZeroModes modesOf cs zm cont).congrPlusModValid := by
  induction cs generalizing zm with
  | nil => exact hcont zm
  | cons c tl ih =>
    apply congrPlusModValid_bigOr
    intro χ hχ
    obtain ⟨gm, hgm_mem, rfl⟩ := List.mem_map.1 hχ
    simp only [OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
    exact ⟨⟨hgm c gm hgm_mem, ⟨ih _, trivial⟩⟩, trivial⟩

/-- Semantic characterization of `branchZeroModes`: if every `c ∈ cs` has a valid guard/mode
    in `modesOf c` that holds for all `y` satisfying `P_geom`, and `cont zm'` realizes `Target`
    whenever `zm'` is valid on `cs` and agrees with `zm` outside `cs`, then `branchZeroModes`
    realizes `Target`! -/
theorem realize_branchZeroModes {n m : ℕ} (K : ℕ) (xs : Fin n → G) (Hs : Fin m → CSub G)
    (P_geom : G → Prop) (Target : Prop)
    (modesOf : LinTerm n → List (OAGForm n m × ZeroMode n m))
    (cs : List (LinTerm n))
    (zm : LinTerm n → ZeroMode n m)
    (cont : (LinTerm n → ZeroMode n m) → OAGForm n m)
    (hcover : ∀ c ∈ cs, ∃ gm ∈ modesOf c, gm.1.Realize xs Hs)
    (hsound : ∀ c ∈ cs, ∀ gm ∈ modesOf c, gm.1.Realize xs Hs →
      ∀ y : G, P_geom y → gm.2.Holds xs Hs (y - c.eval xs) ∧
        ∀ H0 posB K', gm.2 = .atJumpWide H0 posB K' → K ≤ K')
    (hcont : ∀ zm' : LinTerm n → ZeroMode n m,
      (∀ c' ∉ cs, zm' c' = zm c') →
      (∀ c ∈ cs, ∀ y : G, P_geom y → (zm' c).Holds xs Hs (y - c.eval xs) ∧
        ∀ H0 posB K', zm' c = .atJumpWide H0 posB K' → K ≤ K') →
      ((cont zm').Realize xs Hs ↔ Target)) :
    (branchZeroModes modesOf cs zm cont).Realize xs Hs ↔ Target := by
  induction cs generalizing zm with
  | nil => exact hcont zm (fun _ _ => rfl) (fun _ h => by simp at h)
  | cons c tl ih =>
    simp only [branchZeroModes, OAGForm.realize_bigOr]
    have hcont_step : ∀ gm ∈ modesOf c, gm.1.Realize xs Hs →
        ∀ zm' : LinTerm n → ZeroMode n m,
          (∀ c' ∉ tl, zm' c' = if c' = c then gm.2 else zm c') →
          (∀ c' ∈ tl, ∀ y : G, P_geom y → (zm' c').Holds xs Hs (y - c'.eval xs) ∧
            ∀ H0 posB K', zm' c' = .atJumpWide H0 posB K' → K ≤ K') →
          ((cont zm').Realize xs Hs ↔ Target) := by
      intro gm hgm hguard zm' hagree htl
      apply hcont zm'
      · intro c' hc'
        have hc1 : c' ≠ c := fun h => hc' (h ▸ List.mem_cons_self)
        have hc2 : c' ∉ tl := fun h => hc' (List.mem_cons_of_mem _ h)
        rw [hagree c' hc2, if_neg hc1]
      · intro c' hc' y hy
        rcases List.mem_cons.1 hc' with rfl | hmem
        · by_cases hct : c' ∈ tl
          · exact htl c' hct y hy
          · rw [hagree c' hct, if_pos rfl]
            exact hsound c' List.mem_cons_self gm hgm hguard y hy
        · exact htl c' hmem y hy
    constructor
    · rintro ⟨χ, hχ, hχ_real⟩
      obtain ⟨gm, hgm_mem, rfl⟩ := List.mem_map.1 hχ
      rw [OAGForm.realize_and] at hχ_real
      exact (ih (fun c' => if c' = c then gm.2 else zm c')
        (fun c' hc' => hcover c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hsound c' (List.mem_cons_of_mem _ hc'))
        (hcont_step gm hgm_mem hχ_real.1)).1 hχ_real.2
    · intro hT
      obtain ⟨gm, hgm_mem, hguard⟩ := hcover c List.mem_cons_self
      refine ⟨_, List.mem_map.2 ⟨gm, hgm_mem, rfl⟩, ?_⟩
      rw [OAGForm.realize_and]
      exact ⟨hguard, (ih (fun c' => if c' = c then gm.2 else zm c')
        (fun c' hc' => hcover c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hsound c' (List.mem_cons_of_mem _ hc'))
        (hcont_step gm hgm_mem hguard)).2 hT⟩

/-- Helper: `congrPlus u H 2 0` means `u = 0 ∨ archLower u ≤ H`. -/
theorem congrPlus0_iff {u : G} {H : CSub G} :
    (∀ H' : CSub G, H < H' → u ∈ H') ↔ (u = 0 ∨ archLower u ≤ H) := by
  by_cases hu : u = 0
  · subst hu; simp [CSub.zero_mem]
  · simp only [hu, false_or]
    constructor
    · intro hall
      by_contra hgt
      have hlt : H < archLower u := lt_of_not_ge hgt
      exact not_mem_archLower hu (hall (archLower u) hlt)
    · intro hle H' hH'
      exact (mem_csub_iff_archLower_lt hu H').2 (lt_of_le_of_lt hle hH')

/-- Helper: `u ≠ 0` and `archLower v < archLower u` implies `ZeroMode.equivFree` holds for `v + u`. -/
theorem equivFree_of_archLower_lt {v u : G} (hu : u ≠ 0) (hlt : archLower v < archLower u) :
    (v + u) - u ∈ archLower u := by
  have heq : (v + u) - u = v := by abel
  rw [heq]
  by_cases hv : v = 0
  · rw [hv]; exact (archLower u).zero_mem
  · exact (mem_csub_iff_archLower_lt hv (archLower u)).2 hlt

/-- `modesOf` for a wide ray (`y` on the `pos` side of `a` at `H0 = .var 0`, wide by `K`). -/
def modesOf_wideRay {n m : ℕ} (K : ℕ) (a : LinTerm n) (pos : Bool) (c : LinTerm n) :
    List (OAGForm n (m + 1) × ZeroMode n (m + 1)) :=
  let d := if pos then a.sub c else c.sub a
  [ (.atom (.congrPlus d (.var 0) 2 0), .atJumpWide (.var 0) pos K),
    (.not (.atom (.congrPlus d (.var 0) 2 0)), .equivFree (a.sub c)) ]

theorem modesOf_wideRay_valid {n m : ℕ} (K : ℕ) (a : LinTerm n) (pos : Bool) (c : LinTerm n) :
    ∀ gm ∈ modesOf_wideRay (m := m) K a pos c,
      gm.1.isGroupQF = true ∧ gm.1.primesValid ∧ gm.1.congrPlusModValid := by
  intro gm hgm
  simp only [modesOf_wideRay, List.mem_cons, List.not_mem_nil, or_false] at hgm
  rcases hgm with rfl | rfl <;>
    simp [OAGForm.isGroupQF, OAGForm.primesValid, OAGForm.congrPlusModValid,
      OAGAtom.primesValid, OAGAtom.congrPlusModValid, OAGForm.not]

/-- `modesOf` for an exact discrete coset `y - (a + j • step0) ∈ H0` (`IsDiscreteAt H0`, `j ≠ 0`). -/
def modesOf_exact {n m : ℕ} (K : ℕ) (a : LinTerm n) (j : ℤ) (c : LinTerm n) :
    List (OAGForm n (m + 1) × ZeroMode n (m + 1)) :=
  let d := a.sub c
  let rList : List ℤ := (List.range (2 * K + 1)).map fun (i : ℕ) => (i : ℤ) - (K : ℤ) - j
  let exactModes : List (OAGForm n (m + 1) × ZeroMode n (m + 1)) :=
    rList.filterMap fun r =>
      if r = 0 ∨ j + r = 0 then none
      else some (.atom (.congr d (.var 0) r 2 0), .atJumpExact (.var 0) (j + r))
  [ (.not (.atom (.congrPlus d (.var 0) 2 0)), .equivFree d),
    (.atom (.congr d (.var 0) 0 2 0),
      if j.natAbs ≤ K then .atJumpExact (.var 0) j else .atJumpWide (.var 0) (decide (0 < j)) K),
    (.and (.atom (.congrPlus d (.var 0) 2 0)) (.atom (.discPos d (.var 0) ((K : ℤ) - j))),
      .atJumpWide (.var 0) true K),
    (.and (.atom (.congrPlus d (.var 0) 2 0)) (.atom (.discPos (c.sub a) (.var 0) ((K : ℤ) + j))),
      .atJumpWide (.var 0) false K) ] ++ exactModes

theorem modesOf_exact_valid {n m : ℕ} (K : ℕ) (a : LinTerm n) (j : ℤ) (c : LinTerm n) :
    ∀ gm ∈ modesOf_exact (m := m) K a j c,
      gm.1.isGroupQF = true ∧ gm.1.primesValid ∧ gm.1.congrPlusModValid := by
  intro gm hgm
  simp only [modesOf_exact, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgm
  rcases hgm with ((rfl | rfl | rfl | rfl) | hmem)
  · simp [OAGForm.isGroupQF, OAGForm.primesValid, OAGForm.congrPlusModValid,
      OAGAtom.primesValid, OAGAtom.congrPlusModValid, OAGForm.not]
  · simp [OAGForm.isGroupQF, OAGForm.primesValid, OAGForm.congrPlusModValid,
      OAGAtom.primesValid, OAGAtom.congrPlusModValid]
  · simp [OAGForm.isGroupQF, OAGForm.primesValid, OAGForm.congrPlusModValid,
      OAGAtom.primesValid, OAGAtom.congrPlusModValid, OAGForm.and, OAGForm.not]
  · simp [OAGForm.isGroupQF, OAGForm.primesValid, OAGForm.congrPlusModValid,
      OAGAtom.primesValid, OAGAtom.congrPlusModValid, OAGForm.and, OAGForm.not]
  · obtain ⟨r, _, hr_eq⟩ := List.mem_filterMap.1 hmem
    split_ifs at hr_eq
    injection hr_eq with hr_eq'; subst hr_eq'
    simp [OAGForm.isGroupQF, OAGForm.primesValid, OAGForm.congrPlusModValid,
      OAGAtom.primesValid, OAGAtom.congrPlusModValid]

/-- `modesOf` for a wide middle interval `(a_lo, a_hi)` at `H0 = archLower (a_hi - a_lo)`. -/
def modesOf_wideMid {n m : ℕ} (K : ℕ) (a_lo a_hi : LinTerm n) (c : LinTerm n) :
    List (OAGForm n (m + 1) × ZeroMode n (m + 1)) :=
  let leLo : OAGForm n (m + 1) := .or (.atom (.lt0 (a_lo.sub c))) (.atom (.eq0 (a_lo.sub c)))
  let geHi : OAGForm n (m + 1) := .or (.atom (.lt0 (c.sub a_hi))) (.atom (.eq0 (c.sub a_hi)))
  [ (.and leLo (.atom (.congrPlus (a_lo.sub c) (.var 0) 2 0)), .atJumpWide (.var 0) true K),
    (.and leLo (.not (.atom (.congrPlus (a_lo.sub c) (.var 0) 2 0))), .equivFree (a_lo.sub c)),
    (.and geHi (.atom (.congrPlus (c.sub a_hi) (.var 0) 2 0)), .atJumpWide (.var 0) false K),
    (.and geHi (.not (.atom (.congrPlus (c.sub a_hi) (.var 0) 2 0))), .equivFree (a_hi.sub c)) ]

theorem modesOf_wideMid_valid {n m : ℕ} (K : ℕ) (a_lo a_hi c : LinTerm n) :
    ∀ gm ∈ modesOf_wideMid (m := m) K a_lo a_hi c,
      gm.1.isGroupQF = true ∧ gm.1.primesValid ∧ gm.1.congrPlusModValid := by
  intro gm hgm
  simp only [modesOf_wideMid, List.mem_cons, List.not_mem_nil, or_false] at hgm
  rcases hgm with rfl | rfl | rfl | rfl <;>
    simp [OAGForm.isGroupQF, OAGForm.primesValid, OAGForm.congrPlusModValid,
      OAGAtom.primesValid, OAGAtom.congrPlusModValid, OAGForm.and, OAGForm.or, OAGForm.not]

/-- If `IsStep H0 step0` and `∀ H' > H0, u ∈ H'`, then `u - r • step0 ∈ H0` for some `r : ℤ`. -/
theorem exists_zsmul_step_sub_mem {H0 : CSub G} {step0 : G} (hstep : IsStep H0 step0) {u : G}
    (hplus : ∀ H' : CSub G, H0 < H' → u ∈ H') :
    ∃ r : ℤ, u - r • step0 ∈ H0 := by
  have hlt : H0 < archUpper step0 := by
    have := archLower_lt_archUpper (ne_of_gt hstep.1)
    rwa [archLower_eq_of_isStep hstep] at this
  have hu_U : u ∈ archUpper step0 := hplus (archUpper step0) hlt
  have harch : ∃ k : ℕ, |u| ≤ k • step0 := by
    obtain ⟨k, hk⟩ := (archUpper_mem_iff_exists_nsmul u).1 hu_U
    exact ⟨k, by simpa [abs_of_pos hstep.1] using hk⟩
  have hnonneg : ∀ w : G, 0 ≤ w → (∃ k : ℕ, w ≤ k • step0) → ∃ m : ℕ, w - m • step0 ∈ H0 := by
    intro w hw0 ⟨k, hk⟩
    induction k generalizing w with
    | zero =>
      simp only [zero_nsmul] at hk
      exact ⟨0, by simp [le_antisymm hk hw0, H0.zero_mem]⟩
    | succ k ih =>
      by_cases hwH : w ∈ H0
      · exact ⟨0, by simpa using hwH⟩
      · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (fun h => hwH (h ▸ H0.zero_mem))
        rcases hstep.2.2 w hw_pos hwH with hle | hdiff
        · have hsub0 : 0 ≤ w - step0 := by
            have : -(step0 - w) = w - step0 := by abel
            rw [← this]; exact neg_nonneg.2 hle
          have hsub_le : w - step0 ≤ k • step0 := by
            rw [succ_nsmul] at hk; exact sub_le_iff_le_add.2 hk
          obtain ⟨m, hm⟩ := ih (w - step0) hsub0 hsub_le
          refine ⟨m + 1, ?_⟩
          have : w - (m + 1) • step0 = (w - step0) - m • step0 := by rw [succ_nsmul]; abel
          rwa [this]
        · refine ⟨1, ?_⟩
          have : w - 1 • step0 = -(step0 - w) := by rw [one_nsmul]; abel
          rw [this]; exact H0.neg_mem hdiff
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at harch
    obtain ⟨m, hm⟩ := hnonneg u hu0 harch
    exact ⟨(m : ℤ), by simpa [natCast_zsmul] using hm⟩
  · rw [abs_of_nonpos hu0] at harch
    obtain ⟨m, hm⟩ := hnonneg (-u) (neg_nonneg.2 hu0) harch
    refine ⟨-(m : ℤ), ?_⟩
    have : u - (-(m : ℤ)) • step0 = -((-u) - m • step0) := by rw [neg_zsmul, natCast_zsmul]; abel
    rw [this]; exact H0.neg_mem hm

/-- Helper: wide property at `H0` for `v` transfers to `v + d` when `0 ≤ d` (for `pos = true`)
    or `d ≤ 0` (for `pos = false`) and `∀ H' > H0, d ∈ H'`. -/
theorem atJumpWide_add_same_sign {H0 : CSub G} {pos : Bool} {K : ℕ} {v d : G}
    (hv_arch : archLower v = H0)
    (hv_pos : pos = true ↔ 0 < v)
    (hv_ne : v ≠ 0)
    (hv_wide : ∀ step0 : G, IsStep H0 step0 →
      (if pos then 0 < v - (K : ℤ) • step0 ∧ v - (K : ℤ) • step0 ∉ H0
       else 0 < (-v) - (K : ℤ) • step0 ∧ (-v) - (K : ℤ) • step0 ∉ H0))
    (hd_sign : if pos then 0 ≤ d else d ≤ 0)
    (hd_plus : ∀ H' : CSub G, H0 < H' → d ∈ H') :
    (v + d ≠ 0) ∧ archLower (v + d) = H0 ∧ (pos = true ↔ 0 < v + d) ∧
    ∀ step0 : G, IsStep H0 step0 → ∀ k : ℤ, k.natAbs ≤ K →
      (v + d) - k • step0 ∉ H0 ∧ (0 < (v + d) - k • step0 ↔ pos = true) := by
  cases pos with
  | true =>
    simp only [↓reduceIte, true_iff] at hv_pos hv_wide hd_sign ⊢
    have hvd_pos : 0 < v + d := add_pos_of_pos_of_nonneg hv_pos hd_sign
    have hvd_ne : v + d ≠ 0 := ne_of_gt hvd_pos
    have hvd_arch : archLower (v + d) = H0 := by
      refine (archLower_eq_iff hvd_ne H0).2 ⟨?_, fun H' hH' => ?_⟩
      · intro hmem
        have hv_le : v ≤ v + d := le_add_of_nonneg_right hd_sign
        exact not_mem_archLower hv_ne (hv_arch ▸ H0.convex' (le_of_lt hv_pos) hv_le hmem)
      · exact H'.add_mem ((mem_csub_iff_archLower_lt hv_ne H').2 (hv_arch ▸ hH')) (hd_plus H' hH')
    refine ⟨hvd_ne, hvd_arch, hvd_pos, fun step0 hst k hk => ?_⟩
    obtain ⟨hw_pos, hw_not⟩ := hv_wide step0 hst
    have hle : v - (K : ℤ) • step0 ≤ (v + d) - k • step0 := by
      have hkK : k ≤ (K : ℤ) := by omega
      have h1 : 0 ≤ ((K : ℤ) - k) • step0 := zsmul_nonneg (le_of_lt hst.1) (by omega)
      rw [sub_zsmul, ← sub_eq_add_neg] at h1
      have h2 : 0 ≤ d + ((K : ℤ) • step0 - k • step0) := add_nonneg hd_sign h1
      have h3 : ((v + d) - k • step0) - (v - (K : ℤ) • step0) = d + ((K : ℤ) • step0 - k • step0) := by abel
      exact le_of_sub_nonneg (h3 ▸ h2)
    have hpos_k : 0 < (v + d) - k • step0 := lt_of_lt_of_le hw_pos hle
    exact ⟨fun hmem => hw_not (H0.convex' (le_of_lt hw_pos) hle hmem), iff_true_intro hpos_k⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_lt] at hv_pos hv_wide hd_sign ⊢
    have hv_neg : v < 0 := lt_of_le_of_ne hv_pos hv_ne
    have hvd_neg : v + d < 0 := add_lt_of_lt_of_nonpos hv_neg hd_sign
    have hvd_ne : v + d ≠ 0 := ne_of_lt hvd_neg
    have hvd_arch : archLower (v + d) = H0 := by
      refine (archLower_eq_iff hvd_ne H0).2 ⟨?_, fun H' hH' => ?_⟩
      · intro hmem
        have hv_le : -v ≤ -(v + d) := by
          have : -(v + d) - (-v) = -d := by abel
          exact le_of_sub_nonneg (this ▸ neg_nonneg.2 hd_sign)
        have hv_mem : -v ∈ H0 := H0.convex' (le_of_lt (neg_pos.2 hv_neg)) hv_le (H0.neg_mem hmem)
        exact not_mem_archLower hv_ne (hv_arch ▸ by simpa using H0.neg_mem hv_mem)
      · exact H'.add_mem ((mem_csub_iff_archLower_lt hv_ne H').2 (hv_arch ▸ hH')) (hd_plus H' hH')
    refine ⟨hvd_ne, hvd_arch, le_of_lt hvd_neg, fun step0 hst k hk => ?_⟩
    obtain ⟨hw_pos, hw_not⟩ := hv_wide step0 hst
    have hle : (-v) - (K : ℤ) • step0 ≤ -((v + d) - k • step0) := by
      have hkK : -k ≤ (K : ℤ) := by omega
      have h1 : 0 ≤ ((K : ℤ) + k) • step0 := zsmul_nonneg (le_of_lt hst.1) (by omega)
      rw [add_zsmul] at h1
      have h2 : 0 ≤ (-d) + ((K : ℤ) • step0 + k • step0) := add_nonneg (neg_nonneg.2 hd_sign) h1
      have h3 : -((v + d) - k • step0) - ((-v) - (K : ℤ) • step0) = (-d) + ((K : ℤ) • step0 + k • step0) := by abel
      exact le_of_sub_nonneg (h3 ▸ h2)
    have hneg_k : 0 < -((v + d) - k • step0) := lt_of_lt_of_le hw_pos hle
    exact ⟨fun hmem => hw_not (H0.convex' (le_of_lt hw_pos) hle (H0.neg_mem hmem)),
      iff_false_intro (not_lt_of_ge (le_of_lt (neg_pos.1 hneg_k)))⟩

/-- Soundness & coverage of `modesOf_wideRay`. -/
theorem modesOf_wideRay_spec {n m : ℕ} (K : ℕ) (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G)
    (a : LinTerm n) (pos : Bool) (c : LinTerm n)
    (P_geom : G → Prop)
    (hP : ∀ y : G, P_geom y →
      (y - a.eval xs ≠ 0) ∧ archLower (y - a.eval xs) = H0 ∧ (pos = true ↔ 0 < y - a.eval xs) ∧
      ∀ step0 : G, IsStep H0 step0 →
        if pos then 0 < (y - a.eval xs) - (K : ℤ) • step0 ∧ (y - a.eval xs) - (K : ℤ) • step0 ∉ H0
        else 0 < (a.eval xs - y) - (K : ℤ) • step0 ∧ (a.eval xs - y) - (K : ℤ) • step0 ∉ H0)
    (hside : (∀ H' : CSub G, H0 < H' → (if pos then a.eval xs - c.eval xs else c.eval xs - a.eval xs) ∈ H') →
      if pos then 0 ≤ a.eval xs - c.eval xs else a.eval xs - c.eval xs ≤ 0) :
    (∃ gm ∈ modesOf_wideRay (m := m) K a pos c, gm.1.Realize xs (Fin.cons H0 Hs)) ∧
    ∀ gm ∈ modesOf_wideRay (m := m) K a pos c, gm.1.Realize xs (Fin.cons H0 Hs) →
      ∀ y : G, P_geom y → gm.2.Holds xs (Fin.cons H0 Hs) (y - c.eval xs) ∧
        ∀ H0' posB K', gm.2 = .atJumpWide H0' posB K' → K ≤ K' := by
  let d := if pos then a.sub c else c.sub a
  constructor
  · by_cases hcp : (OAGForm.atom (.congrPlus d (.var 0) 2 0)).Realize xs (Fin.cons H0 Hs)
    · exact ⟨_, List.mem_cons_self, hcp⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hcp⟩
  · intro gm hgm hguard y hy
    obtain ⟨hne, harch, hpos, hwide⟩ := hP y hy
    simp only [modesOf_wideRay, List.mem_cons, List.not_mem_nil, or_false] at hgm
    rcases hgm with rfl | rfl
    · simp only [OAGForm.Realize, OAGAtom.Realize, SubTerm.eval, Fin.cons_zero, ↓reduceIte] at hguard
      have hd_eval : (if pos then a.sub c else c.sub a).eval xs =
          if pos then a.eval xs - c.eval xs else c.eval xs - a.eval xs := by
        cases pos <;> simp [LinTerm.eval_sub]
      rw [hd_eval] at hguard
      have hsign := hside hguard
      have hd_plus : ∀ H' : CSub G, H0 < H' → a.eval xs - c.eval xs ∈ H' := by
        intro H' hH'
        cases pos with
        | true => exact hguard H' hH'
        | false =>
          have := H'.neg_mem (hguard H' hH')
          simpa [neg_sub] using this
      have hwide' : ∀ step0 : G, IsStep H0 step0 →
          if pos then 0 < (y - a.eval xs) - (K : ℤ) • step0 ∧ (y - a.eval xs) - (K : ℤ) • step0 ∉ H0
          else 0 < (-(y - a.eval xs)) - (K : ℤ) • step0 ∧ (-(y - a.eval xs)) - (K : ℤ) • step0 ∉ H0 := by
        intro step0 hst; simpa [neg_sub] using hwide step0 hst
      have hres := atJumpWide_add_same_sign harch hpos hne hwide' hsign hd_plus
      have heq : (y - a.eval xs) + (a.eval xs - c.eval xs) = y - c.eval xs := by abel
      rw [heq] at hres
      exact ⟨by simpa [ZeroMode.Holds, SubTerm.eval] using hres,
        fun _ _ _ h => by injection h with _ _ hK; subst hK; exact le_refl K⟩
    · simp only [OAGForm.realize_not, OAGForm.Realize, OAGAtom.Realize, SubTerm.eval,
        Fin.cons_zero, ↓reduceIte, congrPlus0_iff, not_or, not_le] at hguard
      have hd_eval : (if pos then a.sub c else c.sub a).eval xs =
          if pos then a.eval xs - c.eval xs else c.eval xs - a.eval xs := by
        cases pos <;> simp [LinTerm.eval_sub]
      rw [hd_eval] at hguard
      have hac_ne : a.eval xs - c.eval xs ≠ 0 := by
        cases pos with
        | true => exact hguard.1
        | false =>
          intro h; apply hguard.1
          have h1 : c.eval xs - a.eval xs = -(a.eval xs - c.eval xs) := by abel
          simp [h1, h]
      have hac_lt : H0 < archLower (a.eval xs - c.eval xs) := by
        cases pos with
        | true => exact hguard.2
        | false =>
          have h1 : c.eval xs - a.eval xs = -(a.eval xs - c.eval xs) := by abel
          have h2 := hguard.2
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          rw [h1, archLower_neg'] at h2
          exact h2
      refine ⟨?_, fun _ _ _ h => by cases h⟩
      simp only [ZeroMode.Holds, LinTerm.eval_sub]
      refine ⟨hac_ne, ?_⟩
      have h1 : (y - a.eval xs) + (a.eval xs - c.eval xs) = y - c.eval xs := by abel
      rw [← h1]
      exact equivFree_of_archLower_lt hac_ne (harch.symm ▸ hac_lt)

/-- Soundness & coverage of `modesOf_exact`. -/
theorem modesOf_exact_spec {n m : ℕ} (K : ℕ) (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G)
    {step0 : G} (hstep0 : IsStep H0 step0)
    (a : LinTerm n) {j : ℤ} (hj : j ≠ 0) (c : LinTerm n)
    (P_geom : G → Prop)
    (hP : ∀ y : G, P_geom y → y - (a.eval xs + j • step0) ∈ H0)
    (hnot_zero : (a.eval xs - c.eval xs) + j • step0 ∉ H0) :
    (∃ gm ∈ modesOf_exact (m := m) K a j c, gm.1.Realize xs (Fin.cons H0 Hs)) ∧
    ∀ gm ∈ modesOf_exact (m := m) K a j c, gm.1.Realize xs (Fin.cons H0 Hs) →
      ∀ y : G, P_geom y → gm.2.Holds xs (Fin.cons H0 Hs) (y - c.eval xs) ∧
        ∀ H0' posB K', gm.2 = .atJumpWide H0' posB K' → K ≤ K' := by
  have hwide_from_step : ∀ (v : G) (q : ℤ) (hq_gt : (K : ℤ) < q.natAbs)
      (hdiff : v - q • step0 ∈ H0),
      (ZeroMode.atJumpWide (n := n) (m := m + 1) (.var 0) (decide (0 < q)) K).Holds xs (Fin.cons H0 Hs) v := by
    intro v q hq_gt hdiff
    have hq_ne : q ≠ 0 := by omega
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, zero_sub] at hdiff
      have := (zsmul_step_mem_iff hstep0 q).1 (by simpa using H0.neg_mem hdiff)
      exact hq_ne this
    have hv_arch : archLower v = H0 :=
      (eq_archLower_of_step_congr0 hq_ne ⟨step0, hstep0, hdiff⟩).2.symm
    have hq_not : q • step0 ∉ H0 := by rw [zsmul_step_mem_iff hstep0]; exact hq_ne
    have hv_pos : decide (0 < q) = true ↔ 0 < v := by
      rw [decide_eq_true_eq, pos_iff_of_diff_mem hdiff hq_not, zsmul_pos_iff_of_pos hstep0.1]
    refine ⟨hv_ne, hv_arch, hv_pos, fun st hst k hk => ?_⟩
    have hst_diff : st - step0 ∈ H0 := isStep_diff_mem hst hstep0
    have hdiff_k : (v - k • st) - (q - k) • step0 ∈ H0 := by
      have : (v - k • st) - (q - k) • step0 = (v - q • step0) - k • (st - step0) := by
        rw [sub_zsmul, zsmul_sub]; abel
      rw [this]; exact H0.sub_mem hdiff (H0.zsmul_mem hst_diff k)
    have hqk_ne : q - k ≠ 0 := by omega
    have hqk_not : (q - k) • step0 ∉ H0 := by rw [zsmul_step_mem_iff hstep0]; exact hqk_ne
    have hnot_k : v - k • st ∉ H0 := by
      intro hmem
      have : (q - k) • step0 = (v - k • st) - ((v - k • st) - (q - k) • step0) := by abel
      exact hqk_not (this ▸ H0.sub_mem hmem hdiff_k)
    have hpos_k : 0 < v - k • st ↔ decide (0 < q) = true := by
      rw [pos_iff_of_diff_mem hdiff_k hqk_not, zsmul_pos_iff_of_pos hstep0.1, decide_eq_true_eq]
      omega
    exact ⟨hnot_k, hpos_k⟩
  -- Coverage:
  constructor
  · by_cases hcp : ∀ H' : CSub G, H0 < H' → a.eval xs - c.eval xs ∈ H'
    · obtain ⟨r, hr_mem⟩ := exists_zsmul_step_sub_mem hstep0 hcp
      have hjr_ne : j + r ≠ 0 := by
        intro h0
        apply hnot_zero
        have heq : (a.eval xs - c.eval xs) + j • step0 = (a.eval xs - c.eval xs) - r • step0 := by
          have : r = -j := by omega
          rw [this, neg_zsmul]; abel
        rwa [heq]
      by_cases hr0 : r = 0
      · refine ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
        simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval, Fin.cons_zero, ↓reduceIte]
        simpa [hr0] using hr_mem
      · by_cases hsmall : (j + r).natAbs ≤ K
        · refine ⟨(.atom (.congr (a.sub c) (.var 0) r 2 0), .atJumpExact (.var 0) (j + r)), ?_, ?_⟩
          · dsimp only [modesOf_exact]
            rw [List.mem_append]; right; rw [List.mem_filterMap]
            have hnn : 0 ≤ j + r + (K : ℤ) := by omega
            have hlt_r : (j + r + (K : ℤ)).toNat < 2 * K + 1 := by omega
            refine ⟨r, List.mem_map.2 ⟨(j + r + (K : ℤ)).toNat, List.mem_range.2 hlt_r, ?_⟩, ?_⟩
            · rw [Int.toNat_of_nonneg hnn]; omega
            · simp [hr0, hjr_ne]
          · simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval, Fin.cons_zero, hr0, ↓reduceIte]
            exact ⟨step0, hstep0, hr_mem⟩
        · by_cases hpos_jr : (K : ℤ) < j + r
          · refine ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
            simp only [OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub,
              SubTerm.eval, Fin.cons_zero, ↓reduceIte]
            refine ⟨hcp, ?_⟩
            have hdiff' : ((a.eval xs - c.eval xs) - ((K : ℤ) - j) • step0) - (r - ((K : ℤ) - j)) • step0 ∈ H0 := by
              have : ((a.eval xs - c.eval xs) - ((K : ℤ) - j) • step0) - (r - ((K : ℤ) - j)) • step0 =
                  (a.eval xs - c.eval xs) - r • step0 := by rw [sub_zsmul, sub_zsmul, sub_zsmul]; abel
              rwa [this]
            have hnot_rk : (r - ((K : ℤ) - j)) • step0 ∉ H0 := by
              rw [zsmul_step_mem_iff hstep0]; omega
            have hpos_rk : 0 < (a.eval xs - c.eval xs) - ((K : ℤ) - j) • step0 :=
              (pos_iff_of_diff_mem hdiff' hnot_rk).2 (zsmul_pos hstep0.1 (by omega))
            have hnot_sub : (a.eval xs - c.eval xs) - ((K : ℤ) - j) • step0 ∉ H0 := by
              intro hm; apply hnot_rk
              have : (r - ((K : ℤ) - j)) • step0 = ((a.eval xs - c.eval xs) - ((K : ℤ) - j) • step0) -
                  (((a.eval xs - c.eval xs) - ((K : ℤ) - j) • step0) - (r - ((K : ℤ) - j)) • step0) := by abel
              rw [this]; exact H0.sub_mem hm hdiff'
            split_ifs with hKj0
            · rw [hKj0, zero_zsmul, sub_zero] at hpos_rk hnot_sub; exact ⟨hpos_rk, hnot_sub⟩
            · exact ⟨step0, hstep0, hpos_rk, hnot_sub⟩
          · refine ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
            simp only [OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub,
              SubTerm.eval, Fin.cons_zero, ↓reduceIte]
            refine ⟨hcp, ?_⟩
            have hneg_jr : j + r < -(K : ℤ) := by omega
            have hdiff' : ((c.eval xs - a.eval xs) - ((K : ℤ) + j) • step0) - (-r - ((K : ℤ) + j)) • step0 ∈ H0 := by
              have : ((c.eval xs - a.eval xs) - ((K : ℤ) + j) • step0) - (-r - ((K : ℤ) + j)) • step0 =
                  -((a.eval xs - c.eval xs) - r • step0) := by rw [sub_zsmul, neg_zsmul]; abel
              rw [this]; exact H0.neg_mem hr_mem
            have hnot_rk : (-r - ((K : ℤ) + j)) • step0 ∉ H0 := by
              rw [zsmul_step_mem_iff hstep0]; omega
            have hpos_rk : 0 < (c.eval xs - a.eval xs) - ((K : ℤ) + j) • step0 :=
              (pos_iff_of_diff_mem hdiff' hnot_rk).2 (zsmul_pos hstep0.1 (by omega))
            have hnot_sub : (c.eval xs - a.eval xs) - ((K : ℤ) + j) • step0 ∉ H0 := by
              intro hm; apply hnot_rk
              have : (-r - ((K : ℤ) + j)) • step0 = ((c.eval xs - a.eval xs) - ((K : ℤ) + j) • step0) -
                  (((c.eval xs - a.eval xs) - ((K : ℤ) + j) • step0) - (-r - ((K : ℤ) + j)) • step0) := by abel
              rw [this]; exact H0.sub_mem hm hdiff'
            split_ifs with hKj0
            · rw [hKj0, zero_zsmul, sub_zero] at hpos_rk hnot_sub; exact ⟨hpos_rk, hnot_sub⟩
            · exact ⟨step0, hstep0, hpos_rk, hnot_sub⟩
    · refine ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩
      simpa [OAGForm.realize_not, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval] using hcp
  -- Soundness:
  · intro gm hgm hguard y hy
    have hyH : y - (a.eval xs + j • step0) ∈ H0 := hP y hy
    have hya_arch : archLower (y - a.eval xs) = H0 :=
      (eq_archLower_of_step_congr0 hj ⟨step0, hstep0, by simpa [sub_add_eq_sub_sub] using hyH⟩).2.symm
    simp only [modesOf_exact, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgm
    rcases hgm with ((rfl | rfl | rfl | rfl) | hmem)
    · -- Option 1: `¬ congrPlus d H0 2 0` → `equivFree d`
      simp only [OAGForm.realize_not, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub,
        SubTerm.eval, Fin.cons_zero, ↓reduceIte, congrPlus0_iff, not_or, not_le] at hguard
      refine ⟨?_, fun _ _ _ h => by cases h⟩
      simp only [ZeroMode.Holds, LinTerm.eval_sub]
      refine ⟨hguard.1, ?_⟩
      have h1 : (y - a.eval xs) + (a.eval xs - c.eval xs) = y - c.eval xs := by abel
      rw [← h1]
      exact equivFree_of_archLower_lt hguard.1 (hya_arch.symm ▸ hguard.2)
    · -- Option 2: `d ∈ H0`
      simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval, Fin.cons_zero, ↓reduceIte] at hguard
      have hdiff : (y - c.eval xs) - j • step0 ∈ H0 := by
        have : (y - c.eval xs) - j • step0 = (y - (a.eval xs + j • step0)) + (a.eval xs - c.eval xs) := by abel
        rw [this]; exact H0.add_mem hyH hguard
      split_ifs with hjK
      · exact ⟨⟨hj, step0, hstep0, hdiff⟩, fun _ _ _ h => by cases h⟩
      · exact ⟨hwide_from_step (y - c.eval xs) j (by omega) hdiff,
          fun _ _ _ h => by injection h with _ _ hK; subst hK; exact le_refl K⟩
    · -- Option 3: `congrPlus d H0 2 0 ∧ discPos d H0 (K - j)` → `atJumpWide true K`
      simp only [OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub,
        SubTerm.eval, Fin.cons_zero, ↓reduceIte] at hguard
      obtain ⟨r, hr_mem⟩ := exists_zsmul_step_sub_mem hstep0 hguard.1
      have hdiff_yc : (y - c.eval xs) - (j + r) • step0 ∈ H0 := by
        have : (y - c.eval xs) - (j + r) • step0 =
            (y - (a.eval xs + j • step0)) + ((a.eval xs - c.eval xs) - r • step0) := by rw [add_zsmul]; abel
        rw [this]; exact H0.add_mem hyH hr_mem
      have hr_gt : (K : ℤ) - j < r := by
        have hdp := hguard.2
        split_ifs at hdp with hKj0
        · have hnot0 : r • step0 ∉ H0 := by
            intro hm; apply hdp.2
            have : a.eval xs - c.eval xs = ((a.eval xs - c.eval xs) - r • step0) + r • step0 := by abel
            rw [this]; exact H0.add_mem hr_mem hm
          have hpos_r := (pos_iff_of_diff_mem hr_mem hnot0).1 hdp.1
          have := (zsmul_pos_iff_of_pos hstep0.1 r).1 hpos_r; omega
        · obtain ⟨st, hst, hpos_s, hnot_s⟩ := hdp
          have hst_d : st - step0 ∈ H0 := isStep_diff_mem hst hstep0
          have hdiff_s : ((a.eval xs - c.eval xs) - ((K : ℤ) - j) • st) - (r - ((K : ℤ) - j)) • step0 ∈ H0 := by
            have : ((a.eval xs - c.eval xs) - ((K : ℤ) - j) • st) - (r - ((K : ℤ) - j)) • step0 =
                ((a.eval xs - c.eval xs) - r • step0) - ((K : ℤ) - j) • (st - step0) := by
              rw [sub_zsmul, sub_zsmul, zsmul_sub, sub_zsmul, sub_zsmul]; abel
            rw [this]; exact H0.sub_mem hr_mem (H0.zsmul_mem hst_d _)
          have hnot_rk : (r - ((K : ℤ) - j)) • step0 ∉ H0 := by
            intro hm; apply hnot_s
            have : (a.eval xs - c.eval xs) - ((K : ℤ) - j) • st =
                (((a.eval xs - c.eval xs) - ((K : ℤ) - j) • st) - (r - ((K : ℤ) - j)) • step0) +
                (r - ((K : ℤ) - j)) • step0 := by abel
            rw [this]; exact H0.add_mem hdiff_s hm
          have hpos_rk := (pos_iff_of_diff_mem hdiff_s hnot_rk).1 hpos_s
          have := (zsmul_pos_iff_of_pos hstep0.1 _).1 hpos_rk; omega
      have hdec : decide (0 < j + r) = true := decide_eq_true (by omega)
      have hw := hwide_from_step (y - c.eval xs) (j + r) (by omega) hdiff_yc
      rw [hdec] at hw
      exact ⟨hw, fun _ _ _ h => by injection h with _ _ hK; subst hK; exact le_refl K⟩
    · -- Option 4: `congrPlus d H0 2 0 ∧ discPos (c - a) H0 (K + j)` → `atJumpWide false K`
      simp only [OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub,
        SubTerm.eval, Fin.cons_zero, ↓reduceIte] at hguard
      obtain ⟨r, hr_mem⟩ := exists_zsmul_step_sub_mem hstep0 hguard.1
      have hdiff_yc : (y - c.eval xs) - (j + r) • step0 ∈ H0 := by
        have : (y - c.eval xs) - (j + r) • step0 =
            (y - (a.eval xs + j • step0)) + ((a.eval xs - c.eval xs) - r • step0) := by rw [add_zsmul]; abel
        rw [this]; exact H0.add_mem hyH hr_mem
      have hr_lt : r < -((K : ℤ) + j) := by
        have hdp := hguard.2
        have hneg_r : (c.eval xs - a.eval xs) - (-r) • step0 ∈ H0 := by
          have : (c.eval xs - a.eval xs) - (-r) • step0 = -((a.eval xs - c.eval xs) - r • step0) := by
            rw [neg_zsmul]; abel
          rw [this]; exact H0.neg_mem hr_mem
        split_ifs at hdp with hKj0
        · have hnot0 : (-r) • step0 ∉ H0 := by
            intro hm; apply hdp.2
            have : c.eval xs - a.eval xs = ((c.eval xs - a.eval xs) - (-r) • step0) + (-r) • step0 := by abel
            rw [this]; exact H0.add_mem hneg_r hm
          have hpos_r := (pos_iff_of_diff_mem hneg_r hnot0).1 hdp.1
          have := (zsmul_pos_iff_of_pos hstep0.1 (-r)).1 hpos_r; omega
        · obtain ⟨st, hst, hpos_s, hnot_s⟩ := hdp
          have hst_d : st - step0 ∈ H0 := isStep_diff_mem hst hstep0
          have hdiff_s : ((c.eval xs - a.eval xs) - ((K : ℤ) + j) • st) - (-r - ((K : ℤ) + j)) • step0 ∈ H0 := by
            have : ((c.eval xs - a.eval xs) - ((K : ℤ) + j) • st) - (-r - ((K : ℤ) + j)) • step0 =
                ((c.eval xs - a.eval xs) - (-r) • step0) - ((K : ℤ) + j) • (st - step0) := by
              rw [sub_zsmul, zsmul_sub]; abel
            rw [this]; exact H0.sub_mem hneg_r (H0.zsmul_mem hst_d _)
          have hnot_rk : (-r - ((K : ℤ) + j)) • step0 ∉ H0 := by
            intro hm; apply hnot_s
            have : (c.eval xs - a.eval xs) - ((K : ℤ) + j) • st =
                (((c.eval xs - a.eval xs) - ((K : ℤ) + j) • st) - (-r - ((K : ℤ) + j)) • step0) +
                (-r - ((K : ℤ) + j)) • step0 := by abel
            rw [this]; exact H0.add_mem hdiff_s hm
          have hpos_rk := (pos_iff_of_diff_mem hdiff_s hnot_rk).1 hpos_s
          have := (zsmul_pos_iff_of_pos hstep0.1 _).1 hpos_rk; omega
      have hdec : decide (0 < j + r) = false := decide_eq_false (by omega)
      have hw := hwide_from_step (y - c.eval xs) (j + r) (by omega) hdiff_yc
      rw [hdec] at hw
      exact ⟨hw, fun _ _ _ h => by injection h with _ _ hK; subst hK; exact le_refl K⟩
    · -- Option 5: `congr d H0 r 2 0` → `atJumpExact (j + r)`
      obtain ⟨r, _, hr_eq⟩ := List.mem_filterMap.1 hmem
      split_ifs at hr_eq with hbad
      injection hr_eq with hr_eq'; subst hr_eq'
      push Not at hbad
      simp only [OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, SubTerm.eval,
        Fin.cons_zero, hbad.1, ↓reduceIte] at hguard
      obtain ⟨st, hst, hmem_d⟩ := hguard
      have hst_d : st - step0 ∈ H0 := isStep_diff_mem hst hstep0
      have hdiff_yc : (y - c.eval xs) - (j + r) • step0 ∈ H0 := by
        have : (y - c.eval xs) - (j + r) • step0 =
            (y - (a.eval xs + j • step0)) + ((a.eval xs - c.eval xs) - r • st) + r • (st - step0) := by
          rw [add_zsmul, zsmul_sub]; abel
        rw [this]; exact H0.add_mem (H0.add_mem hyH hmem_d) (H0.zsmul_mem hst_d r)
      exact ⟨⟨hbad.2, step0, hstep0, hdiff_yc⟩, fun _ _ _ h => by cases h⟩

/-- Soundness & coverage of `modesOf_wideMid`. -/
theorem modesOf_wideMid_spec {n m : ℕ} (K : ℕ) (xs : Fin n → G) (H0 : CSub G) (Hs : Fin m → CSub G)
    (a_lo a_hi c : LinTerm n) (hcut : c.eval xs ≤ a_lo.eval xs ∨ a_hi.eval xs ≤ c.eval xs)
    (P_geom : G → Prop)
    (hP : ∀ y : G, P_geom y →
      a_lo.eval xs < y ∧ y < a_hi.eval xs ∧
      archLower (y - a_lo.eval xs) = H0 ∧ archLower (a_hi.eval xs - y) = H0 ∧
      ∀ step0 : G, IsStep H0 step0 →
        0 < (y - a_lo.eval xs) - (K : ℤ) • step0 ∧ (y - a_lo.eval xs) - (K : ℤ) • step0 ∉ H0 ∧
        0 < (a_hi.eval xs - y) - (K : ℤ) • step0 ∧ (a_hi.eval xs - y) - (K : ℤ) • step0 ∉ H0) :
    (∃ gm ∈ modesOf_wideMid (m := m) K a_lo a_hi c, gm.1.Realize xs (Fin.cons H0 Hs)) ∧
    ∀ gm ∈ modesOf_wideMid (m := m) K a_lo a_hi c, gm.1.Realize xs (Fin.cons H0 Hs) →
      ∀ y : G, P_geom y → gm.2.Holds xs (Fin.cons H0 Hs) (y - c.eval xs) ∧
        ∀ H0' posB K', gm.2 = .atJumpWide H0' posB K' → K ≤ K' := by
  constructor
  · rcases hcut with hle | hge
    · have hle_r : (OAGForm.or (.atom (.lt0 (a_lo.sub c))) (.atom (.eq0 (a_lo.sub c)))).Realize xs (Fin.cons H0 Hs) := by
        simp only [OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, sub_pos, sub_eq_zero]
        exact (lt_or_eq_of_le hle).imp id Eq.symm
      by_cases hcp : (OAGForm.atom (.congrPlus (a_lo.sub c) (.var 0) 2 0)).Realize xs (Fin.cons H0 Hs)
      · exact ⟨_, List.mem_cons_self, by rw [OAGForm.realize_and]; exact ⟨hle_r, hcp⟩⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [OAGForm.realize_and]; exact ⟨hle_r, hcp⟩⟩
    · have hge_r : (OAGForm.or (.atom (.lt0 (c.sub a_hi))) (.atom (.eq0 (c.sub a_hi)))).Realize xs (Fin.cons H0 Hs) := by
        simp only [OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, sub_pos, sub_eq_zero]
        exact (lt_or_eq_of_le hge).imp id Eq.symm
      by_cases hcp : (OAGForm.atom (.congrPlus (c.sub a_hi) (.var 0) 2 0)).Realize xs (Fin.cons H0 Hs)
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          by rw [OAGForm.realize_and]; exact ⟨hge_r, hcp⟩⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
          by rw [OAGForm.realize_and]; exact ⟨hge_r, hcp⟩⟩
  · intro gm hgm hguard y hy
    obtain ⟨hylo, hyhi, harch_lo, harch_hi, hwide⟩ := hP y hy
    simp only [modesOf_wideMid, List.mem_cons, List.not_mem_nil, or_false] at hgm
    rcases hgm with rfl | rfl | rfl | rfl
    · simp only [OAGForm.realize_and, OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize,
        LinTerm.eval_sub, SubTerm.eval, Fin.cons_zero, ↓reduceIte, sub_pos, sub_eq_zero] at hguard
      have hd0 : 0 ≤ a_lo.eval xs - c.eval xs :=
        sub_nonneg.2 (hguard.1.elim le_of_lt (fun h => le_of_eq h.symm))
      have hres := atJumpWide_add_same_sign (pos := true) (K := K) harch_lo
        (by simp [sub_pos.2 hylo]) (ne_of_gt (sub_pos.2 hylo))
        (fun st hst => by simp only [↓reduceIte]; exact ⟨(hwide st hst).1, (hwide st hst).2.1⟩) hd0 hguard.2
      have heq : (y - a_lo.eval xs) + (a_lo.eval xs - c.eval xs) = y - c.eval xs := by abel
      rw [heq] at hres
      exact ⟨by simpa [ZeroMode.Holds, SubTerm.eval] using hres,
        fun _ _ _ h => by injection h with _ _ hK; subst hK; exact le_refl K⟩
    · simp only [OAGForm.realize_and, OAGForm.realize_not, OAGForm.Realize, OAGAtom.Realize,
        LinTerm.eval_sub, SubTerm.eval, Fin.cons_zero, ↓reduceIte, congrPlus0_iff, not_or, not_le] at hguard
      refine ⟨?_, fun _ _ _ h => by cases h⟩
      simp only [ZeroMode.Holds, LinTerm.eval_sub]
      refine ⟨hguard.2.1, ?_⟩
      have h1 : (y - a_lo.eval xs) + (a_lo.eval xs - c.eval xs) = y - c.eval xs := by abel
      rw [← h1]
      exact equivFree_of_archLower_lt hguard.2.1 (harch_lo.symm ▸ hguard.2.2)
    · simp only [OAGForm.realize_and, OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize,
        LinTerm.eval_sub, SubTerm.eval, Fin.cons_zero, ↓reduceIte, sub_pos, sub_eq_zero] at hguard
      have hd0 : a_hi.eval xs - c.eval xs ≤ 0 :=
        sub_nonpos.2 (hguard.1.elim le_of_lt (fun h => le_of_eq h.symm))
      have harch_neg : archLower (y - a_hi.eval xs) = H0 := by
        have : y - a_hi.eval xs = -(a_hi.eval xs - y) := by abel
        rw [this, archLower_neg']; exact harch_hi
      have hd_plus : ∀ H' : CSub G, H0 < H' → a_hi.eval xs - c.eval xs ∈ H' := by
        intro H' hH'; have := H'.neg_mem (hguard.2 H' hH'); simpa [neg_sub] using this
      have hres := atJumpWide_add_same_sign (pos := false) (K := K) harch_neg
        (by simp [not_lt_of_ge (sub_nonpos.2 (le_of_lt hyhi))]) (ne_of_lt (sub_neg.2 hyhi))
        (fun st hst => by simp only [Bool.false_eq_true, ↓reduceIte]; rw [neg_sub]; exact ⟨(hwide st hst).2.2.1, (hwide st hst).2.2.2⟩) hd0 hd_plus
      have heq : (y - a_hi.eval xs) + (a_hi.eval xs - c.eval xs) = y - c.eval xs := by abel
      rw [heq] at hres
      exact ⟨by simpa [ZeroMode.Holds, SubTerm.eval] using hres,
        fun _ _ _ h => by injection h with _ _ hK; subst hK; exact le_refl K⟩
    · simp only [OAGForm.realize_and, OAGForm.realize_not, OAGForm.Realize, OAGAtom.Realize,
        LinTerm.eval_sub, SubTerm.eval, Fin.cons_zero, ↓reduceIte, congrPlus0_iff, not_or, not_le] at hguard
      refine ⟨?_, fun _ _ _ h => by cases h⟩
      simp only [ZeroMode.Holds, LinTerm.eval_sub]
      have hac_ne : a_hi.eval xs - c.eval xs ≠ 0 := by
        intro h; apply hguard.2.1
        have h1 : c.eval xs - a_hi.eval xs = -(a_hi.eval xs - c.eval xs) := by abel
        rw [h1, h, neg_zero]
      have hac_lt : H0 < archLower (a_hi.eval xs - c.eval xs) := by
        have h1 : c.eval xs - a_hi.eval xs = -(a_hi.eval xs - c.eval xs) := by abel
        have h2 := hguard.2.2
        rw [h1, archLower_neg'] at h2
        exact h2
      have harch_neg : archLower (y - a_hi.eval xs) = H0 := by
        have : y - a_hi.eval xs = -(a_hi.eval xs - y) := by abel
        rw [this, archLower_neg']; exact harch_hi
      refine ⟨hac_ne, ?_⟩
      have h1 : (y - a_hi.eval xs) + (a_hi.eval xs - c.eval xs) = y - c.eval xs := by abel
      rw [← h1]
      exact equivFree_of_archLower_lt hac_ne (harch_neg.symm ▸ hac_lt)

end QE5Helpers

end FODecide.OrderedAbelianGroups
