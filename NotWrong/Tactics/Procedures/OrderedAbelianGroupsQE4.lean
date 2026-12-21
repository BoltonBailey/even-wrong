module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsQE3

/-!
# Complete Group Quantifier Elimination (`solveCongrSys`, `elimOneG`, `elimAllG`)

This file builds:
1. `solveCongrSys`: eliminates all `e ≥ 1` congruence / `congrPlus` / `congrPlusMod`
   queries for `y` by branching over `div` / `exS p` (`nonDiv` + discrete residue +
   `congrPlusMod` booleans) and invoking `rewriteY` + `twoChainCongrUnsorted`.
2. `elimOneG`: eliminates a single `exG` quantifier from a group-QF formula via `scale0`,
   point cases (`substG0`), and non-point geometric cuts (lower ray, upper ray, open interval).
3. `elimAllG`: eliminates all `exG` quantifiers bottom-up from any `OAGForm n m`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

/-! ## Section 1: Helpers and `solveCongrSys` -/

section QE4CongrSys

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Convex subgroups of an ordered abelian group are pure: `N • x ∈ H → x ∈ H` for `0 < N`. -/
theorem mem_csub_of_nsmul_mem {H : CSub G} {N : ℕ} (hN : 0 < N) {x : G} (hx : N • x ∈ H) :
    x ∈ H := by
  have h1 : 1 ≤ N := hN
  have habs_le : |x| ≤ |N • x| := by
    rw [abs_nsmul]
    have hdiff : 0 ≤ (N - 1) • |x| := nsmul_nonneg (abs_nonneg x) (N - 1)
    have hsum : |x| + (N - 1) • |x| = N • |x| := by
      rw [← succ_nsmul', Nat.sub_add_cancel h1]
    have hle : |x| ≤ |x| + (N - 1) • |x| := le_add_of_nonneg_right hdiff
    rwa [hsum] at hle
  exact H.mem_of_abs_le habs_le hx

/-- If `v ∈ PlusSub p e S \ (S + p^e • G)` with `p.Prime` and `e ≥ 1`, then
    `HasJumpDimAtLeast p S 1`. -/
theorem hasJumpDimAtLeast_of_mem_plusSub_not_mem {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    {S : CSub G} {v : G}
    (hnot : ¬ ∃ h ∈ S, ∃ g : G, v = h + (p ^ e) • g)
    (hplus : ∀ H' : CSub G, S < H' → ∃ h ∈ H', ∃ g : G, v = h + (p ^ e) • g) :
    HasJumpDimAtLeast p S 1 := by
  classical
  -- Find the smallest `j ≥ 1` with `v ∉ S + p^j • G`.
  have hex_j : ∃ j : ℕ, 1 ≤ j ∧ ¬ ∃ h ∈ S, ∃ g : G, v = h + (p ^ j) • g := ⟨e, he, hnot⟩
  let j := Nat.find hex_j
  have hj_spec : 1 ≤ j ∧ ¬ ∃ h ∈ S, ∃ g : G, v = h + (p ^ j) • g := Nat.find_spec hex_j
  have hj_le : j ≤ e := Nat.find_min' hex_j ⟨he, hnot⟩
  have hj_prev : ∃ h ∈ S, ∃ g : G, v = h + (p ^ (j - 1)) • g := by
    by_cases h1 : j = 1
    · rw [h1]; exact ⟨0, S.zero_mem, v, by simp⟩
    · have hlt : j - 1 < j := by omega
      have hmin := Nat.find_min hex_j hlt
      push Not at hmin
      exact hmin (by omega)
  obtain ⟨h0, hh0, u, hu_eq⟩ := hj_prev
  have hu_not : ¬ ∃ h ∈ S, ∃ g : G, u = h + p • g := by
    rintro ⟨h1, hh1, g1, rfl⟩
    apply hj_spec.2
    refine ⟨h0 + (p ^ (j - 1)) • h1, S.add_mem hh0 (S.nsmul_mem hh1 _), g1, ?_⟩
    have hpow : (p ^ (j - 1)) • (p • g1) = (p ^ j) • g1 := by
      rw [← mul_nsmul', ← pow_succ, Nat.sub_add_cancel hj_spec.1]
    rw [hu_eq, smul_add, hpow]; abel
  have hu_plus : ∀ H' : CSub G, S < H' → ∃ h ∈ H', ∃ g : G, u = h + p • g := by
    intro H' hH'
    obtain ⟨h', hh', g', hv'⟩ := hplus H' hH'
    have hpow : (p ^ e) • g' = (p ^ j) • ((p ^ (e - j)) • g') := by
      rw [← mul_nsmul', ← pow_add, Nat.add_sub_of_le hj_le]
    have hpow2 : (p ^ j) • ((p ^ (e - j)) • g') = (p ^ (j - 1)) • (p • ((p ^ (e - j)) • g')) := by
      conv_rhs => rw [← mul_nsmul', ← pow_succ, Nat.sub_add_cancel hj_spec.1]
    have hdiff_H' : (p ^ (j - 1)) • (u - p • ((p ^ (e - j)) • g')) ∈ H' := by
      have heq : (p ^ (j - 1)) • (u - p • ((p ^ (e - j)) • g')) = h' - h0 := by
        rw [smul_sub, ← hpow2, ← hpow]
        have : (p ^ (j - 1)) • u = v - h0 := by rw [hu_eq]; abel
        rw [this, hv']; abel
      rw [heq]; exact H'.sub_mem hh' ((le_of_lt hH') _ hh0)
    have hmem := mem_csub_of_nsmul_mem (pow_pos hp.pos (j - 1)) hdiff_H'
    exact ⟨u - p • ((p ^ (e - j)) • g'), hmem, (p ^ (e - j)) • g', by abel⟩
  have hu_nd : ¬ ∃ g : G, u = p • g := fun ⟨g, hg⟩ => hu_not ⟨0, S.zero_mem, g, by rw [zero_add, hg]⟩
  have hu_Hn : H_n p u = S := by
    apply le_antisymm
    · by_contra hgt
      have hlt : S < H_n p u := lt_of_not_ge hgt
      have hmem := hu_plus (H_n p u) hlt
      exact lt_irrefl _ ((mem_add_nsmul_iff_H_n_lt hp.two_le hu_nd (H_n p u)).1 hmem)
    · by_contra hgt
      have hlt : H_n p u < S := lt_of_not_ge hgt
      exact hu_not ((mem_add_nsmul_iff_H_n_lt hp.two_le hu_nd S).2 hlt)
  refine ⟨fun _ => u, fun _ => ⟨hu_nd, hu_Hn⟩, fun c hc hne => ?_⟩
  obtain ⟨i, hi⟩ := hne
  have hi0 : i = 0 := Fin.eq_zero i
  subst hi0
  have hc0 : c 0 ≠ 0 := hi
  have hclt : c 0 < p := hc 0
  rintro ⟨h, hh, g, hsum⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
  have hcop : Nat.Coprime (c 0) p :=
    ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hc0) hclt)).symm
  let a : ℤ := Nat.gcdA (c 0) p
  let b : ℤ := Nat.gcdB (c 0) p
  have hbez : (c 0 : ℤ) * a + (p : ℤ) * b = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab (c 0) p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd; exact hgcd.symm
  apply hu_not
  refine ⟨a • h, S.zsmul_mem hh a, a • g + b • u, ?_⟩
  have h1 : u = ((c 0 : ℤ) * a + (p : ℤ) * b) • u := by rw [hbez, one_zsmul]
  have hca : ((c 0 : ℤ) * a) • u = a • (c 0 • u) := by
    rw [mul_comm, mul_zsmul, natCast_zsmul]
  have hpb : ((p : ℤ) * b) • u = p • (b • u) := by
    rw [mul_zsmul, natCast_zsmul]
  have hap : a • (p • g) = p • (a • g) := by
    rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul]
  rw [add_zsmul, hca, hsum, smul_add, hap, hpb] at h1
  rw [smul_add, ← add_assoc, ← h1]

/-- If `IsDiscreteAt S`, `v ∉ S + N • G`, and `∀ H' > S, v ∈ H' + N • G` (with `N ≥ 1`),
    then there is `r` with `1 ≤ r < N` and `v - r • step ∈ S + N • G`. -/
theorem exists_discrete_residue {S : CSub G} {step : G} (hstep : IsStep S step)
    {N : ℕ} (hN : 1 ≤ N) {v : G}
    (hnot : ¬ ∃ h ∈ S, ∃ g : G, v = h + N • g)
    (hplus : ∀ H' : CSub G, S < H' → ∃ h ∈ H', ∃ g : G, v = h + N • g) :
    ∃ r : ℕ, 1 ≤ r ∧ r < N ∧ ∃ h ∈ S, ∃ g : G, v - (r : ℤ) • step = h + N • g := by
  have hlt : S < archUpper step := by
    have := archLower_lt_archUpper (ne_of_gt hstep.1)
    rwa [archLower_eq_of_isStep hstep] at this
  obtain ⟨w, hw, g, hv⟩ := hplus (archUpper step) hlt
  -- Since `S` is discrete with step `step`, every `w ∈ archUpper step` is `m • step + h` for `h ∈ S`.
  have hw_decomp : ∃ m : ℤ, ∃ h ∈ S, w = m • step + h := by
    have hmem_plus : w ∈ PlusSub 2 1 S ∨ True := Or.inr trivial
    -- Use `archUpper step = S + ℤ • step` via `IsStep`:
    -- Find minimal `k : ℕ` with `|w| < (k + 1) • step` (since `w ∈ archUpper step`).
    have harch : ∃ k : ℕ, |w| ≤ k • step := by
      obtain ⟨k, hk⟩ := (archUpper_mem_iff_exists_nsmul w).1 hw
      exact ⟨k, by simpa [abs_of_pos hstep.1] using hk⟩
    have hnonneg : ∀ u : G, 0 ≤ u → (∃ k : ℕ, u ≤ k • step) → ∃ m : ℕ, ∃ h ∈ S, u = m • step + h := by
      intro u hu0 ⟨k, hk⟩
      induction k generalizing u with
      | zero =>
        simp only [zero_nsmul] at hk
        have hu : u = 0 := le_antisymm hk hu0
        exact ⟨0, 0, S.zero_mem, by simp [hu]⟩
      | succ k ih =>
        by_cases huS : u ∈ S
        · exact ⟨0, u, huS, by simp⟩
        · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (fun h => huS (h ▸ S.zero_mem))
          rcases hstep.2.2 u hu_pos huS with hle | hdiff
          · have hsub0 : 0 ≤ u - step := by
              have : -(step - u) = u - step := by abel
              rw [← this]; exact neg_nonneg.2 hle
            have hsub_le : u - step ≤ k • step := by
              rw [succ_nsmul] at hk
              exact sub_le_iff_le_add.2 hk
            obtain ⟨m, h, hh, heq⟩ := ih (u - step) hsub0 hsub_le
            refine ⟨m + 1, h, hh, ?_⟩
            have h1 : u = (u - step) + step := by abel
            rw [h1, heq, succ_nsmul]; abel
          · exact ⟨1, -(step - u), S.neg_mem hdiff, by rw [one_nsmul]; abel⟩
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0] at harch
      obtain ⟨m, h, hh, heq⟩ := hnonneg w hw0 harch
      exact ⟨(m : ℤ), h, hh, by simpa [natCast_zsmul] using heq⟩
    · rw [abs_of_nonpos hw0] at harch
      obtain ⟨m, h, hh, heq⟩ := hnonneg (-w) (neg_nonneg.2 hw0) harch
      exact ⟨-(m : ℤ), -h, S.neg_mem hh, by
        have : w = -(-w) := (neg_neg w).symm
        rw [this, heq, neg_add, neg_zsmul, natCast_zsmul]⟩
  obtain ⟨m, h, hh, rfl⟩ := hw_decomp
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  set rZ : ℤ := m % (N : ℤ)
  set q : ℤ := m / (N : ℤ)
  have hrZ0 : 0 ≤ rZ := Int.emod_nonneg m (ne_of_gt hNpos)
  have hrZlt : rZ < (N : ℤ) := Int.emod_lt_of_pos m hNpos
  have hmq : m = (N : ℤ) * q + rZ := (Int.mul_ediv_add_emod m (N : ℤ)).symm
  let r : ℕ := rZ.toNat
  have hr_eq : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ0
  have hr_lt : r < N := by omega
  have hv_r : v - (r : ℤ) • step = h + N • (g + q • step) := by
    rw [hv, hr_eq, hmq, add_zsmul, mul_zsmul, natCast_zsmul, smul_add]; abel
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    rw [hr0, Nat.cast_zero, zero_zsmul, sub_zero] at hv_r
    exact hnot ⟨h, hh, g + q • step, hv_r⟩
  exact ⟨r, Nat.pos_of_ne_zero hr_ne0, hr_lt, h, hh, g + q • step, hv_r⟩

/-- Shift a `RawCongrItem n m` into `RawCongrItem n (m + 1)`. -/
def RawCongrItem.shiftS {n m : ℕ} (it : RawCongrItem n m) : RawCongrItem n (m + 1) where
  sub := it.sub.shift
  plusK := it.plusK
  exp := it.exp
  center := it.center
  stepOff := it.stepOff

theorem RawCongrItem.valid_shiftS {n m : ℕ} (E : ℕ) (it : RawCongrItem n m) :
    it.shiftS.Valid E ↔ it.Valid E := Iff.rfl

@[simp] theorem RawCongrItem.holds_shiftS {n m : ℕ} (p E : ℕ) (xs : Fin n → G)
    (H1 : CSub G) (Hs : Fin m → CSub G) (y : G) (it : RawCongrItem n m) :
    it.shiftS.Holds p E xs (Fin.cons H1 Hs) y ↔ it.Holds p E xs Hs y := by
  unfold RawCongrItem.Holds RawCongrItem.shiftS
  cases it.plusK <;> simp

/-- `RawCongrItem.Holds` with `exp ≤ E` is `(p ^ E)`-invariant in `y`. -/
theorem RawCongrItem.holds_invariant {n m : ℕ} {p E : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G)
    (it : RawCongrItem n m) (hle : it.exp ≤ E) {x y : G} (hxy : ∃ g : G, x - y = (p ^ E) • g) :
    it.Holds p E xs Hs x ↔ it.Holds p E xs Hs y := by
  obtain ⟨g0, hg0⟩ := hxy
  have hpe_mem : (p ^ E) • g0 ∈ pPowSub (G := G) p it.exp := by
    refine ⟨(p ^ (E - it.exp)) • g0, ?_⟩
    rw [← mul_nsmul', ← pow_add, Nat.add_sub_of_le hle]
  have hsymm : ∀ (A : AddSubgroup G), pPowSub p it.exp ≤ A →
      ∀ c : G, (x - c ∈ A ↔ y - c ∈ A) := by
    intro A hA c
    constructor
    · intro hx
      have : y - c = (x - c) - (x - y) := by abel
      rw [this, hg0]; exact A.sub_mem hx (hA hpe_mem)
    · intro hy
      have : x - c = (y - c) + (x - y) := by abel
      rw [this, hg0]; exact A.add_mem hy (hA hpe_mem)
  rcases it with ⟨c, s, pk, ex, st⟩
  cases pk with
  | none =>
    simp only [RawCongrItem.Holds, hle, ↓reduceIte]
    by_cases hst : st = 0
    · simp only [hst, ↓reduceIte]; exact hsymm _ le_sup_right _
    · simp only [hst, ↓reduceIte]
      apply exists_congr; intro step; apply and_congr_right; intro _
      exact hsymm _ le_sup_right _
  | some k =>
    simp only [RawCongrItem.Holds, hle, ↓reduceIte]
    exact hsymm _ le_sup_right _

theorem OAGAtom.primesValid_substG0 {n m : ℕ} (u : LinTerm n) (a : OAGAtom (n + 1) m) :
    (a.substG0 u).primesValid ↔ a.primesValid := by
  cases a <;> rfl

theorem OAGForm.primesValid_substG0 {n : ℕ} (u : LinTerm n) :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.isGroupQF = true →
      ((φ.substG0 u).primesValid ↔ φ.primesValid)
  | _, .atom a => fun _ => by simp only [substG0, primesValid]; exact a.primesValid_substG0 u
  | _, .falsum => fun _ => by simp [substG0, primesValid]
  | _, .imp φ ψ => fun hqf => by
    simp only [isGroupQF, Bool.and_eq_true] at hqf
    simp only [substG0, primesValid, primesValid_substG0 u φ hqf.1, primesValid_substG0 u ψ hqf.2]
  | _, .exG _ => fun hqf => by simp [isGroupQF] at hqf
  | _, .exS _ φ => fun hqf => by
    simp only [isGroupQF] at hqf
    simp only [substG0, primesValid, primesValid_substG0 u φ hqf]
  | _, .exJ φ => fun hqf => by
    simp only [isGroupQF] at hqf
    simp only [substG0, primesValid, primesValid_substG0 u φ hqf]

theorem OAGAtom.congrPlusModValid_substG0 {n m : ℕ} (u : LinTerm n) (a : OAGAtom (n + 1) m) :
    (a.substG0 u).congrPlusModValid ↔ a.congrPlusModValid := by
  cases a <;> rfl

theorem OAGForm.congrPlusModValid_substG0 {n : ℕ} (u : LinTerm n) :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.isGroupQF = true →
      ((φ.substG0 u).congrPlusModValid ↔ φ.congrPlusModValid)
  | _, .atom a => fun _ => by simp only [substG0, congrPlusModValid]; exact a.congrPlusModValid_substG0 u
  | _, .falsum => fun _ => by simp [substG0, congrPlusModValid]
  | _, .imp φ ψ => fun hqf => by
    simp only [isGroupQF, Bool.and_eq_true] at hqf
    simp only [substG0, congrPlusModValid, congrPlusModValid_substG0 u φ hqf.1,
      congrPlusModValid_substG0 u ψ hqf.2]
  | _, .exG _ => fun hqf => by simp [isGroupQF] at hqf
  | _, .exS _ φ => fun hqf => by
    simp only [isGroupQF] at hqf
    simp only [substG0, congrPlusModValid, congrPlusModValid_substG0 u φ hqf]
  | _, .exJ φ => fun hqf => by
    simp only [isGroupQF] at hqf
    simp only [substG0, congrPlusModValid, congrPlusModValid_substG0 u φ hqf]

theorem OAGForm.headUnit_shiftSAt {n : ℕ} :
    ∀ {m : ℕ} (k : ℕ) (φ : OAGForm (n + 1) m), (φ.shiftSAt k).headUnit ↔ φ.headUnit
  | _, _, .atom a => by cases a <;> simp [shiftSAt, shiftAtomAt, headUnit, OAGAtom.headUnit]
  | _, _, .falsum => by simp [shiftSAt, headUnit]
  | _, k, .imp φ ψ => by simp [shiftSAt, headUnit, headUnit_shiftSAt k φ, headUnit_shiftSAt k ψ]
  | _, _, .exG _ => by simp [shiftSAt, headUnit]
  | _, k, .exS _ φ => by simp only [shiftSAt, headUnit]; exact headUnit_shiftSAt (k + 1) φ
  | _, k, .exJ φ => by simp only [shiftSAt, headUnit]; exact headUnit_shiftSAt (k + 1) φ

theorem OAGForm.primesValid_shiftSAt {n : ℕ} :
    ∀ {m : ℕ} (k : ℕ) (φ : OAGForm n m), (φ.shiftSAt k).primesValid ↔ φ.primesValid
  | _, _, .atom a => by cases a <;> simp [shiftSAt, shiftAtomAt, primesValid, OAGAtom.primesValid]
  | _, _, .falsum => by simp [shiftSAt, primesValid]
  | _, k, .imp φ ψ => by simp [shiftSAt, primesValid, primesValid_shiftSAt k φ, primesValid_shiftSAt k ψ]
  | _, k, .exG φ => by simp only [shiftSAt, primesValid]; exact primesValid_shiftSAt k φ
  | _, k, .exS _ φ => by simp only [shiftSAt, primesValid, primesValid_shiftSAt (k + 1) φ]
  | _, k, .exJ φ => by simp only [shiftSAt, primesValid]; exact primesValid_shiftSAt (k + 1) φ

theorem OAGForm.congrPlusModValid_shiftSAt {n : ℕ} :
    ∀ {m : ℕ} (k : ℕ) (φ : OAGForm n m), (φ.shiftSAt k).congrPlusModValid ↔ φ.congrPlusModValid
  | _, _, .atom a => by
      cases a <;> simp [shiftSAt, shiftAtomAt, congrPlusModValid, OAGAtom.congrPlusModValid]
  | _, _, .falsum => by simp [shiftSAt, congrPlusModValid]
  | _, k, .imp φ ψ => by
    simp [shiftSAt, congrPlusModValid, congrPlusModValid_shiftSAt k φ, congrPlusModValid_shiftSAt k ψ]
  | _, k, .exG φ => by simp only [shiftSAt, congrPlusModValid]; exact congrPlusModValid_shiftSAt k φ
  | _, k, .exS _ φ => by simp only [shiftSAt, congrPlusModValid]; exact congrPlusModValid_shiftSAt (k + 1) φ
  | _, k, .exJ φ => by simp only [shiftSAt, congrPlusModValid]; exact congrPlusModValid_shiftSAt (k + 1) φ

theorem OAGForm.yCenters_shiftSAt {n : ℕ} :
    ∀ {m : ℕ} (k : ℕ) (φ : OAGForm (n + 1) m), (φ.shiftSAt k).yCenters = φ.yCenters
  | _, _, .atom a => by cases a <;> simp [shiftSAt, shiftAtomAt, yCenters, OAGAtom.yCenters]
  | _, _, .falsum => by simp [shiftSAt, yCenters]
  | _, k, .imp φ ψ => by simp [shiftSAt, yCenters, yCenters_shiftSAt k φ, yCenters_shiftSAt k ψ]
  | _, _, .exG _ => by simp [shiftSAt, yCenters]
  | _, k, .exS _ φ => by simp only [shiftSAt, yCenters]; exact yCenters_shiftSAt (k + 1) φ
  | _, k, .exJ φ => by simp only [shiftSAt, yCenters]; exact yCenters_shiftSAt (k + 1) φ

theorem OAGForm.yCongrQueries_shiftSAt {n : ℕ} :
    ∀ {m : ℕ} (k : ℕ) (φ : OAGForm (n + 1) m), (φ.shiftSAt k).yCongrQueries = φ.yCongrQueries
  | _, _, .atom a => by
      cases a <;> simp [shiftSAt, shiftAtomAt, yCongrQueries, OAGAtom.yCongrQueries]
  | _, _, .falsum => by simp [shiftSAt, yCongrQueries]
  | _, k, .imp φ ψ => by
    simp [shiftSAt, yCongrQueries, yCongrQueries_shiftSAt k φ, yCongrQueries_shiftSAt k ψ]
  | _, _, .exG _ => by simp [shiftSAt, yCongrQueries]
  | _, k, .exS _ φ => by simp only [shiftSAt, yCongrQueries]; exact yCongrQueries_shiftSAt (k + 1) φ
  | _, k, .exJ φ => by simp only [shiftSAt, yCongrQueries]; exact yCongrQueries_shiftSAt (k + 1) φ

theorem OAGForm.yPlusModQueries_shiftSAt {n : ℕ} :
    ∀ {m : ℕ} (k : ℕ) (φ : OAGForm (n + 1) m), (φ.shiftSAt k).yPlusModQueries = φ.yPlusModQueries
  | _, _, .atom a => by
      cases a <;> simp [shiftSAt, shiftAtomAt, yPlusModQueries, OAGAtom.yPlusModQueries]
  | _, _, .falsum => by simp [shiftSAt, yPlusModQueries]
  | _, k, .imp φ ψ => by
    simp [shiftSAt, yPlusModQueries, yPlusModQueries_shiftSAt k φ, yPlusModQueries_shiftSAt k ψ]
  | _, _, .exG _ => by simp [shiftSAt, yPlusModQueries]
  | _, k, .exS _ φ => by simp only [shiftSAt, yPlusModQueries]; exact yPlusModQueries_shiftSAt (k + 1) φ
  | _, k, .exJ φ => by simp only [shiftSAt, yPlusModQueries]; exact yPlusModQueries_shiftSAt (k + 1) φ

theorem OAGForm.yMaxStep_shiftSAt {n : ℕ} :
    ∀ {m : ℕ} (k : ℕ) (φ : OAGForm (n + 1) m), (φ.shiftSAt k).yMaxStep = φ.yMaxStep
  | _, _, .atom a => by cases a <;> simp [shiftSAt, shiftAtomAt, yMaxStep, OAGAtom.yMaxStep]
  | _, _, .falsum => by simp [shiftSAt, yMaxStep]
  | _, k, .imp φ ψ => by simp [shiftSAt, yMaxStep, yMaxStep_shiftSAt k φ, yMaxStep_shiftSAt k ψ]
  | _, _, .exG _ => by simp [shiftSAt, yMaxStep]
  | _, k, .exS _ φ => by simp only [shiftSAt, yMaxStep]; exact yMaxStep_shiftSAt (k + 1) φ
  | _, k, .exJ φ => by simp only [shiftSAt, yMaxStep]; exact yMaxStep_shiftSAt (k + 1) φ

theorem isGroupQF_bigAnd {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.isGroupQF = true) : (OAGForm.bigAnd l).isGroupQF = true := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp [OAGForm.bigAnd, OAGForm.and, OAGForm.not, OAGForm.isGroupQF,
      h a (by simp), ih fun φ hφ => h φ (by simp [hφ])]

theorem isGroupQF_bigOr {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.isGroupQF = true) : (OAGForm.bigOr l).isGroupQF = true := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp [OAGForm.bigOr, OAGForm.or, OAGForm.not, OAGForm.isGroupQF,
      h a (by simp), ih fun φ hφ => h φ (by simp [hφ])]

theorem primesValid_bigAnd {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.primesValid) : (OAGForm.bigAnd l).primesValid := by
  induction l with
  | nil => simp [OAGForm.bigAnd, OAGForm.tru, OAGForm.primesValid]
  | cons a tl ih =>
    simp only [OAGForm.bigAnd, OAGForm.and, OAGForm.not, OAGForm.primesValid]
    exact ⟨⟨h a (by simp), ⟨ih fun φ hφ => h φ (by simp [hφ]), trivial⟩⟩, trivial⟩

theorem primesValid_bigOr {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.primesValid) : (OAGForm.bigOr l).primesValid := by
  induction l with
  | nil => simp [OAGForm.bigOr, OAGForm.primesValid]
  | cons a tl ih =>
    simp only [OAGForm.bigOr, OAGForm.or, OAGForm.not, OAGForm.primesValid]
    exact ⟨⟨h a (by simp), trivial⟩, ih fun φ hφ => h φ (by simp [hφ])⟩

theorem congrPlusModValid_bigAnd {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.congrPlusModValid) : (OAGForm.bigAnd l).congrPlusModValid := by
  induction l with
  | nil => simp [OAGForm.bigAnd, OAGForm.tru, OAGForm.congrPlusModValid]
  | cons a tl ih =>
    simp only [OAGForm.bigAnd, OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
    exact ⟨⟨h a (by simp), ⟨ih fun φ hφ => h φ (by simp [hφ]), trivial⟩⟩, trivial⟩

theorem congrPlusModValid_bigOr {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.congrPlusModValid) : (OAGForm.bigOr l).congrPlusModValid := by
  induction l with
  | nil => simp [OAGForm.bigOr, OAGForm.congrPlusModValid]
  | cons a tl ih =>
    simp only [OAGForm.bigOr, OAGForm.or, OAGForm.not, OAGForm.congrPlusModValid]
    exact ⟨⟨h a (by simp), trivial⟩, ih fun φ hφ => h φ (by simp [hφ])⟩

/-- Helper: enumerate all `List (ℕ × Bool)` assignments to a list of exponents `ks : List ℕ`. -/
def allBoolAssigns : List ℕ → List (List (ℕ × Bool))
  | [] => [[]]
  | k :: tl =>
    let rest := allBoolAssigns tl
    rest.map (fun l => (k, true) :: l) ++ rest.map (fun l => (k, false) :: l)

theorem mem_allBoolAssigns_iff (ks : List ℕ) (pbs : List (ℕ × Bool)) :
    pbs ∈ allBoolAssigns ks ↔ pbs.map Prod.fst = ks := by
  induction ks generalizing pbs with
  | nil =>
    simp [allBoolAssigns]
  | cons k tl ih =>
    simp only [allBoolAssigns, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
      · simp [(ih l).1 hl]
      · simp [(ih l).1 hl]
    · intro hmap
      cases pbs with
      | nil => simp at hmap
      | cons kb rest =>
        rcases kb with ⟨k', b⟩
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases hmap with ⟨rfl, hrest⟩
        cases b
        · right; exact ⟨rest, (ih rest).2 hrest, rfl⟩
        · left; exact ⟨rest, (ih rest).2 hrest, rfl⟩

theorem find?_allBoolAssigns_some {ks : List ℕ} {pbs : List (ℕ × Bool)}
    (h : pbs.map Prod.fst = ks) {k : ℕ} (hk : k ∈ ks) :
    ∃ b : Bool, pbs.find? (fun kb => kb.1 == k) = some (k, b) := by
  induction ks generalizing pbs with
  | nil => simp at hk
  | cons k0 tl ih =>
    cases pbs with
    | nil => simp at h
    | cons kb rest =>
      rcases kb with ⟨k0', b0⟩
      simp only [List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      by_cases heq : k0' = k
      · subst heq; exact ⟨b0, by simp [List.find?]⟩
      · have hbeq : (k0' == k) = false := beq_false_of_ne heq
        simp only [List.find?, hbeq]
        exact ih hrest ((List.mem_cons.1 hk).resolve_left (Ne.symm heq))

theorem mem_of_find?_eq_some {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x tl ih =>
    simp only [List.find?] at h
    cases hx : p x
    · rw [hx] at h
      obtain ⟨hmem, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hp⟩
    · rw [hx] at h
      injection h with hxa
      subst hxa
      exact ⟨List.mem_cons_self, hx⟩

/-- Recursively branch over remaining `(a, p, e)` congruence queries in `rem`,
    accumulating `congrChoice` into `cfg`, and `pos` / `forb` `RawCongrItem`s per prime `p`.
    At the base case `rem = []`, emits `rewriteY cfg ψ ∧ ⋀_{(p, E)} twoChainCongrUnsorted`. -/
def solveCongrSys {n : ℕ} (primeExps : List (ℕ × ℕ)) (pQueries : List (LinTerm n × ℕ × ℕ × ℕ)) :
    ∀ {m : ℕ},
      List (LinTerm n × ℕ × ℕ) →
      OAGForm (n + 1) m →
      RewriteCfg n m →
      (ℕ → ℕ → List (RawCongrItem n m)) →
      (ℕ → ℕ → List (RawCongrItem n m)) →
      OAGForm n m
  | _, [], ψ, cfg, pos, forb =>
      .and (rewriteY cfg ψ)
        (.bigAnd (primeExps.map fun pe => twoChainCongrUnsorted pe.1 pe.2 (pos pe.1 pe.2) (forb pe.1 pe.2)))
  | m, (a, p, e) :: tl, ψ, cfg, pos, forb =>
      -- Branch 1: `div` (`y - a ∈ p^e • G`)
      let cfgDiv : RewriteCfg n m :=
        { zeroMode := cfg.zeroMode
          congrChoice := fun a' p' e' =>
            if a' = a ∧ p' = p ∧ e' = e then .div else cfg.congrChoice a' p' e' }
      let posDiv : ℕ → ℕ → List (RawCongrItem n m) := fun p' E' =>
        if p' = p then
          { sub := .bot, plusK := none, exp := e, center := a, stepOff := 0 } :: pos p' E'
        else pos p' E'
      let branchDiv := solveCongrSys primeExps pQueries tl ψ cfgDiv posDiv forb
      -- Branch 2: `nonDiv` (`S = H_n (p^e) (y - a) ∈ S_p(G)`)
      let ψ' := ψ.shiftS
      let cfg' := cfg.shiftS
      let pos' : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
        (pos p' E').map RawCongrItem.shiftS
      let forb' : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
        (forb p' E').map RawCongrItem.shiftS
      let ks : List ℕ :=
        ((pQueries.filter fun q => decide (q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e)).map fun q => q.2.2.1).eraseDups
      let mkPlusBranches (r : ℕ) (extraPos : List (RawCongrItem n (m + 1))) : OAGForm n (m + 1) :=
        OAGForm.bigOr ((allBoolAssigns ks).map fun pbs =>
          let cfgND : RewriteCfg n (m + 1) :=
            { zeroMode := cfg'.zeroMode
              congrChoice := fun a' p' e' =>
                if a' = a ∧ p' = p ∧ e' = e then .nonDiv (.var 0) r pbs else cfg'.congrChoice a' p' e' }
          let plusPos : List (RawCongrItem n (m + 1)) :=
            pbs.filterMap fun kb =>
              if kb.2 then some { sub := .var 0, plusK := some kb.1, exp := e, center := a, stepOff := 0 }
              else none
          let plusForb : List (RawCongrItem n (m + 1)) :=
            pbs.filterMap fun kb =>
              if !kb.2 then some { sub := .var 0, plusK := some kb.1, exp := e, center := a, stepOff := 0 }
              else none
          let posND : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
            if p' = p then
              { sub := .var 0, plusK := some e, exp := e, center := a, stepOff := 0 } ::
                (extraPos ++ plusPos ++ pos' p' E')
            else pos' p' E'
          let forbND : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
            if p' = p then
              { sub := .var 0, plusK := none, exp := e, center := a, stepOff := 0 } ::
                (plusForb ++ forb' p' E')
            else forb' p' E'
          solveCongrSys primeExps pQueries tl ψ' cfgND posND forbND)
      -- Sub-branch 2a: `¬ IsDiscreteAt S`
      let branchND_dense : OAGForm n (m + 1) :=
        .and (.not (.atom (.isDisc (.var 0)))) (mkPlusBranches 0 [])
      -- Sub-branch 2b: `IsDiscreteAt S` and `r ∈ {1, ..., p^e - 1}`
      let rs : List ℕ := (List.range (p ^ e - 1)).map (· + 1)
      let branchND_disc : OAGForm n (m + 1) :=
        .and (.atom (.isDisc (.var 0)))
          (OAGForm.bigOr (rs.map fun r =>
            mkPlusBranches r [{ sub := .var 0, plusK := none, exp := e, center := a, stepOff := (r : ℤ) }]))
      .or branchDiv (.exS p (.or branchND_dense branchND_disc))

theorem isGroupQF_solveCongrSys {n : ℕ} (primeExps : List (ℕ × ℕ))
    (pQueries : List (LinTerm n × ℕ × ℕ × ℕ)) :
    ∀ {m : ℕ} (rem : List (LinTerm n × ℕ × ℕ)) (ψ : OAGForm (n + 1) m)
      (cfg : RewriteCfg n m) (pos forb : ℕ → ℕ → List (RawCongrItem n m)),
      (solveCongrSys primeExps pQueries rem ψ cfg pos forb).isGroupQF = true
  | _, [], ψ, cfg, pos, forb => by
    simp only [solveCongrSys, OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true,
      and_true, true_and]
    refine ⟨isGroupQF_rewriteY cfg ψ, isGroupQF_bigAnd _ fun χ hχ => ?_⟩
    obtain ⟨pe, _, rfl⟩ := List.mem_map.1 hχ
    exact isGroupQF_twoChainCongrUnsorted pe.1 pe.2 _ _
  | _, (a, p, e) :: tl, ψ, cfg, pos, forb => by
    simp only [solveCongrSys, OAGForm.or, OAGForm.not, OAGForm.and, OAGForm.isGroupQF,
      Bool.and_eq_true, and_true, true_and]
    refine ⟨isGroupQF_solveCongrSys primeExps pQueries tl _ _ _ _, ⟨?_, ?_⟩⟩
    · exact isGroupQF_bigOr _ fun χ hχ => by
        obtain ⟨pbs, _, rfl⟩ := List.mem_map.1 hχ
        exact isGroupQF_solveCongrSys primeExps pQueries tl _ _ _ _
    · exact isGroupQF_bigOr _ fun χ hχ => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.1 hχ
        exact isGroupQF_bigOr _ fun χ' hχ' => by
          obtain ⟨pbs, _, rfl⟩ := List.mem_map.1 hχ'
          exact isGroupQF_solveCongrSys primeExps pQueries tl _ _ _ _

theorem primesValid_solveCongrSys {n : ℕ} (primeExps : List (ℕ × ℕ))
    (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (hpe : ∀ pe ∈ primeExps, pe.1.Prime) :
    ∀ {m : ℕ} (rem : List (LinTerm n × ℕ × ℕ)) (ψ : OAGForm (n + 1) m)
      (cfg : RewriteCfg n m) (pos forb : ℕ → ℕ → List (RawCongrItem n m)),
      ψ.primesValid → (∀ q ∈ rem, q.2.1.Prime) →
      (solveCongrSys primeExps pQueries rem ψ cfg pos forb).primesValid
  | _, [], ψ, cfg, pos, forb, hψ, _ => by
    simp only [solveCongrSys, OAGForm.and, OAGForm.not, OAGForm.primesValid]
    refine ⟨⟨primesValid_rewriteY cfg ψ hψ, ⟨primesValid_bigAnd _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩
    obtain ⟨pe, hmem, rfl⟩ := List.mem_map.1 hχ
    exact primesValid_twoChainCongrUnsorted (hpe pe hmem) pe.2 _ _
  | _, (a, p, e) :: tl, ψ, cfg, pos, forb, hψ, hrem => by
    have hp : p.Prime := hrem (a, p, e) (by simp)
    have htl : ∀ q ∈ tl, q.2.1.Prime := fun q hq => hrem q (by simp [hq])
    have hψ' : ψ.shiftS.primesValid := (OAGForm.primesValid_shiftSAt 0 ψ).2 hψ
    simp only [solveCongrSys, OAGForm.or, OAGForm.not, OAGForm.and, OAGForm.primesValid]
    refine ⟨⟨primesValid_solveCongrSys primeExps pQueries hpe tl _ _ _ _ hψ htl, trivial⟩, hp, ?_⟩
    refine ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨primesValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩, trivial⟩, ?_⟩
    · obtain ⟨pbs, _, rfl⟩ := List.mem_map.1 hχ
      exact primesValid_solveCongrSys primeExps pQueries hpe tl _ _ _ _ hψ' htl
    · refine ⟨⟨trivial, ⟨primesValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hχ
      exact primesValid_bigOr _ fun χ' hχ' => by
        obtain ⟨pbs, _, rfl⟩ := List.mem_map.1 hχ'
        exact primesValid_solveCongrSys primeExps pQueries hpe tl _ _ _ _ hψ' htl

/-- For `k ≥ 1`, `v ∈ PlusSub p k H ↔ ∀ H' > H, v ∈ H' + p^k • G`. -/
theorem mem_PlusSub_of_pos {p k : ℕ} (hk : 1 ≤ k) {H : CSub G} {v : G} :
    v ∈ PlusSub p k H ↔ ∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, v = h + (p ^ k) • g := by
  cases k with
  | zero => omega
  | succ k' => exact mem_PlusSub_succ

/-- Helper: in a list with pairwise distinct first components, equal first components imply
    equal second components. -/
theorem pairwise_snd_eq_of_fst_eq {α β : Type*} {l : List (α × β)}
    (hpw : l.Pairwise fun a b => a.1 ≠ b.1) {x y : α × β}
    (hx : x ∈ l) (hy : y ∈ l) (hfst : x.1 = y.1) : x.2 = y.2 := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.1 hx with rfl | hxtl
    · rcases List.mem_cons.1 hy with rfl | hytl
      · rfl
      · exact absurd hfst (hpw.1 y hytl)
    · rcases List.mem_cons.1 hy with rfl | hytl
      · exact absurd hfst.symm (hpw.1 x hxtl)
      · exact ih hpw.2 hxtl hytl

theorem congrPlusModValid_solveCongrSys {n : ℕ} (primeExps : List (ℕ × ℕ))
    (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (hpe_nodup : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (hpQ_valid : ∀ q ∈ pQueries, 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧
      ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2.1 ≤ E) :
    ∀ {m : ℕ} (rem : List (LinTerm n × ℕ × ℕ)) (ψ : OAGForm (n + 1) m)
      (cfg : RewriteCfg n m) (pos forb : ℕ → ℕ → List (RawCongrItem n m)),
      ψ.congrPlusModValid →
      (∀ q ∈ rem, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E) →
      (∀ pe ∈ primeExps, ∀ x ∈ pos pe.1 pe.2, x.Valid pe.2) →
      (∀ pe ∈ primeExps, ∀ z ∈ forb pe.1 pe.2, z.Valid pe.2) →
      (solveCongrSys primeExps pQueries rem ψ cfg pos forb).congrPlusModValid
  | _, [], ψ, cfg, pos, forb, hψ, _, hvp, hvf => by
    simp only [solveCongrSys, OAGForm.and, OAGForm.not, OAGForm.congrPlusModValid]
    refine ⟨⟨congrPlusModValid_rewriteY cfg ψ hψ, ⟨congrPlusModValid_bigAnd _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hχ
    exact congrPlusModValid_twoChainCongrUnsorted pe.1 pe.2 _ _ (hvp pe hpe) (hvf pe hpe)
  | _, (a, p, e) :: tl, ψ, cfg, pos, forb, hψ, hrem, hvp, hvf => by
    obtain ⟨he1, E0, hE0_mem, he_le_E0⟩ := hrem (a, p, e) (by simp)
    have hrem_tl : ∀ q ∈ tl, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E :=
      fun q hq => hrem q (by simp [hq])
    have hE_eq : ∀ pe ∈ primeExps, pe.1 = p → pe.2 = E0 :=
      fun pe hpe heq => pairwise_snd_eq_of_fst_eq hpe_nodup hpe hE0_mem heq
    have hψ' : ψ.shiftS.congrPlusModValid := (OAGForm.congrPlusModValid_shiftSAt 0 ψ).2 hψ
    have hvp_div : ∀ pe ∈ primeExps, ∀ x ∈
        (if pe.1 = p then { sub := .bot, plusK := none, exp := e, center := a, stepOff := 0 } :: pos pe.1 pe.2
         else pos pe.1 pe.2), x.Valid pe.2 := by
      intro pe hpe x hx
      split_ifs at hx with hpp
      · rcases List.mem_cons.1 hx with rfl | hx'
        · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp; rw [hEeq]; exact ⟨he1, Nat.le_succ_of_le he_le_E0, trivial⟩
        · exact hvp pe hpe x hx'
      · exact hvp pe hpe x hx
    have hks_valid : ∀ k ∈ ((pQueries.filter fun q => decide (q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e)).map
        fun q => q.2.2.1).eraseDups, e ≤ k ∧ k ≤ E0 := by
      intro k hk
      obtain ⟨q, hq_f, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hk)
      obtain ⟨hq_mem, hq_dec⟩ := List.mem_filter.1 hq_f
      have hq_eq : q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e := of_decide_eq_true hq_dec
      obtain ⟨_, hek, E', hE'_mem, hkE'⟩ := hpQ_valid q hq_mem
      have hE'_eq : E' = E0 := hE_eq (q.2.1, E') hE'_mem hq_eq.2.1
      rw [hq_eq.2.2] at hek; omega
    have hnd_step : ∀ (r : ℕ) (extraPos : List (RawCongrItem n _))
        (hextra : ∀ x ∈ extraPos, x.Valid E0) (pbs : List (ℕ × Bool))
        (hpbs : pbs ∈ allBoolAssigns
          ((pQueries.filter fun q => decide (q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e)).map fun q => q.2.2.1).eraseDups),
        (solveCongrSys primeExps pQueries tl ψ.shiftS
          { zeroMode := cfg.shiftS.zeroMode
            congrChoice := fun a' p' e' =>
              if a' = a ∧ p' = p ∧ e' = e then .nonDiv (.var 0) r pbs else cfg.shiftS.congrChoice a' p' e' }
          (fun p' E' => if p' = p then
            { sub := .var 0, plusK := some e, exp := e, center := a, stepOff := 0 } ::
              (extraPos ++ (pbs.filterMap fun kb => if kb.2 then
                some { sub := .var 0, plusK := some kb.1, exp := e, center := a, stepOff := 0 } else none) ++
                (pos p' E').map RawCongrItem.shiftS)
            else (pos p' E').map RawCongrItem.shiftS)
          (fun p' E' => if p' = p then
            { sub := .var 0, plusK := none, exp := e, center := a, stepOff := 0 } ::
              ((pbs.filterMap fun kb => if !kb.2 then
                some { sub := .var 0, plusK := some kb.1, exp := e, center := a, stepOff := 0 } else none) ++
                (forb p' E').map RawCongrItem.shiftS)
            else (forb p' E').map RawCongrItem.shiftS)).congrPlusModValid := by
      intro r extraPos hextra pbs hpbs
      have hpbs_map := (mem_allBoolAssigns_iff _ pbs).1 hpbs
      apply congrPlusModValid_solveCongrSys primeExps pQueries hpe_nodup hpQ_valid tl _ _ _ _ hψ' hrem_tl
      · intro pe hpe x hx
        split_ifs at hx with hpp
        · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp
          rcases List.mem_cons.1 hx with rfl | hx1
          · rw [hEeq]; exact ⟨he1, Nat.le_succ_of_le he_le_E0, he1, he_le_E0, le_refl e, rfl⟩
          · rcases List.mem_append.1 hx1 with hx2 | hx_old
            · rcases List.mem_append.1 hx2 with hx_ext | hx_pl
              · rw [hEeq]; exact hextra x hx_ext
              · obtain ⟨kb, hkb_mem, hkb_eq⟩ := List.mem_filterMap.1 hx_pl
                split_ifs at hkb_eq
                · injection hkb_eq with hkb_eq'; subst hkb_eq'
                  have hk_in : kb.1 ∈ ((pQueries.filter fun q => decide (q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e)).map
                      fun q => q.2.2.1).eraseDups := by
                    rw [← hpbs_map]; exact List.mem_map.2 ⟨kb, hkb_mem, rfl⟩
                  obtain ⟨hek, hkE0⟩ := hks_valid kb.1 hk_in
                  rw [hEeq]; exact ⟨he1, Nat.le_succ_of_le he_le_E0, le_trans he1 hek, hkE0, hek, rfl⟩
            · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx_old
              exact (RawCongrItem.valid_shiftS _ _).2 (hvp pe hpe x0 hx0)
        · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
          exact (RawCongrItem.valid_shiftS _ _).2 (hvp pe hpe x0 hx0)
      · intro pe hpe z hz
        split_ifs at hz with hpp
        · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp
          rcases List.mem_cons.1 hz with rfl | hz1
          · rw [hEeq]; exact ⟨he1, Nat.le_succ_of_le he_le_E0, trivial⟩
          · rcases List.mem_append.1 hz1 with hz_pl | hz_old
            · obtain ⟨kb, hkb_mem, hkb_eq⟩ := List.mem_filterMap.1 hz_pl
              split_ifs at hkb_eq
              · injection hkb_eq with hkb_eq'; subst hkb_eq'
                have hk_in : kb.1 ∈ ((pQueries.filter fun q => decide (q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e)).map
                    fun q => q.2.2.1).eraseDups := by
                  rw [← hpbs_map]; exact List.mem_map.2 ⟨kb, hkb_mem, rfl⟩
                obtain ⟨hek, hkE0⟩ := hks_valid kb.1 hk_in
                rw [hEeq]; exact ⟨he1, Nat.le_succ_of_le he_le_E0, le_trans he1 hek, hkE0, hek, rfl⟩
            · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz_old
              exact (RawCongrItem.valid_shiftS _ _).2 (hvf pe hpe z0 hz0)
        · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
          exact (RawCongrItem.valid_shiftS _ _).2 (hvf pe hpe z0 hz0)
    simp only [solveCongrSys, OAGForm.or, OAGForm.not, OAGForm.and, OAGForm.congrPlusModValid]
    refine ⟨⟨congrPlusModValid_solveCongrSys primeExps pQueries hpe_nodup hpQ_valid tl _ _ _ _
      hψ hrem_tl hvp_div hvf, trivial⟩, ?_⟩
    refine ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨congrPlusModValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩, trivial⟩, ?_⟩
    · obtain ⟨pbs, hpbs, rfl⟩ := List.mem_map.1 hχ
      exact hnd_step 0 [] (by simp) pbs hpbs
    · refine ⟨⟨trivial, ⟨congrPlusModValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hχ
      exact congrPlusModValid_bigOr _ fun χ' hχ' => by
        obtain ⟨pbs, hpbs, rfl⟩ := List.mem_map.1 hχ'
        exact hnd_step r _ (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨he1, Nat.le_succ_of_le he_le_E0, trivial⟩) pbs hpbs

/-- Main semantic theorem for `solveCongrSys`!
    Parameterized by a geometric predicate `P_geom : G → Prop` and a multi-prime combiner
    `hcombine` that merges per-prime solutions `(y_p)` into a single geometric witness `y`. -/
theorem realize_solveCongrSys {n : ℕ} (primeExps : List (ℕ × ℕ))
    (pQueries : List (LinTerm n × ℕ × ℕ × ℕ))
    (hpe_prime : ∀ pe ∈ primeExps, pe.1.Prime ∧ 1 ≤ pe.2)
    (hpe_nodup : primeExps.Pairwise fun a b => a.1 ≠ b.1)
    (hpQ_valid : ∀ q ∈ pQueries, 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧
      ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2.1 ≤ E)
    (K : ℕ) (xs : Fin n → G) (P_geom : G → Prop) :
    ∀ {m : ℕ} (rem : List (LinTerm n × ℕ × ℕ)) (Hs : Fin m → CSub G)
      (ψ : OAGForm (n + 1) m) (cfg : RewriteCfg n m)
      (basePos pos forb : ℕ → ℕ → List (RawCongrItem n m)),
      ψ.isGroupQF = true → ψ.headUnit → ψ.primesValid → ψ.congrPlusModValid →
      ψ.yMaxStep ≤ K →
      rem.Nodup →
      (∀ q ∈ rem, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E) →
      (∀ q ∈ ψ.yCongrQueries, q ∈ rem ∨
        (∀ y : G, (∀ pe ∈ primeExps, (∀ x ∈ pos pe.1 pe.2, x.Holds pe.1 pe.2 xs Hs y) ∧
          (∀ z ∈ forb pe.1 pe.2, ¬ z.Holds pe.1 pe.2 xs Hs y)) →
          (cfg.congrChoice q.1 q.2.1 q.2.2).Holds Hs (y - q.1.eval xs) q.2.1 q.2.2)) →
      (∀ q ∈ ψ.yPlusModQueries, (q.1, q.2.1, q.2.2.2) ∈ rem ∨
        ∀ S r pbs, cfg.congrChoice q.1 q.2.1 q.2.2.2 = .nonDiv S r pbs →
          ∃ b, pbs.find? (fun kb => kb.1 == q.2.2.1) = some (q.2.2.1, b)) →
      (∀ q ∈ ψ.yPlusModQueries, q ∈ pQueries) →
      (∀ pe ∈ primeExps, ∀ x ∈ basePos pe.1 pe.2, x ∈ pos pe.1 pe.2) →
      (∀ pe ∈ primeExps, ∀ x ∈ pos pe.1 pe.2, x.Valid pe.2 ∧ (x ∉ basePos pe.1 pe.2 → x.exp ≤ pe.2)) →
      (∀ pe ∈ primeExps, ∀ z ∈ forb pe.1 pe.2, z.Valid pe.2 ∧ z.exp ≤ pe.2) →
      (∀ pe ∈ primeExps, ∀ x ∈ pos pe.1 pe.2, x.stepOff ≠ 0 → IsDiscreteAt (x.sub.eval Hs)) →
      (∀ pe ∈ primeExps, ∀ z ∈ forb pe.1 pe.2, z.stepOff ≠ 0 → IsDiscreteAt (z.sub.eval Hs)) →
      (∀ y : G, P_geom y →
        ∀ c ∈ ψ.yCenters, (cfg.zeroMode c).Holds xs Hs (y - c.eval xs) ∧
          ∀ H0 posB K', cfg.zeroMode c = .atJumpWide H0 posB K' → K ≤ K') →
      (∀ y : G, P_geom y → ∀ pe ∈ primeExps, ∀ x ∈ basePos pe.1 pe.2, x.Holds pe.1 pe.2 xs Hs y) →
      (∀ (P : ℕ → ℕ → G → Prop),
        (∀ pe ∈ primeExps, ∀ x y : G, (∃ g : G, x - y = (pe.1 ^ pe.2) • g) → (P pe.1 pe.2 x ↔ P pe.1 pe.2 y)) →
        (∀ pe ∈ primeExps, ∃ y_p : G,
          (∀ x ∈ basePos pe.1 pe.2, x.Holds pe.1 pe.2 xs Hs y_p) ∧ P pe.1 pe.2 y_p) →
        ∃ y : G, P_geom y ∧ ∀ pe ∈ primeExps, P pe.1 pe.2 y) →
      ((solveCongrSys primeExps pQueries rem ψ cfg pos forb).Realize xs Hs ↔
        ∃ y : G, P_geom y ∧
          (∀ pe ∈ primeExps, (∀ x ∈ pos pe.1 pe.2, x.Holds pe.1 pe.2 xs Hs y) ∧
            (∀ z ∈ forb pe.1 pe.2, ¬ z.Holds pe.1 pe.2 xs Hs y)) ∧
          ψ.Realize (Fin.cons y xs) Hs)
  | _, [], Hs, ψ, cfg, basePos, pos, forb =>
    fun hqf hu hp hc hK _ _ hCcov hPcov _ hbase_sub hvp hvf hdp hdf hZ hbase hcombine => by
      simp only [solveCongrSys, OAGForm.realize_and, OAGForm.realize_bigAnd]
      constructor
      · rintro ⟨hrew, hall⟩
        let P : ℕ → ℕ → G → Prop := fun p E y =>
          (∀ x ∈ pos p E, x ∉ basePos p E → x.Holds p E xs Hs y) ∧
          (∀ z ∈ forb p E, ¬ z.Holds p E xs Hs y)
        have hPinv : ∀ pe ∈ primeExps, ∀ x y : G,
            (∃ g : G, x - y = (pe.1 ^ pe.2) • g) → (P pe.1 pe.2 x ↔ P pe.1 pe.2 y) := by
          intro pe hpe x y hxy
          dsimp only [P]
          constructor
          · rintro ⟨hpx, hfx⟩
            exact ⟨fun it hit hnot => (RawCongrItem.holds_invariant xs Hs it ((hvp pe hpe it hit).2 hnot) hxy).1 (hpx it hit hnot),
                   fun it hit hmem => hfx it hit ((RawCongrItem.holds_invariant xs Hs it (hvf pe hpe it hit).2 hxy).2 hmem)⟩
          · rintro ⟨hpy, hfy⟩
            exact ⟨fun it hit hnot => (RawCongrItem.holds_invariant xs Hs it ((hvp pe hpe it hit).2 hnot) hxy).2 (hpy it hit hnot),
                   fun it hit hmem => hfy it hit ((RawCongrItem.holds_invariant xs Hs it (hvf pe hpe it hit).2 hxy).1 hmem)⟩
        have hPex : ∀ pe ∈ primeExps, ∃ y_p : G,
            (∀ x ∈ basePos pe.1 pe.2, x.Holds pe.1 pe.2 xs Hs y_p) ∧ P pe.1 pe.2 y_p := by
          intro pe hpe
          have h2c := hall (twoChainCongrUnsorted pe.1 pe.2 (pos pe.1 pe.2) (forb pe.1 pe.2))
            (List.mem_map.2 ⟨pe, hpe, rfl⟩)
          rw [realize_twoChainCongrUnsorted (hpe_prime pe hpe).1 pe.2 xs Hs _ _
            (fun x hx => (hvp pe hpe x hx).1) (fun z hz => (hvf pe hpe z hz).1)
            (fun z hz => (hvf pe hpe z hz).2) (hdp pe hpe) (hdf pe hpe)] at h2c
          obtain ⟨yp, hyp_pos, hyp_forb⟩ := h2c
          exact ⟨yp, fun x hx => hyp_pos x (hbase_sub pe hpe x hx),
            fun x hx _ => hyp_pos x hx, hyp_forb⟩
        obtain ⟨y, hy_geom, hy_P⟩ := hcombine P hPinv hPex
        have hy_pf : ∀ pe ∈ primeExps, (∀ x ∈ pos pe.1 pe.2, x.Holds pe.1 pe.2 xs Hs y) ∧
            (∀ z ∈ forb pe.1 pe.2, ¬ z.Holds pe.1 pe.2 xs Hs y) := by
          intro pe hpe
          refine ⟨fun x hx => ?_, (hy_P pe hpe).2⟩
          by_cases hb : x ∈ basePos pe.1 pe.2
          · exact hbase y hy_geom pe hpe x hb
          · exact (hy_P pe hpe).1 x hx hb
        have hcfg : cfg.Holds K y xs Hs ψ := by
          refine ⟨hZ y hy_geom, fun q hq => ?_, fun q hq => ?_⟩
          · exact (hCcov q hq).resolve_left (by simp) y hy_pf
          · exact (hPcov q hq).resolve_left (by simp)
        exact ⟨y, hy_geom, hy_pf, (realize_rewriteY ψ cfg K y xs Hs hqf hu hp hc hK hcfg).1 hrew⟩
      · rintro ⟨y, hy_geom, hy_pf, hψ⟩
        have hcfg : cfg.Holds K y xs Hs ψ := by
          refine ⟨hZ y hy_geom, fun q hq => ?_, fun q hq => ?_⟩
          · exact (hCcov q hq).resolve_left (by simp) y hy_pf
          · exact (hPcov q hq).resolve_left (by simp)
        refine ⟨(realize_rewriteY ψ cfg K y xs Hs hqf hu hp hc hK hcfg).2 hψ, fun χ hχ => ?_⟩
        obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hχ
        rw [realize_twoChainCongrUnsorted (hpe_prime pe hpe).1 pe.2 xs Hs _ _
          (fun x hx => (hvp pe hpe x hx).1) (fun z hz => (hvf pe hpe z hz).1)
          (fun z hz => (hvf pe hpe z hz).2) (hdp pe hpe) (hdf pe hpe)]
        exact ⟨y, (hy_pf pe hpe).1, (hy_pf pe hpe).2⟩
  | m, (a, p, e) :: tl, Hs, ψ, cfg, basePos, pos, forb =>
    fun hqf hu hp hc hK hnodup hrem hCcov hPcov hpQsub hbase_sub hvp hvf hdp hdf hZ hbase hcombine => by
      classical
      have hnodup_tl : tl.Nodup := (List.nodup_cons.1 hnodup).2
      have ha_not_tl : (a, p, e) ∉ tl := (List.nodup_cons.1 hnodup).1
      obtain ⟨he1, E0, hE0_mem, he_le_E0⟩ := hrem (a, p, e) (by simp)
      have hp_prime : p.Prime := (hpe_prime (p, E0) hE0_mem).1
      have hrem_tl : ∀ q ∈ tl, 1 ≤ q.2.2 ∧ ∃ E, (q.2.1, E) ∈ primeExps ∧ q.2.2 ≤ E :=
        fun q hq => hrem q (by simp [hq])
      -- Helper: any `(p, E) ∈ primeExps` has `E = E0`.
      have hE_eq : ∀ pe ∈ primeExps, pe.1 = p → pe.2 = E0 :=
        fun pe hpe heq => pairwise_snd_eq_of_fst_eq hpe_nodup hpe hE0_mem heq
      simp only [solveCongrSys, OAGForm.realize_or, OAGForm.Realize, OAGForm.realize_and,
        OAGForm.realize_not, OAGForm.realize_bigOr]
      let cfgDiv : RewriteCfg n m :=
        { zeroMode := cfg.zeroMode
          congrChoice := fun a' p' e' =>
            if a' = a ∧ p' = p ∧ e' = e then .div else cfg.congrChoice a' p' e' }
      let posDiv : ℕ → ℕ → List (RawCongrItem n m) := fun p' E' =>
        if p' = p then
          { sub := .bot, plusK := none, exp := e, center := a, stepOff := 0 } :: pos p' E'
        else pos p' E'
      -- Apply IH to `branchDiv`:
      have hDiv_iff : (solveCongrSys primeExps pQueries tl ψ cfgDiv posDiv forb).Realize xs Hs ↔
          ∃ y : G, P_geom y ∧
            (∀ pe ∈ primeExps, (∀ x ∈ posDiv pe.1 pe.2, x.Holds pe.1 pe.2 xs Hs y) ∧
              (∀ z ∈ forb pe.1 pe.2, ¬ z.Holds pe.1 pe.2 xs Hs y)) ∧
            ψ.Realize (Fin.cons y xs) Hs := by
        apply realize_solveCongrSys primeExps pQueries hpe_prime hpe_nodup hpQ_valid K xs P_geom
          tl Hs ψ cfgDiv basePos posDiv forb hqf hu hp hc hK hnodup_tl hrem_tl
        · intro q hq
          rcases hCcov q hq with hmem | hhold
          · rcases List.mem_cons.1 hmem with rfl | htl
            · right; intro y hy
              have hdiv_item := (hy (p, E0) hE0_mem).1
                { sub := .bot, plusK := none, exp := e, center := a, stepOff := 0 } (by simp [posDiv])
              simp only [cfgDiv, ↓reduceIte, CongrChoice.Holds]
              unfold RawCongrItem.Holds at hdiv_item
              simp only [he_le_E0, ↓reduceIte, SubTerm.eval] at hdiv_item
              have hbot : (⊥ : CSub G).toAddSubgroup = ⊥ := rfl
              rw [hbot, bot_sup_eq] at hdiv_item
              obtain ⟨g, hg⟩ := hdiv_item
              exact ⟨g, hg⟩
            · left; exact htl
          · right; intro y hy
            by_cases hqa : q.1 = a ∧ q.2.1 = p ∧ q.2.2 = e
            · rcases hqa with ⟨h1, h2, h3⟩
              have hdiv_item := (hy (p, E0) hE0_mem).1
                { sub := .bot, plusK := none, exp := e, center := a, stepOff := 0 } (by simp [posDiv])
              simp only [cfgDiv, h1, h2, h3, and_self, ↓reduceIte, CongrChoice.Holds]
              unfold RawCongrItem.Holds at hdiv_item
              simp only [he_le_E0, ↓reduceIte, SubTerm.eval] at hdiv_item
              have hbot : (⊥ : CSub G).toAddSubgroup = ⊥ := rfl
              rw [hbot, bot_sup_eq] at hdiv_item
              obtain ⟨g, hg⟩ := hdiv_item
              exact ⟨g, hg⟩
            · simp only [cfgDiv, hqa, ↓reduceIte]
              apply hhold y
              intro pe hpe
              refine ⟨fun x hx => (hy pe hpe).1 x ?_, (hy pe hpe).2⟩
              dsimp only [posDiv]; split_ifs <;> simp [hx]
        · intro q hq
          rcases hPcov q hq with hmem | hhold
          · rcases List.mem_cons.1 hmem with heq | htl
            · right; intro S r pbs hnd
              have h1 : q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e := by
                injection heq with h1 h2; injection h2 with h2 h3; exact ⟨h1, h2, h3⟩
              simp [cfgDiv, h1] at hnd
            · left; exact htl
          · right; intro S r pbs hnd
            by_cases hqa : q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e
            · simp [cfgDiv, hqa] at hnd
            · simp only [cfgDiv, hqa, ↓reduceIte] at hnd
              exact hhold S r pbs hnd
        · exact hpQsub
        · intro pe hpe x hx
          dsimp only [posDiv]; split_ifs <;> simp [hbase_sub pe hpe x hx]
        · intro pe hpe x hx
          dsimp only [posDiv] at hx
          split_ifs at hx with hpp
          · rcases List.mem_cons.1 hx with rfl | hx'
            · have heE : e ≤ pe.2 := by rw [hE_eq pe hpe hpp]; exact he_le_E0
              exact ⟨⟨he1, Nat.le_succ_of_le heE, trivial⟩, fun _ => heE⟩
            · exact hvp pe hpe x hx'
          · exact hvp pe hpe x hx
        · exact hvf
        · intro pe hpe x hx hne
          dsimp only [posDiv] at hx
          split_ifs at hx with hpp
          · rcases List.mem_cons.1 hx with rfl | hx'
            · exact absurd rfl hne
            · exact hdp pe hpe x hx' hne
          · exact hdp pe hpe x hx hne
        · exact hdf
        · exact hZ
        · exact hbase
        · exact hcombine
      -- Now prove the main iff by combining `branchDiv` and `nonDiv`:
      let ks : List ℕ :=
        ((pQueries.filter fun q => decide (q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e)).map fun q => q.2.2.1).eraseDups
      have hks_valid : ∀ k ∈ ks, e ≤ k ∧ k ≤ E0 := by
        intro k hk
        have hk' := List.mem_eraseDups.1 hk
        obtain ⟨q, hq_f, rfl⟩ := List.mem_map.1 hk'
        obtain ⟨hq_mem, hq_dec⟩ := List.mem_filter.1 hq_f
        have hq_eq : q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e := of_decide_eq_true hq_dec
        obtain ⟨_, hek, E', hE'_mem, hkE'⟩ := hpQ_valid q hq_mem
        rw [hq_eq.2.2] at hek
        have hE'_eq : E' = E0 := hE_eq (q.2.1, E') hE'_mem hq_eq.2.1
        omega
      -- Helper to invoke IH on any `nonDiv` branch `(S, r, extraPos, pbs)`:
      have hND_iff : ∀ (S : CSub G) (r : ℕ) (extraPos : List (RawCongrItem n (m + 1)))
          (pbs : List (ℕ × Bool)) (hpbs : pbs.map Prod.fst = ks)
          (hextra_valid : ∀ x ∈ extraPos, x.Valid E0 ∧ x.exp ≤ E0 ∧ (x.stepOff ≠ 0 → IsDiscreteAt (x.sub.eval (Fin.cons S Hs))))
          (hextra_disc : IsDiscreteAt S → 1 ≤ r ∧ r < p ^ e ∧
            ∀ y : G, (∀ x ∈ extraPos, x.Holds p E0 xs (Fin.cons S Hs) y) →
              ∃ step0, IsStep S step0 ∧ ∃ h ∈ S, ∃ g : G, y - a.eval xs - (r : ℤ) • step0 = h + (p ^ e) • g),
          let ψ' := ψ.shiftS
          let cfg' := cfg.shiftS
          let pos' : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
            (pos p' E').map RawCongrItem.shiftS
          let forb' : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
            (forb p' E').map RawCongrItem.shiftS
          let cfgND : RewriteCfg n (m + 1) :=
            { zeroMode := cfg'.zeroMode
              congrChoice := fun a' p' e' =>
                if a' = a ∧ p' = p ∧ e' = e then .nonDiv (.var 0) r pbs else cfg'.congrChoice a' p' e' }
          let plusPos : List (RawCongrItem n (m + 1)) :=
            pbs.filterMap fun kb =>
              if kb.2 then some { sub := .var 0, plusK := some kb.1, exp := e, center := a, stepOff := 0 }
              else none
          let plusForb : List (RawCongrItem n (m + 1)) :=
            pbs.filterMap fun kb =>
              if !kb.2 then some { sub := .var 0, plusK := some kb.1, exp := e, center := a, stepOff := 0 }
              else none
          let posND : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
            if p' = p then
              { sub := .var 0, plusK := some e, exp := e, center := a, stepOff := 0 } ::
                (extraPos ++ plusPos ++ pos' p' E')
            else pos' p' E'
          let forbND : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
            if p' = p then
              { sub := .var 0, plusK := none, exp := e, center := a, stepOff := 0 } ::
                (plusForb ++ forb' p' E')
            else forb' p' E'
          (solveCongrSys primeExps pQueries tl ψ' cfgND posND forbND).Realize xs (Fin.cons S Hs) ↔
          ∃ y : G, P_geom y ∧
            (∀ pe ∈ primeExps, (∀ x ∈ posND pe.1 pe.2, x.Holds pe.1 pe.2 xs (Fin.cons S Hs) y) ∧
              (∀ z ∈ forbND pe.1 pe.2, ¬ z.Holds pe.1 pe.2 xs (Fin.cons S Hs) y)) ∧
            ψ.Realize (Fin.cons y xs) Hs := by
        intro S r extraPos pbs hpbs hextra_valid hextra_disc
        intro ψ' cfg' pos' forb' cfgND plusPos plusForb posND forbND
        let basePos' : ℕ → ℕ → List (RawCongrItem n (m + 1)) := fun p' E' =>
          (basePos p' E').map RawCongrItem.shiftS
        have hih := realize_solveCongrSys primeExps pQueries hpe_prime hpe_nodup hpQ_valid K xs P_geom
          tl (Fin.cons S Hs) ψ' cfgND basePos' posND forbND
          (by dsimp only [ψ']; rw [OAGForm.shiftS, OAGForm.isGroupQF_shiftSAt]; exact hqf)
          (by dsimp only [ψ']; rw [OAGForm.shiftS, OAGForm.headUnit_shiftSAt]; exact hu)
          (by dsimp only [ψ']; rw [OAGForm.shiftS, OAGForm.primesValid_shiftSAt]; exact hp)
          (by dsimp only [ψ']; rw [OAGForm.shiftS, OAGForm.congrPlusModValid_shiftSAt]; exact hc)
          (by dsimp only [ψ']; rw [OAGForm.shiftS, OAGForm.yMaxStep_shiftSAt]; exact hK)
          hnodup_tl hrem_tl
          -- hCcov':
          (by
            intro q hq
            dsimp only [ψ'] at hq; rw [OAGForm.shiftS, OAGForm.yCongrQueries_shiftSAt] at hq
            have hND_holds : ∀ y : G,
                (∀ pe ∈ primeExps, (∀ x ∈ posND pe.1 pe.2, x.Holds pe.1 pe.2 xs (Fin.cons S Hs) y) ∧
                  (∀ z ∈ forbND pe.1 pe.2, ¬ z.Holds pe.1 pe.2 xs (Fin.cons S Hs) y)) →
                (CongrChoice.nonDiv (.var 0) r pbs).Holds (Fin.cons S Hs) (y - a.eval xs) p e := by
              intro y hy
              have hnot_it := (hy (p, E0) hE0_mem).2
                { sub := .var 0, plusK := none, exp := e, center := a, stepOff := 0 } (by simp [forbND])
              have hplus_it := (hy (p, E0) hE0_mem).1
                { sub := .var 0, plusK := some e, exp := e, center := a, stepOff := 0 } (by simp [posND])
              unfold RawCongrItem.Holds at hnot_it hplus_it
              simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero] at hnot_it hplus_it
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro ⟨h, hh, g, heq⟩
                apply hnot_it
                rw [AddSubgroup.mem_sup]
                exact ⟨h, hh, (p ^ e) • g, ⟨g, rfl⟩, heq.symm⟩
              · intro H' hH'
                rw [AddSubgroup.mem_sup] at hplus_it
                obtain ⟨w, hw, z, ⟨g1, rfl⟩, heq⟩ := hplus_it
                obtain ⟨h, hh, g2, hwg⟩ := (mem_PlusSub_of_pos he1).1 hw H' hH'
                exact ⟨h, hh, g2 + g1, by rw [← heq, hwg, smul_add]; abel⟩
              · intro hdiscS
                obtain ⟨hr1, hrlt, hstep_fn⟩ := hextra_disc hdiscS
                refine ⟨hr1, hrlt, hstep_fn y fun x hx => (hy (p, E0) hE0_mem).1 x ?_⟩
                simp [posND, hx]
              · intro k b hfind
                obtain ⟨hkb_mem, _⟩ := mem_of_find?_eq_some hfind
                have hk_in : k ∈ ks := by rw [← hpbs]; exact List.mem_map.2 ⟨(k, b), hkb_mem, rfl⟩
                have hk1 : 1 ≤ k := le_trans he1 (hks_valid k hk_in).1
                cases b
                · simp only [Bool.false_eq_true, false_iff]
                  intro ⟨w, hw, g, heq⟩
                  have hforb_k := (hy (p, E0) hE0_mem).2
                    { sub := .var 0, plusK := some k, exp := e, center := a, stepOff := 0 }
                    (by
                      simp only [forbND, plusForb, ↓reduceIte, List.mem_cons, List.mem_append, List.mem_filterMap]
                      right; left; exact ⟨(k, false), hkb_mem, by simp⟩)
                  apply hforb_k
                  unfold RawCongrItem.Holds
                  simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero]
                  rw [AddSubgroup.mem_sup]
                  exact ⟨w, (mem_PlusSub_of_pos hk1).2 hw, (p ^ e) • g, ⟨g, rfl⟩, heq.symm⟩
                · simp only [true_iff]
                  have hpos_k := (hy (p, E0) hE0_mem).1
                    { sub := .var 0, plusK := some k, exp := e, center := a, stepOff := 0 }
                    (by
                      simp only [posND, plusPos, ↓reduceIte, List.mem_cons, List.mem_append, List.mem_filterMap]
                      right; left; right; exact ⟨(k, true), hkb_mem, by simp⟩)
                  unfold RawCongrItem.Holds at hpos_k
                  simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero] at hpos_k
                  rw [AddSubgroup.mem_sup] at hpos_k
                  obtain ⟨w, hw, z, ⟨g, rfl⟩, heq⟩ := hpos_k
                  exact ⟨w, (mem_PlusSub_of_pos hk1).1 hw, g, heq.symm⟩
            rcases hCcov q hq with hmem | hhold
            · rcases List.mem_cons.1 hmem with rfl | htl
              · right; intro y hy
                simp only [cfgND, ↓reduceIte]
                exact hND_holds y hy
              · left; exact htl
            · right; intro y hy
              by_cases hqa : q.1 = a ∧ q.2.1 = p ∧ q.2.2 = e
              · rcases hqa with ⟨h1, h2, h3⟩
                simp only [cfgND, h1, h2, h3, and_self, ↓reduceIte]
                exact hND_holds y hy
              · simp only [cfgND, hqa, ↓reduceIte, cfg', RewriteCfg.shiftS]
                rw [CongrChoice.holds_shiftS]
                apply hhold y
                intro pe hpe
                refine ⟨fun x hx => ?_, fun z hz => ?_⟩
                · have h1 := (hy pe hpe).1 x.shiftS (by
                    dsimp only [posND, pos']; split_ifs <;> simp [List.mem_map.2 ⟨x, hx, rfl⟩])
                  rwa [RawCongrItem.holds_shiftS] at h1
                · have h1 := (hy pe hpe).2 z.shiftS (by
                    dsimp only [forbND, forb']; split_ifs <;> simp [List.mem_map.2 ⟨z, hz, rfl⟩])
                  rwa [RawCongrItem.holds_shiftS] at h1)
          -- hPcov':
          (by
            intro q hq
            dsimp only [ψ'] at hq; rw [OAGForm.shiftS, OAGForm.yPlusModQueries_shiftSAt] at hq
            rcases hPcov q hq with hmem | hhold
            · rcases List.mem_cons.1 hmem with heq | htl
              · right; intro S' r' pbs' hnd
                have h1 : q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e := by
                  injection heq with h1 h2; injection h2 with h2 h3; exact ⟨h1, h2, h3⟩
                simp only [cfgND, h1, and_self, ↓reduceIte] at hnd
                injection hnd with _ _ hpbs_eq
                subst hpbs_eq
                have hk_in : q.2.2.1 ∈ ks := by
                  rw [List.mem_eraseDups]
                  exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hpQsub q hq, decide_eq_true h1⟩, rfl⟩
                exact find?_allBoolAssigns_some hpbs hk_in
              · left; exact htl
            · right; intro S' r' pbs' hnd
              by_cases hqa : q.1 = a ∧ q.2.1 = p ∧ q.2.2.2 = e
              · simp only [cfgND, hqa, and_self, ↓reduceIte] at hnd
                injection hnd with _ _ hpbs_eq
                subst hpbs_eq
                have hk_in : q.2.2.1 ∈ ks := by
                  rw [List.mem_eraseDups]
                  exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hpQsub q hq, decide_eq_true hqa⟩, rfl⟩
                exact find?_allBoolAssigns_some hpbs hk_in
              · simp only [cfgND, hqa, ↓reduceIte, cfg', RewriteCfg.shiftS] at hnd
                cases hcc0 : cfg.congrChoice q.1 q.2.1 q.2.2.2 with
                | div => simp [hcc0, CongrChoice.shiftS] at hnd
                | nonDiv S0 r0 pbs0 =>
                  simp only [hcc0, CongrChoice.shiftS] at hnd
                  injection hnd with _ _ hpbs0
                  subst hpbs0
                  exact hhold S0 r0 pbs0 hcc0)
          (by
            intro q hq
            dsimp only [ψ'] at hq; rw [OAGForm.shiftS, OAGForm.yPlusModQueries_shiftSAt] at hq
            exact hpQsub q hq)
          -- hbase_sub':
          (by
            intro pe hpe x hx
            obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
            dsimp only [posND, pos']; split_ifs <;> simp [List.mem_map.2 ⟨x0, hbase_sub pe hpe x0 hx0, rfl⟩])
          -- hvp':
          (by
            intro pe hpe x hx
            dsimp only [posND, pos'] at hx
            split_ifs at hx with hpp
            · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp
              rcases List.mem_cons.1 hx with rfl | hx1
              · rw [hEeq]; exact ⟨⟨he1, Nat.le_succ_of_le he_le_E0, he1, he_le_E0, le_refl e, rfl⟩, fun _ => he_le_E0⟩
              · rcases List.mem_append.1 hx1 with hx2 | hx_old
                · rcases List.mem_append.1 hx2 with hx_ext | hx_pl
                  · rw [hEeq]; exact ⟨(hextra_valid x hx_ext).1, fun _ => (hextra_valid x hx_ext).2.1⟩
                  · obtain ⟨kb, hkb_mem, hkb_eq⟩ := List.mem_filterMap.1 hx_pl
                    split_ifs at hkb_eq with hkb2
                    · injection hkb_eq with hkb_eq'; subst hkb_eq'
                      have hk_in : kb.1 ∈ ks := by rw [← hpbs]; exact List.mem_map.2 ⟨kb, hkb_mem, rfl⟩
                      obtain ⟨hek, hkE0⟩ := hks_valid kb.1 hk_in
                      rw [hEeq]; exact ⟨⟨he1, Nat.le_succ_of_le he_le_E0, le_trans he1 hek, hkE0, hek, rfl⟩, fun _ => he_le_E0⟩
                · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx_old
                  exact ⟨(RawCongrItem.valid_shiftS _ _).2 (hvp pe hpe x0 hx0).1,
                    fun hnot => (hvp pe hpe x0 hx0).2 (fun hb => hnot (List.mem_map.2 ⟨x0, hb, rfl⟩))⟩
            · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
              exact ⟨(RawCongrItem.valid_shiftS _ _).2 (hvp pe hpe x0 hx0).1,
                fun hnot => (hvp pe hpe x0 hx0).2 (fun hb => hnot (List.mem_map.2 ⟨x0, hb, rfl⟩))⟩)
          -- hvf':
          (by
            intro pe hpe z hz
            dsimp only [forbND, forb'] at hz
            split_ifs at hz with hpp
            · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp
              rcases List.mem_cons.1 hz with rfl | hz1
              · rw [hEeq]; exact ⟨⟨he1, Nat.le_succ_of_le he_le_E0, trivial⟩, he_le_E0⟩
              · rcases List.mem_append.1 hz1 with hz_pl | hz_old
                · obtain ⟨kb, hkb_mem, hkb_eq⟩ := List.mem_filterMap.1 hz_pl
                  split_ifs at hkb_eq with hkb2
                  · injection hkb_eq with hkb_eq'; subst hkb_eq'
                    have hk_in : kb.1 ∈ ks := by rw [← hpbs]; exact List.mem_map.2 ⟨kb, hkb_mem, rfl⟩
                    obtain ⟨hek, hkE0⟩ := hks_valid kb.1 hk_in
                    rw [hEeq]; exact ⟨⟨he1, Nat.le_succ_of_le he_le_E0, le_trans he1 hek, hkE0, hek, rfl⟩, he_le_E0⟩
                · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz_old
                  exact ⟨(RawCongrItem.valid_shiftS _ _).2 (hvf pe hpe z0 hz0).1, (hvf pe hpe z0 hz0).2⟩
            · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
              exact ⟨(RawCongrItem.valid_shiftS _ _).2 (hvf pe hpe z0 hz0).1, (hvf pe hpe z0 hz0).2⟩)
          -- hdp':
          (by
            intro pe hpe x hx hne
            dsimp only [posND, pos'] at hx
            split_ifs at hx with hpp
            · rcases List.mem_cons.1 hx with rfl | hx1
              · exact absurd rfl hne
              · rcases List.mem_append.1 hx1 with hx2 | hx_old
                · rcases List.mem_append.1 hx2 with hx_ext | hx_pl
                  · exact (hextra_valid x hx_ext).2.2 hne
                  · obtain ⟨kb, _, hkb_eq⟩ := List.mem_filterMap.1 hx_pl
                    split_ifs at hkb_eq
                    · injection hkb_eq with hkb_eq'; subst hkb_eq'; exact absurd rfl hne
                · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx_old
                  simpa [RawCongrItem.shiftS] using hdp pe hpe x0 hx0 hne
            · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
              simpa [RawCongrItem.shiftS] using hdp pe hpe x0 hx0 hne)
          -- hdf':
          (by
            intro pe hpe z hz hne
            dsimp only [forbND, forb'] at hz
            split_ifs at hz with hpp
            · rcases List.mem_cons.1 hz with rfl | hz1
              · exact absurd rfl hne
              · rcases List.mem_append.1 hz1 with hz_pl | hz_old
                · obtain ⟨kb, _, hkb_eq⟩ := List.mem_filterMap.1 hz_pl
                  split_ifs at hkb_eq
                  · injection hkb_eq with hkb_eq'; subst hkb_eq'; exact absurd rfl hne
                · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz_old
                  simpa [RawCongrItem.shiftS] using hdf pe hpe z0 hz0 hne
            · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
              simpa [RawCongrItem.shiftS] using hdf pe hpe z0 hz0 hne)
          -- hZ':
          (by
            intro y hy c hc
            dsimp only [ψ'] at hc; rw [OAGForm.shiftS, OAGForm.yCenters_shiftSAt] at hc
            obtain ⟨h1, h2⟩ := hZ y hy c hc
            refine ⟨(ZeroMode.holds_shiftS xs S Hs _ _).2 h1, ?_⟩
            intro H0 posB K' heq
            cases hm : cfg.zeroMode c with
            | equivFree _ => simp [cfgND, cfg', RewriteCfg.shiftS, ZeroMode.shiftS, hm] at heq
            | atJumpExact _ _ => simp [cfgND, cfg', RewriteCfg.shiftS, ZeroMode.shiftS, hm] at heq
            | atJumpWide H0' posB' K'' =>
              simp only [cfgND, cfg', RewriteCfg.shiftS, ZeroMode.shiftS, hm] at heq
              injection heq with _ _ hKeq
              subst hKeq
              exact h2 H0' posB' K'' hm)
          -- hbase':
          (by
            intro y hy pe hpe x hx
            obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
            rw [RawCongrItem.holds_shiftS]
            exact hbase y hy pe hpe x0 hx0)
          -- hcombine':
          (by
            intro P hPinv hPex
            refine hcombine P hPinv fun pe hpe => ?_
            obtain ⟨yp, hyp_b, hyp_P⟩ := hPex pe hpe
            refine ⟨yp, fun x0 hx0 => ?_, hyp_P⟩
            have h1 := hyp_b x0.shiftS (List.mem_map.2 ⟨x0, hx0, rfl⟩)
            rwa [RawCongrItem.holds_shiftS] at h1)
        simpa only [ψ', OAGForm.realize_shiftS] using hih
      -- Now prove the outer `↔`:
      constructor
      · rintro (hdiv | ⟨S, _, hnd_dense | hnd_disc⟩)
        · obtain ⟨y, hy_geom, hy_pf, hψ⟩ := hDiv_iff.1 hdiv
          refine ⟨y, hy_geom, fun pe hpe => ⟨fun x hx => (hy_pf pe hpe).1 x ?_, (hy_pf pe hpe).2⟩, hψ⟩
          dsimp only [posDiv]; split_ifs <;> simp [hx]
        · rcases hnd_dense with ⟨hnot_disc, χ, hχ, hχ_real⟩
          obtain ⟨pbs, hpbs_mem, rfl⟩ := List.mem_map.1 hχ
          have hpbs := (mem_allBoolAssigns_iff ks pbs).1 hpbs_mem
          have hiff := hND_iff S 0 [] pbs hpbs (by simp) (fun h => absurd h hnot_disc)
          obtain ⟨y, hy_geom, hy_pf, hψ⟩ := hiff.1 hχ_real
          refine ⟨y, hy_geom, fun pe hpe => ⟨fun x hx => ?_, fun z hz => ?_⟩, hψ⟩
          · have h1 := (hy_pf pe hpe).1 x.shiftS (by
              dsimp only; split_ifs <;> simp [List.mem_map.2 ⟨x, hx, rfl⟩])
            rwa [RawCongrItem.holds_shiftS] at h1
          · have h1 := (hy_pf pe hpe).2 z.shiftS (by
              dsimp only; split_ifs <;> simp [List.mem_map.2 ⟨z, hz, rfl⟩])
            rwa [RawCongrItem.holds_shiftS] at h1
        · rcases hnd_disc with ⟨hdiscS, χ1, hχ1, hχ1_real⟩
          obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.1 hχ1
          obtain ⟨r0, hr0_lt, rfl⟩ := List.mem_map.1 hr_mem
          rw [List.mem_range] at hr0_lt
          have hpe_ge2 : 2 ≤ p ^ e := le_trans hp_prime.two_le (Nat.le_self_pow (Nat.ne_of_gt he1) p)
          have hr_lt : r0 + 1 < p ^ e := by omega
          rw [OAGForm.realize_bigOr] at hχ1_real
          obtain ⟨χ2, hχ2, hχ2_real⟩ := hχ1_real
          obtain ⟨pbs, hpbs_mem, rfl⟩ := List.mem_map.1 hχ2
          have hpbs := (mem_allBoolAssigns_iff ks pbs).1 hpbs_mem
          have hiff := hND_iff S (r0 + 1)
            [{ sub := .var 0, plusK := none, exp := e, center := a, stepOff := ((r0 + 1 : ℕ) : ℤ) }]
            pbs hpbs
            (by
              intro x hx; simp only [List.mem_singleton] at hx; subst hx
              exact ⟨⟨he1, Nat.le_succ_of_le he_le_E0, trivial⟩, he_le_E0, fun _ => hdiscS⟩)
            (by
              intro _; refine ⟨by omega, hr_lt, fun y hy => ?_⟩
              have h1 := hy _ (List.mem_singleton_self _)
              dsimp only [RawCongrItem.Holds] at h1
              simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero] at h1
              split_ifs at h1 with hzero
              · omega
              · obtain ⟨step0, hst0, hmem⟩ := h1
                rw [AddSubgroup.mem_sup] at hmem
                obtain ⟨h, hh, _, ⟨g, rfl⟩, heq⟩ := hmem
                exact ⟨step0, hst0, h, hh, g, by rw [heq]; abel⟩)
          obtain ⟨y, hy_geom, hy_pf, hψ⟩ := hiff.1 hχ2_real
          refine ⟨y, hy_geom, fun pe hpe => ⟨fun x hx => ?_, fun z hz => ?_⟩, hψ⟩
          · have h1 := (hy_pf pe hpe).1 x.shiftS (by
              dsimp only; split_ifs <;> simp [List.mem_map.2 ⟨x, hx, rfl⟩])
            rwa [RawCongrItem.holds_shiftS] at h1
          · have h1 := (hy_pf pe hpe).2 z.shiftS (by
              dsimp only; split_ifs <;> simp [List.mem_map.2 ⟨z, hz, rfl⟩])
            rwa [RawCongrItem.holds_shiftS] at h1
      · rintro ⟨y, hy_geom, hy_pf, hψ⟩
        by_cases hdiv : ∃ g : G, y - a.eval xs = (p ^ e) • g
        · left
          rw [hDiv_iff]
          refine ⟨y, hy_geom, fun pe hpe => ⟨fun x hx => ?_, (hy_pf pe hpe).2⟩, hψ⟩
          dsimp only [posDiv] at hx
          split_ifs at hx with hpp
          · rcases List.mem_cons.1 hx with rfl | hx'
            · unfold RawCongrItem.Holds
              have heE : e ≤ pe.2 := by rw [hE_eq pe hpe hpp]; exact he_le_E0
              simp only [heE, ↓reduceIte, SubTerm.eval]
              have hbot : (⊥ : CSub G).toAddSubgroup = ⊥ := rfl
              rw [hpp, hbot, bot_sup_eq]
              obtain ⟨g, hg⟩ := hdiv
              exact ⟨g, hg⟩
            · exact (hy_pf pe hpe).1 x hx'
          · exact (hy_pf pe hpe).1 x hx
        · right
          have hpe_ge2 : 2 ≤ p ^ e := le_trans hp_prime.two_le (Nat.le_self_pow (Nat.ne_of_gt he1) p)
          let S : CSub G := H_n (p ^ e) (y - a.eval xs)
          have hS_not : ¬ ∃ h ∈ S, ∃ g : G, y - a.eval xs = h + (p ^ e) • g := by
            intro ⟨h, hh, g, heq⟩
            have hle : S < S := (mem_add_nsmul_iff_H_n_lt hpe_ge2 hdiv S).1
              ⟨h, hh, g, heq⟩
            exact lt_irrefl S hle
          have hS_plus : ∀ H' : CSub G, S < H' → ∃ h ∈ H', ∃ g : G, y - a.eval xs = h + (p ^ e) • g :=
            fun H' hH' => (mem_add_nsmul_iff_H_n_lt hpe_ge2 hdiv H').2 hH'
          have hS_jump : HasJumpDimAtLeast p S 1 :=
            hasJumpDimAtLeast_of_mem_plusSub_not_mem hp_prime he1 hS_not hS_plus
          -- Build the exact `pbs` for `y` at `S`:
          let pbs : List (ℕ × Bool) := ks.map fun k =>
            (k, decide (∃ w : G, (∀ H' : CSub G, S < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k) • g) ∧
              ∃ g : G, y - a.eval xs = w + (p ^ e) • g))
          have hpbs_map : pbs.map Prod.fst = ks := by
            simp only [pbs, List.map_map, Function.comp_def, List.map_id']
          have hpbs_mem : pbs ∈ allBoolAssigns ks := (mem_allBoolAssigns_iff ks pbs).2 hpbs_map
          have hcommon_holds : ∀ (pe : ℕ × ℕ) (hpe : pe ∈ primeExps),
              (∀ x ∈ (pos pe.1 pe.2).map RawCongrItem.shiftS, x.Holds pe.1 pe.2 xs (Fin.cons S Hs) y) ∧
              (∀ z ∈ (forb pe.1 pe.2).map RawCongrItem.shiftS, ¬ z.Holds pe.1 pe.2 xs (Fin.cons S Hs) y) := by
            intro pe hpe
            refine ⟨fun x hx => ?_, fun z hz => ?_⟩
            · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
              rw [RawCongrItem.holds_shiftS]; exact (hy_pf pe hpe).1 x0 hx0
            · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
              rw [RawCongrItem.holds_shiftS]; exact (hy_pf pe hpe).2 z0 hz0
          have hplus_holds : ∀ (kb : ℕ × Bool), kb ∈ pbs →
              if kb.2 then
                ({ sub := .var 0, plusK := some kb.1, exp := e, center := a, stepOff := 0 } :
                  RawCongrItem n (m + 1)).Holds p E0 xs (Fin.cons S Hs) y
              else
                ¬ ({ sub := .var 0, plusK := some kb.1, exp := e, center := a, stepOff := 0 } :
                  RawCongrItem n (m + 1)).Holds p E0 xs (Fin.cons S Hs) y := by
            intro kb hkb
            obtain ⟨k, hk_in, rfl⟩ := List.mem_map.1 hkb
            have hk1 : 1 ≤ k := le_trans he1 (hks_valid k hk_in).1
            dsimp only
            by_cases hcond : ∃ w : G, (∀ H' : CSub G, S < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k) • g) ∧
                ∃ g : G, y - a.eval xs = w + (p ^ e) • g
            · simp only [decide_eq_true hcond, ↓reduceIte]
              unfold RawCongrItem.Holds; simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero]
              rw [AddSubgroup.mem_sup]
              obtain ⟨w, hw, g, heq⟩ := hcond
              exact ⟨w, (mem_PlusSub_of_pos hk1).2 hw, (p ^ e) • g, ⟨g, rfl⟩, heq.symm⟩
            · simp only [decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte]
              intro hmem
              unfold RawCongrItem.Holds at hmem; simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero] at hmem
              rw [AddSubgroup.mem_sup] at hmem
              obtain ⟨w, hw, _, ⟨g, rfl⟩, heq⟩ := hmem
              exact hcond ⟨w, (mem_PlusSub_of_pos hk1).1 hw, g, heq.symm⟩
          have hS_plus_item : ({ sub := .var 0, plusK := some e, exp := e, center := a, stepOff := 0 } :
              RawCongrItem n (m + 1)).Holds p E0 xs (Fin.cons S Hs) y := by
            unfold RawCongrItem.Holds; simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero]
            exact AddSubgroup.mem_sup_left ((mem_PlusSub_of_pos he1).2 hS_plus)
          have hS_not_item : ¬ ({ sub := .var 0, plusK := none, exp := e, center := a, stepOff := 0 } :
              RawCongrItem n (m + 1)).Holds p E0 xs (Fin.cons S Hs) y := by
            intro hmem
            unfold RawCongrItem.Holds at hmem
            simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero] at hmem
            rw [AddSubgroup.mem_sup] at hmem
            obtain ⟨h, hh, _, ⟨g, rfl⟩, heq⟩ := hmem
            exact hS_not ⟨h, hh, g, heq.symm⟩
          refine ⟨S, hS_jump, ?_⟩
          by_cases hdiscS : IsDiscreteAt S
          · right
            obtain ⟨step0, hstep0⟩ := hdiscS
            obtain ⟨r, hr1, hrlt, h_r, hh_r, g_r, hv_r⟩ :=
              exists_discrete_residue hstep0 (pow_pos hp_prime.pos e) hS_not hS_plus
            refine ⟨⟨step0, hstep0⟩, _, List.mem_map.2 ⟨r, List.mem_map.2 ⟨r - 1,
              List.mem_range.2 (by omega), by omega⟩, rfl⟩, ?_⟩
            rw [OAGForm.realize_bigOr]
            refine ⟨_, List.mem_map.2 ⟨pbs, hpbs_mem, rfl⟩, ?_⟩
            have hiff := hND_iff S r
              [{ sub := .var 0, plusK := none, exp := e, center := a, stepOff := (r : ℤ) }]
              pbs hpbs_map
              (by
                intro x hx; simp only [List.mem_singleton] at hx; subst hx
                exact ⟨⟨he1, Nat.le_succ_of_le he_le_E0, trivial⟩, he_le_E0, fun _ => ⟨step0, hstep0⟩⟩)
              (by
                intro _; refine ⟨hr1, hrlt, fun y' hy' => ?_⟩
                have h1 := hy' _ (List.mem_singleton_self _)
                dsimp only [RawCongrItem.Holds] at h1
                simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero] at h1
                split_ifs at h1 with hzero
                · omega
                · obtain ⟨step', hst', hmem⟩ := h1
                  rw [AddSubgroup.mem_sup] at hmem
                  obtain ⟨h', hh', _, ⟨g', rfl⟩, heq⟩ := hmem
                  exact ⟨step', hst', h', hh', g', by rw [heq]; abel⟩)
            dsimp only at hiff
            rw [hiff]
            refine ⟨y, hy_geom, fun pe hpe => ⟨fun x hx => ?_, fun z hz => ?_⟩, hψ⟩
            · split_ifs at hx with hpp
              · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp
                rcases List.mem_cons.1 hx with rfl | hx1
                · rw [hpp, hEeq]; exact hS_plus_item
                · rcases List.mem_append.1 hx1 with hx2 | hx_old
                  · rcases List.mem_append.1 hx2 with hx_ext | hx_pl
                    · simp only [List.mem_singleton] at hx_ext; subst hx_ext
                      rw [hpp, hEeq]
                      unfold RawCongrItem.Holds
                      simp only [he_le_E0, ↓reduceIte, SubTerm.eval, Fin.cons_zero]
                      have hne : (r : ℤ) ≠ 0 := by omega
                      rw [if_neg hne]
                      refine ⟨step0, hstep0, ?_⟩
                      rw [AddSubgroup.mem_sup]
                      exact ⟨h_r, hh_r, (p ^ e) • g_r, ⟨g_r, rfl⟩, by rw [← hv_r]; abel⟩
                    · obtain ⟨kb, hkb_mem, hkb_eq⟩ := List.mem_filterMap.1 hx_pl
                      split_ifs at hkb_eq with hkb2
                      · injection hkb_eq with hkb_eq'; subst hkb_eq'
                        rw [hpp, hEeq]
                        have := hplus_holds kb hkb_mem; simpa [hkb2] using this
                  · exact (hcommon_holds pe hpe).1 x hx_old
              · exact (hcommon_holds pe hpe).1 x hx
            · split_ifs at hz with hpp
              · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp
                rcases List.mem_cons.1 hz with rfl | hz1
                · rw [hpp, hEeq]; exact hS_not_item
                · rcases List.mem_append.1 hz1 with hz_pl | hz_old
                  · obtain ⟨kb, hkb_mem, hkb_eq⟩ := List.mem_filterMap.1 hz_pl
                    split_ifs at hkb_eq with hkb2
                    · injection hkb_eq with hkb_eq'; subst hkb_eq'
                      rw [hpp, hEeq]
                      have hkb_false : kb.2 = false := by simpa using hkb2
                      have := hplus_holds kb hkb_mem; simpa [hkb_false] using this
                  · exact (hcommon_holds pe hpe).2 z hz_old
              · exact (hcommon_holds pe hpe).2 z hz
          · left
            refine ⟨hdiscS, _, List.mem_map.2 ⟨pbs, hpbs_mem, rfl⟩, ?_⟩
            have hiff := hND_iff S 0 [] pbs hpbs_map (by simp) (fun h => absurd h hdiscS)
            dsimp only at hiff
            rw [hiff]
            refine ⟨y, hy_geom, fun pe hpe => ⟨fun x hx => ?_, fun z hz => ?_⟩, hψ⟩
            · split_ifs at hx with hpp
              · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp
                rcases List.mem_cons.1 hx with rfl | hx1
                · rw [hpp, hEeq]; exact hS_plus_item
                · rcases List.mem_append.1 hx1 with hx2 | hx_old
                  · rcases List.mem_append.1 hx2 with hx_ext | hx_pl
                    · simp at hx_ext
                    · obtain ⟨kb, hkb_mem, hkb_eq⟩ := List.mem_filterMap.1 hx_pl
                      split_ifs at hkb_eq with hkb2
                      · injection hkb_eq with hkb_eq'; subst hkb_eq'
                        rw [hpp, hEeq]
                        have := hplus_holds kb hkb_mem; simpa [hkb2] using this
                  · exact (hcommon_holds pe hpe).1 x hx_old
              · exact (hcommon_holds pe hpe).1 x hx
            · split_ifs at hz with hpp
              · have hEeq : pe.2 = E0 := hE_eq pe hpe hpp
                rcases List.mem_cons.1 hz with rfl | hz1
                · rw [hpp, hEeq]; exact hS_not_item
                · rcases List.mem_append.1 hz1 with hz_pl | hz_old
                  · obtain ⟨kb, hkb_mem, hkb_eq⟩ := List.mem_filterMap.1 hz_pl
                    split_ifs at hkb_eq with hkb2
                    · injection hkb_eq with hkb_eq'; subst hkb_eq'
                      rw [hpp, hEeq]
                      have hkb_false : kb.2 = false := by simpa using hkb2
                      have := hplus_holds kb hkb_mem; simpa [hkb_false] using this
                  · exact (hcommon_holds pe hpe).2 z hz_old
              · exact (hcommon_holds pe hpe).2 z hz

end QE4CongrSys

end FODecide.OrderedAbelianGroups
