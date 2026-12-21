module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsPlus

/-!
# Graded Index Formula, 2-Chain Congruence Formula, and `elimOneG` / `elimAllG`

This file proves the graded index formula for intersections in the 2-chain lattice of `B` and
`p^e • G`, builds the computable syntactic formula `twoChainCongrForm` (using 2-Chain CRT +
Neumann's Covering Theorem + Inclusion–Exclusion), and implements `elimOneG` and `elimAllG`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

section GradedIndex

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Subgroup `p^e • G` as an `AddSubgroup G`. -/
def pPowSub (p e : ℕ) : AddSubgroup G where
  carrier := { v | ∃ g : G, v = (p ^ e) • g }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨g1, rfl⟩ ⟨g2, rfl⟩; exact ⟨g1 + g2, by rw [smul_add]⟩
  neg_mem' := by rintro _ ⟨g, rfl⟩; exact ⟨-g, by rw [smul_neg]⟩

theorem mem_pPowSub {p e : ℕ} {v : G} : v ∈ pPowSub p e ↔ ∃ g : G, v = (p ^ e) • g := Iff.rfl

theorem pPowSub_zero (p : ℕ) : (pPowSub p 0 : AddSubgroup G) = ⊤ := by
  ext v; simp [mem_pPowSub]

theorem pPowSub_anti {p e1 e2 : ℕ} (h : e1 ≤ e2) :
    (pPowSub p e2 : AddSubgroup G) ≤ pPowSub p e1 := by
  rintro v ⟨g, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(p ^ d) • g, by rw [← mul_smul, ← pow_add]⟩

/-- Antitone chain `P : Fin (E + 2) → AddSubgroup G`:
    `P e = p^e • G` for `e ≤ E`, and `P (Fin.last (E + 1)) = ⊥`. -/
def pChain (p E : ℕ) : Fin (E + 2) → AddSubgroup G := fun e =>
  if e.val ≤ E then pPowSub p e.val else ⊥

theorem pChain_anti (p E : ℕ) : Antitone (pChain (G := G) p E) := by
  intro e1 e2 hle
  dsimp only [pChain]
  have hle' : e1.val ≤ e2.val := hle
  by_cases h1 : e1.val ≤ E <;> by_cases h2 : e2.val ≤ E
  · simp only [h1, h2, ↓reduceIte]; exact pPowSub_anti hle'
  · simp only [h1, h2, ↓reduceIte]; exact bot_le
  · omega
  · simp only [h1, h2, ↓reduceIte]; exact le_refl (⊥ : AddSubgroup G)

/-- Second isomorphism theorem for `relIdx`: `relIdx (A ⊔ C) (B ⊔ C) = relIdx A (B ⊔ (A ⊓ C))`
    whenever `B ≤ A`. Even simpler: `relIdx (A ⊔ C) (B ⊔ C) = relIdx A ((B ⊔ C))`! -/
theorem relIdx_sup_eq_left {A B C : AddSubgroup G} (hBA : B ≤ A) :
    relIdx (A ⊔ C) (B ⊔ C) = relIdx A (B ⊔ C) := by
  -- Map `A ⧸ (B ⊔ C) → (A ⊔ C) ⧸ (B ⊔ C)` is a bijection!
  have hA_le : A ≤ A ⊔ C := le_sup_left
  let φ : A ⧸ (B ⊔ C).addSubgroupOf A → (A ⊔ C : AddSubgroup G) ⧸ (B ⊔ C).addSubgroupOf (A ⊔ C) :=
    QuotientAddGroup.lift ((B ⊔ C).addSubgroupOf A)
      ((QuotientAddGroup.mk' ((B ⊔ C).addSubgroupOf (A ⊔ C))).comp (AddSubgroup.inclusion hA_le))
      (fun a ha => (QuotientAddGroup.eq_zero_iff _).2 ha)
  have hbij : Function.Bijective φ := by
    constructor
    · intro q1 q2 heq
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q1
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q2
      have h1 : (⟨u.1, hA_le u.2⟩ : (A ⊔ C : AddSubgroup G)) - ⟨v.1, hA_le v.2⟩ ∈ (B ⊔ C).addSubgroupOf (A ⊔ C) :=
        QuotientAddGroup.eq_iff_sub_mem.1 heq
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact h1
    · intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨a, haA, c, hcC, hx_eq⟩ := mem_sup_iff_exists.1 x.2
      refine ⟨QuotientAddGroup.mk ⟨a, haA⟩, ?_⟩
      change (QuotientAddGroup.mk ⟨a, hA_le haA⟩ : (A ⊔ C : AddSubgroup G) ⧸ (B ⊔ C).addSubgroupOf (A ⊔ C)) =
          QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq_iff_sub_mem]
      change a - (x : G) ∈ B ⊔ C
      have heq : a - (x : G) = -c := by rw [hx_eq]; abel
      rw [heq]
      exact mem_sup_iff_exists.2 ⟨0, B.zero_mem, -c, C.neg_mem hcC, by simp⟩
  have hfin_iff : Finite (A ⧸ (B ⊔ C).addSubgroupOf A) ↔
      Finite ((A ⊔ C : AddSubgroup G) ⧸ (B ⊔ C).addSubgroupOf (A ⊔ C)) :=
    ⟨fun _ => Finite.of_surjective φ hbij.2, fun _ => Finite.of_injective φ hbij.1⟩
  unfold relIdx
  by_cases h1 : Finite (A ⧸ (B ⊔ C).addSubgroupOf A)
  · have h2 : Finite ((A ⊔ C : AddSubgroup G) ⧸ (B ⊔ C).addSubgroupOf (A ⊔ C)) := hfin_iff.1 h1
    simp only [h1, h2, ↓reduceDIte]
    letI : Fintype (A ⧸ (B ⊔ C).addSubgroupOf A) := @Fintype.ofFinite _ h1
    letI : Fintype ((A ⊔ C : AddSubgroup G) ⧸ (B ⊔ C).addSubgroupOf (A ⊔ C)) := @Fintype.ofFinite _ h2
    exact (Fintype.card_of_bijective hbij).symm
  · have h2 : ¬ Finite ((A ⊔ C : AddSubgroup G) ⧸ (B ⊔ C).addSubgroupOf (A ⊔ C)) := fun h => h1 (hfin_iff.2 h)
    simp only [h1, h2, ↓reduceDIte]

/-- If `HasSubDim p A B d` and `¬ HasSubDim p A B (d + 1)` (`A ≤ B`, `p • G ≤ A`), then
    `relIdx B A = p ^ d` (via bijection `(Fin d → Fin p) → B ⧸ A.addSubgroupOf B`). -/
theorem relIdx_eq_pow_of_exact_hasSubDim {p : ℕ} (hp : p.Prime) {A B : AddSubgroup G}
    (hAB : A ≤ B) (hpA : ∀ g : G, p • g ∈ A) {d : ℕ}
    (hdim : HasSubDim p A B d) (hnot : ¬ HasSubDim p A B (d + 1)) :
    relIdx B A = p ^ d := by
  classical
  obtain ⟨f, hfB, hfincongr⟩ := exists_incongr_of_hasSubDim hp hpA hdim
  let φ : (Fin d → Fin p) → B ⧸ A.addSubgroupOf B :=
    fun c => QuotientAddGroup.mk ⟨f c, hfB c⟩
  have hinj : Function.Injective φ := fun c1 c2 heq => by
    by_contra hne
    have h1 : (⟨f c1, hfB c1⟩ : B) - ⟨f c2, hfB c2⟩ ∈ A.addSubgroupOf B :=
      QuotientAddGroup.eq_iff_sub_mem.1 heq
    exact hfincongr c1 c2 hne h1
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    by_contra hno; push Not at hno
    let rs : List G := (Finset.univ : Finset (Fin d → Fin p)).toList.map f
    have hrs_len : rs.length = p ^ d := by
      simp [rs, Finset.length_toList, Fintype.card_fun, Fintype.card_fin]
    have hrsB : ∀ r ∈ rs, r ∈ B := by
      intro r hr; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hr; exact hfB c
    have hpw : rs.Pairwise fun a b => a - b ∉ A := by
      have hndup : (Finset.univ : Finset (Fin d → Fin p)).toList.Nodup := Finset.nodup_toList _
      rw [List.pairwise_map]
      exact (List.pairwise_iff_getElem.2 fun i j hi hj hij =>
        hfincongr _ _ fun heq => by
          have hfin_eq : (⟨i, hi⟩ : Fin _) = ⟨j, hj⟩ :=
            (List.nodup_iff_injective_getElem.1 hndup) heq
          have : i = j := congrArg Fin.val hfin_eq; omega)
    have havoid : ∃ w ∈ B, ∀ r ∈ rs, w - r ∉ A := by
      refine ⟨x.1, x.2, fun r hr hmem => ?_⟩
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hr
      apply hno c
      dsimp only [φ]
      rw [QuotientAddGroup.eq_iff_sub_mem]
      change f c - (x : G) ∈ A
      have := A.neg_mem hmem; simpa using this
    have hdim_m := hasSubDim_of_exists_avoid_sub_cosets hp hAB hpA rs hrsB hpw havoid
    have hmin_le : d + 1 ≤ minDimFor p 1 rs.length := by
      rw [hrs_len]
      have hlt : p ^ d < p ^ (1 * minDimFor p 1 (p ^ d)) :=
        (minDimFor_spec hp.two_le (le_refl 1)).1
      simp only [one_mul] at hlt
      by_contra hlt2; push Not at hlt2
      have hle := Nat.pow_le_pow_right hp.pos (by omega : minDimFor p 1 (p ^ d) ≤ d)
      omega
    exact hnot (hasSubDim_mono hmin_le hdim_m)
  have hfin : Finite (B ⧸ A.addSubgroupOf B) := Finite.of_surjective φ hsurj
  unfold relIdx
  simp only [hfin, ↓reduceDIte]
  letI : Fintype (B ⧸ A.addSubgroupOf B) := @Fintype.ofFinite _ hfin
  have hcard := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Connection between `relIdx B A` and `HasSubDim p A B` when `A ≤ B` and `p • G ≤ A`. -/
theorem relIdx_eq_pow_iff_hasSubDim {p : ℕ} (hp : p.Prime) {A B : AddSubgroup G}
    (hAB : A ≤ B) (hpA : ∀ g : G, p • g ∈ A) (d : ℕ) :
    relIdx B A = p ^ d ↔ HasSubDim p A B d ∧ ¬ HasSubDim p A B (d + 1) := by
  constructor
  · intro hrel
    have hpd_pos : 0 < p ^ d := Nat.pow_pos hp.pos
    have hfin : Finite (B ⧸ A.addSubgroupOf B) := (relIdx_pos_iff_finite B A).1 (by omega)
    letI : Fintype (B ⧸ A.addSubgroupOf B) := @Fintype.ofFinite _ hfin
    have hcard : Fintype.card (B ⧸ A.addSubgroupOf B) = p ^ d := by
      unfold relIdx at hrel; simp only [hfin, ↓reduceDIte] at hrel; exact hrel
    have hnot : ¬ HasSubDim p A B (d + 1) := by
      intro hdim1
      obtain ⟨f, hfB, hfincongr⟩ := exists_incongr_of_hasSubDim hp hpA hdim1
      let g : (Fin (d + 1) → Fin p) → B ⧸ A.addSubgroupOf B :=
        fun c => QuotientAddGroup.mk ⟨f c, hfB c⟩
      have hinj : Function.Injective g := fun c1 c2 heq => by
        by_contra hne
        have h1 : (⟨f c1, hfB c1⟩ : B) - ⟨f c2, hfB c2⟩ ∈ A.addSubgroupOf B :=
          QuotientAddGroup.eq_iff_sub_mem.1 heq
        exact hfincongr c1 c2 hne h1
      have hle := Fintype.card_le_of_injective g hinj
      simp only [Fintype.card_fun, Fintype.card_fin, hcard] at hle
      have hlt : p ^ d < p ^ (d + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self d)
      omega
    refine ⟨?_, hnot⟩
    by_contra hnotd
    have h0 : HasSubDim p A B 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
    have hex_k : ∃ k < d, HasSubDim p A B k ∧ ¬ HasSubDim p A B (k + 1) := by
      suffices ∀ m, HasSubDim p A B m → ¬ HasSubDim p A B d →
          ∃ k, m ≤ k ∧ k < d ∧ HasSubDim p A B k ∧ ¬ HasSubDim p A B (k + 1) by
        obtain ⟨k, _, hlt, hk, hnk⟩ := this 0 h0 hnotd
        exact ⟨k, hlt, hk, hnk⟩
      intro m hm hnd
      induction hdiff : d - m generalizing m with
      | zero => exfalso; exact hnd (hasSubDim_mono (by omega) hm)
      | succ r ih =>
        by_cases hm1 : HasSubDim p A B (m + 1)
        · obtain ⟨k, hmk, hkd, hk, hnk⟩ := ih (m + 1) hm1 (by omega)
          exact ⟨k, by omega, hkd, hk, hnk⟩
        · exact ⟨m, le_refl m, by omega, hm, hm1⟩
    obtain ⟨k, hkd, hk, hnk⟩ := hex_k
    have hrel_k := relIdx_eq_pow_of_exact_hasSubDim hp hAB hpA hk hnk
    have hlt : p ^ k < p ^ d := Nat.pow_lt_pow_right hp.one_lt hkd
    omega
  · rintro ⟨hdim, hnot⟩
    exact relIdx_eq_pow_of_exact_hasSubDim hp hAB hpA hdim hnot

/-- If `HasSubDim p A B d` holds for `d`, then either `relIdx B A = 0` (infinite) or `p^d ≤ relIdx B A`. -/
theorem relIdx_ge_pow_of_hasSubDim {p : ℕ} (hp : p.Prime) {A B : AddSubgroup G}
    (hpA : ∀ g : G, p • g ∈ A) {d : ℕ} (hdim : HasSubDim p A B d) :
    relIdx B A = 0 ∨ p ^ d ≤ relIdx B A := by
  by_cases hfin : Finite (B ⧸ A.addSubgroupOf B)
  · right
    unfold relIdx; simp only [hfin, ↓reduceDIte]
    letI : Fintype (B ⧸ A.addSubgroupOf B) := @Fintype.ofFinite _ hfin
    obtain ⟨f, hfB, hfincongr⟩ := exists_incongr_of_hasSubDim hp hpA hdim
    let g : (Fin d → Fin p) → B ⧸ A.addSubgroupOf B := fun c => QuotientAddGroup.mk ⟨f c, hfB c⟩
    have hinj : Function.Injective g := fun c1 c2 heq => by
      by_contra hne
      have h1 : (⟨f c1, hfB c1⟩ : B) - ⟨f c2, hfB c2⟩ ∈ A.addSubgroupOf B :=
        QuotientAddGroup.eq_iff_sub_mem.1 heq
      exact hfincongr c1 c2 hne h1
    have hle := Fintype.card_le_of_injective g hinj
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  · left
    exact (relIdx_eq_zero_iff_infinite B A).2 (not_finite_iff_infinite.1 hfin)

/-- General multiplicativity of `relIdx` (even when infinite!): if `K ≤ M ≤ N`, then
    `relIdx N K = relIdx N M * relIdx M K`. -/
theorem relIdx_mul_of_le_all {K M N : AddSubgroup G} (hKM : K ≤ M) (hMN : M ≤ N) :
    relIdx N K = relIdx N M * relIdx M K := by
  by_cases hfin : Finite (N ⧸ K.addSubgroupOf N)
  · exact relIdx_mul_of_le hKM hMN hfin
  · have h0 : relIdx N K = 0 := (relIdx_eq_zero_iff_infinite N K).2 (not_finite_iff_infinite.1 hfin)
    rw [h0]
    by_cases hfinNM : Finite (N ⧸ M.addSubgroupOf N)
    · have hinfMK : Infinite (M ⧸ K.addSubgroupOf M) := by
        by_contra hnot; rw [not_infinite_iff_finite] at hnot
        -- Bijection `(N ⧸ M) × (M ⧸ K) → N ⧸ K` shows `Finite (N ⧸ K)`, contradiction!
        have hsurj_M : Function.Surjective (QuotientAddGroup.mk : N → N ⧸ M.addSubgroupOf N) :=
          QuotientAddGroup.mk_surjective
        choose rep hrep using hsurj_M
        let ι : M ⧸ K.addSubgroupOf M → N ⧸ K.addSubgroupOf N :=
          QuotientAddGroup.lift (K.addSubgroupOf M)
            ((QuotientAddGroup.mk' (K.addSubgroupOf N)).comp (AddSubgroup.inclusion hMN))
            (fun a ha => (QuotientAddGroup.eq_zero_iff _).2 ha)
        let f : (N ⧸ M.addSubgroupOf N) × (M ⧸ K.addSubgroupOf M) → (N ⧸ K.addSubgroupOf N) :=
          fun p => QuotientAddGroup.mk (rep p.1) + ι p.2
        have hsurj : Function.Surjective f := fun q => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
          let qM : N ⧸ M.addSubgroupOf N := QuotientAddGroup.mk x
          have hxM : (x : G) - (rep qM : G) ∈ M :=
            (QuotientAddGroup.eq_iff_sub_mem.1 (hrep qM).symm : x - rep qM ∈ M.addSubgroupOf N)
          refine ⟨(qM, QuotientAddGroup.mk ⟨(x : G) - (rep qM : G), hxM⟩), ?_⟩
          change (QuotientAddGroup.mk (rep qM + ⟨(x : G) - (rep qM : G), hMN hxM⟩) : N ⧸ K.addSubgroupOf N) =
              QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq_iff_sub_mem]
          change ((rep qM : G) + ((x : G) - (rep qM : G))) - (x : G) ∈ K
          have : ((rep qM : G) + ((x : G) - (rep qM : G))) - (x : G) = 0 := by abel
          rw [this]; exact K.zero_mem
        exact hfin (Finite.of_surjective f hsurj)
      rw [(relIdx_eq_zero_iff_infinite M K).2 hinfMK, mul_zero]
    · rw [(relIdx_eq_zero_iff_infinite N M).2 (not_finite_iff_infinite.1 hfinNM), zero_mul]

/-- Telescoping `relIdx` along a monotone chain `W : Fin (k + 1) → AddSubgroup G`. -/
theorem relIdx_chain_telescope : ∀ {k : ℕ} (W : Fin (k + 1) → AddSubgroup G),
    Monotone W →
    relIdx (W (Fin.last k)) (W 0) =
    Finset.univ.prod fun i : Fin k => relIdx (W i.succ) (W i.castSucc)
  | 0, W, _ => by
    simp only [Fin.last_zero, Finset.univ_eq_empty, Finset.prod_empty]
    have hsub : Subsingleton (W 0 ⧸ (W 0).addSubgroupOf (W 0)) := ⟨fun a b => by
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
      rw [QuotientAddGroup.eq_iff_sub_mem]; exact (W 0).sub_mem u.2 v.2⟩
    have hfin : Finite (W 0 ⧸ (W 0).addSubgroupOf (W 0)) := inferInstance
    unfold relIdx; simp only [hfin, ↓reduceDIte]
    letI : Fintype (W 0 ⧸ (W 0).addSubgroupOf (W 0)) := @Fintype.ofFinite _ hfin
    have h1 := Fintype.card_le_one_iff_subsingleton.2 hsub
    have h2 : 0 < Fintype.card (W 0 ⧸ (W 0).addSubgroupOf (W 0)) := Fintype.card_pos_iff.2 ⟨0⟩
    omega
  | k + 1, W, hW => by
    rw [Fin.prod_univ_castSucc]
    have hih := relIdx_chain_telescope (fun i : Fin (k + 1) => W i.castSucc)
      (fun i j hij => hW (Fin.castSucc_le_castSucc_iff.2 hij))
    simp_rw [Fin.succ_castSucc]
    rw [← hih]
    have h1 : W 0 ≤ W (Fin.last k).castSucc := hW (Fin.zero_le _)
    have h2 : W (Fin.last k).castSucc ≤ W (Fin.last (k + 1)) := hW (Fin.le_last _)
    rw [relIdx_mul_of_le_all h1 h2, mul_comm]
    rfl

/-- Iterated `divP` property: `p^e • x ∈ B u ↔ x ∈ B (divP^[e] u)`. -/
theorem iter_divP_iff {p M : ℕ} {B : Fin (M + 1) → AddSubgroup G}
    {divP : Fin (M + 1) → Fin (M + 1)}
    (hdivP : ∀ u (x : G), p • x ∈ B u ↔ x ∈ B (divP u)) :
    ∀ e u (x : G), (p ^ e) • x ∈ B u ↔ x ∈ B (divP^[e] u)
  | 0, u, x => by simp
  | e + 1, u, x => by
    rw [pow_succ', mul_smul, hdivP, iter_divP_iff hdivP e (divP u) x, Function.iterate_succ_apply]

/-- Intersection of a list of 2-chain subgroups `B u ⊔ P e`. -/
def interTwoChain {M E : ℕ} (B : Fin (M + 1) → AddSubgroup G) (P : Fin (E + 2) → AddSubgroup G)
    (L : List (Fin (M + 1) × Fin (E + 2))) : AddSubgroup G :=
  L.foldr (fun x acc => (B x.1 ⊔ P x.2) ⊓ acc) ⊤

theorem mem_interTwoChain {M E : ℕ} (B : Fin (M + 1) → AddSubgroup G)
    (P : Fin (E + 2) → AddSubgroup G) (L : List (Fin (M + 1) × Fin (E + 2))) (v : G) :
    v ∈ interTwoChain B P L ↔ ∀ x ∈ L, v ∈ B x.1 ⊔ P x.2 := by
  induction L with
  | nil => simp [interTwoChain]
  | cons a tl ih =>
    simp only [interTwoChain, List.foldr_cons, AddSubgroup.mem_inf, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

/-- Effective `B`-index at exponent `e` for a list `L` of 2-chain constraints. -/
def minDivIdx {M E : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (L : List (Fin (M + 1) × Fin (E + 2))) (e : ℕ) : Fin (M + 1) :=
  L.foldr (fun x acc => if e < x.2.val then min (divP^[e] x.1) acc else acc) (Fin.last M)

theorem minDivIdx_le {M E : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (L : List (Fin (M + 1) × Fin (E + 2))) (e : ℕ) :
    ∀ x ∈ L, e < x.2.val → minDivIdx divP L e ≤ divP^[e] x.1 := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons a tl ih =>
    intro x hx hlt
    simp only [minDivIdx, List.foldr_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · simp only [hlt, ↓reduceIte]; exact min_le_left _ _
    · split_ifs
      · exact le_trans (min_le_right _ _) (ih x htl hlt)
      · exact ih x htl hlt

theorem minDivIdx_eq_mem_or_last {M E : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (L : List (Fin (M + 1) × Fin (E + 2))) (e : ℕ) :
    minDivIdx divP L e = Fin.last M ∨
    ∃ x ∈ L, e < x.2.val ∧ minDivIdx divP L e = divP^[e] x.1 := by
  induction L with
  | nil => left; rfl
  | cons a tl ih =>
    simp only [minDivIdx, List.foldr_cons]
    split_ifs with hlt
    · rcases le_total (divP^[e] a.1) (minDivIdx divP tl e) with hle | hge
      · rw [show List.foldr (fun x acc => if e < x.2.val then min (divP^[e] x.1) acc else acc) (Fin.last M) tl =
            minDivIdx divP tl e from rfl, min_eq_left hle]
        right; exact ⟨a, by simp, hlt, rfl⟩
      · rw [show List.foldr (fun x acc => if e < x.2.val then min (divP^[e] x.1) acc else acc) (Fin.last M) tl =
            minDivIdx divP tl e from rfl, min_eq_right hge]
        rcases ih with hlast | ⟨x, hx, hlt', heq⟩
        · left; exact hlast
        · right; exact ⟨x, by simp [hx], hlt', heq⟩
    · rcases ih with hlast | ⟨x, hx, hlt', heq⟩
      · left; exact hlast
      · right; exact ⟨x, by simp [hx], hlt', heq⟩

/-- **Graded Index Formula**:
    For two 2-chain intersections `N1 = interTwoChain B P L1` and `N2 = interTwoChain B P L2`
    with `L1 ⊆ L2`, `(Fin.last M, Fin.last (E + 1)) ∈ L1`, and every `x ∈ L2` having
    `x.2.val ≤ E ∨ x ∈ L1`:
    `relIdx N1 N2 = ∏ e : Fin E, relIdx (B (v1 e) ⊔ p • G) (B (v2 e) ⊔ p • G)`! -/
theorem graded_index_eq {p M E : ℕ} (hp : p.Prime)
    (B : Fin (M + 1) → AddSubgroup G) (hB : Monotone B)
    (divP : Fin (M + 1) → Fin (M + 1))
    (hdivP : ∀ u (x : G), p • x ∈ B u ↔ x ∈ B (divP u))
    (hdivP_last : divP (Fin.last M) = Fin.last M)
    (L1 L2 : List (Fin (M + 1) × Fin (E + 2)))
    (hsub : ∀ x ∈ L1, x ∈ L2)
    (htop : (Fin.last M, Fin.last (E + 1)) ∈ L1)
    (hlow : ∀ x ∈ L2, x.2.val ≤ E ∨ x ∈ L1) :
    let P := pChain (G := G) p E
    let N1 := interTwoChain B P L1
    let N2 := interTwoChain B P L2
    relIdx N1 N2 =
    Finset.univ.prod fun e : Fin E =>
      relIdx (B (minDivIdx divP L1 e.val) ⊔ pPowSub p 1)
             (B (minDivIdx divP L2 e.val) ⊔ pPowSub p 1) := by
  intro P N1 N2
  have hN2_le_N1 : N2 ≤ N1 := fun v hv => by
    rw [mem_interTwoChain] at hv ⊢; exact fun x hx => hv x (hsub x hx)
  -- `N1 ⊓ pPowSub p E ≤ N2`!
  have hN1E_le_N2 : N1 ⊓ pPowSub p E ≤ N2 := fun v ⟨hv1, hvE⟩ => by
    have hv1' : v ∈ interTwoChain B P L1 := hv1
    rw [mem_interTwoChain] at hv1'
    change v ∈ interTwoChain B P L2
    rw [mem_interTwoChain]
    intro x hx
    rcases hlow x hx with hle | hx1
    · have hP : pPowSub p E ≤ P x.2 := by
        dsimp only [P, pChain]; simp only [hle, ↓reduceIte]; exact pPowSub_anti hle
      exact AddSubgroup.mem_sup_right (hP hvE)
    · exact hv1' x hx1
  -- Define the `E + 1`-step filtration `W i = N2 ⊔ (N1 ⊓ pPowSub p (E - i))`!
  let W : Fin (E + 1) → AddSubgroup G := fun i => N2 ⊔ (N1 ⊓ pPowSub p (E - i.val))
  have hW_mono : Monotone W := fun i j hij =>
    sup_le_sup (le_refl N2) (inf_le_inf_left N1 (pPowSub_anti (by
      have : i.val ≤ j.val := hij; omega)))
  have hW0 : W 0 = N2 := by
    simp only [W, Fin.val_zero, Nat.sub_zero]
    exact sup_eq_left.2 hN1E_le_N2
  have hWlast : W (Fin.last E) = N1 := by
    simp only [W, Fin.val_last, Nat.sub_self, pPowSub_zero, inf_top_eq]
    exact sup_eq_right.2 hN2_le_N1
  have htele := relIdx_chain_telescope W hW_mono
  rw [hW0, hWlast] at htele
  rw [htele]
  -- Reindex the product `i ↦ E - 1 - i`!
  refine Finset.prod_bij (fun i _ => ⟨E - 1 - i.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    have h1 := congrArg Fin.val hab; dsimp only at h1
    exact Fin.ext (by omega)
  · intro b _
    refine ⟨⟨E - 1 - b.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro i _
    set e : ℕ := E - 1 - i.val
    have heE : e < E := by omega
    have h1 : E - i.succ.val = e := by simp only [Fin.val_succ]; omega
    have h2 : E - i.castSucc.val = e + 1 := by simp only [Fin.val_castSucc]; omega
    dsimp only [W]
    rw [h1, h2]
    -- Show `relIdx (N2 ⊔ (N1 ⊓ pPowSub p e)) (N2 ⊔ (N1 ⊓ pPowSub p (e + 1)))`
    -- `= relIdx (B (minDivIdx divP L1 e) ⊔ pPowSub p 1) (B (minDivIdx divP L2 e) ⊔ pPowSub p 1)`!
    -- Step 1: `relIdx_sup_eq_left` removes `N2` on the outside!
    have hstep1 : relIdx (N2 ⊔ (N1 ⊓ pPowSub p e)) (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))) =
        relIdx (N1 ⊓ pPowSub p e) (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))) := by
      rw [sup_comm N2 (N1 ⊓ pPowSub p e), sup_comm N2 (N1 ⊓ pPowSub p (e + 1))]
      exact relIdx_sup_eq_left (inf_le_inf_left N1 (pPowSub_anti (Nat.le_succ e)))
    rw [hstep1]
    -- Step 2: Pull back along the injective endomorphism `z ↦ (p ^ e) • z`!
    let K1 : AddSubgroup G :=
      { carrier := { z | (p ^ e) • z ∈ N1 }
        zero_mem' := by change (p ^ e) • (0 : G) ∈ N1; simp [N1.zero_mem]
        add_mem' := fun {a b} ha hb => by
          change (p ^ e) • (a + b) ∈ N1; rw [smul_add]; exact N1.add_mem ha hb
        neg_mem' := fun {a} ha => by
          change (p ^ e) • (-a) ∈ N1; rw [smul_neg]; exact N1.neg_mem ha }
    let K2 : AddSubgroup G :=
      { carrier := { z | (p ^ e) • z ∈ N2 }
        zero_mem' := by change (p ^ e) • (0 : G) ∈ N2; simp [N2.zero_mem]
        add_mem' := fun {a b} ha hb => by
          change (p ^ e) • (a + b) ∈ N2; rw [smul_add]; exact N2.add_mem ha hb
        neg_mem' := fun {a} ha => by
          change (p ^ e) • (-a) ∈ N2; rw [smul_neg]; exact N2.neg_mem ha }
    have hK2_le_K1 : K2 ≤ K1 := fun z hz => hN2_le_N1 hz
    let ψ : K1 ⧸ (K2 ⊔ pPowSub p 1).addSubgroupOf K1 →
        (N1 ⊓ pPowSub p e : AddSubgroup G) ⧸ (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))).addSubgroupOf (N1 ⊓ pPowSub p e) :=
      QuotientAddGroup.lift ((K2 ⊔ pPowSub p 1).addSubgroupOf K1)
        (AddMonoidHom.mk' (fun z : K1 =>
          (QuotientAddGroup.mk ⟨(p ^ e) • (z : G), z.2, z, rfl⟩ :
            (N1 ⊓ pPowSub p e : AddSubgroup G) ⧸ (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))).addSubgroupOf (N1 ⊓ pPowSub p e)))
          (fun a b => by
            change (QuotientAddGroup.mk ⟨(p ^ e) • ((a : G) + (b : G)), _⟩ :
              (N1 ⊓ pPowSub p e : AddSubgroup G) ⧸ _) =
              QuotientAddGroup.mk (⟨(p ^ e) • (a : G), _⟩ + ⟨(p ^ e) • (b : G), _⟩)
            congr 1; apply Subtype.ext; exact smul_add (p ^ e) (a : G) (b : G)))
        (fun z hz => by
          rw [AddMonoidHom.mem_ker]
          change (QuotientAddGroup.mk ⟨(p ^ e) • (z : G), z.2, z, rfl⟩ :
            (N1 ⊓ pPowSub p e : AddSubgroup G) ⧸ (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))).addSubgroupOf (N1 ⊓ pPowSub p e)) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          change (p ^ e) • (z : G) ∈ N2 ⊔ (N1 ⊓ pPowSub p (e + 1))
          obtain ⟨a, haK2, b, ⟨g, rfl⟩, hz_eq⟩ := mem_sup_iff_exists.1 hz
          have hz_eq' : (z : G) = a + (p ^ 1) • g := hz_eq
          have hpa_N2 : (p ^ e) • a ∈ N2 := haK2
          have hpb_N1 : (p ^ e) • (p ^ 1 • g) ∈ N1 := by
            have h1 : (p ^ e) • (p ^ 1 • g) = (p ^ e) • (z : G) - (p ^ e) • a := by
              rw [hz_eq', smul_add]; abel
            rw [h1]; exact N1.sub_mem z.2 (hN2_le_N1 hpa_N2)
          have hpb_pe1 : (p ^ e) • (p ^ 1 • g) ∈ pPowSub p (e + 1) :=
            ⟨g, by rw [← mul_smul, ← pow_add]⟩
          rw [hz_eq', smul_add]
          exact mem_sup_iff_exists.2 ⟨(p ^ e) • a, hpa_N2, (p ^ e) • (p ^ 1 • g), ⟨hpb_N1, hpb_pe1⟩, rfl⟩)
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro q1 q2 heq
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q1
        obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q2
        have hmem : (p ^ e) • (u : G) - (p ^ e) • (v : G) ∈ N2 ⊔ (N1 ⊓ pPowSub p (e + 1)) := by
          have h1 : (⟨(p ^ e) • (u : G), u.2, u, rfl⟩ : (N1 ⊓ pPowSub p e : AddSubgroup G)) -
              ⟨(p ^ e) • (v : G), v.2, v, rfl⟩ ∈ (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))).addSubgroupOf _ :=
            QuotientAddGroup.eq_iff_sub_mem.1 heq
          exact h1
        obtain ⟨a, haN2, b, ⟨_, g, rfl⟩, hab_eq⟩ := mem_sup_iff_exists.1 hmem
        rw [QuotientAddGroup.eq_iff_sub_mem]
        change (u : G) - (v : G) ∈ K2 ⊔ pPowSub p 1
        refine mem_sup_iff_exists.2 ⟨(u : G) - (v : G) - p • g, ?_, p • g, ⟨g, by rw [pow_one]⟩, by abel⟩
        change (p ^ e) • ((u : G) - (v : G) - p • g) ∈ N2
        have hcalc : (p ^ e) • ((u : G) - (v : G) - p • g) = a := by
          rw [smul_sub, smul_sub, ← mul_smul, ← pow_succ, hab_eq]; abel
        rwa [hcalc]
      · intro q
        obtain ⟨⟨x, hxN1, z, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact ⟨QuotientAddGroup.mk ⟨z, hxN1⟩, rfl⟩
    have hstep2 : relIdx (N1 ⊓ pPowSub p e) (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))) =
        relIdx K1 (K2 ⊔ pPowSub p 1) := by
      have hfin_iff : Finite (K1 ⧸ (K2 ⊔ pPowSub p 1).addSubgroupOf K1) ↔
          Finite ((N1 ⊓ pPowSub p e : AddSubgroup G) ⧸
            (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))).addSubgroupOf (N1 ⊓ pPowSub p e)) :=
        ⟨fun _ => Finite.of_surjective ψ hψ_bij.2, fun _ => Finite.of_injective ψ hψ_bij.1⟩
      unfold relIdx
      by_cases hfin1 : Finite (K1 ⧸ (K2 ⊔ pPowSub p 1).addSubgroupOf K1)
      · have hfin2 := hfin_iff.1 hfin1
        simp only [hfin1, hfin2, ↓reduceDIte]
        letI : Fintype (K1 ⧸ (K2 ⊔ pPowSub p 1).addSubgroupOf K1) := @Fintype.ofFinite _ hfin1
        letI : Fintype ((N1 ⊓ pPowSub p e : AddSubgroup G) ⧸
          (N2 ⊔ (N1 ⊓ pPowSub p (e + 1))).addSubgroupOf (N1 ⊓ pPowSub p e)) := @Fintype.ofFinite _ hfin2
        exact (Fintype.card_of_bijective hψ_bij).symm
      · have hfin2 : ¬ Finite _ := fun h => hfin1 (hfin_iff.2 h)
        simp only [hfin1, hfin2, ↓reduceDIte]
    rw [hstep2, ← relIdx_sup_eq_left hK2_le_K1]
    -- Step 3: Show `K1 ⊔ pPowSub p 1 = B (minDivIdx divP L1 e) ⊔ pPowSub p 1` (and same for `K2`)!
    have hK_sup : ∀ (L : List (Fin (M + 1) × Fin (E + 2))) (K : AddSubgroup G),
        (Fin.last M, Fin.last (E + 1)) ∈ L →
        (∀ z, z ∈ K ↔ (p ^ e) • z ∈ interTwoChain B P L) →
        K ⊔ pPowSub p 1 = B (minDivIdx divP L e) ⊔ pPowSub p 1 := by
      intro L K hLtop hKmem
      apply le_antisymm
      · refine sup_le (fun z hz => ?_) le_sup_right
        have hzN : (p ^ e) • z ∈ interTwoChain B P L := (hKmem z).1 hz
        rw [mem_interTwoChain] at hzN
        rcases minDivIdx_eq_mem_or_last divP L e with hlast | ⟨x, hxL, hlt, hmin_eq⟩
        · have htop_mem := hzN _ hLtop
          have hPbot : P (Fin.last (E + 1)) = ⊥ := by dsimp only [P, pChain]; simp
          rw [hPbot, sup_bot_eq] at htop_mem
          have hiter_last : divP^[e] (Fin.last M) = Fin.last M := by
            clear htop_mem hzN
            induction e with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply, hdivP_last, ih]
          have hzB : z ∈ B (Fin.last M) := by
            rwa [iter_divP_iff hdivP e (Fin.last M) z, hiter_last] at htop_mem
          rw [hlast]; exact AddSubgroup.mem_sup_left hzB
        · have hx_mem := hzN x hxL
          rw [hmin_eq]
          dsimp only [P, pChain] at hx_mem
          split_ifs at hx_mem with hleE
          · obtain ⟨b, hbB, _, ⟨g, rfl⟩, hpe_eq⟩ := mem_sup_iff_exists.1 hx_mem
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
            have hsub_mem : (p ^ e) • (z - (p ^ (d + 1)) • g) ∈ B x.1 := by
              have hcalc : (p ^ e) • (z - (p ^ (d + 1)) • g) = b := by
                rw [smul_sub, ← mul_smul, ← pow_add, show e + (d + 1) = x.2.val by omega, hpe_eq]; abel
              rwa [hcalc]
            have hz_sub : z - (p ^ (d + 1)) • g ∈ B (divP^[e] x.1) :=
              (iter_divP_iff hdivP e x.1 _).1 hsub_mem
            refine mem_sup_iff_exists.2 ⟨z - (p ^ (d + 1)) • g, hz_sub, (p ^ (d + 1)) • g,
              ⟨(p ^ d) • g, by rw [← mul_smul, ← pow_add, Nat.add_comm 1 d]⟩, by abel⟩
          · rw [sup_bot_eq] at hx_mem
            exact AddSubgroup.mem_sup_left ((iter_divP_iff hdivP e x.1 z).1 hx_mem)
      · refine sup_le (fun z hz => AddSubgroup.mem_sup_left ((hKmem z).2 ?_)) le_sup_right
        rw [mem_interTwoChain]
        intro x hxL
        by_cases hlt : e < x.2.val
        · have hle_idx := minDivIdx_le divP L e x hxL hlt
          have hzB : z ∈ B (divP^[e] x.1) := hB hle_idx hz
          exact AddSubgroup.mem_sup_left ((iter_divP_iff hdivP e x.1 z).2 hzB)
        · have hxE : x.2.val ≤ E := by omega
          have hP : pPowSub p e ≤ P x.2 := by
            dsimp only [P, pChain]; simp only [hxE, ↓reduceIte]; exact pPowSub_anti (by omega)
          exact AddSubgroup.mem_sup_right (hP ⟨z, rfl⟩)
    rw [hK_sup L1 K1 htop (fun _ => Iff.rfl), hK_sup L2 K2 (hsub _ htop) (fun _ => Iff.rfl)]

end GradedIndex

section OAGBChain

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The OAG `B`-chain of length `t * (E + 1) + 1` built from a strictly increasing chain
    `H : Fin (t + 1) → CSub G`:
    - `u = q * (E + 1) + 0`: `(H q).toAddSubgroup`
    - `u = q * (E + 1) + r` (`1 ≤ r ≤ E`): `PlusSub p (E + 1 - r) (H q) ⊓ (H (q + 1)).toAddSubgroup`. -/
def oagBChain {t : ℕ} (H : Fin (t + 1) → CSub G) (p E : ℕ) :
    Fin (t * (E + 1) + 1) → AddSubgroup G := fun u =>
  let q := u.val / (E + 1)
  let r := u.val % (E + 1)
  if hr : r = 0 then
    (H ⟨q, by
      have hu := u.isLt
      have hdiv : u.val / (E + 1) ≤ t := by
        have := Nat.div_le_div_right (c := E + 1) (show u.val ≤ t * (E + 1) by omega)
        rwa [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this
      omega⟩).toAddSubgroup
  else
    have hq_lt : q < t := by
      have hu := u.isLt
      have hmod := Nat.div_add_mod u.val (E + 1)
      have hmul : q * (E + 1) + r = u.val := by rw [mul_comm]; exact hmod
      by_contra hge; push Not at hge
      have : t * (E + 1) ≤ q * (E + 1) := Nat.mul_le_mul_right (E + 1) hge
      omega
    PlusSub p (E + 1 - r) (H ⟨q, by omega⟩) ⊓ (H ⟨q + 1, by omega⟩).toAddSubgroup

/-- The divide-by-`p` shift map on `Fin (t * (E + 1) + 1)`:
    fixes plain levels (`r = 0`) and advances `PlusSub` levels by `+1`. -/
def oagDivP {t : ℕ} (E : ℕ) (u : Fin (t * (E + 1) + 1)) : Fin (t * (E + 1) + 1) :=
  if hr : u.val % (E + 1) = 0 then u
  else ⟨u.val + 1, by
    have hu := u.isLt
    have hne : u.val ≠ t * (E + 1) := by
      intro heq
      have : u.val % (E + 1) = 0 := by rw [heq, Nat.mul_mod_left]
      exact hr this
    omega⟩

theorem oagDivP_last {t : ℕ} (E : ℕ) :
    oagDivP (t := t) E (Fin.last (t * (E + 1))) = Fin.last (t * (E + 1)) := by
  simp only [oagDivP, Fin.val_last, Nat.mul_mod_left, ↓reduceDIte]

/-- Monotonicity of `oagBChain` for a strictly increasing `H`. -/
theorem oagBChain_mono {t : ℕ} {H : Fin (t + 1) → CSub G} (hH : StrictMono H) (p E : ℕ) :
    Monotone (oagBChain H p E) := by
  -- Enough to show `oagBChain u ≤ oagBChain (u + 1)` for every `u < t * (E + 1)`!
  suffices hstep : ∀ (k : ℕ) (hk : k + 1 < t * (E + 1) + 1),
      oagBChain H p E ⟨k, by omega⟩ ≤ oagBChain H p E ⟨k + 1, hk⟩ by
    intro u v huv
    have huv' : u.val ≤ v.val := huv
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv'
    have hgo : ∀ m (hm : u.val + m < t * (E + 1) + 1),
        oagBChain H p E u ≤ oagBChain H p E ⟨u.val + m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact le_refl _
      | succ m ih =>
        intro hm
        exact le_trans (ih (by omega)) (hstep (u.val + m) hm)
    have hres := hgo d (by omega)
    have heq : (⟨u.val + d, by omega⟩ : Fin (t * (E + 1) + 1)) = v := Fin.ext hd.symm
    rwa [heq] at hres
  intro k hk
  unfold oagBChain
  dsimp only
  set q := k / (E + 1)
  set r := k % (E + 1)
  have hq_lt : q < t :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (show k < t * (E + 1) by omega) (Nat.mul_comm t (E + 1)))
  have hmod : q * (E + 1) + r = k := by rw [mul_comm]; exact Nat.div_add_mod k (E + 1)
  have hr_lt : r < E + 1 := Nat.mod_lt k (Nat.succ_pos E)
  by_cases hr0 : r = 0
  · -- `r = 0`: `k = q * (E + 1)`.
    have hr0' : k % (E + 1) = 0 := hr0
    simp only [hr0', ↓reduceDIte]
    by_cases hE0 : E = 0
    · -- `E = 0`: `k + 1` also has `% 1 = 0`, quotient `q + 1`!
      have hmod1 : (k + 1) % (E + 1) = 0 := by simp [hE0, Nat.mod_one]
      simp only [hmod1, ↓reduceDIte]
      have hdiv1 : (k + 1) / (E + 1) = q + 1 := by simp [q, hE0]
      have hlt : (⟨q, by omega⟩ : Fin (t + 1)) < ⟨(k + 1) / (E + 1), by omega⟩ := by
        simp [Fin.lt_def, hdiv1]
      exact le_of_lt (hH hlt)
    · -- `E ≥ 1`: `(k + 1) % (E + 1) = 1`, quotient `q`!
      have hmod1 : (k + 1) % (E + 1) = 1 := by
        have hk_eq : k + 1 = q * (E + 1) + 1 := by omega
        rw [hk_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hne1 : (k + 1) % (E + 1) ≠ 0 := by omega
      have hdiv1 : (k + 1) / (E + 1) = q := by
        have hk_eq : k + 1 = 1 + (E + 1) * q := by rw [mul_comm]; omega
        rw [hk_eq, Nat.add_mul_div_left _ _ (Nat.succ_pos E), Nat.div_eq_of_lt (by omega), zero_add]
      simp only [hne1, ↓reduceDIte]
      refine le_inf ?_ ?_
      · have heq : (⟨(k + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨q, by omega⟩ := Fin.ext hdiv1
        rw [heq]; exact CSub_le_PlusSub _
      · have hlt : (⟨q, by omega⟩ : Fin (t + 1)) < ⟨(k + 1) / (E + 1) + 1, by omega⟩ := by
          simp [Fin.lt_def, hdiv1]
        exact le_of_lt (hH hlt)
  · -- `1 ≤ r ≤ E`:
    have hr0' : k % (E + 1) ≠ 0 := hr0
    simp only [hr0', ↓reduceDIte]
    by_cases hrE : r = E
    · -- `r = E`: `k + 1 = (q + 1) * (E + 1)`!
      have hk1 : k + 1 = (q + 1) * (E + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hmod1 : (k + 1) % (E + 1) = 0 := by rw [hk1, Nat.mul_mod_left]
      have hdiv1 : (k + 1) / (E + 1) = q + 1 := by rw [hk1, Nat.mul_div_cancel _ (Nat.succ_pos E)]
      simp only [hmod1, ↓reduceDIte]
      have heq : (⟨(k + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨q + 1, by omega⟩ := Fin.ext hdiv1
      rw [heq]; exact inf_le_right
    · -- `1 ≤ r < E`: `(k + 1) % (E + 1) = r + 1`, quotient `q`!
      have hmod1 : (k + 1) % (E + 1) = r + 1 := by
        have hk1 : k + 1 = q * (E + 1) + (r + 1) := by omega
        rw [hk1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hne1 : (k + 1) % (E + 1) ≠ 0 := by omega
      have hdiv1 : (k + 1) / (E + 1) = q := by
        have hk1 : k + 1 = (r + 1) + (E + 1) * q := by rw [mul_comm]; omega
        rw [hk1, Nat.add_mul_div_left _ _ (Nat.succ_pos E), Nat.div_eq_of_lt (by omega), zero_add]
      simp only [hne1, ↓reduceDIte]
      have heq1 : (⟨(k + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨q, by omega⟩ := Fin.ext hdiv1
      have heq2 : (⟨(k + 1) / (E + 1) + 1, by omega⟩ : Fin (t + 1)) = ⟨q + 1, by omega⟩ :=
        Fin.ext (by simp [hdiv1])
      rw [heq1, heq2, hmod1]
      exact inf_le_inf_right _ (PlusSub_anti (by omega))

/-- Key `divP` property for `oagBChain`: `p • x ∈ oagBChain u ↔ x ∈ oagBChain (oagDivP u)`. -/
theorem oagBChain_divP {t : ℕ} {H : Fin (t + 1) → CSub G} {p E : ℕ} (hp : p.Prime)
    (u : Fin (t * (E + 1) + 1)) (x : G) :
    p • x ∈ oagBChain H p E u ↔ x ∈ oagBChain H p E (oagDivP E u) := by
  unfold oagDivP oagBChain
  dsimp only
  set q := u.val / (E + 1)
  set r := u.val % (E + 1)
  have hmod : q * (E + 1) + r = u.val := by rw [mul_comm]; exact Nat.div_add_mod u.val (E + 1)
  have hr_lt : r < E + 1 := Nat.mod_lt u.val (Nat.succ_pos E)
  by_cases hr0 : r = 0
  · have hr0' : u.val % (E + 1) = 0 := hr0
    simp only [hr0', ↓reduceDIte]
    exact ⟨fun h => (H _).mem_of_nsmul_mem' hp.pos h, fun h => (H _).nsmul_mem h p⟩
  · have hr0' : u.val % (E + 1) ≠ 0 := hr0
    have hq_lt : q < t := by
      have hu := u.isLt
      by_contra hge; push Not at hge
      have : t * (E + 1) ≤ q * (E + 1) := Nat.mul_le_mul_right (E + 1) hge
      omega
    simp only [hr0', ↓reduceDIte]
    by_cases hrE : r = E
    · -- `r = E` (`E + 1 - r = 1`): `u + 1 = (q + 1) * (E + 1)`!
      have hu1 : u.val + 1 = (q + 1) * (E + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hmod1 : (u.val + 1) % (E + 1) = 0 := by rw [hu1, Nat.mul_mod_left]
      have hdiv1 : (u.val + 1) / (E + 1) = q + 1 := by rw [hu1, Nat.mul_div_cancel _ (Nat.succ_pos E)]
      simp only [hmod1, ↓reduceDIte]
      have heq : (⟨(u.val + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨q + 1, by omega⟩ := Fin.ext hdiv1
      rw [heq, show E + 1 - r = 1 by omega]
      constructor
      · intro h; exact (H _).mem_of_nsmul_mem' hp.pos h.2
      · intro hx
        refine ⟨?_, (H _).nsmul_mem hx p⟩
        have := psmul_mem_PlusSub (p := p) (k := 1) (H ⟨q, by omega⟩) x
        rwa [pow_one] at this
    · -- `1 ≤ r < E`: `(u + 1) % (E + 1) = r + 1`, quotient `q`!
      have hmod1 : (u.val + 1) % (E + 1) = r + 1 := by
        have hu1 : u.val + 1 = q * (E + 1) + (r + 1) := by omega
        rw [hu1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hne1 : (u.val + 1) % (E + 1) ≠ 0 := by omega
      have hdiv1 : (u.val + 1) / (E + 1) = q := by
        have hu1 : u.val + 1 = (r + 1) + (E + 1) * q := by rw [Nat.mul_comm (E + 1) q]; omega
        rw [hu1, Nat.add_mul_div_left _ _ (Nat.succ_pos E), Nat.div_eq_of_lt (by omega), zero_add]
      simp only [hne1, ↓reduceDIte]
      have heq1 : (⟨(u.val + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨q, by omega⟩ := Fin.ext hdiv1
      have heq2 : (⟨(u.val + 1) / (E + 1) + 1, by omega⟩ : Fin (t + 1)) = ⟨q + 1, by omega⟩ :=
        Fin.ext (by simp [hdiv1])
      rw [heq1, heq2, hmod1]
      have hconv : p • x ∈ (H ⟨q + 1, by omega⟩).toAddSubgroup ↔ x ∈ (H ⟨q + 1, by omega⟩).toAddSubgroup :=
        ⟨fun h => (H _).mem_of_nsmul_mem' hp.pos h, fun h => (H _).nsmul_mem h p⟩
      simp only [AddSubgroup.mem_inf]
      refine and_congr ?_ hconv
      -- `p • x ∈ PlusSub p (E + 1 - r) (H q) ↔ x ∈ PlusSub p (E - r) (H q)`!
      have h1 : E + 1 - r = (E - r) + 1 := by omega
      have h2 : E + 1 - (r + 1) = E - r := by omega
      rw [h1, h2]
      have hiff := mem_PlusSub_inter_psmul hp (e := 1) (k := E - r + 1) (by omega) (H ⟨q, by omega⟩) (p • x)
      rw [show E - r + 1 - 1 = E - r by omega, pow_one] at hiff
      constructor
      · intro hpx
        obtain ⟨h, hh, z, hz, heq_z⟩ := hiff.1 ⟨hpx, 0, (H _).zero_mem, x, by simp⟩
        have hsub : p • (x - z) = h := by rw [smul_sub, heq_z]; abel
        have hxz : x - z ∈ H ⟨q, by omega⟩ := (H _).mem_of_nsmul_mem' hp.pos (hsub ▸ hh)
        have hx_eq : x = (x - z) + z := by abel
        rw [hx_eq]
        exact (PlusSub p (E - r) _).add_mem (CSub_le_PlusSub _ hxz) hz
      · intro hx
        exact (hiff.2 ⟨0, (H _).zero_mem, x, hx, by simp⟩).1

theorem mem_PlusSub_iff_of_pos {p k : ℕ} (hk : 1 ≤ k) (H : CSub G) (v : G) :
    v ∈ PlusSub p k H ↔ ∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, v = h + (p ^ k) • g := by
  cases k with
  | zero => omega
  | succ _ => rfl

/-- Removing the `⊓ H (q + 1)` intersection inside `PlusSub p k (H q) ⊔ p^e • G` when `1 ≤ e ≤ k`
    and `H q < H (q + 1)`. -/
theorem plusSub_inf_sup_pPowSub {p k e : ℕ} (hek : e ≤ k) (hk : 1 ≤ k)
    {H1 H2 : CSub G} (h12 : H1 < H2) :
    (PlusSub p k H1 ⊓ H2.toAddSubgroup) ⊔ pPowSub p e = PlusSub p k H1 ⊔ pPowSub p e := by
  apply le_antisymm
  · exact sup_le_sup inf_le_left (le_refl _)
  · refine sup_le (fun w hw => ?_) le_sup_right
    cases hk_eq : k with
    | zero => omega
    | succ k' =>
      have hw' : w ∈ PlusSub p (k' + 1) H1 := hk_eq ▸ hw
      obtain ⟨h2, hh2, g, rfl⟩ := hw' H2 h12
      have hh2_plus : h2 ∈ PlusSub p k H1 := by
        have h1 : h2 = (h2 + (p ^ (k' + 1)) • g) - (p ^ k) • g := by rw [hk_eq]; abel
        rw [h1]
        exact (PlusSub p k H1).sub_mem hw (psmul_mem_PlusSub H1 g)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show e ≤ k' + 1 by omega)
      refine mem_sup_iff_exists.2 ⟨h2, ⟨hk_eq ▸ hh2_plus, hh2⟩, (p ^ (k' + 1)) • g,
        ⟨(p ^ d) • g, by rw [← mul_smul, ← pow_add, ← hd]⟩, rfl⟩

/-- Syntactic formula for `HasSubDim p (oagBChain H p E i ⊔ p • G) (oagBChain H p E (i + 1) ⊔ p • G) d`. -/
def oagStepDimForm {n m t : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p E : ℕ)
    (i : Fin (t * (E + 1))) (d : ℕ) : OAGForm n m :=
  let q := i.val / (E + 1)
  let r := i.val % (E + 1)
  have hq_lt : q < t :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm t (E + 1)))
  if r = 0 then
    if E = 0 then .atom (.hasDim p (Hs ⟨q, by omega⟩) (Hs ⟨q + 1, by omega⟩) d)
    else .atom (.hasQuotDim p (Hs ⟨q, by omega⟩) E 0 d)
  else if r = E then
    strictDimForm p (Hs ⟨q, by omega⟩) (Hs ⟨q + 1, by omega⟩) d
  else
    .atom (.hasQuotDim p (Hs ⟨q, by omega⟩) (E - r) (E + 1 - r) d)

theorem isGroupQF_oagStepDimForm {n m t : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p E : ℕ)
    (i : Fin (t * (E + 1))) (d : ℕ) :
    (oagStepDimForm (n := n) Hs p E i d).isGroupQF = true := by
  dsimp only [oagStepDimForm, strictDimForm]
  split_ifs <;> simp [OAGForm.isGroupQF, OAGForm.tru, OAGForm.and, OAGForm.not]

theorem realize_oagStepDimForm {n m t : ℕ} {p E : ℕ} (hp : p.Prime)
    (Hs : Fin (t + 1) → SubTerm m) (xs : Fin n → G) (env : Fin m → CSub G)
    (hH : StrictMono fun j => (Hs j).eval env)
    (i : Fin (t * (E + 1))) (d : ℕ) :
    (oagStepDimForm Hs p E i d).Realize xs env ↔
    HasSubDim p (oagBChain (fun j => (Hs j).eval env) p E i.castSucc ⊔ pPowSub p 1)
                (oagBChain (fun j => (Hs j).eval env) p E i.succ ⊔ pPowSub p 1) d := by
  let H : Fin (t + 1) → CSub G := fun j => (Hs j).eval env
  set q := i.val / (E + 1)
  set r := i.val % (E + 1)
  have hq_lt : q < t :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm t (E + 1)))
  have hmod : q * (E + 1) + r = i.val := by rw [mul_comm]; exact Nat.div_add_mod i.val (E + 1)
  have hr_lt : r < E + 1 := Nat.mod_lt i.val (Nat.succ_pos E)
  -- Helper: `HasSubDim p (A ⊔ pPowSub p 1) (B ⊔ pPowSub p 1) d ↔ HasSubDim p (A ⊔ pPowSub p 1) B d`!
  have hsub_drop : ∀ (A B : AddSubgroup G),
      HasSubDim p (A ⊔ pPowSub p 1) (B ⊔ pPowSub p 1) d ↔
      HasSubDim p (A ⊔ pPowSub p 1) B d := fun A B => by
    constructor
    · rintro ⟨u, hu, hind⟩
      have hex : ∀ j : Fin d, ∃ b ∈ B, ∃ g : G, u j = b + p • g := fun j => by
        obtain ⟨b, hb, _, ⟨g, rfl⟩, heq⟩ := mem_sup_iff_exists.1 (hu j)
        exact ⟨b, hb, g, by simpa [pow_one] using heq⟩
      choose b hb g hg using hex
      refine ⟨b, hb, fun c hcp hcne hmem => hind c hcp hcne ?_⟩
      have hdiff : (Finset.univ.sum fun j => c j • u j) - (Finset.univ.sum fun j => c j • b j) ∈ A ⊔ pPowSub p 1 := by
        rw [← Finset.sum_sub_distrib]
        suffices ∀ (S : Finset (Fin d)), S.sum (fun j => c j • u j - c j • b j) ∈ A ⊔ pPowSub p 1 from
          this Finset.univ
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [(A ⊔ pPowSub p 1).zero_mem]
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          refine (A ⊔ pPowSub p 1).add_mem ?_ ih
          rw [hg a, smul_add, add_sub_cancel_left]
          exact AddSubgroup.mem_sup_right ⟨c a • g a, by rw [pow_one, smul_comm]⟩
      have := (A ⊔ pPowSub p 1).add_mem hdiff hmem
      simpa using this
    · rintro ⟨u, hu, hind⟩
      exact ⟨u, fun j => AddSubgroup.mem_sup_left (hu j), hind⟩
  unfold oagStepDimForm
  dsimp only
  by_cases hr0 : r = 0
  · have hr0' : i.val % (E + 1) = 0 := hr0
    simp only [hr0', ↓reduceIte]
    by_cases hE0 : E = 0
    · subst hE0
      simp only [↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      have hB0 : oagBChain H p 0 i.castSucc = (H ⟨q, by omega⟩).toAddSubgroup := by
        unfold oagBChain; simp [Fin.val_castSucc, q, Nat.mod_one]
      have hB1 : oagBChain H p 0 i.succ = (H ⟨q + 1, by omega⟩).toAddSubgroup := by
        unfold oagBChain; simp [Fin.val_succ, q, Nat.mod_one]
      rw [hB0, hB1, hsub_drop]
      simp only [HasDimAtLeast, HasSubDim, mem_sup_iff_exists, mem_pPowSub, pow_one]
      constructor
      · rintro ⟨u, hu, hind⟩; exact ⟨u, hu, fun c hcp hcne ⟨h, hh, _, ⟨g, rfl⟩, heq⟩ => hind c hcp hcne ⟨h, hh, g, heq⟩⟩
      · rintro ⟨u, hu, hind⟩; exact ⟨u, hu, fun c hcp hcne ⟨h, hh, g, heq⟩ => hind c hcp hcne ⟨h, hh, p • g, ⟨g, rfl⟩, heq⟩⟩
    · simp only [hE0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      have hB0 : oagBChain H p E i.castSucc = (H ⟨q, by omega⟩).toAddSubgroup := by
        unfold oagBChain; simp [Fin.val_castSucc, q, r, hr0]
      have hB1 : oagBChain H p E i.succ = PlusSub p E (H ⟨q, by omega⟩) ⊓ (H ⟨q + 1, by omega⟩).toAddSubgroup := by
        unfold oagBChain
        have hm1 : (i.val + 1) % (E + 1) = 1 := by
          have : i.val + 1 = q * (E + 1) + 1 := by omega
          rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hne1 : (i.val + 1) % (E + 1) ≠ 0 := by omega
        have hd1 : (i.val + 1) / (E + 1) = q := by
          have : i.val + 1 = 1 + (E + 1) * q := by rw [Nat.mul_comm (E + 1) q]; omega
          rw [this, Nat.add_mul_div_left _ _ (Nat.succ_pos E), Nat.div_eq_of_lt (by omega), zero_add]
        dsimp only
        simp only [Fin.val_succ, hm1, Nat.one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        have heq1 : (⟨(i.val + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨q, by omega⟩ := Fin.ext hd1
        have heq2 : (⟨(i.val + 1) / (E + 1) + 1, by omega⟩ : Fin (t + 1)) = ⟨q + 1, by omega⟩ :=
          Fin.ext (by simp [hd1])
        rw [heq1, heq2]
      rw [hB0, hB1, plusSub_inf_sup_pPowSub (by omega) (by omega) (hH (show (⟨q, by omega⟩ : Fin (t + 1)) < ⟨q + 1, by omega⟩ by simp [Fin.lt_def])), hsub_drop]
      simp only [HasQuotDimAtLeast, HasSubDim, ↓reduceIte, mem_sup_iff_exists, mem_pPowSub, pow_one,
        mem_PlusSub_iff_of_pos (show 1 ≤ E by omega)]
      constructor
      · rintro ⟨u, hu, hind⟩
        exact ⟨u, hu, fun c hcp hcne ⟨h, hh, _, ⟨g, rfl⟩, heq⟩ => hind c hcp hcne ⟨h, hh, g, heq⟩⟩
      · rintro ⟨u, hu, hind⟩
        exact ⟨u, hu, fun c hcp hcne ⟨h, hh, g, heq⟩ => hind c hcp hcne ⟨h, hh, p • g, ⟨g, rfl⟩, heq⟩⟩
  · have hr0' : i.val % (E + 1) ≠ 0 := hr0
    simp only [hr0', ↓reduceIte]
    have hB0 : oagBChain H p E i.castSucc =
        PlusSub p (E + 1 - r) (H ⟨q, by omega⟩) ⊓ (H ⟨q + 1, by omega⟩).toAddSubgroup := by
      unfold oagBChain; simp [Fin.val_castSucc, q, r, hr0]
    by_cases hrE : r = E
    · have hrE' : i.val % (E + 1) = E := hrE
      simp only [hrE', ↓reduceIte, realize_strictDimForm hp]
      have hB1 : oagBChain H p E i.succ = (H ⟨q + 1, by omega⟩).toAddSubgroup := by
        unfold oagBChain
        have hi1 : i.val + 1 = (q + 1) * (E + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hm1 : (i.val + 1) % (E + 1) = 0 := by rw [hi1, Nat.mul_mod_left]
        have hd1 : (i.val + 1) / (E + 1) = q + 1 := by rw [hi1, Nat.mul_div_cancel _ (Nat.succ_pos E)]
        simp only [Fin.val_succ, hm1, ↓reduceDIte]
        have heq : (⟨(i.val + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨q + 1, by omega⟩ := Fin.ext hd1
        rw [heq]
      rw [hB0, hB1, show E + 1 - r = 1 by omega,
        plusSub_inf_sup_pPowSub (le_refl 1) (le_refl 1) (hH (show (⟨q, by omega⟩ : Fin (t + 1)) < ⟨q + 1, by omega⟩ by simp [Fin.lt_def])),
        hsub_drop]
      simp only [HasStrictDimAtLeast, HasSubDim, PlusMem, mem_sup_iff_exists, mem_pPowSub, pow_one,
        mem_PlusSub_iff_of_pos (le_refl 1)]
      constructor
      · rintro ⟨u, hu, hind⟩
        refine ⟨u, hu, fun c hcp hcne ⟨w, hw, _, ⟨g, rfl⟩, heq⟩ => ?_⟩
        apply hind c hcp hcne
        intro H' hH'
        obtain ⟨h, hh, g', rfl⟩ := hw H' hH'
        exact ⟨h, hh, g' + g, by rw [heq, smul_add]; abel⟩
      · rintro ⟨u, hu, hind⟩
        refine ⟨u, hu, fun c hcp hcne hplus => ?_⟩
        apply hind c hcp hcne
        exact ⟨_, fun H' hH' => by simpa [pow_one] using hplus H' hH', 0, ⟨0, by simp⟩, by simp⟩
    · have hrE' : i.val % (E + 1) ≠ E := hrE
      simp only [hrE', ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      have hB1 : oagBChain H p E i.succ =
          PlusSub p (E - r) (H ⟨q, by omega⟩) ⊓ (H ⟨q + 1, by omega⟩).toAddSubgroup := by
        unfold oagBChain
        have hm1 : (i.val + 1) % (E + 1) = r + 1 := by
          have : i.val + 1 = q * (E + 1) + (r + 1) := by omega
          rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hne1 : (i.val + 1) % (E + 1) ≠ 0 := by omega
        have hd1 : (i.val + 1) / (E + 1) = q := by
          have : i.val + 1 = (r + 1) + (E + 1) * q := by rw [Nat.mul_comm (E + 1) q]; omega
          rw [this, Nat.add_mul_div_left _ _ (Nat.succ_pos E), Nat.div_eq_of_lt (by omega), zero_add]
        dsimp only
        simp only [Fin.val_succ, hm1, Nat.succ_ne_zero, ↓reduceDIte, show E + 1 - (r + 1) = E - r by omega]
        have heq1 : (⟨(i.val + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨q, by omega⟩ := Fin.ext hd1
        have heq2 : (⟨(i.val + 1) / (E + 1) + 1, by omega⟩ : Fin (t + 1)) = ⟨q + 1, by omega⟩ :=
          Fin.ext (by simp [hd1])
        rw [heq1, heq2]
      have hlt_q : (⟨q, by omega⟩ : Fin (t + 1)) < ⟨q + 1, by omega⟩ := by simp [Fin.lt_def]
      rw [hB0, hB1,
        plusSub_inf_sup_pPowSub (by omega) (by omega) (hH hlt_q),
        plusSub_inf_sup_pPowSub (by omega) (by omega) (hH hlt_q),
        hsub_drop]
      have hk2_ne : E + 1 - i.val % (E + 1) ≠ 0 := by omega
      simp only [HasQuotDimAtLeast, HasSubDim, hk2_ne, ↓reduceIte, mem_sup_iff_exists, mem_pPowSub, pow_one,
        mem_PlusSub_iff_of_pos (show 1 ≤ E - r by omega),
        mem_PlusSub_iff_of_pos (show 1 ≤ E + 1 - r by omega)]
      constructor
      · rintro ⟨u, hu, hind⟩
        exact ⟨u, hu, fun c hcp hcne ⟨w, hw, _, ⟨g, rfl⟩, heq⟩ => hind c hcp hcne ⟨w, hw, g, heq⟩⟩
      · rintro ⟨u, hu, hind⟩
        exact ⟨u, hu, fun c hcp hcne ⟨w, hw, g, heq⟩ => hind c hcp hcne ⟨w, hw, p • g, ⟨g, rfl⟩, heq⟩⟩

end OAGBChain

section TwoChainFormula

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A single 2-chain congruence item: `(term, bIdx, pIdx, stepOff)` representing
    `y - (term + stepOff • step(bIdx)) ∈ oagBChain bIdx ⊔ pChain pIdx`.
    Valid items satisfy:
    - if `bIdx.val % (E + 1) ≠ 0`, then `stepOff = 0` and `pIdx.val ≤ E + 1 - bIdx.val % (E + 1)`;
    - if `stepOff ≠ 0`, then `bIdx.val % (E + 1) = 0` and `IsDiscreteAt (H (bIdx / (E + 1)))`. -/
abbrev TwoChainItem (n t E : ℕ) :=
  LinTerm n × Fin (t * (E + 1) + 1) × Fin (E + 2) × ℤ

/-- Syntactic validity of a `TwoChainItem` (for `p` prime, `E ≥ 1`). -/
def TwoChainItem.Valid {n t E : ℕ} (x : TwoChainItem n t E) : Prop :=
  let r := x.2.1.val % (E + 1)
  (r ≠ 0 → x.2.2.2 = 0 ∧ x.2.2.1.val ≤ E + 1 - r) ∧
  (1 ≤ x.2.2.1.val)

/-- Semantic center of a `TwoChainItem`: `t.eval xs + stepOff • step(H q)`. -/
def TwoChainItem.center {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m)
    (xs : Fin n → G) (env : Fin m → CSub G)
    (steps : Fin (t + 1) → G) (x : TwoChainItem n t E) : G :=
  if h : x.2.1.val % (E + 1) = 0 then
    let q : Fin (t + 1) := ⟨x.2.1.val / (E + 1), by
      have hu := x.2.1.isLt
      have hdiv : x.2.1.val / (E + 1) ≤ t := by
        have := Nat.div_le_div_right (c := E + 1) (show x.2.1.val ≤ t * (E + 1) by omega)
        rwa [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this
      omega⟩
    x.1.eval xs + x.2.2.2 • steps q
  else
    x.1.eval xs

/-- Syntactic OAG formula for `x1.center - x2.center ∈ oagBChain (max u1 u2) ⊔ pChain (min e1 e2)`. -/
def oagTwoChainPairForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (x1 x2 : TwoChainItem n t E) : OAGForm n m :=
  let u1 := x1.2.1
  let u2 := x2.2.1
  let u := max u1 u2
  let e := min x1.2.2.1 x2.2.2.1
  let r := u.val % (E + 1)
  let q : Fin (t + 1) := ⟨u.val / (E + 1), by
    have hu := u.isLt
    have hdiv : u.val / (E + 1) ≤ t := by
      have := Nat.div_le_div_right (c := E + 1) (show u.val ≤ t * (E + 1) by omega)
      rwa [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this
    omega⟩
  let diff := x1.1.sub x2.1
  let eNat := if e.val ≤ E then e.val else 0
  if r = 0 then
    let k1 : ℤ := if u1 = u then x1.2.2.2 else 0
    let k2 : ℤ := if u2 = u then x2.2.2.2 else 0
    let kEff : ℤ := k2 - k1
    .atom (.congr diff (Hs q) kEff p eNat)
  else
    let kPlus := E + 1 - r
    if e.val ≤ E then
      .atom (.congrPlusMod diff (Hs q) p kPlus e.val)
    else
      .atom (.congrPlus diff (Hs q) p 0)

theorem isGroupQF_oagTwoChainPairForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (x1 x2 : TwoChainItem n t E) :
    (oagTwoChainPairForm Hs p x1 x2).isGroupQF = true := by
  dsimp only [oagTwoChainPairForm]
  split_ifs <;> simp [OAGForm.isGroupQF]

/-- Key helper: if `IsStep H step` and `H < H'`, then `step ∈ H'`. -/
theorem step_mem_of_lt {H H' : CSub G} {step : G} (hstep : IsStep H step) (hlt : H < H') :
    step ∈ H' := by
  obtain ⟨hpos, hnotH, hmin⟩ := hstep
  by_contra hnotH'
  -- Since `H < H'`, pick `v ∈ H' \ H` with `v > 0`.
  have hex : ∃ v ∈ H', 0 < v ∧ v ∉ H := by
    by_contra hall; push Not at hall
    apply not_le_of_gt hlt
    intro v hv
    rcases lt_trichotomy v 0 with hneg | rfl | hpos'
    · have hpos_neg : 0 < -v := neg_pos.2 hneg
      have := hall (-v) (H'.neg_mem hv) hpos_neg
      simpa using H.neg_mem this
    · exact H.zero_mem
    · exact hall v hv hpos'
  obtain ⟨v, hvH', hvpos, hvnotH⟩ := hex
  have hv_lt : v < step := by
    by_contra hge; push Not at hge
    exact hnotH' (H'.convex' (le_of_lt hpos) hge hvH')
  -- `step - v > 0` and `step - v ∉ H`? By `hmin v hvpos hvnotH`, `step - v ≤ 0 ∨ step - v ∈ H`!
  -- Wait: `hstep` is `IsStep H step`! Let's check its exact fields!
  rcases hmin v hvpos hvnotH with hle | hmemH
  · exact not_lt_of_ge (sub_nonpos.1 hle) hv_lt
  · exact hnotH' (by
      have := H'.add_mem (le_of_lt hlt _ hmemH) hvH'
      simpa using this)

theorem realize_oagTwoChainPairForm {n m t E : ℕ} {p : ℕ} (hp : p.Prime)
    (Hs : Fin (t + 1) → SubTerm m) (xs : Fin n → G) (env : Fin m → CSub G)
    (hH : StrictMono fun j => (Hs j).eval env)
    (steps : Fin (t + 1) → G)
    (x1 x2 : TwoChainItem n t E)
    (hv1 : x1.Valid) (hv2 : x2.Valid)
    (hstep1 : x1.2.2.2 ≠ 0 → ∀ (h0 : x1.2.1.val % (E + 1) = 0),
      IsStep ((Hs ⟨x1.2.1.val / (E + 1), by
        have hu := x1.2.1.isLt
        have := Nat.div_le_div_right (c := E + 1) (show x1.2.1.val ≤ t * (E + 1) by omega)
        rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩).eval env)
        (steps ⟨x1.2.1.val / (E + 1), by
          have hu := x1.2.1.isLt
          have := Nat.div_le_div_right (c := E + 1) (show x1.2.1.val ≤ t * (E + 1) by omega)
          rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩))
    (hstep2 : x2.2.2.2 ≠ 0 → ∀ (h0 : x2.2.1.val % (E + 1) = 0),
      IsStep ((Hs ⟨x2.2.1.val / (E + 1), by
        have hu := x2.2.1.isLt
        have := Nat.div_le_div_right (c := E + 1) (show x2.2.1.val ≤ t * (E + 1) by omega)
        rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩).eval env)
        (steps ⟨x2.2.1.val / (E + 1), by
          have hu := x2.2.1.isLt
          have := Nat.div_le_div_right (c := E + 1) (show x2.2.1.val ≤ t * (E + 1) by omega)
          rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩)) :
    (oagTwoChainPairForm Hs p x1 x2).Realize xs env ↔
    x1.center Hs xs env steps - x2.center Hs xs env steps ∈
      oagBChain (fun j => (Hs j).eval env) p E (max x1.2.1 x2.2.1) ⊔
      pChain p E (min x1.2.2.1 x2.2.2.1) := by
  let H : Fin (t + 1) → CSub G := fun j => (Hs j).eval env
  set u1 := x1.2.1
  set u2 := x2.2.1
  set u := max u1 u2
  set e := min x1.2.2.1 x2.2.2.1
  set r := u.val % (E + 1)
  have he_pos : 1 ≤ e.val := le_min hv1.2 hv2.2
  -- Helper: if `x` has `u_x < u` and `stepOff ≠ 0`, then `stepOff • step ∈ oagBChain u`!
  have hstep_vanish : ∀ (x : TwoChainItem n t E) (hvx : x.Valid)
      (hsx : x.2.2.2 ≠ 0 → ∀ (h0 : x.2.1.val % (E + 1) = 0),
        IsStep (H ⟨x.2.1.val / (E + 1), by
          have hu := x.2.1.isLt
          have := Nat.div_le_div_right (c := E + 1) (show x.2.1.val ≤ t * (E + 1) by omega)
          rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩)
          (steps ⟨x.2.1.val / (E + 1), by
            have hu := x.2.1.isLt
            have := Nat.div_le_div_right (c := E + 1) (show x.2.1.val ≤ t * (E + 1) by omega)
            rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩)),
      x.2.1 < u → x.center Hs xs env steps - x.1.eval xs ∈ oagBChain H p E u := by
    intro x hvx hsx hlt
    unfold TwoChainItem.center
    split_ifs with h0
    · by_cases hk0 : x.2.2.2 = 0
      · simp [hk0, (oagBChain H p E u).zero_mem]
      · have hst := hsx hk0 h0
        have hqx_le : x.2.1.val / (E + 1) < t + 1 := by
          have hu := x.2.1.isLt
          have h := Nat.div_le_div_right (c := E + 1) (show x.2.1.val ≤ t * (E + 1) by omega)
          rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at h; omega
        have hstep_in : steps ⟨x.2.1.val / (E + 1), hqx_le⟩ ∈ oagBChain H p E u := by
          -- Since `x.2.1 < u` and `x.2.1 % (E + 1) = 0`, `x.2.1.val + 1 ≤ u.val`!
          have hle_succ : (⟨x.2.1.val + 1, by omega⟩ : Fin (t * (E + 1) + 1)) ≤ u :=
            Fin.le_iff_val_le_val.2 (Nat.succ_le_of_lt hlt)
          refine oagBChain_mono hH p E hle_succ ?_
          -- Show `step ∈ oagBChain (x.2.1 + 1)`!
          set qx := x.2.1.val / (E + 1)
          have hmodx : qx * (E + 1) = x.2.1.val := by
            have := Nat.div_add_mod x.2.1.val (E + 1); rw [h0, add_zero, mul_comm] at this; exact this
          have hqx_lt : qx < t := by
            have hu := u.isLt
            have hlt' : x.2.1.val < t * (E + 1) := by omega
            have h1 : qx * (E + 1) < t * (E + 1) := hmodx.symm ▸ hlt'
            exact Nat.lt_of_mul_lt_mul_right h1
          have hstep_Hnext : steps ⟨qx, by omega⟩ ∈ H ⟨qx + 1, by omega⟩ :=
            step_mem_of_lt hst (hH (show (⟨qx, by omega⟩ : Fin (t + 1)) < ⟨qx + 1, by omega⟩ by simp [Fin.lt_def]))
          unfold oagBChain; dsimp only
          by_cases hE0 : E = 0
          · have hm1 : (x.2.1.val + 1) % (E + 1) = 0 := by simp [hE0, Nat.mod_one]
            have hd1 : (x.2.1.val + 1) / (E + 1) = qx + 1 := by simp [qx, hE0]
            simp only [hm1, ↓reduceDIte]
            have heq : (⟨(x.2.1.val + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨qx + 1, by omega⟩ := Fin.ext hd1
            rw [heq]; exact hstep_Hnext
          · have hm1 : (x.2.1.val + 1) % (E + 1) = 1 := by
              have : x.2.1.val + 1 = qx * (E + 1) + 1 := by omega
              rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hd1 : (x.2.1.val + 1) / (E + 1) = qx := by
              have : x.2.1.val + 1 = 1 + (E + 1) * qx := by rw [Nat.mul_comm (E + 1) qx]; omega
              rw [this, Nat.add_mul_div_left _ _ (Nat.succ_pos E), Nat.div_eq_of_lt (by omega), zero_add]
            simp only [hm1, Nat.one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            have heq1 : (⟨(x.2.1.val + 1) / (E + 1), by omega⟩ : Fin (t + 1)) = ⟨qx, by omega⟩ := Fin.ext hd1
            have heq2 : (⟨(x.2.1.val + 1) / (E + 1) + 1, by omega⟩ : Fin (t + 1)) = ⟨qx + 1, by omega⟩ :=
              Fin.ext (by simp [hd1])
            rw [heq1, heq2]
            refine ⟨?_, hstep_Hnext⟩
            change steps ⟨qx, hqx_le⟩ ∈ PlusSub p E (H ⟨qx, hqx_le⟩)
            rw [mem_PlusSub_iff_of_pos (by omega)]
            intro H' hH'
            exact ⟨steps ⟨qx, hqx_le⟩, step_mem_of_lt hst hH', 0, by simp⟩
        have heq_sub : x.1.eval xs + x.2.2.2 • steps ⟨x.2.1.val / (E + 1), hqx_le⟩ - x.1.eval xs =
            x.2.2.2 • steps ⟨x.2.1.val / (E + 1), hqx_le⟩ := by abel
        rw [heq_sub]
        exact (oagBChain H p E u).zsmul_mem hstep_in x.2.2.2
    · simp [(oagBChain H p E u).zero_mem]
  unfold oagTwoChainPairForm
  dsimp only
  by_cases hr0 : r = 0
  · have hr0' : (max x1.2.1 x2.2.1).val % (E + 1) = 0 := hr0
    simp only [hr0', ↓reduceIte, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub]
    set q : Fin (t + 1) := ⟨u.val / (E + 1), by
      have hu := u.isLt
      have hdiv : u.val / (E + 1) ≤ t := by
        have := Nat.div_le_div_right (c := E + 1) (show u.val ≤ t * (E + 1) by omega)
        rwa [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this
      omega⟩
    have hBu : oagBChain H p E u = (H q).toAddSubgroup := by
      have hr0'' : u.val % (E + 1) = 0 := hr0
      unfold oagBChain; simp [hr0'', q]
    rw [hBu]
    -- Compare `x1.center - x2.center` with `(x1.1 - x2.1) - (k2 - k1) • steps q` modulo `H q`!
    let k1 : ℤ := if u1 = u then x1.2.2.2 else 0
    let k2 : ℤ := if u2 = u then x2.2.2.2 else 0
    have hcenter_diff : (x1.center Hs xs env steps - x2.center Hs xs env steps) -
        ((x1.1.eval xs - x2.1.eval xs) - (k2 - k1) • steps q) ∈ H q := by
      have h1 : x1.center Hs xs env steps - (x1.1.eval xs + k1 • steps q) ∈ H q := by
        by_cases hu1 : u1 = u
        · simp only [k1, hu1, ↓reduceIte, TwoChainItem.center]
          have h01 : x1.2.1.val % (E + 1) = 0 := by rw [show x1.2.1 = u from hu1]; exact hr0'
          simp only [h01, ↓reduceDIte]
          have hq1 : ∀ h, (⟨x1.2.1.val / (E + 1), h⟩ : Fin (t + 1)) = q := fun _ =>
            Fin.ext (by simp [q, ← hu1, u1])
          rw [hq1]; simp [(H q).zero_mem]
        · simp only [k1, hu1, ↓reduceIte, zero_zsmul, add_zero]
          have hlt1 : x1.2.1 < u := lt_of_le_of_ne (le_max_left _ _) hu1
          have h := hstep_vanish x1 hv1 hstep1 hlt1
          rw [hBu] at h; exact h
      have h2 : x2.center Hs xs env steps - (x2.1.eval xs + k2 • steps q) ∈ H q := by
        by_cases hu2 : u2 = u
        · simp only [k2, hu2, ↓reduceIte, TwoChainItem.center]
          have h02 : x2.2.1.val % (E + 1) = 0 := by rw [show x2.2.1 = u from hu2]; exact hr0'
          simp only [h02, ↓reduceDIte]
          have hq2 : ∀ h, (⟨x2.2.1.val / (E + 1), h⟩ : Fin (t + 1)) = q := fun _ =>
            Fin.ext (by simp [q, ← hu2, u2])
          rw [hq2]; simp [(H q).zero_mem]
        · simp only [k2, hu2, ↓reduceIte, zero_zsmul, add_zero]
          have hlt2 : x2.2.1 < u := lt_of_le_of_ne (le_max_right _ _) hu2
          have h := hstep_vanish x2 hv2 hstep2 hlt2
          rw [hBu] at h; exact h
      have hsub := (H q).sub_mem h1 h2
      have heq : (x1.center Hs xs env steps - (x1.1.eval xs + k1 • steps q)) -
          (x2.center Hs xs env steps - (x2.1.eval xs + k2 • steps q)) =
          (x1.center Hs xs env steps - x2.center Hs xs env steps) -
          ((x1.1.eval xs - x2.1.eval xs) - (k2 - k1) • steps q) := by
        rw [sub_zsmul]; abel
      rwa [heq] at hsub
    have hmem_shift : x1.center Hs xs env steps - x2.center Hs xs env steps ∈ (H q).toAddSubgroup ⊔ pChain p E e ↔
        (x1.1.eval xs - x2.1.eval xs) - (k2 - k1) • steps q ∈ (H q).toAddSubgroup ⊔ pChain p E e := by
      constructor
      · intro h
        have hsub := ((H q).toAddSubgroup ⊔ pChain p E e).sub_mem h (AddSubgroup.mem_sup_left hcenter_diff)
        simpa using hsub
      · intro h
        have hadd := ((H q).toAddSubgroup ⊔ pChain p E e).add_mem (AddSubgroup.mem_sup_left hcenter_diff) h
        simpa using hadd
    rw [hmem_shift]
    -- Now check `k2 - k1 = 0` vs `≠ 0` and `e.val ≤ E` vs `> E`!
    have hkeff_eq : ((if x2.2.1 = max x1.2.1 x2.2.1 then x2.2.2.2 else 0) -
        if x1.2.1 = max x1.2.1 x2.2.1 then x1.2.2.2 else 0) = k2 - k1 := rfl
    have he_eq : (min x1.2.2.1 x2.2.2.1).val = e.val := rfl
    simp only [hkeff_eq, he_eq]
    by_cases hkeff : k2 - k1 = 0
    · simp only [hkeff, ↓reduceIte, zero_zsmul, sub_zero]
      dsimp only [pChain]
      by_cases heE : e.val ≤ E
      · have hene : e.val ≠ 0 := by omega
        simp only [heE, ↓reduceIte, hene, mem_sup_iff_exists, mem_pPowSub]
        constructor
        · rintro ⟨h, hh, g, heq⟩; exact ⟨h, hh, (p ^ e.val) • g, ⟨g, rfl⟩, heq⟩
        · rintro ⟨h, hh, _, ⟨g, rfl⟩, heq⟩; exact ⟨h, hh, g, heq⟩
      · simp only [heE, ↓reduceIte, sup_bot_eq]; rfl
    · simp only [hkeff, ↓reduceIte]
      -- Since `k2 - k1 ≠ 0`, either `k1 ≠ 0` (so `u1 = u` and `hstep1` gives `IsStep (H q) (steps q)`)
      -- or `k2 ≠ 0` (so `u2 = u` and `hstep2` gives `IsStep (H q) (steps q)`)!
      have hst_q : IsStep (H q) (steps q) := by
        by_cases hk1 : k1 = 0
        · have hk2 : k2 ≠ 0 := by omega
          have hu2 : u2 = u := by by_contra hne; simp [k2, hne] at hk2
          have hx2k : x2.2.2.2 ≠ 0 := by simpa [k2, hu2] using hk2
          have h02 : x2.2.1.val % (E + 1) = 0 := by rw [show x2.2.1 = u from hu2]; exact hr0'
          have hst2 := hstep2 hx2k h02
          have hq2 : ∀ h, (⟨x2.2.1.val / (E + 1), h⟩ : Fin (t + 1)) = q := fun _ =>
            Fin.ext (by simp [q, ← hu2, u2])
          rwa [hq2] at hst2
        · have hu1 : u1 = u := by by_contra hne; simp [k1, hne] at hk1
          have hx1k : x1.2.2.2 ≠ 0 := by simpa [k1, hu1] using hk1
          have h01 : x1.2.1.val % (E + 1) = 0 := by rw [show x1.2.1 = u from hu1]; exact hr0'
          have hst1 := hstep1 hx1k h01
          have hq1 : ∀ h, (⟨x1.2.1.val / (E + 1), h⟩ : Fin (t + 1)) = q := fun _ =>
            Fin.ext (by simp [q, ← hu1, u1])
          rwa [hq1] at hst1
      dsimp only [pChain]
      by_cases heE : e.val ≤ E
      · have hene : e.val ≠ 0 := by omega
        simp only [heE, ↓reduceIte, hene, mem_sup_iff_exists, mem_pPowSub]
        constructor
        · rintro ⟨step', hst', h, hh, g, heq⟩
          have huniq : step' - steps q ∈ H q := isDiscreteAt_unique_step hst' hst_q
          refine ⟨h + (k2 - k1) • (step' - steps q), (H q).add_mem hh ((H q).zsmul_mem huniq _),
            (p ^ e.val) • g, ⟨g, rfl⟩, ?_⟩
          have h1 : (x1.1.eval xs - x2.1.eval xs) - (k2 - k1) • steps q =
              ((x1.1.eval xs - x2.1.eval xs) - (k2 - k1) • step') + (k2 - k1) • (step' - steps q) := by
            rw [smul_sub]; abel
          rw [h1, heq]; abel
        · rintro ⟨h, hh, _, ⟨g, rfl⟩, heq⟩
          exact ⟨steps q, hst_q, h, hh, g, heq⟩
      · simp only [heE, ↓reduceIte, sup_bot_eq]
        constructor
        · rintro ⟨step', hst', hmem⟩
          have huniq : step' - steps q ∈ H q := isDiscreteAt_unique_step hst' hst_q
          have h1 := (H q).add_mem hmem ((H q).zsmul_mem huniq (k2 - k1))
          have heq : ((x1.1.eval xs - x2.1.eval xs) - (k2 - k1) • step') + (k2 - k1) • (step' - steps q) =
              (x1.1.eval xs - x2.1.eval xs) - (k2 - k1) • steps q := by rw [smul_sub]; abel
          rwa [heq] at h1
        · intro hmem; exact ⟨steps q, hst_q, hmem⟩
  · -- `r ≠ 0`: `u = max u1 u2` is a `PlusSub` level!
    have hr0' : (max x1.2.1 x2.2.1).val % (E + 1) ≠ 0 := hr0
    simp only [hr0', ↓reduceIte]
    -- Both `x1.center - x1.1` and `x2.center - x2.1` lie in `oagBChain u`!
    -- (If `u_i = u`, then `u_i % (E + 1) ≠ 0`, so `center = eval`; if `u_i < u`, by `hstep_vanish`!)
    have hdiff1 : x1.center Hs xs env steps - x1.1.eval xs ∈ oagBChain H p E u := by
      by_cases hu1 : u1 = u
      · unfold TwoChainItem.center
        have h01 : x1.2.1.val % (E + 1) ≠ 0 := by rw [show x1.2.1 = u from hu1]; exact hr0'
        simp [h01, (oagBChain H p E u).zero_mem]
      · exact hstep_vanish x1 hv1 hstep1 (lt_of_le_of_ne (le_max_left _ _) hu1)
    have hdiff2 : x2.center Hs xs env steps - x2.1.eval xs ∈ oagBChain H p E u := by
      by_cases hu2 : u2 = u
      · unfold TwoChainItem.center
        have h02 : x2.2.1.val % (E + 1) ≠ 0 := by rw [show x2.2.1 = u from hu2]; exact hr0'
        simp [h02, (oagBChain H p E u).zero_mem]
      · exact hstep_vanish x2 hv2 hstep2 (lt_of_le_of_ne (le_max_right _ _) hu2)
    have hmem_shift : x1.center Hs xs env steps - x2.center Hs xs env steps ∈ oagBChain H p E u ⊔ pChain p E e ↔
        x1.1.eval xs - x2.1.eval xs ∈ oagBChain H p E u ⊔ pChain p E e := by
      have hd : (x1.center Hs xs env steps - x2.center Hs xs env steps) - (x1.1.eval xs - x2.1.eval xs) ∈
          oagBChain H p E u := by
        have := (oagBChain H p E u).sub_mem hdiff1 hdiff2
        have heq : (x1.center Hs xs env steps - x1.1.eval xs) - (x2.center Hs xs env steps - x2.1.eval xs) =
            (x1.center Hs xs env steps - x2.center Hs xs env steps) - (x1.1.eval xs - x2.1.eval xs) := by abel
        rwa [heq] at this
      constructor
      · intro h
        have := (oagBChain H p E u ⊔ pChain p E e).sub_mem h (AddSubgroup.mem_sup_left hd)
        simpa using this
      · intro h
        have := (oagBChain H p E u ⊔ pChain p E e).add_mem (AddSubgroup.mem_sup_left hd) h
        simpa using this
    rw [hmem_shift]
    -- Show `e.val ≤ E + 1 - r` (hence `e.val ≤ E`!) from `hv1` / `hv2`!
    have hr_lt : r < E + 1 := Nat.mod_lt u.val (Nat.succ_pos E)
    have he_le_k : e.val ≤ E + 1 - r := by
      rcases le_total u1 u2 with hle | hge
      · have hu_eq : u = u2 := max_eq_right hle
        have h02 : u2.val % (E + 1) ≠ 0 := hu_eq ▸ hr0'
        have h2 := (hv2.1 h02).2
        have hr2 : r = u2.val % (E + 1) := by simp [r, hu_eq]
        calc e.val ≤ x2.2.2.1.val := min_le_right _ _
          _ ≤ E + 1 - u2.val % (E + 1) := h2
          _ = E + 1 - r := by rw [hr2]
      · have hu_eq : u = u1 := max_eq_left hge
        have h01 : u1.val % (E + 1) ≠ 0 := hu_eq ▸ hr0'
        have h1 := (hv1.1 h01).2
        have hr1 : r = u1.val % (E + 1) := by simp [r, hu_eq]
        calc e.val ≤ x1.2.2.1.val := min_le_left _ _
          _ ≤ E + 1 - u1.val % (E + 1) := h1
          _ = E + 1 - r := by rw [hr1]
    have heE : (min x1.2.2.1 x2.2.2.1).val ≤ E := by
      have : (min x1.2.2.1 x2.2.2.1).val = e.val := rfl
      omega
    have hk_pos : 1 ≤ E + 1 - r := by omega
    have hk_ne : E + 1 - (max x1.2.1 x2.2.1).val % (E + 1) ≠ 0 := by
      have : (max x1.2.1 x2.2.1).val % (E + 1) = r := rfl
      omega
    have he_ne : (min x1.2.2.1 x2.2.2.1).val ≠ 0 := by omega
    simp only [heE, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_sub, he_ne, hk_ne]
    -- Rewrite `oagBChain H p E u ⊔ pChain p E e` via `plusSub_inf_sup_pPowSub`!
    have hq_lt : u.val / (E + 1) < t := by
      have hu := u.isLt
      have hmod : (u.val / (E + 1)) * (E + 1) + r = u.val := by rw [mul_comm]; exact Nat.div_add_mod u.val (E + 1)
      by_contra hge; push Not at hge
      have : t * (E + 1) ≤ (u.val / (E + 1)) * (E + 1) := Nat.mul_le_mul_right (E + 1) hge
      omega
    have hBu : oagBChain H p E u =
        PlusSub p (E + 1 - r) (H ⟨u.val / (E + 1), by omega⟩) ⊓ (H ⟨u.val / (E + 1) + 1, by omega⟩).toAddSubgroup := by
      have hr0'' : u.val % (E + 1) ≠ 0 := hr0
      unfold oagBChain; simp [hr0'', r]
    have hPe : pChain (G := G) p E e = pPowSub p e.val := by
      have heE' : e.val ≤ E := heE
      dsimp only [pChain]; simp [heE']
    rw [hBu, hPe, plusSub_inf_sup_pPowSub he_le_k hk_pos
      (hH (show (⟨u.val / (E + 1), by omega⟩ : Fin (t + 1)) < ⟨u.val / (E + 1) + 1, by omega⟩ by simp [Fin.lt_def]))]
    simp only [mem_sup_iff_exists, mem_pPowSub, mem_PlusSub_iff_of_pos hk_pos]
    constructor
    · rintro ⟨w, hw, g, heq⟩; exact ⟨w, hw, (p ^ e.val) • g, ⟨g, rfl⟩, heq⟩
    · rintro ⟨w, hw, _, ⟨g, rfl⟩, heq⟩; exact ⟨w, hw, g, heq⟩

/-- Conjunction of pairwise consistency over a list of `TwoChainItem`s. -/
def crtConsistentForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (L : List (TwoChainItem n t E)) : OAGForm n m :=
  OAGForm.bigAnd (L.flatMap fun x => L.map fun z => oagTwoChainPairForm Hs p x z)

theorem isGroupQF_bigAnd' {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.isGroupQF = true) : (OAGForm.bigAnd l).isGroupQF = true := by
  induction l with
  | nil => simp [OAGForm.bigAnd, OAGForm.tru, OAGForm.isGroupQF]
  | cons a tl ih =>
    simp only [OAGForm.bigAnd, OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true]
    exact ⟨⟨h a (by simp), ⟨ih (fun φ hφ => h φ (by simp [hφ])), trivial⟩⟩, trivial⟩

theorem isGroupQF_bigOr' {n m : ℕ} (l : List (OAGForm n m))
    (h : ∀ φ ∈ l, φ.isGroupQF = true) : (OAGForm.bigOr l).isGroupQF = true := by
  induction l with
  | nil => simp [OAGForm.bigOr, OAGForm.isGroupQF]
  | cons a tl ih =>
    simp only [OAGForm.bigOr, OAGForm.or, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true]
    exact ⟨⟨h a (by simp), trivial⟩, ih (fun φ hφ => h φ (by simp [hφ]))⟩

theorem isGroupQF_crtConsistentForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (L : List (TwoChainItem n t E)) :
    (crtConsistentForm Hs p L).isGroupQF = true := by
  unfold crtConsistentForm
  refine isGroupQF_bigAnd' _ fun φ hφ => ?_
  obtain ⟨x, _, hmap⟩ := List.mem_flatMap.1 hφ
  obtain ⟨z, _, rfl⟩ := List.mem_map.1 hmap
  exact isGroupQF_oagTwoChainPairForm Hs p x z

theorem realize_crtConsistentForm {n m t E : ℕ} {p : ℕ} (hp : p.Prime)
    (Hs : Fin (t + 1) → SubTerm m) (xs : Fin n → G) (env : Fin m → CSub G)
    (hH : StrictMono fun j => (Hs j).eval env)
    (steps : Fin (t + 1) → G)
    (L : List (TwoChainItem n t E))
    (hval : ∀ x ∈ L, x.Valid)
    (hsteps : ∀ x ∈ L, x.2.2.2 ≠ 0 → ∀ (h0 : x.2.1.val % (E + 1) = 0),
      IsStep ((Hs ⟨x.2.1.val / (E + 1), by
        have hu := x.2.1.isLt
        have := Nat.div_le_div_right (c := E + 1) (show x.2.1.val ≤ t * (E + 1) by omega)
        rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩).eval env)
        (steps ⟨x.2.1.val / (E + 1), by
          have hu := x.2.1.isLt
          have := Nat.div_le_div_right (c := E + 1) (show x.2.1.val ≤ t * (E + 1) by omega)
          rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩)) :
    (crtConsistentForm Hs p L).Realize xs env ↔
    ∃ y : G, ∀ x ∈ L, y - x.center Hs xs env steps ∈
      oagBChain (fun j => (Hs j).eval env) p E x.2.1 ⊔ pChain p E x.2.2.1 := by
  have hcrt := exists_two_chain_crt_iff (oagBChain (fun j => (Hs j).eval env) p E)
    (oagBChain_mono hH p E) (pChain p E) (pChain_anti p E)
    (L.map fun x => (x.center Hs xs env steps, x.2.1, x.2.2.1))
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hcrt
  rw [hcrt]
  unfold crtConsistentForm
  rw [OAGForm.realize_bigAnd]
  simp only [List.mem_flatMap, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro hall x hx z hz
    have hpair := hall _ x hx z hz rfl
    exact (realize_oagTwoChainPairForm hp Hs xs env hH steps x z (hval x hx) (hval z hz)
      (hsteps x hx) (hsteps z hz)).1 hpair
  · intro hall φ x hx z hz hφ
    subst hφ
    exact (realize_oagTwoChainPairForm hp Hs xs env hH steps x z (hval x hx) (hval z hz)
      (hsteps x hx) (hsteps z hz)).2 (hall x hx z hz)

/-! ### Section 3b: Graded Log-Index, Greedy Small-Index Selection, and `twoChainCongrForm` -/

theorem relIdx_inf_left (N K : AddSubgroup G) : relIdx N (N ⊓ K) = relIdx N K := by
  have heq : (N ⊓ K).addSubgroupOf N = K.addSubgroupOf N := by
    ext ⟨u, hu⟩; simp [hu]
  unfold relIdx; rw [heq]

theorem minDivIdx_anti {M E : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (L1 L2 : List (Fin (M + 1) × Fin (E + 2))) (e : ℕ)
    (hsub : ∀ x ∈ L1, x ∈ L2) :
    minDivIdx divP L2 e ≤ minDivIdx divP L1 e := by
  rcases minDivIdx_eq_mem_or_last divP L1 e with hlast | ⟨x, hx1, hlt, heq⟩
  · rw [hlast]; exact Fin.le_last _
  · rw [heq]; exact minDivIdx_le divP L2 e x (hsub x hx1) hlt

theorem minDivIdx_append {M E : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (L1 L2 : List (Fin (M + 1) × Fin (E + 2))) (e : ℕ) :
    minDivIdx divP (L1 ++ L2) e = min (minDivIdx divP L1 e) (minDivIdx divP L2 e) := by
  apply le_antisymm
  · exact le_min (minDivIdx_anti divP L1 (L1 ++ L2) e fun x hx => List.mem_append_left _ hx)
                 (minDivIdx_anti divP L2 (L1 ++ L2) e fun x hx => List.mem_append_right _ hx)
  · rcases minDivIdx_eq_mem_or_last divP (L1 ++ L2) e with hlast | ⟨x, hx, hlt, heq⟩
    · rw [hlast]; exact Fin.le_last _
    · rw [heq]
      rcases List.mem_append.1 hx with h1 | h2
      · exact le_trans (min_le_left _ _) (minDivIdx_le divP L1 e x h1 hlt)
      · exact le_trans (min_le_right _ _) (minDivIdx_le divP L2 e x h2 hlt)

theorem relIdx_chain_range {M : ℕ} (W : Fin (M + 1) → AddSubgroup G) (hW : Monotone W)
    (a b : Fin (M + 1)) (hab : a ≤ b) :
    relIdx (W b) (W a) =
      (Finset.univ.filter fun u : Fin M => a.val ≤ u.val ∧ u.val < b.val).prod
        fun u => relIdx (W u.succ) (W u.castSucc) := by
  let d := b.val - a.val
  let V : Fin (d + 1) → AddSubgroup G := fun i => W ⟨a.val + i.val, by have := b.isLt; omega⟩
  have hV : Monotone V := fun i j hij => hW (by
    change a.val + i.val ≤ a.val + j.val; have : i.val ≤ j.val := hij; omega)
  have htele := relIdx_chain_telescope V hV
  have hV0 : V 0 = W a := by
    dsimp only [V]; congr 1
  have hVlast : V (Fin.last d) = W b := by
    dsimp only [V]; congr 1; exact Fin.ext (by simp [d]; have : a.val ≤ b.val := hab; omega)
  rw [hV0, hVlast] at htele
  rw [htele]
  refine Finset.prod_bij (fun (i : Fin d) _ => (⟨a.val + i.val, by have := b.isLt; omega⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.isLt; omega
  · intro i _ j _ hij
    have := congrArg Fin.val hij; dsimp only at this
    exact Fin.ext (by omega)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨⟨u.val - a.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro i _
    dsimp only [V]
    congr 1

/-- Addition on `Option ℕ` where `none` represents `∞` (or `> D_cap`). -/
def optAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

/-- Sum of capped step dimensions on `[a, b)`, returning `none` if any step hits `D_cap + 1`. -/
def rangeDim {M D_cap : ℕ} (d : Fin M → Fin (D_cap + 2)) (a b : Fin (M + 1)) : Option ℕ :=
  (List.finRange M).foldl (fun acc u =>
    if a.val ≤ u.val ∧ u.val < b.val then
      if (d u).val ≤ D_cap then optAdd acc (some (d u).val) else none
    else acc) (some 0)

theorem rangeDim_eq_none_iff {M D_cap : ℕ} (d : Fin M → Fin (D_cap + 2)) (a b : Fin (M + 1)) :
    rangeDim d a b = none ↔ ∃ u : Fin M, a.val ≤ u.val ∧ u.val < b.val ∧ (d u).val = D_cap + 1 := by
  unfold rangeDim
  suffices ∀ (l : List (Fin M)) (acc : Option ℕ),
      l.foldl (fun acc u =>
        if a.val ≤ u.val ∧ u.val < b.val then
          if (d u).val ≤ D_cap then optAdd acc (some (d u).val) else none
        else acc) acc = none ↔
      acc = none ∨ ∃ u ∈ l, a.val ≤ u.val ∧ u.val < b.val ∧ (d u).val = D_cap + 1 by
    simpa [List.mem_finRange] using this (List.finRange M) (some 0)
  intro l
  induction l with
  | nil => intro acc; simp
  | cons u tl ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [ih]
    by_cases hr : a.val ≤ u.val ∧ u.val < b.val
    · simp only [hr, ↓reduceIte, true_and]
      by_cases hd : (d u).val ≤ D_cap
      · simp only [hd, ↓reduceIte]
        have hne : (d u).val ≠ D_cap + 1 := by omega
        simp only [hne, false_or]
        cases acc with
        | none => simp [optAdd]
        | some s => simp [optAdd]
      · have heq : (d u).val = D_cap + 1 := by have := (d u).isLt; omega
        simp [hd, heq]
    · simp only [hr, ↓reduceIte]; tauto

theorem rangeDim_eq_some_sum {M D_cap : ℕ} (d : Fin M → Fin (D_cap + 2)) (a b : Fin (M + 1))
    (hall : ∀ u : Fin M, a.val ≤ u.val → u.val < b.val → (d u).val ≤ D_cap) :
    rangeDim d a b = some ((Finset.univ.filter fun u : Fin M => a.val ≤ u.val ∧ u.val < b.val).sum
      fun u => (d u).val) := by
  unfold rangeDim
  suffices ∀ (l : List (Fin M)) (s : ℕ),
      (∀ u ∈ l, a.val ≤ u.val → u.val < b.val → (d u).val ≤ D_cap) →
      l.foldl (fun acc u =>
        if a.val ≤ u.val ∧ u.val < b.val then
          if (d u).val ≤ D_cap then optAdd acc (some (d u).val) else none
        else acc) (some s) =
      some (s + (l.map fun u => if a.val ≤ u.val ∧ u.val < b.val then (d u).val else 0).sum) by
    have h := this (List.finRange M) 0 (fun u _ => hall u)
    rw [h, zero_add]
    congr 1
    rw [Finset.sum_filter, Fin.sum_univ_def]
  intro l
  induction l with
  | nil => intro s _; simp
  | cons u tl ih =>
    intro s hl
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases hr : a.val ≤ u.val ∧ u.val < b.val
    · have hd : (d u).val ≤ D_cap := hl u (by simp) hr.1 hr.2
      simp only [hr, and_self, hd, ↓reduceIte]
      change List.foldl _ (some (s + (d u).val)) tl = _
      rw [ih (s + (d u).val) (fun v hv => hl v (by simp [hv]))]
      congr 1; omega
    · simp only [hr, ↓reduceIte, zero_add]
      exact ih s (fun v hv => hl v (by simp [hv]))

/-- Specification of `rangeDim` against `relIdx (B b ⊔ pPowSub p 1) (B a ⊔ pPowSub p 1)`. -/
theorem rangeDim_spec {p M D_cap : ℕ} (hp : p.Prime)
    (B : Fin (M + 1) → AddSubgroup G) (hB : Monotone B)
    (d : Fin M → Fin (D_cap + 2))
    (hd : ∀ u : Fin M,
      ((d u).val ≤ D_cap →
        relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1) = p ^ (d u).val) ∧
      ((d u).val = D_cap + 1 →
        relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1) = 0 ∨
        p ^ (D_cap + 1) ≤ relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1)))
    (a b : Fin (M + 1)) (hab : a ≤ b) :
    match rangeDim d a b with
    | some s => relIdx (B b ⊔ pPowSub p 1) (B a ⊔ pPowSub p 1) = p ^ s
    | none =>
      relIdx (B b ⊔ pPowSub p 1) (B a ⊔ pPowSub p 1) = 0 ∨
      p ^ (D_cap + 1) ≤ relIdx (B b ⊔ pPowSub p 1) (B a ⊔ pPowSub p 1) := by
  let W : Fin (M + 1) → AddSubgroup G := fun u => B u ⊔ pPowSub p 1
  have hW : Monotone W := fun i j hij => sup_le_sup_right (hB hij) _
  have hrange := relIdx_chain_range W hW a b hab
  cases h : rangeDim d a b with
  | some s =>
    have hall : ∀ u : Fin M, a.val ≤ u.val → u.val < b.val → (d u).val ≤ D_cap := by
      intro u ha hb
      by_contra hgt
      have heq : (d u).val = D_cap + 1 := by have := (d u).isLt; omega
      have hnone : rangeDim d a b = none := (rangeDim_eq_none_iff d a b).2 ⟨u, ha, hb, heq⟩
      rw [h] at hnone; cases hnone
    have hsum := rangeDim_eq_some_sum d a b hall
    rw [h] at hsum; injection hsum with hs
    dsimp only
    rw [hs, hrange, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact (hd u).1 (hall u hu.1 hu.2)
  | none =>
    obtain ⟨u0, ha0, hb0, hd0⟩ := (rangeDim_eq_none_iff d a b).1 h
    let S := Finset.univ.filter fun u : Fin M => a.val ≤ u.val ∧ u.val < b.val
    have hu0S : u0 ∈ S := by simp [S, ha0, hb0]
    rw [hrange]
    change S.prod (fun u => relIdx (W u.succ) (W u.castSucc)) = 0 ∨
      p ^ (D_cap + 1) ≤ S.prod (fun u => relIdx (W u.succ) (W u.castSucc))
    by_cases hzero : ∃ u ∈ S, relIdx (W u.succ) (W u.castSucc) = 0
    · left; obtain ⟨u, huS, hz⟩ := hzero
      exact Finset.prod_eq_zero huS hz
    · right
      push Not at hzero
      have hpos_all : ∀ u ∈ S, 1 ≤ relIdx (W u.succ) (W u.castSucc) := fun u hu =>
        Nat.one_le_iff_ne_zero.2 (hzero u hu)
      have hu0_ge : p ^ (D_cap + 1) ≤ relIdx (W u0.succ) (W u0.castSucc) := by
        rcases (hd u0).2 hd0 with hz | hge
        · exact absurd hz (hzero u0 hu0S)
        · exact hge
      rw [← Finset.mul_prod_erase S _ hu0S]
      have hrest : 1 ≤ (S.erase u0).prod (fun u => relIdx (W u.succ) (W u.castSucc)) :=
        Finset.one_le_prod' fun u hu => hpos_all u (Finset.mem_of_mem_erase hu)
      calc p ^ (D_cap + 1) = p ^ (D_cap + 1) * 1 := (mul_one _).symm
        _ ≤ relIdx (W u0.succ) (W u0.castSucc) *
            (S.erase u0).prod (fun u => relIdx (W u.succ) (W u.castSucc)) :=
          Nat.mul_le_mul hu0_ge hrest

/-- Graded log-index of `L2` in `L1` computed from capped adjacent dimensions `d`. -/
def gradedLogIdx {M E D_cap : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (d : Fin M → Fin (D_cap + 2))
    (L1 L2 : List (Fin (M + 1) × Fin (E + 2))) : Option ℕ :=
  (List.finRange E).foldl (fun acc e =>
    optAdd acc (rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val))) (some 0)

theorem gradedLogIdx_eq_none_iff {M E D_cap : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (d : Fin M → Fin (D_cap + 2)) (L1 L2 : List (Fin (M + 1) × Fin (E + 2))) :
    gradedLogIdx divP d L1 L2 = none ↔
      ∃ e : Fin E, rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val) = none := by
  unfold gradedLogIdx
  suffices ∀ (l : List (Fin E)) (acc : Option ℕ),
      l.foldl (fun acc e =>
        optAdd acc (rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val))) acc = none ↔
      acc = none ∨ ∃ e ∈ l, rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val) = none by
    simpa [List.mem_finRange] using this (List.finRange E) (some 0)
  intro l
  induction l with
  | nil => intro acc; simp
  | cons e tl ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [ih]
    cases acc <;> cases rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val) <;>
      simp [optAdd]

theorem gradedLogIdx_eq_some_sum {M E D_cap : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (d : Fin M → Fin (D_cap + 2)) (L1 L2 : List (Fin (M + 1) × Fin (E + 2)))
    (f : Fin E → ℕ)
    (hf : ∀ e : Fin E, rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val) = some (f e)) :
    gradedLogIdx divP d L1 L2 = some (Finset.univ.sum f) := by
  unfold gradedLogIdx
  suffices ∀ (l : List (Fin E)) (s : ℕ),
      l.foldl (fun acc e =>
        optAdd acc (rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val))) (some s) =
      some (s + (l.map f).sum) by
    have h := this (List.finRange E) 0
    rw [h, zero_add, Fin.sum_univ_def]
  intro l
  induction l with
  | nil => intro s; simp
  | cons e tl ih =>
    intro s
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hf e]
    change List.foldl _ (some (s + f e)) tl = _
    rw [ih (s + f e)]; congr 1; omega

/-- If every single element `x ∈ S` has `gradedLogIdx divP d L1 (L1 ++ [x]) ≠ none`,
    then `gradedLogIdx divP d L1 (L1 ++ S) ≠ none`! -/
theorem gradedLogIdx_ne_none_of_mem {M E D_cap : ℕ} (divP : Fin (M + 1) → Fin (M + 1))
    (d : Fin M → Fin (D_cap + 2)) (L1 S : List (Fin (M + 1) × Fin (E + 2)))
    (hS : ∀ x ∈ S, gradedLogIdx divP d L1 (L1 ++ [x]) ≠ none) :
    gradedLogIdx divP d L1 (L1 ++ S) ≠ none := by
  intro hnone
  obtain ⟨e, he⟩ := (gradedLogIdx_eq_none_iff divP d L1 (L1 ++ S)).1 hnone
  obtain ⟨u, hlo, hhi, hdu⟩ := (rangeDim_eq_none_iff d _ _).1 he
  rcases minDivIdx_eq_mem_or_last divP (L1 ++ S) e.val with hlast | ⟨x, hx, hlt, hmin_eq⟩
  · have hle : minDivIdx divP L1 e.val ≤ Fin.last M := Fin.le_last _
    rw [hlast] at hlo; have : (minDivIdx divP L1 e.val).val ≤ M := hle; omega
  · rcases List.mem_append.1 hx with hx1 | hxS
    · have hle1 := minDivIdx_le divP L1 e.val x hx1 hlt
      rw [hmin_eq] at hlo; have : (minDivIdx divP L1 e.val).val ≤ (divP^[e.val] x.1).val := hle1; omega
    · apply hS x hxS
      rw [gradedLogIdx_eq_none_iff]
      refine ⟨e, (rangeDim_eq_none_iff d _ _).2 ⟨u, ?_, hhi, hdu⟩⟩
      have hle_x := minDivIdx_le divP (L1 ++ [x]) e.val x (by simp) hlt
      rw [hmin_eq] at hlo
      have : (minDivIdx divP (L1 ++ [x]) e.val).val ≤ (divP^[e.val] x.1).val := hle_x
      omega

/-- Specification of `gradedLogIdx` against `relIdx (interTwoChain B P L1) (interTwoChain B P L2)`. -/
theorem gradedLogIdx_spec {p M E D_cap : ℕ} (hp : p.Prime)
    (B : Fin (M + 1) → AddSubgroup G) (hB : Monotone B)
    (divP : Fin (M + 1) → Fin (M + 1))
    (hdivP : ∀ u (x : G), p • x ∈ B u ↔ x ∈ B (divP u))
    (hdivP_last : divP (Fin.last M) = Fin.last M)
    (d : Fin M → Fin (D_cap + 2))
    (hd : ∀ u : Fin M,
      ((d u).val ≤ D_cap →
        relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1) = p ^ (d u).val) ∧
      ((d u).val = D_cap + 1 →
        relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1) = 0 ∨
        p ^ (D_cap + 1) ≤ relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1)))
    (L1 L2 : List (Fin (M + 1) × Fin (E + 2)))
    (hsub : ∀ x ∈ L1, x ∈ L2)
    (htop : (Fin.last M, Fin.last (E + 1)) ∈ L1)
    (hlow : ∀ x ∈ L2, x.2.val ≤ E ∨ x ∈ L1) :
    let P := pChain (G := G) p E
    let N1 := interTwoChain B P L1
    let N2 := interTwoChain B P L2
    match gradedLogIdx divP d L1 L2 with
    | some s => relIdx N1 N2 = p ^ s
    | none => relIdx N1 N2 = 0 ∨ p ^ (D_cap + 1) ≤ relIdx N1 N2 := by
  intro P N1 N2
  have hgrad := graded_index_eq hp B hB divP hdivP hdivP_last L1 L2 hsub htop hlow
  cases h : gradedLogIdx divP d L1 L2 with
  | some s =>
    have hall : ∀ e : Fin E, ∃ v, rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val) = some v := by
      intro e
      cases hre : rangeDim d (minDivIdx divP L2 e.val) (minDivIdx divP L1 e.val) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        have hnone := (gradedLogIdx_eq_none_iff divP d L1 L2).2 ⟨e, hre⟩
        rw [h] at hnone; cases hnone
    choose f hf using hall
    have hsum := gradedLogIdx_eq_some_sum divP d L1 L2 f hf
    rw [h] at hsum; injection hsum with hs
    dsimp only
    rw [hs, hgrad, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hspec := rangeDim_spec hp B hB d hd _ _ (minDivIdx_anti divP L1 L2 e.val hsub)
    rw [hf e] at hspec; exact hspec
  | none =>
    obtain ⟨e0, he0⟩ := (gradedLogIdx_eq_none_iff divP d L1 L2).1 h
    rw [hgrad]
    by_cases hzero : ∃ e : Fin E,
        relIdx (B (minDivIdx divP L1 e.val) ⊔ pPowSub p 1)
               (B (minDivIdx divP L2 e.val) ⊔ pPowSub p 1) = 0
    · left; obtain ⟨e, hz⟩ := hzero
      exact Finset.prod_eq_zero (Finset.mem_univ e) hz
    · right
      push Not at hzero
      have he0_spec := rangeDim_spec hp B hB d hd _ _ (minDivIdx_anti divP L1 L2 e0.val hsub)
      rw [he0] at he0_spec
      have he0_ge : p ^ (D_cap + 1) ≤
          relIdx (B (minDivIdx divP L1 e0.val) ⊔ pPowSub p 1)
                 (B (minDivIdx divP L2 e0.val) ⊔ pPowSub p 1) := by
        rcases he0_spec with hz | hge
        · exact absurd hz (hzero e0)
        · exact hge
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e0)]
      have hrest : 1 ≤ (Finset.univ.erase e0).prod fun e : Fin E =>
          relIdx (B (minDivIdx divP L1 e.val) ⊔ pPowSub p 1)
                 (B (minDivIdx divP L2 e.val) ⊔ pPowSub p 1) :=
        Finset.one_le_prod' fun e _ => Nat.one_le_iff_ne_zero.2 (hzero e)
      calc p ^ (D_cap + 1) = p ^ (D_cap + 1) * 1 := (mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul he0_ge hrest

/-! ### Greedy Small-Index Selection (Computable) -/

/-- One round of greedy small-index selection: add the first `j ∉ J` with `logs j = some s`
    and `s < k + sum_J`, if any. -/
def greedySmallStep {k : ℕ} (logs : Fin k → Option ℕ) (J : List (Fin k)) : List (Fin k) :=
  let thresh := k + (J.map fun i => (logs i).getD 0).sum
  match (List.finRange k).find? fun j =>
    !(J.contains j) && match logs j with | some s => decide (s < thresh) | none => false with
  | some j => j :: J
  | none => J

/-- Run `k` rounds of `greedySmallStep` starting from `[]`. -/
def greedySmall {k : ℕ} (logs : Fin k → Option ℕ) : List (Fin k) :=
  (greedySmallStep logs)^[k] []

theorem greedySmallStep_nodup {k : ℕ} (logs : Fin k → Option ℕ) (J : List (Fin k)) (hnd : J.Nodup) :
    (greedySmallStep logs J).Nodup := by
  unfold greedySmallStep
  dsimp only
  split
  · rename_i j hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hp
    exact List.nodup_cons.2 ⟨hp.1, hnd⟩
  · exact hnd

theorem greedySmallStep_mem_some {k : ℕ} (logs : Fin k → Option ℕ) (J : List (Fin k))
    (hJ : ∀ i ∈ J, ∃ s, logs i = some s) :
    ∀ i ∈ greedySmallStep logs J, ∃ s, logs i = some s := by
  unfold greedySmallStep
  dsimp only
  split
  · rename_i j hfind
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hiJ
    · have hp := List.find?_some hfind
      simp only [Bool.and_eq_true] at hp
      cases hlj : logs i with
      | none => simp [hlj] at hp
      | some s => exact ⟨s, rfl⟩
    · exact hJ i hiJ
  · exact hJ

/-- Stronger clean invariant for `greedySmallStep`: after `r` steps from `[]`,
    `(J.map (fun i => (logs i).getD 0)).sum ≤ k * (2 ^ J.length - 1)` AND `J.Nodup`
    AND either `J.length = r` or `greedySmallStep logs J = J`! -/
theorem greedySmallStep_inv {k : ℕ} (logs : Fin k → Option ℕ) :
    ∀ r : ℕ,
      let J := (greedySmallStep logs)^[r] []
      J.Nodup ∧
      (∀ i ∈ J, ∃ s, logs i = some s) ∧
      (J.map fun i => (logs i).getD 0).sum ≤ k * (2 ^ J.length - 1) ∧
      (J.length = r ∨ greedySmallStep logs J = J) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rcases ih with ⟨hnd, hsome, hsum, hlen⟩
    rw [Function.iterate_succ_apply']
    set J := (greedySmallStep logs)^[r] []
    refine ⟨greedySmallStep_nodup logs J hnd, greedySmallStep_mem_some logs J hsome, ?_, ?_⟩
    · unfold greedySmallStep; dsimp only
      split
      · rename_i j hfind
        have hp := List.find?_some hfind
        simp only [Bool.and_eq_true] at hp
        cases hlj : logs j with
        | none => simp [hlj] at hp
        | some s =>
          simp only [hlj, decide_eq_true_eq] at hp
          simp only [List.map_cons, List.sum_cons, List.length_cons, hlj, Option.getD_some]
          have hpow : 1 ≤ 2 ^ J.length := Nat.one_le_two_pow
          have h1 : s + (J.map fun i => (logs i).getD 0).sum ≤
              k + 2 * (J.map fun i => (logs i).getD 0).sum := by omega
          have h2 : k + 2 * (k * (2 ^ J.length - 1)) = k * (2 ^ (J.length + 1) - 1) := by
            have : 2 ^ (J.length + 1) = 2 * 2 ^ J.length := by ring
            rw [this]
            zify [hpow, show 1 ≤ 2 * 2 ^ J.length by omega]
            ring
          calc s + (J.map fun i => (logs i).getD 0).sum
              ≤ k + 2 * (J.map fun i => (logs i).getD 0).sum := h1
            _ ≤ k + 2 * (k * (2 ^ J.length - 1)) := by omega
            _ = k * (2 ^ (J.length + 1) - 1) := h2
      · exact hsum
    · unfold greedySmallStep; dsimp only
      split
      · rename_i j hfind
        rcases hlen with hl | hfix
        · left; simp [hl]
        · exfalso
          have hne : (greedySmallStep logs J).length ≠ J.length := by
            unfold greedySmallStep; dsimp only; rw [hfind]; simp
          exact hne (congrArg List.length hfix)
      · rename_i hfind
        right
        rw [hfind]

theorem greedySmall_spec {k : ℕ} (logs : Fin k → Option ℕ) :
    let J := greedySmall logs
    J.Nodup ∧
    (∀ i ∈ J, ∃ s, logs i = some s) ∧
    (J.map fun i => (logs i).getD 0).sum ≤ k * (2 ^ k - 1) ∧
    (∀ j : Fin k, j ∉ J →
      logs j = none ∨ ∃ s, logs j = some s ∧ k + (J.map fun i => (logs i).getD 0).sum ≤ s) := by
  obtain ⟨hnd, hsome, hsum, hlen⟩ := greedySmallStep_inv logs k
  change (greedySmall logs).Nodup at hnd
  change ∀ i ∈ greedySmall logs, ∃ s, logs i = some s at hsome
  change ((greedySmall logs).map fun i => (logs i).getD 0).sum ≤
    k * (2 ^ (greedySmall logs).length - 1) at hsum
  change (greedySmall logs).length = k ∨ greedySmallStep logs (greedySmall logs) = greedySmall logs at hlen
  set J := greedySmall logs
  have hlen_le : J.length ≤ k := by
    have := hnd.length_le_card; simpa using this
  have hsum_k : (J.map fun i => (logs i).getD 0).sum ≤ k * (2 ^ k - 1) := by
    have hpow : 2 ^ J.length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlen_le
    exact le_trans hsum (Nat.mul_le_mul_left k (Nat.sub_le_sub_right hpow 1))
  refine ⟨hnd, hsome, hsum_k, fun j hj => ?_⟩
  rcases hlen with hfull | hfix
  · exfalso
    have hsub : J.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup hnd, hfull]; simp)
    have : j ∈ J.toFinset := by rw [hsub]; exact Finset.mem_univ j
    exact hj (List.mem_toFinset.1 this)
  · cases hlj : logs j with
    | none => left; rfl
    | some s =>
      right; refine ⟨s, rfl, ?_⟩
      by_contra hlt; push Not at hlt
      have hfind_none : ((List.finRange k).find? fun i =>
          !(J.contains i) && match logs i with
            | some s => decide (s < k + (J.map fun i => (logs i).getD 0).sum)
            | none => false) = none := by
        cases hf : (List.finRange k).find? _ with
        | none => rfl
        | some i =>
          exfalso
          have hne : (greedySmallStep logs J).length ≠ J.length := by
            unfold greedySmallStep; dsimp only; rw [hf]; simp
          exact hne (congrArg List.length hfix)
      have hall := List.find?_eq_none.1 hfind_none j (List.mem_finRange j)
      simp [hlj, hlt] at hall
      exact hj hall

/-! ### Combinatorial Enumeration Helpers (Computable) -/

/-- All sublists of a list `l` (used for inclusion-exclusion over `J`). -/
def allSubsets {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: tl =>
    let rest := allSubsets tl
    rest ++ rest.map (a :: ·)

theorem allSubsets_nodup_sub {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) :
    (∀ s ∈ allSubsets l, s.Nodup ∧ ∀ x ∈ s, x ∈ l) ∧
    (∀ S : Finset α, (∀ x ∈ S, x ∈ l) → ∃! s ∈ allSubsets l, s.toFinset = S) := by
  induction l with
  | nil =>
    refine ⟨by simp [allSubsets], fun S hS => ?_⟩
    have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by simpa using hS x hx
    subst hSe
    exact ⟨[], by simp [allSubsets], fun s ⟨hs, _⟩ => by simpa [allSubsets] using hs⟩
  | cons a tl ih =>
    obtain ⟨ha_not, hnd_tl⟩ := List.nodup_cons.1 hnd
    obtain ⟨h1, h2⟩ := ih hnd_tl
    constructor
    · intro s hs
      simp only [allSubsets, List.mem_append, List.mem_map] at hs
      rcases hs with hs | ⟨t, ht, rfl⟩
      · exact ⟨(h1 s hs).1, fun x hx => List.mem_cons_of_mem a ((h1 s hs).2 x hx)⟩
      · refine ⟨List.nodup_cons.2 ⟨fun ha => ha_not ((h1 t ht).2 a ha), (h1 t ht).1⟩,
          fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a ((h1 t ht).2 x hx')
    · intro S hS
      by_cases haS : a ∈ S
      · obtain ⟨t, ⟨ht_mem, ht_eq⟩, ht_uniq⟩ := h2 (S.erase a) (fun x hx => by
          have ⟨hne, hxS⟩ := Finset.mem_erase.1 hx
          rcases List.mem_cons.1 (hS x hxS) with rfl | htl
          · exact absurd rfl hne
          · exact htl)
        refine ⟨a :: t, ⟨by simp [allSubsets]; exact Or.inr ht_mem, ?_⟩, ?_⟩
        · rw [List.toFinset_cons, ht_eq, Finset.insert_erase haS]
        · rintro s ⟨hs_mem, hs_eq⟩
          simp only [allSubsets, List.mem_append, List.mem_map] at hs_mem
          rcases hs_mem with hs_tl | ⟨t', ht', rfl⟩
          · exfalso
            have ha_s : a ∈ s := List.mem_toFinset.1 (hs_eq.symm ▸ haS)
            exact ha_not ((h1 s hs_tl).2 a ha_s)
          · congr 1
            apply ht_uniq t' ⟨ht', ?_⟩
            have ha_t' : a ∉ t' := fun h => ha_not ((h1 t' ht').2 a h)
            rw [← hs_eq, List.toFinset_cons, Finset.erase_insert (by simpa using ha_t')]
      · obtain ⟨t, ⟨ht_mem, ht_eq⟩, ht_uniq⟩ := h2 S (fun x hx => by
          rcases List.mem_cons.1 (hS x hx) with rfl | htl
          · exact absurd hx haS
          · exact htl)
        refine ⟨t, ⟨by simp [allSubsets]; left; exact ht_mem, ht_eq⟩, ?_⟩
        rintro s ⟨hs_mem, hs_eq⟩
        simp only [allSubsets, List.mem_append, List.mem_map] at hs_mem
        rcases hs_mem with hs_tl | ⟨t', _, rfl⟩
        · exact ht_uniq s ⟨hs_tl, hs_eq⟩
        · exfalso; apply haS; rw [← hs_eq]; simp

/-- All Boolean lists of length `n`. -/
def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := allBools n
    rest.map (false :: ·) ++ rest.map (true :: ·)

theorem mem_allBools_iff (n : ℕ) (bs : List Bool) :
    bs ∈ allBools n ↔ bs.length = n := by
  induction n generalizing bs with
  | zero =>
    simp only [allBools, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allBools, List.mem_append, List.mem_map]
    cases bs with
    | nil => simp
    | cons b tl =>
      cases b <;> simp [ih]

/-- All functions `Fin M → Fin (B + 1)` as a computable list. -/
def allFinFuns : (M B : ℕ) → List (Fin M → Fin (B + 1))
  | 0, _ => [Fin.elim0]
  | M + 1, B =>
    (List.finRange (B + 1)).flatMap fun v =>
      (allFinFuns M B).map fun f => Fin.cons v f

theorem mem_allFinFuns {M B : ℕ} (f : Fin M → Fin (B + 1)) :
    f ∈ allFinFuns M B := by
  induction M with
  | zero =>
    simp only [allFinFuns, List.mem_singleton]
    ext i; exact Fin.elim0 i
  | succ M ih =>
    simp only [allFinFuns, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, List.mem_finRange _, fun i => f i.succ, ih _, ?_⟩
    ext i; refine Fin.cases ?_ ?_ i <;> simp

/-! ### `dimTupleForm` and `twoChainCongrForm` -/

/-- Formula asserting that each step `u : Fin (t * (E + 1))` of `oagBChain` has capped dimension `d u`. -/
def dimTupleForm {n m t E D_cap : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (d : Fin (t * (E + 1)) → Fin (D_cap + 2)) : OAGForm n m :=
  OAGForm.bigAnd ((List.finRange (t * (E + 1))).map fun u =>
    if (d u).val ≤ D_cap then
      OAGForm.and (oagStepDimForm Hs p E u (d u).val)
                  (OAGForm.not (oagStepDimForm Hs p E u ((d u).val + 1)))
    else
      oagStepDimForm Hs p E u (D_cap + 1))

theorem isGroupQF_dimTupleForm {n m t E D_cap : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (d : Fin (t * (E + 1)) → Fin (D_cap + 2)) :
    (dimTupleForm (n := n) Hs p d).isGroupQF = true := by
  unfold dimTupleForm
  refine isGroupQF_bigAnd' _ fun φ hφ => ?_
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hφ
  split_ifs
  · simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true]
    exact ⟨⟨isGroupQF_oagStepDimForm Hs p E u _,
      ⟨⟨isGroupQF_oagStepDimForm Hs p E u _, trivial⟩, trivial⟩⟩, trivial⟩
  · exact isGroupQF_oagStepDimForm Hs p E u _

theorem exists_dimTuple {n m t E D_cap : ℕ} {p : ℕ} (hp : p.Prime)
    (Hs : Fin (t + 1) → SubTerm m) (xs : Fin n → G) (env : Fin m → CSub G)
    (hH : StrictMono fun j => (Hs j).eval env) :
    ∃ d : Fin (t * (E + 1)) → Fin (D_cap + 2), (dimTupleForm Hs p d).Realize xs env := by
  classical
  have hex_u : ∀ u : Fin (t * (E + 1)), ∃ v : Fin (D_cap + 2),
      if v.val ≤ D_cap then
        (oagStepDimForm (n := n) Hs p E u v.val).Realize xs env ∧
        ¬ (oagStepDimForm (n := n) Hs p E u (v.val + 1)).Realize xs env
      else
        (oagStepDimForm (n := n) Hs p E u (D_cap + 1)).Realize xs env := by
    intro u
    by_cases hcap : (oagStepDimForm (n := n) Hs p E u (D_cap + 1)).Realize xs env
    · refine ⟨Fin.last (D_cap + 1), ?_⟩
      have hnot : ¬ (Fin.last (D_cap + 1)).val ≤ D_cap := by simp
      simp [hnot, hcap]
    · -- Find the largest `r ≤ D_cap` such that `oagStepDimForm Hs p E u r` holds!
      have h0 : (oagStepDimForm (n := n) Hs p E u 0).Realize xs env := by
        rw [realize_oagStepDimForm hp Hs xs env hH u 0]
        exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ _ ⟨i, _⟩ => Fin.elim0 i⟩
      suffices ∀ k : ℕ, k ≤ D_cap + 1 →
          ¬ (oagStepDimForm (n := n) Hs p E u k).Realize xs env →
          ∃ r < k, (oagStepDimForm (n := n) Hs p E u r).Realize xs env ∧
            ¬ (oagStepDimForm (n := n) Hs p E u (r + 1)).Realize xs env by
        obtain ⟨r, hr_lt, hr_yes, hr_no⟩ := this (D_cap + 1) (le_refl _) hcap
        refine ⟨⟨r, by omega⟩, ?_⟩
        simp only [show r ≤ D_cap by omega, ↓reduceIte]
        exact ⟨hr_yes, hr_no⟩
      intro k
      induction k with
      | zero => intro _ hno; exact absurd h0 hno
      | succ k ih =>
        intro hk hno
        by_cases hk_yes : (oagStepDimForm (n := n) Hs p E u k).Realize xs env
        · exact ⟨k, Nat.lt_succ_self k, hk_yes, hno⟩
        · obtain ⟨r, hr_lt, hr_yes, hr_no⟩ := ih (by omega) hk_yes
          exact ⟨r, Nat.lt_succ_of_lt hr_lt, hr_yes, hr_no⟩
  choose d hd using hex_u
  refine ⟨d, ?_⟩
  unfold dimTupleForm
  rw [OAGForm.realize_bigAnd]
  intro φ hφ
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hφ
  have hdu := hd u
  split_ifs with hle
  · simp only [hle, ↓reduceIte] at hdu
    simpa [OAGForm.realize_and, OAGForm.realize_not] using hdu
  · simp only [hle, ↓reduceIte] at hdu
    exact hdu

theorem realize_dimTupleForm_relIdx {n m t E D_cap : ℕ} {p : ℕ} (hp : p.Prime)
    (Hs : Fin (t + 1) → SubTerm m) (xs : Fin n → G) (env : Fin m → CSub G)
    (hH : StrictMono fun j => (Hs j).eval env)
    (d : Fin (t * (E + 1)) → Fin (D_cap + 2))
    (hreal : (dimTupleForm Hs p d).Realize xs env) :
    let B := oagBChain (fun j => (Hs j).eval env) p E
    ∀ u : Fin (t * (E + 1)),
      ((d u).val ≤ D_cap →
        relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1) = p ^ (d u).val) ∧
      ((d u).val = D_cap + 1 →
        relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1) = 0 ∨
        p ^ (D_cap + 1) ≤ relIdx (B u.succ ⊔ pPowSub p 1) (B u.castSucc ⊔ pPowSub p 1)) := by
  intro B u
  unfold dimTupleForm at hreal
  rw [OAGForm.realize_bigAnd] at hreal
  have hu := hreal _ (List.mem_map.2 ⟨u, List.mem_finRange u, rfl⟩)
  have hle_B : B u.castSucc ⊔ pPowSub p 1 ≤ B u.succ ⊔ pPowSub p 1 :=
    sup_le_sup_right (oagBChain_mono hH p E (Fin.castSucc_le_succ u)) _
  have hp_mem : ∀ g : G, p • g ∈ B u.castSucc ⊔ pPowSub p 1 := fun g =>
    AddSubgroup.mem_sup_right ⟨g, by simp⟩
  constructor
  · intro hle
    simp only [hle, ↓reduceIte, OAGForm.realize_and, OAGForm.realize_not] at hu
    have h1 := (realize_oagStepDimForm hp Hs xs env hH u (d u).val).1 hu.1
    have h2 : ¬ HasSubDim p (B u.castSucc ⊔ pPowSub p 1) (B u.succ ⊔ pPowSub p 1) ((d u).val + 1) := fun h =>
      hu.2 ((realize_oagStepDimForm hp Hs xs env hH u ((d u).val + 1)).2 h)
    exact relIdx_eq_pow_of_exact_hasSubDim hp hle_B hp_mem h1 h2
  · intro heq
    have hnot : ¬ (d u).val ≤ D_cap := by omega
    simp only [hnot, ↓reduceIte] at hu
    have h1 := (realize_oagStepDimForm hp Hs xs env hH u (D_cap + 1)).1 hu
    exact relIdx_ge_pow_of_hasSubDim hp hp_mem h1

/-- Single `d`-branch of `twoChainCongrForm` (for fixed capped step-dimension tuple `d`). -/
def twoChainCongrBranch {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (pos forb : List (TwoChainItem n t E))
    (d : Fin (t * (E + 1)) → Fin (forb.length * 2 ^ forb.length + 2)) : OAGForm n m :=
  let k := forb.length
  let M := t * (E + 1)
  let divP := oagDivP (t := t) E
  let L1 : List (Fin (M + 1) × Fin (E + 2)) :=
    (Fin.last M, Fin.last (E + 1)) :: pos.map fun x => (x.2.1, x.2.2.1)
  let logs : Fin k → Option ℕ := fun j =>
    let z := forb[j.val]
    gradedLogIdx divP d L1 (L1 ++ [(z.2.1, z.2.2.1)])
  let J : List (Fin k) := greedySmall logs
  let LJ := L1 ++ J.map fun j => let z := forb[j.val]; (z.2.1, z.2.2.1)
  let sJ : ℕ := (gradedLogIdx divP d L1 LJ).getD 0
  let subsets := allSubsets J
  let weights : List (List (Fin k) × ℤ) := subsets.map fun S =>
    let LS := L1 ++ S.map fun j => let z := forb[j.val]; (z.2.1, z.2.2.1)
    let sS : ℕ := (gradedLogIdx divP d L1 LS).getD 0
    (S, (-1 : ℤ) ^ S.length * ((p ^ (sJ - sS) : ℕ) : ℤ))
  OAGForm.bigOr ((allBools subsets.length).filterMap fun bs =>
    let ieSum : ℤ := (weights.zip bs).foldl (fun acc wb =>
      if wb.2 then acc + wb.1.2 else acc) 0
    if 0 < ieSum then
      some (OAGForm.bigAnd ((subsets.zip bs).map fun Sb =>
        let φS := crtConsistentForm Hs p (pos ++ Sb.1.map fun j => forb[j.val])
        if Sb.2 then φS else OAGForm.not φS))
    else none)

theorem isGroupQF_twoChainCongrBranch {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (pos forb : List (TwoChainItem n t E))
    (d : Fin (t * (E + 1)) → Fin (forb.length * 2 ^ forb.length + 2)) :
    (twoChainCongrBranch Hs p pos forb d).isGroupQF = true := by
  unfold twoChainCongrBranch
  dsimp only
  refine isGroupQF_bigOr' _ fun ψ hψ => ?_
  obtain ⟨bs, _, hbs⟩ := List.mem_filterMap.1 hψ
  split_ifs at hbs with hpos
  injection hbs with hψ_eq; subst hψ_eq
  refine isGroupQF_bigAnd' _ fun χ hχ => ?_
  obtain ⟨Sb, _, rfl⟩ := List.mem_map.1 hχ
  split_ifs
  · exact isGroupQF_crtConsistentForm Hs p _
  · simp [OAGForm.not, OAGForm.isGroupQF, isGroupQF_crtConsistentForm]

/-- Computable group-QF formula deciding satisfiability of a single-prime 2-chain congruence
    system `pos` (positive congruences) and `forb` (forbidden congruences). -/
def twoChainCongrForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (pos forb : List (TwoChainItem n t E)) : OAGForm n m :=
  if forb.isEmpty then
    crtConsistentForm Hs p pos
  else
    let k := forb.length
    let D_cap := k * 2 ^ k
    let M := t * (E + 1)
    OAGForm.and (crtConsistentForm Hs p pos)
      (OAGForm.bigOr ((allFinFuns M (D_cap + 1)).map fun d =>
        OAGForm.and (dimTupleForm Hs p d) (twoChainCongrBranch Hs p pos forb d)))

theorem isGroupQF_twoChainCongrForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (pos forb : List (TwoChainItem n t E)) :
    (twoChainCongrForm Hs p pos forb).isGroupQF = true := by
  unfold twoChainCongrForm
  split_ifs
  · exact isGroupQF_crtConsistentForm Hs p pos
  · simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true]
    refine ⟨⟨isGroupQF_crtConsistentForm Hs p pos, ⟨?_, trivial⟩⟩, trivial⟩
    refine isGroupQF_bigOr' _ fun φ hφ => ?_
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hφ
    simp only [OAGForm.and, OAGForm.not, OAGForm.isGroupQF, Bool.and_eq_true]
    exact ⟨⟨isGroupQF_dimTupleForm Hs p d, ⟨isGroupQF_twoChainCongrBranch Hs p pos forb d, trivial⟩⟩, trivial⟩

/-- Helper: foldl of `weights.zip bs` equals sum over zipped elements. -/
theorem foldl_zip_ieSum {α : Type*} (l : List (α × ℤ)) (bs : List Bool) :
    ∀ acc : ℤ,
      (l.zip bs).foldl (fun a wb => if wb.2 then a + wb.1.2 else a) acc =
      acc + ((l.zip bs).map fun wb => if wb.2 then wb.1.2 else 0).sum := by
  induction l generalizing bs with
  | nil => intro acc; simp
  | cons a tl ih =>
    intro acc
    cases bs with
    | nil => simp
    | cons b btl =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih btl]
      cases b <;> simp <;> ring

set_option maxHeartbeats 400000 in
/-- Main realization theorem for `twoChainCongrForm`! -/
theorem realize_twoChainCongrForm {n m t E : ℕ} {p : ℕ} (hp : p.Prime)
    (Hs : Fin (t + 1) → SubTerm m) (xs : Fin n → G) (env : Fin m → CSub G)
    (hH : StrictMono fun j => (Hs j).eval env)
    (hHtop : (Hs (Fin.last t)).eval env = ⊤)
    (steps : Fin (t + 1) → G)
    (pos forb : List (TwoChainItem n t E))
    (hval_pos : ∀ x ∈ pos, x.Valid)
    (hval_forb : ∀ z ∈ forb, z.Valid)
    (hforb_le : ∀ z ∈ forb, z.2.2.1.val ≤ E)
    (hsteps_pos : ∀ x ∈ pos, x.2.2.2 ≠ 0 → ∀ (_h0 : x.2.1.val % (E + 1) = 0),
      IsStep ((Hs ⟨x.2.1.val / (E + 1), by
        have hu := x.2.1.isLt
        have := Nat.div_le_div_right (c := E + 1) (show x.2.1.val ≤ t * (E + 1) by omega)
        rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩).eval env)
        (steps ⟨x.2.1.val / (E + 1), by
          have hu := x.2.1.isLt
          have := Nat.div_le_div_right (c := E + 1) (show x.2.1.val ≤ t * (E + 1) by omega)
          rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩))
    (hsteps_forb : ∀ z ∈ forb, z.2.2.2 ≠ 0 → ∀ (_h0 : z.2.1.val % (E + 1) = 0),
      IsStep ((Hs ⟨z.2.1.val / (E + 1), by
        have hu := z.2.1.isLt
        have := Nat.div_le_div_right (c := E + 1) (show z.2.1.val ≤ t * (E + 1) by omega)
        rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩).eval env)
        (steps ⟨z.2.1.val / (E + 1), by
          have hu := z.2.1.isLt
          have := Nat.div_le_div_right (c := E + 1) (show z.2.1.val ≤ t * (E + 1) by omega)
          rw [Nat.mul_div_cancel _ (Nat.succ_pos E)] at this; omega⟩)) :
    (twoChainCongrForm Hs p pos forb).Realize xs env ↔
    ∃ y : G,
      (∀ x ∈ pos, y - x.center Hs xs env steps ∈
        oagBChain (fun j => (Hs j).eval env) p E x.2.1 ⊔ pChain p E x.2.2.1) ∧
      (∀ z ∈ forb, y - z.center Hs xs env steps ∉
        oagBChain (fun j => (Hs j).eval env) p E z.2.1 ⊔ pChain p E z.2.2.1) := by
  classical
  let H := fun j => (Hs j).eval env
  let B := oagBChain H p E
  let P := pChain (G := G) p E
  unfold twoChainCongrForm
  by_cases hemp : forb.isEmpty
  · simp only [hemp, ↓reduceIte]
    have hnil : forb = [] := List.isEmpty_iff.1 hemp
    subst hnil
    simp only [List.not_mem_nil, false_implies, implies_true, and_true]
    exact realize_crtConsistentForm hp Hs xs env hH steps pos hval_pos hsteps_pos
  · rw [if_neg hemp]
    dsimp only
    rw [OAGForm.realize_and, OAGForm.realize_bigOr]
    let k := forb.length
    let D_cap := k * 2 ^ k
    let M := t * (E + 1)
    let divP := oagDivP (t := t) E
    let L1 : List (Fin (M + 1) × Fin (E + 2)) :=
      (Fin.last M, Fin.last (E + 1)) :: pos.map fun x => (x.2.1, x.2.2.1)
    let N : AddSubgroup G := interTwoChain B P L1
    have htop_eq : B (Fin.last M) ⊔ P (Fin.last (E + 1)) = ⊤ := by
      have hBtop : B (Fin.last M) = ⊤ := by
        change oagBChain H p E (Fin.last M) = ⊤
        unfold oagBChain
        have hm0 : (Fin.last M).val % (E + 1) = 0 := by simp [M]
        simp only [hm0, ↓reduceDIte]
        have hq : (⟨(Fin.last M).val / (E + 1), by
            have := (Fin.last M).isLt; simp [M]⟩ : Fin (t + 1)) = Fin.last t := by
          ext; simp [M, Nat.mul_div_cancel _ (Nat.succ_pos E)]
        rw [hq]; change (H (Fin.last t)).toAddSubgroup = ⊤
        rw [show H (Fin.last t) = ⊤ from hHtop]; rfl
      rw [hBtop, top_sup_eq]
    have hN_mem : ∀ v : G, v ∈ N ↔ ∀ x ∈ pos, v ∈ B x.2.1 ⊔ P x.2.2.1 := by
      intro v
      dsimp only [N]
      rw [mem_interTwoChain]
      simp only [L1, List.mem_cons, List.mem_map, forall_eq_or_imp, htop_eq,
        AddSubgroup.mem_top, true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    -- Both directions require `crtConsistentForm Hs p pos`, which gives `y0`!
    have hpos_iff := realize_crtConsistentForm hp Hs xs env hH steps pos hval_pos hsteps_pos
    -- Rewrite LHS/RHS assuming `y0` exists:
    suffices hcore : ∀ (y0 : G),
        (∀ x ∈ pos, y0 - x.center Hs xs env steps ∈ B x.2.1 ⊔ P x.2.2.1) →
        ((∃ φ ∈ (allFinFuns (t * (E + 1)) (forb.length * 2 ^ forb.length + 1)).map fun d =>
          OAGForm.and (dimTupleForm Hs p d) (twoChainCongrBranch Hs p pos forb d),
          φ.Realize xs env) ↔
        ∃ y : G, y - y0 ∈ N ∧ ∀ z ∈ forb, y - z.center Hs xs env steps ∉ B z.2.1 ⊔ P z.2.2.1) by
      constructor
      · rintro ⟨hpos, hdisj⟩
        obtain ⟨y0, hy0⟩ := hpos_iff.1 hpos
        obtain ⟨y, hyN, hav⟩ := (hcore y0 hy0).1 hdisj
        refine ⟨y, fun x hx => ?_, hav⟩
        have h1 := (B x.2.1 ⊔ P x.2.2.1).add_mem ((hN_mem _).1 hyN x hx) (hy0 x hx)
        simpa [sub_add_sub_cancel] using h1
      · rintro ⟨y, hypos, hyforb⟩
        refine ⟨hpos_iff.2 ⟨y, hypos⟩, (hcore y hypos).2 ⟨y, by simp [N.zero_mem], hyforb⟩⟩
    intro y0 hy0
    -- For ANY `d` satisfying `dimTupleForm Hs p d`, `twoChainCongrBranch` is equivalent to
    -- `∃ y, y - y0 ∈ N ∧ ∀ z ∈ forb, y - z.center ∉ B z.2.1 ⊔ P z.2.2.1`!
    have hfor_d : ∀ (d : Fin (t * (E + 1)) → Fin (forb.length * 2 ^ forb.length + 2)),
        (dimTupleForm Hs p d).Realize xs env →
        ((twoChainCongrBranch Hs p pos forb d).Realize xs env ↔
        ∃ y : G, y - y0 ∈ N ∧ ∀ z ∈ forb, y - z.center Hs xs env steps ∉ B z.2.1 ⊔ P z.2.2.1) := by
      intro d hd_real
      unfold twoChainCongrBranch
      dsimp only
      have hd_rel := realize_dimTupleForm_relIdx hp Hs xs env hH d hd_real
      let forb' : List (G × AddSubgroup G) :=
        forb.map fun z => (z.center Hs xs env steps, B z.2.1 ⊔ P z.2.2.1)
      have hlen' : forb'.length = forb.length := List.length_map _
      let logs : Fin forb.length → Option ℕ := fun j =>
        let z := forb[j.val]
        gradedLogIdx divP d L1 (L1 ++ [(z.2.1, z.2.2.1)])
      -- For every `S : List (Fin forb.length)`, `interTwoChain B P (L1 ++ S') = finsetSubInf N forb' hlen' S.toFinset`!
      have hinter_eq : ∀ (S : List (Fin forb.length)),
          interTwoChain B P (L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)) =
          finsetSubInf N forb' hlen' S.toFinset := by
        intro S; ext v
        rw [mem_interTwoChain, finsetSubInf_mem_iff]
        simp only [List.mem_append, List.mem_map, List.mem_toFinset]
        constructor
        · intro hall
          refine ⟨(mem_interTwoChain B P L1 v).2 fun x hx => hall x (Or.inl hx), fun j hj => ?_⟩
          have := hall _ (Or.inr ⟨j, hj, rfl⟩)
          simpa [forb'] using this
        · rintro ⟨hvN, hvS⟩ x (hx1 | ⟨j, hj, rfl⟩)
          · exact (mem_interTwoChain B P L1 v).1 hvN x hx1
          · simpa [forb'] using hvS j hj
      -- For every `S : List (Fin forb.length)`, `gradedLogIdx_spec` applies to `L1` and `L1 ++ S'`!
      have hgrad_S : ∀ (S : List (Fin forb.length)),
          match gradedLogIdx divP d L1 (L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)) with
          | some s => relIdx N (finsetSubInf N forb' hlen' S.toFinset) = p ^ s
          | none => relIdx N (finsetSubInf N forb' hlen' S.toFinset) = 0 ∨
                    p ^ (D_cap + 1) ≤ relIdx N (finsetSubInf N forb' hlen' S.toFinset) := by
        intro S
        have hspec := gradedLogIdx_spec hp B (oagBChain_mono hH p E) divP
          (oagBChain_divP hp) (oagDivP_last (t := t) E) d hd_rel L1
          (L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1))
          (fun x hx => List.mem_append_left _ hx) (by simp [L1, M])
          (fun x hx => by
            rcases List.mem_append.1 hx with h1 | h2
            · right; exact h1
            · left; obtain ⟨j, _, rfl⟩ := List.mem_map.1 h2
              exact hforb_le _ (List.getElem_mem j.isLt))
        dsimp only at hspec
        rwa [hinter_eq S] at hspec
      -- Single element `logs j` matches `relIdx N forb'[j].2`!
      have hlogs_spec : ∀ j : Fin forb.length,
          match logs j with
          | some s => relIdx N (forb'[j.val]'(by omega)).2 = p ^ s
          | none => relIdx N (forb'[j.val]'(by omega)).2 = 0 ∨
                    p ^ (D_cap + 1) ≤ relIdx N (forb'[j.val]'(by omega)).2 := by
        intro j
        have h := hgrad_S [j]
        have hfin_eq : finsetSubInf N forb' hlen' ([j] : List (Fin forb.length)).toFinset =
            N ⊓ (forb'[j.val]'(by omega)).2 := by
          ext v; simp [finsetSubInf_mem_iff]
        rw [hfin_eq, relIdx_inf_left] at h
        exact h
      -- Apply `greedySmall_spec`!
      obtain ⟨hJ_nd, hJ_some, hJ_sum, hJ_large⟩ := greedySmall_spec logs
      set J := greedySmall logs
      let Jf : Finset (Fin forb.length) := J.toFinset
      -- Cast `Jf` to `Finset (Fin forb'.length)` via `hlen'`!
      let eFin : Fin forb.length ≃ Fin forb'.length := finCongr hlen'.symm
      let Jf' : Finset (Fin forb'.length) := Jf.map eFin.toEmbedding
      have hJ_fin' : ∀ j ∈ Jf', 0 < relIdx N forb'[j.val].2 := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        obtain ⟨s, hs⟩ := hJ_some i (List.mem_toFinset.1 hi)
        have hsp := hlogs_spec i; rw [hs] at hsp
        change 0 < relIdx N (forb'[i.val]'(by omega)).2
        rw [hsp]; exact pow_pos hp.pos s
      have hJ_prod_eq : (Jf'.prod fun j => relIdx N forb'[j.val].2) =
          p ^ (J.map fun i => (logs i).getD 0).sum := by
        rw [Finset.prod_map]
        have hprod_list : (Jf.prod fun i => relIdx N (forb'[i.val]'(by omega)).2) =
            (J.map fun i => p ^ ((logs i).getD 0)).prod := by
          rw [← List.prod_toFinset _ hJ_nd]
          refine Finset.prod_congr rfl fun i hi => ?_
          obtain ⟨s, hs⟩ := hJ_some i (List.mem_toFinset.1 hi)
          have hsp := hlogs_spec i; rw [hs] at hsp
          simp [hs, hsp]
        rw [show (Jf.prod fun i => relIdx N forb'[(eFin.toEmbedding i).val].2) =
            Jf.prod fun i => relIdx N (forb'[i.val]'(by omega)).2 from rfl, hprod_list]
        clear hprod_list
        induction J with
        | nil => simp
        | cons a tl ih => simp [ih, pow_add]
      have hJ_large' : ∀ j : Fin forb'.length, j ∉ Jf' →
          relIdx N forb'[j.val].2 = 0 ∨
          forb'.length * (Jf'.prod fun i => relIdx N forb'[i.val].2) < relIdx N forb'[j.val].2 := by
        intro j hj
        let j0 : Fin forb.length := eFin.symm j
        have hj0_not : j0 ∉ J := fun h => hj (Finset.mem_map.2 ⟨j0, List.mem_toFinset.2 h, by simp [j0]⟩)
        have hrel_eq : relIdx N forb'[j.val].2 = relIdx N (forb'[j0.val]'(by omega)).2 := rfl
        rw [hrel_eq, hJ_prod_eq]
        rw [show forb'.length * p ^ (J.map fun i => (logs i).getD 0).sum =
            forb.length * p ^ (J.map fun i => (logs i).getD 0).sum from congrArg (· * _) hlen']
        have hk_lt_pk : forb.length < p ^ forb.length :=
          lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le forb.length)
        rcases hJ_large j0 hj0_not with hnone | ⟨s, hs, hge⟩
        · have hsp := hlogs_spec j0; rw [hnone] at hsp
          rcases hsp with hz | hbig
          · left; exact hz
          · right
            have h1 : forb.length * p ^ (J.map fun i => (logs i).getD 0).sum <
                p ^ forb.length * p ^ (J.map fun i => (logs i).getD 0).sum :=
              Nat.mul_lt_mul_of_pos_right hk_lt_pk (pow_pos hp.pos _)
            rw [← pow_add] at h1
            have hexp : forb.length + (J.map fun i => (logs i).getD 0).sum ≤ D_cap + 1 := by
              have hpow : 1 ≤ 2 ^ forb.length := Nat.one_le_two_pow
              have : forb.length + forb.length * (2 ^ forb.length - 1) = forb.length * 2 ^ forb.length := by
                zify [hpow]; ring
              dsimp only [D_cap, k]; omega
            exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right hp.pos hexp) hbig)
        · have hsp := hlogs_spec j0; rw [hs] at hsp
          right; rw [hsp]
          have h1 : forb.length * p ^ (J.map fun i => (logs i).getD 0).sum <
              p ^ forb.length * p ^ (J.map fun i => (logs i).getD 0).sum :=
            Nat.mul_lt_mul_of_pos_right hk_lt_pk (pow_pos hp.pos _)
          rw [← pow_add] at h1
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hp.pos hge)
      -- Combine `neumann_drop_large` + `exists_avoid_fin_iff_ie`!
      have hforb_iff_fin :
          (∃ y : G, y - y0 ∈ N ∧ ∀ z ∈ forb, y - z.center Hs xs env steps ∉ B z.2.1 ⊔ P z.2.2.1) ↔
          (∃ y : G, y - y0 ∈ N ∧ ∀ j : Fin forb'.length, y - forb'[j.val].1 ∉ forb'[j.val].2) := by
        constructor
        · rintro ⟨y, hyN, hav⟩
          refine ⟨y, hyN, fun j => ?_⟩
          have := hav forb[j.val] (List.getElem_mem (by omega))
          simpa [forb'] using this
        · rintro ⟨y, hyN, hav⟩
          refine ⟨y, hyN, fun z hz => ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
          have := hav ⟨i, by omega⟩
          simpa [forb'] using this
      rw [hforb_iff_fin, neumann_drop_large N y0 forb' Jf' hJ_fin' hJ_large',
          exists_avoid_fin_iff_ie N y0 forb' Jf' hJ_fin']
      -- Now match the IE sum on `Jf'` with our computable `weights.zip bs`!
      let LJ := L1 ++ J.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)
      let sJ : ℕ := (gradedLogIdx divP d L1 LJ).getD 0
      -- Show `gradedLogIdx divP d L1 LS = some sS` for every `S ⊆ J` (including `J` itself)!
      have hS_some : ∀ S : List (Fin forb.length), (∀ j ∈ S, j ∈ J) →
          ∃ sS, gradedLogIdx divP d L1 (L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)) = some sS := by
        intro S hSJ
        have hne : gradedLogIdx divP d L1 (L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)) ≠ none := by
          apply gradedLogIdx_ne_none_of_mem
          intro x hx
          obtain ⟨j, hjS, rfl⟩ := List.mem_map.1 hx
          obtain ⟨s, hs⟩ := hJ_some j (hSJ j hjS)
          rw [show gradedLogIdx divP d L1 (L1 ++ [(forb[j.val].2.1, forb[j.val].2.2.1)]) = logs j from rfl, hs]
          simp
        cases h : gradedLogIdx divP d L1 _ with
        | none => exact absurd h hne
        | some sS => exact ⟨sS, rfl⟩
      obtain ⟨sJ0, hsJ0⟩ := hS_some J (fun _ h => h)
      have hsJ_eq : sJ = sJ0 := by simp [sJ, LJ, hsJ0]
      have hKJ_rel : relIdx N (finsetSubInf N forb' hlen' Jf) = p ^ sJ := by
        have h := hgrad_S J; rw [hsJ0] at h; rw [hsJ_eq]; exact h
      -- For every `S ∈ allSubsets J`, `(crtConsistentForm Hs p (pos ++ S')).Realize xs env`
      -- matches `∃ y, y - y0 ∈ N ∧ ∀ j ∈ S.toFinset.map eFin, y - forb'[j].1 ∈ forb'[j].2`!
      have hcons_S : ∀ S : List (Fin forb.length),
          (crtConsistentForm Hs p (pos ++ S.map fun j => forb[j.val])).Realize xs env ↔
          ∃ y : G, y - y0 ∈ N ∧ ∀ j ∈ S.toFinset.map eFin.toEmbedding,
            y - forb'[j.val].1 ∈ forb'[j.val].2 := by
        intro S
        rw [realize_crtConsistentForm hp Hs xs env hH steps (pos ++ S.map fun j => forb[j.val])
          (fun x hx => by
            rcases List.mem_append.1 hx with hp1 | hs1
            · exact hval_pos x hp1
            · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hs1
              exact hval_forb _ (List.getElem_mem j.isLt))
          (fun x hx => by
            rcases List.mem_append.1 hx with hp1 | hs1
            · exact hsteps_pos x hp1
            · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hs1
              exact hsteps_forb _ (List.getElem_mem j.isLt))]
        constructor
        · rintro ⟨y, hy⟩
          refine ⟨y, (hN_mem _).2 fun x hx => ?_, fun j hj => ?_⟩
          · have h1 := (B x.2.1 ⊔ P x.2.2.1).sub_mem (hy x (List.mem_append_left _ hx)) (hy0 x hx)
            simpa using h1
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
            have h1 := hy forb[i.val] (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_toFinset.1 hi, rfl⟩))
            simpa [forb', eFin] using h1
        · rintro ⟨y, hyN, hyS⟩
          refine ⟨y, fun x hx => ?_⟩
          rcases List.mem_append.1 hx with hp1 | hs1
          · have h1 := (B x.2.1 ⊔ P x.2.2.1).add_mem ((hN_mem _).1 hyN x hp1) (hy0 x hp1)
            simpa [sub_add_sub_cancel] using h1
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs1
            have h1 := hyS (eFin i) (Finset.mem_map.2 ⟨i, List.mem_toFinset.2 hi, rfl⟩)
            simpa [forb', eFin] using h1
      -- For every `S ∈ allSubsets J`, `relIdx N KJ / relIdx N MS = p ^ (sJ - sS)`!
      have hratio_S : ∀ S ∈ allSubsets J,
          relIdx N (finsetSubInf N forb' rfl Jf') /
            relIdx N (finsetSubInf N forb' rfl (S.toFinset.map eFin.toEmbedding)) =
            p ^ (sJ - (gradedLogIdx divP d L1 (L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1))).getD 0) := by
        intro S hS
        have hSJ : ∀ j ∈ S, j ∈ J := (allSubsets_nodup_sub J hJ_nd).1 S hS |>.2
        obtain ⟨sS0, hsS0⟩ := hS_some S hSJ
        have hsS_eq : (gradedLogIdx divP d L1 (L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1))).getD 0 = sS0 := by
          rw [hsS0]; rfl
        have hMS_rel : relIdx N (finsetSubInf N forb' hlen' S.toFinset) = p ^ sS0 := by
          have h := hgrad_S S; rw [hsS0] at h; exact h
        have hfin_eq_J : finsetSubInf N forb' rfl Jf' = finsetSubInf N forb' hlen' Jf := by
          ext v; simp only [finsetSubInf_mem_iff, Jf', Finset.mem_map]
          constructor
          · rintro ⟨hvN, hv⟩; refine ⟨hvN, fun i hi => ?_⟩
            simpa [eFin] using hv (eFin i) ⟨i, hi, rfl⟩
          · rintro ⟨hvN, hv⟩; refine ⟨hvN, fun j ⟨i, hi, hj⟩ => ?_⟩
            subst hj; simpa [eFin] using hv i hi
        have hfin_eq_S : finsetSubInf N forb' rfl (S.toFinset.map eFin.toEmbedding) =
            finsetSubInf N forb' hlen' S.toFinset := by
          ext v; simp only [finsetSubInf_mem_iff, Finset.mem_map]
          constructor
          · rintro ⟨hvN, hv⟩; refine ⟨hvN, fun i hi => ?_⟩
            simpa [eFin] using hv (eFin i) ⟨i, hi, rfl⟩
          · rintro ⟨hvN, hv⟩; refine ⟨hvN, fun j ⟨i, hi, hj⟩ => ?_⟩
            subst hj; simpa [eFin] using hv i hi
        rw [hfin_eq_J, hfin_eq_S, hKJ_rel, hMS_rel, hsS_eq]
        -- Show `sS0 ≤ sJ` because `finsetSubInf ... Jf ≤ finsetSubInf ... S.toFinset`!
        have hle_sub : finsetSubInf N forb' hlen' Jf ≤ finsetSubInf N forb' hlen' S.toFinset :=
          finsetSubInf_anti N forb' hlen' (fun j hj => List.mem_toFinset.2 (hSJ j (List.mem_toFinset.1 hj)))
        have hfinKJ : Finite (N ⧸ (finsetSubInf N forb' hlen' Jf).addSubgroupOf N) :=
          (relIdx_pos_iff_finite _ _).1 (by rw [hKJ_rel]; exact pow_pos hp.pos _)
        have hmul := relIdx_mul_of_le hle_sub (finsetSubInf_le_N N forb' hlen' S.toFinset) hfinKJ
        rw [hKJ_rel, hMS_rel] at hmul
        have hle_pow : p ^ sS0 ≤ p ^ sJ := by
          have hpos_r : 0 < relIdx (finsetSubInf N forb' hlen' S.toFinset) (finsetSubInf N forb' hlen' Jf) := by
            by_contra h0; push Not at h0
            have : relIdx (finsetSubInf N forb' hlen' S.toFinset) (finsetSubInf N forb' hlen' Jf) = 0 := by omega
            rw [this, mul_zero] at hmul
            exact absurd hmul (ne_of_gt (pow_pos hp.pos sJ))
          calc p ^ sS0 = p ^ sS0 * 1 := (mul_one _).symm
            _ ≤ p ^ sS0 * _ := Nat.mul_le_mul_left _ hpos_r
            _ = p ^ sJ := hmul.symm
        have hs_le : sS0 ≤ sJ := (Nat.pow_le_pow_iff_right hp.one_lt).1 hle_pow
        rw [← Nat.pow_div hs_le hp.pos]
      -- Now connect the `bigOr` over `allBools subsets.length` with the IE sum!
      let subsets := allSubsets J
      let weights : List (List (Fin forb.length) × ℤ) := subsets.map fun S =>
        let LS := L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)
        let sS : ℕ := (gradedLogIdx divP d L1 LS).getD 0
        (S, (-1 : ℤ) ^ S.length * ((p ^ (sJ - sS) : ℕ) : ℤ))
      -- The TRUE consistency vector `bsTrue` has `bsTrue[i] = decide ((crtConsistentForm ... subsets[i]).Realize xs env)`!
      let bsTrue : List Bool := subsets.map fun S =>
        decide ((crtConsistentForm Hs p (pos ++ S.map fun j => forb[j.val])).Realize xs env)
      have hbsTrue_len : bsTrue.length = subsets.length := List.length_map _
      -- Any `bs` with `bs.length = subsets.length` satisfies the `bigAnd` iff `bs = bsTrue`!
      have hbigAnd_iff : ∀ bs : List Bool, bs.length = subsets.length →
          ((OAGForm.bigAnd ((subsets.zip bs).map fun Sb =>
            let φS := crtConsistentForm Hs p (pos ++ Sb.1.map fun j => forb[j.val])
            if Sb.2 then φS else OAGForm.not φS)).Realize xs env ↔ bs = bsTrue) := by
        intro bs hblen
        rw [OAGForm.realize_bigAnd]
        constructor
        · intro hall
          apply List.ext_getElem (by rw [hblen, hbsTrue_len])
          intro i hi1 hi2
          have hi' : i < subsets.length := by omega
          have hmem : (subsets[i]'hi', bs[i]) ∈ subsets.zip bs := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [hblen, hi'], by simp⟩
          have hi_real := hall _ (List.mem_map.2 ⟨(subsets[i]'hi', bs[i]), hmem, rfl⟩)
          simp only [bsTrue, List.getElem_map]
          cases hb : bs[i] with
          | true => simp [hb] at hi_real ⊢; exact hi_real
          | false => simp [hb, OAGForm.realize_not] at hi_real ⊢; exact hi_real
        · rintro rfl φ hφ
          obtain ⟨⟨S, b⟩, hmem, rfl⟩ := List.mem_map.1 hφ
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hmem
          simp only [List.getElem_zip, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hi' : i < subsets.length := by simp [hbsTrue_len] at hi; exact hi
          simp only [bsTrue, List.getElem_map]
          by_cases hr : (crtConsistentForm Hs p (pos ++ (subsets[i]'hi').map fun j => forb[j.val])).Realize xs env
          · simp [hr]
          · simp [hr, OAGForm.realize_not]
      -- And for `bsTrue`, `ieSum` equals the exact `Jf'.powerset.sum`!
      have hie_eq :
          (weights.zip bsTrue).foldl (fun acc wb => if wb.2 then acc + wb.1.2 else acc) 0 =
          Jf'.powerset.sum fun T =>
            (-1 : ℤ) ^ T.card *
              @ite ℤ (∃ y : G, y - y0 ∈ N ∧ ∀ j ∈ T, y - forb'[j.val].1 ∈ forb'[j.val].2)
                (Classical.propDecidable _)
                ((relIdx N (finsetSubInf N forb' rfl Jf') /
                  relIdx N (finsetSubInf N forb' rfl T) : ℕ) : ℤ)
                0 := by
        rw [foldl_zip_ieSum, zero_add]
        have hzip_map : ((weights.zip bsTrue).map fun wb => if wb.2 then wb.1.2 else 0) =
            subsets.map fun S =>
              let LS := L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)
              let sS : ℕ := (gradedLogIdx divP d L1 LS).getD 0
              if decide ((crtConsistentForm Hs p (pos ++ S.map fun j => forb[j.val])).Realize xs env) then
                (-1 : ℤ) ^ S.length * ((p ^ (sJ - sS) : ℕ) : ℤ)
              else 0 := by
          dsimp only [weights, bsTrue]
          suffices ∀ l : List (List (Fin forb.length)),
              ((l.map fun S =>
                let LS := L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)
                let sS : ℕ := (gradedLogIdx divP d L1 LS).getD 0
                (S, (-1 : ℤ) ^ S.length * ((p ^ (sJ - sS) : ℕ) : ℤ))).zip
               (l.map fun S =>
                decide ((crtConsistentForm Hs p (pos ++ S.map fun j => forb[j.val])).Realize xs env))).map
                (fun wb => if wb.2 then wb.1.2 else 0) =
              l.map fun S =>
                let LS := L1 ++ S.map fun j => (forb[j.val].2.1, forb[j.val].2.2.1)
                let sS : ℕ := (gradedLogIdx divP d L1 LS).getD 0
                if decide ((crtConsistentForm Hs p (pos ++ S.map fun j => forb[j.val])).Realize xs env) then
                  (-1 : ℤ) ^ S.length * ((p ^ (sJ - sS) : ℕ) : ℤ)
                else 0 from this subsets
          intro l; induction l with
          | nil => rfl
          | cons a tl ih => simp only [List.map_cons, List.zip_cons_cons, ih]
        rw [hzip_map]
        -- Biject `subsets` (which is `Nodup`!) with `Jf'.powerset` via `S ↦ S.toFinset.map eFin.toEmbedding`!
        have hsub_nd : subsets.Nodup := by
          have hnd_all : ∀ l : List (Fin forb.length), l.Nodup → (allSubsets l).Nodup := by
            intro l; induction l with
            | nil => intro _; simp [allSubsets]
            | cons a tl ih =>
              intro h
              obtain ⟨ha, htl⟩ := List.nodup_cons.1 h
              have ihtl := ih htl
              simp only [allSubsets, List.nodup_append]
              refine ⟨ihtl, ihtl.map (fun _ _ h => List.cons.inj h |>.2), fun s hs t ht heq => ?_⟩
              obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
              subst heq
              exact ha ((allSubsets_nodup_sub tl htl).1 (a :: t') hs |>.2 a List.mem_cons_self)
          exact hnd_all J hJ_nd
        rw [← List.sum_toFinset _ hsub_nd]
        refine Finset.sum_bij (fun S _ => S.toFinset.map eFin.toEmbedding) ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_powerset]
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
          exact Finset.mem_map.2 ⟨i, List.mem_toFinset.2
            ((allSubsets_nodup_sub J hJ_nd).1 S (List.mem_toFinset.1 hS) |>.2 i (List.mem_toFinset.1 hi)), rfl⟩
        · intro S1 hS1 S2 hS2 heq
          have h1 := List.mem_toFinset.1 hS1
          have h2 := List.mem_toFinset.1 hS2
          have hfin : S1.toFinset = S2.toFinset := by
            ext i
            have := Finset.ext_iff.1 heq (eFin i)
            simpa using this
          obtain ⟨s, _, huniq⟩ := (allSubsets_nodup_sub J hJ_nd).2 S1.toFinset
            (fun i hi => (allSubsets_nodup_sub J hJ_nd).1 S1 h1 |>.2 i (List.mem_toFinset.1 hi))
          exact (huniq S1 ⟨h1, rfl⟩).trans (huniq S2 ⟨h2, hfin.symm⟩).symm
        · intro T hT
          have hTJ : T ⊆ Jf' := Finset.mem_powerset.1 hT
          let T0 : Finset (Fin forb.length) := T.map eFin.symm.toEmbedding
          have hT0J : ∀ i ∈ T0, i ∈ J := by
            intro i hi
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
            obtain ⟨i', hi', heq⟩ := Finset.mem_map.1 (hTJ hj)
            have : eFin.symm j = i' := by rw [← heq]; simp
            change eFin.symm j ∈ J
            rw [this]; exact List.mem_toFinset.1 hi'
          obtain ⟨S, ⟨hSm, hSeq⟩, _⟩ := (allSubsets_nodup_sub J hJ_nd).2 T0 hT0J
          refine ⟨S, List.mem_toFinset.2 hSm, ?_⟩
          rw [hSeq]; ext j
          simp only [T0, Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨i, ⟨j', hj', rfl⟩, rfl⟩; simpa using hj'
          · intro hj; exact ⟨eFin.symm j, ⟨j, hj, rfl⟩, by simp⟩
        · intro S hS
          have hSm := List.mem_toFinset.1 hS
          have hSnd : S.Nodup := (allSubsets_nodup_sub J hJ_nd).1 S hSm |>.1
          have hcard : (S.toFinset.map eFin.toEmbedding).card = S.length := by
            rw [Finset.card_map, List.toFinset_card_of_nodup hSnd]
          rw [hcard, hratio_S S hSm]
          have hc := hcons_S S
          by_cases h : (crtConsistentForm Hs p (pos ++ S.map fun j => forb[j.val])).Realize xs env
          · have h' := hc.1 h
            simp only [decide_eq_true h, ↓reduceIte, h']
          · have h' : ¬ (∃ y : G, y - y0 ∈ N ∧ ∀ j ∈ S.toFinset.map eFin.toEmbedding,
                y - forb'[j.val].1 ∈ forb'[j.val].2) := fun x => h (hc.2 x)
            simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, h', mul_zero]
      -- Finally, prove the `bigOr` over `allBools subsets.length` iff `0 < ieSum(bsTrue)`!
      rw [OAGForm.realize_bigOr]
      rw [← hie_eq]
      constructor
      · rintro ⟨ψ, hψ, hψ_real⟩
        obtain ⟨bs, hbs_mem, hbs_eq⟩ := List.mem_filterMap.1 hψ
        have hblen : bs.length = subsets.length := (mem_allBools_iff _ _).1 hbs_mem
        split_ifs at hbs_eq with hpos
        injection hbs_eq with hψ_e; subst hψ_e
        have hbeq : bs = bsTrue := (hbigAnd_iff bs hblen).1 hψ_real
        rwa [← hbeq]
      · intro hpos
        refine ⟨OAGForm.bigAnd ((subsets.zip bsTrue).map fun Sb =>
            let φS := crtConsistentForm Hs p (pos ++ Sb.1.map fun j => forb[j.val])
            if Sb.2 then φS else OAGForm.not φS),
          List.mem_filterMap.2 ⟨bsTrue, (mem_allBools_iff _ _).2 hbsTrue_len, ?_⟩, ?_⟩
        · exact if_pos hpos
        · exact (hbigAnd_iff bsTrue hbsTrue_len).2 rfl
    -- Now combine `exists_dimTuple` and `hfor_d`!
    constructor
    · rintro ⟨φ, hφ, hφ_real⟩
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hφ
      rw [OAGForm.realize_and] at hφ_real
      exact (hfor_d d hφ_real.1).1 hφ_real.2
    · intro hex
      obtain ⟨d, hd⟩ := exists_dimTuple (n := n) (D_cap := forb.length * 2 ^ forb.length) hp Hs xs env hH
      refine ⟨_, List.mem_map.2 ⟨d, mem_allFinFuns d, rfl⟩, ?_⟩
      rw [OAGForm.realize_and]
      exact ⟨hd, (hfor_d d hd).2 hex⟩

end TwoChainFormula

end FODecide.OrderedAbelianGroups
