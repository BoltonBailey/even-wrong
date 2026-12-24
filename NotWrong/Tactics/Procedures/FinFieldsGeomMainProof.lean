/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsGeomProof

/-!
# Bivariate Monic Division, `geomFactor_spec`, and `ostrowskiWitnesses_spec`

Proves:
1. `bivMonicDivModFuel_spec` and `bivExactDiv?_spec` (plus subring closure for Ostrowski!).
2. `geomFactor_spec`: `geomFactor E F a₀ roots` factors `F` into monic **geometrically irreducible**
   factors in `F[X][Z]` (irreducible in `Ω[X][Z]` for every field extension `Ω` of `F`).
3. `ostrowskiWitnesses_spec`: every witness in `ostrowskiWitnesses E F a₀ roots` is nonzero in `F`,
   and under any specialization `φ : R →+* Ω` from a subring `R ≤ F` containing `F`, `a₀`, `roots`,
   and `(F_Z(a₀, r))⁻¹` that keeps `roots` distinct and avoids vanishing on all witnesses,
   `F^φ` remains irreducible in `Ω[X][Z]`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

namespace CompFieldModel

variable {α : Type} {E : CompField α} {F : Type*} [Field F] (M : CompFieldModel E F)

/-! ## Section 1: `bivMonicDivModFuel_spec` and `bivExactDiv?_spec` -/

/-- Predicate: all coefficients of a polynomial `p : Poly α` lie in a subring `R ≤ F`. -/
def PolyInSubring (R : Subring F) (p : Poly α) : Prop :=
  ∀ c ∈ p, M.toF c ∈ R

/-- Predicate: all coefficients of a bivariate polynomial `P : Poly (Poly α)` lie in `R ≤ F`. -/
def BivInSubring (R : Subring F) (P : Poly (Poly α)) : Prop :=
  ∀ c ∈ P, M.PolyInSubring R c

lemma polyInSubring_iff_coeff {R : Subring F} {p : Poly α} :
    M.PolyInSubring R p ↔ ∀ k, (M.polyToF p).coeff k ∈ R := by
  constructor
  · intro hp k
    rw [M.polyToF_coeff]
    cases h : p[k]? with
    | none => exact R.zero_mem
    | some c => exact hp c (List.mem_of_getElem? h)
  · intro hk c hc
    obtain ⟨k, hlt, rfl⟩ := List.getElem_of_mem hc
    have h1 := hk k
    rw [M.polyToF_coeff, List.getElem?_eq_getElem hlt] at h1
    exact h1

lemma polyInSubring_trim {R : Subring F} {p : Poly α} (hp_v : M.PolyValid p)
    (hp : M.PolyInSubring R p) : M.PolyInSubring R (polyTrim E p) := by
  rw [polyInSubring_iff_coeff] at hp ⊢
  intro k; rw [M.polyToF_trim hp_v]; exact hp k

lemma polyInSubring_add {R : Subring F} {a b : Poly α} (ha_v : M.PolyValid a) (hb_v : M.PolyValid b)
    (ha : M.PolyInSubring R a) (hb : M.PolyInSubring R b) :
    M.PolyInSubring R (polyAdd E a b) := by
  rw [polyInSubring_iff_coeff] at ha hb ⊢
  intro k; rw [M.polyToF_add ha_v hb_v, Polynomial.coeff_add]; exact R.add_mem (ha k) (hb k)

lemma polyInSubring_neg {R : Subring F} {a : Poly α} (ha_v : M.PolyValid a)
    (ha : M.PolyInSubring R a) : M.PolyInSubring R (polyNeg E a) := by
  rw [polyInSubring_iff_coeff] at ha ⊢
  intro k; rw [M.polyToF_neg ha_v, Polynomial.coeff_neg]; exact R.neg_mem (ha k)

lemma polyInSubring_scale {R : Subring F} {s : α} {a : Poly α} (hs_v : M.valid s)
    (ha_v : M.PolyValid a) (hs : M.toF s ∈ R) (ha : M.PolyInSubring R a) :
    M.PolyInSubring R (polyScale E s a) := by
  rw [polyInSubring_iff_coeff] at ha ⊢
  intro k; rw [M.polyToF_scale hs_v ha_v, Polynomial.coeff_C_mul]; exact R.mul_mem hs (ha k)

lemma polyInSubring_shift {R : Subring F} (k : ℕ) {a : Poly α} (ha_v : M.PolyValid a)
    (ha : M.PolyInSubring R a) : M.PolyInSubring R (polyShift E k a) := by
  rw [polyInSubring_iff_coeff] at ha ⊢
  intro j; rw [M.polyToF_shift ha_v, Polynomial.coeff_X_pow_mul']
  split_ifs
  · exact ha _
  · exact R.zero_mem

lemma polyInSubring_mul {R : Subring F} {a b : Poly α} (ha_v : M.PolyValid a) (hb_v : M.PolyValid b)
    (ha : M.PolyInSubring R a) (hb : M.PolyInSubring R b) :
    M.PolyInSubring R (polyMul E a b) := by
  rw [polyInSubring_iff_coeff] at ha hb ⊢
  intro k; rw [M.polyToF_mul ha_v hb_v, Polynomial.coeff_mul]
  exact R.sum_mem fun x _ => R.mul_mem (ha x.1) (hb x.2)

lemma polyInSubring_comp {R : Subring F} {p q : Poly α} (hp_v : M.PolyValid p) (hq_v : M.PolyValid q)
    (hp : M.PolyInSubring R p) (hq : M.PolyInSubring R q) :
    M.PolyInSubring R (polyComp E p q) := by
  induction p with
  | nil => intro _ h; exact absurd h (List.not_mem_nil)
  | cons a rest ih =>
      have ha_v : M.valid a := hp_v a (by simp)
      have hrest_v : M.PolyValid rest := fun z hz => hp_v z (by simp [hz])
      unfold polyComp; simp only [List.foldr_cons]
      have hacc_v : M.PolyValid (polyComp E rest q) := M.polyValid_comp hrest_v hq_v
      exact M.polyInSubring_add (M.polyValid_C ha_v) (M.polyValid_mul hq_v hacc_v)
        (fun c hc => by
          unfold polyC at hc
          split_ifs at hc
          · simp at hc
          · simp only [List.mem_singleton] at hc; subst c; exact hp a (by simp))
        (M.polyInSubring_mul hq_v hacc_v hq (ih hrest_v (fun z hz => hp z (by simp [hz]))))

/-- Helper for `trimBiv` inside `bivMonicDivModFuel`. -/
def trimBivAux (E : CompField α) (p : Poly (Poly α)) : Poly (Poly α) :=
  p.foldr (fun c acc => if acc.isEmpty && polyIsZero E c then [] else c :: acc) []

lemma trimBivAux_spec {p : Poly (Poly α)} (hp : M.BivValid p) :
    M.BivValid (trimBivAux E p) ∧
    M.bivToF (trimBivAux E p) = M.bivToF p ∧
    (trimBivAux E p).length ≤ p.length ∧
    (trimBivAux E p = [] ↔ M.bivToF p = 0) ∧
    (trimBivAux E p ≠ [] → M.polyToF ((trimBivAux E p).getLastD []) ≠ 0 ∧
      (M.bivToF p).natDegree = (trimBivAux E p).length - 1 ∧
      (M.bivToF p).leadingCoeff = M.polyToF ((trimBivAux E p).getLastD [])) := by
  induction p with
  | nil =>
      refine ⟨fun _ h => absurd h (List.not_mem_nil), rfl, le_refl 0, by simp [trimBivAux, bivToF],
        fun h => absurd rfl h⟩
  | cons a rest ih =>
      have ha_v : M.PolyValid a := hp a (by simp)
      have hrest_v : M.BivValid rest := fun c hc => hp c (by simp [hc])
      have ⟨hr_v, hr_eq, hr_len, hr_empty, hr_last⟩ := ih hrest_v
      unfold trimBivAux at *
      simp only [List.foldr_cons]
      set rt := rest.foldr (fun c acc => if acc.isEmpty && polyIsZero E c then [] else c :: acc) []
      by_cases hcond : (rt.isEmpty && polyIsZero E a) = true
      · simp only [hcond, ↓reduceIte]
        rw [Bool.and_eq_true] at hcond
        have hrt0 : rt = [] := List.isEmpty_iff.mp hcond.1
        have ha0 : M.polyToF a = 0 := (M.polyToF_eq_zero_iff ha_v).mpr (List.isEmpty_iff.mp hcond.2)
        have hrest0 : M.bivToF rest = 0 := hr_empty.mp hrt0
        refine ⟨fun _ h => absurd h (List.not_mem_nil), by simp [bivToF, ha0, hrest0],
          Nat.zero_le _, by simp [bivToF, ha0, hrest0], fun h => absurd rfl h⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun c hc => by
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact ha_v
          · exact hr_v c hc,
          by rw [M.bivToF_cons, M.bivToF_cons, hr_eq],
          by simp; omega,
          ?_, ?_⟩
        · constructor
          · intro h; simp at h
          · intro h0
            exfalso
            have h0' : Polynomial.C (M.polyToF a) + Polynomial.X * M.bivToF rest = 0 := h0
            have hc0 := congrArg (fun q => q.coeff 0) h0'
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
              add_zero, Polynomial.coeff_zero] at hc0
            have hrest0 : M.bivToF rest = 0 := by
              apply Polynomial.ext
              intro k
              have hck := congrArg (fun q => q.coeff (k + 1)) h0'
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
                Polynomial.coeff_X_mul, Polynomial.coeff_zero] at hck
              exact hck
            have hrt0 : rt = [] := hr_empty.mpr hrest0
            have ha_z : polyIsZero E a = true := by
              unfold polyIsZero; exact List.isEmpty_iff.mpr ((M.polyToF_eq_zero_iff ha_v).mp hc0)
            have : (rt.isEmpty && polyIsZero E a) = true := by simp [hrt0, ha_z]
            exact hcond this
        · intro _
          cases hrt : rt with
          | nil =>
              have hrest0 : M.bivToF rest = 0 := hr_empty.mp hrt
              have ha_ne : M.polyToF a ≠ 0 := by
                intro ha0
                have ha_z : polyIsZero E a = true := by
                  unfold polyIsZero; exact List.isEmpty_iff.mpr ((M.polyToF_eq_zero_iff ha_v).mp ha0)
                exact hcond (by simp [hrt, ha_z])
              simp only [List.getLastD, List.length_singleton, Nat.sub_self, bivToF_cons, hrest0,
                mul_zero, add_zero, Polynomial.natDegree_C, Polynomial.leadingCoeff_C]
              exact ⟨ha_ne, trivial, rfl⟩
          | cons b tl =>
              have hrt_ne : rt ≠ [] := by rw [hrt]; simp
              have ⟨hlast_ne, hdeg_r, hlc_r⟩ := hr_last hrt_ne
              have hrest_ne : M.bivToF rest ≠ 0 := fun h0 => hrt_ne (hr_empty.mpr h0)
              have hlast_eq : (a :: b :: tl).getLastD [] = (b :: tl).getLastD [] := by
                simp [List.getLastD]
              rw [hlast_eq]
              rw [hrt] at hlast_ne hdeg_r hlc_r
              have hlt_deg : (Polynomial.C (M.polyToF a)).degree < (Polynomial.X * M.bivToF rest).degree := by
                rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hrest_ne]
                exact lt_of_le_of_lt Polynomial.degree_C_le (by
                  change (0 : WithBot ℕ) < (1 : WithBot ℕ) + ((M.bivToF rest).natDegree : WithBot ℕ)
                  exact_mod_cast Nat.add_pos_left Nat.one_pos (M.bivToF rest).natDegree)
              have hdeg_eq : (M.bivToF (a :: rest)).natDegree = (M.bivToF rest).natDegree + 1 := by
                rw [M.bivToF_cons, add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt hlt_deg,
                  Polynomial.natDegree_X_mul hrest_ne]
              have hlc_eq : (M.bivToF (a :: rest)).leadingCoeff = (M.bivToF rest).leadingCoeff := by
                rw [M.bivToF_cons, add_comm, Polynomial.leadingCoeff_add_of_degree_lt' hlt_deg,
                  Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]
              refine ⟨hlast_ne, ?_, by rw [hlc_eq, hlc_r]⟩
              simp only [List.length_cons, hdeg_eq, hdeg_r]; omega

lemma trimBivAux_inSubring {R : Subring F} {p : Poly (Poly α)} (hp : M.BivInSubring R p) :
    M.BivInSubring R (trimBivAux E p) := by
  induction p with
  | nil => intro _ h; exact absurd h (List.not_mem_nil)
  | cons a rest ih =>
      unfold trimBivAux at *; simp only [List.foldr_cons]
      split_ifs
      · intro _ h; exact absurd h (List.not_mem_nil)
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hp c (by simp)
        · exact ih (fun x hx => hp x (by simp [hx])) c hc

lemma bivMonicDivModFuel_spec {G : Poly (Poly α)} (hG_v : M.BivValid G)
    (hG_mon : (M.bivToF G).Monic) (dg : ℕ) (hdg : dg = (M.bivToF G).natDegree) :
    ∀ (fuel : ℕ) (q r : Poly (Poly α)),
      M.BivValid q → M.BivValid r →
      (trimBivAux E r).length ≤ dg + fuel →
      let (q', r') := bivMonicDivModFuel E G dg fuel q r
      M.BivValid q' ∧ M.BivValid r' ∧
      M.bivToF q' * M.bivToF G + M.bivToF r' = M.bivToF q * M.bivToF G + M.bivToF r ∧
      (M.bivToF r' = 0 ∨ (M.bivToF r').natDegree < dg) ∧
      (∀ R : Subring F, M.BivInSubring R G → M.BivInSubring R q → M.BivInSubring R r →
        M.BivInSubring R q' ∧ M.BivInSubring R r') := by
  intro fuel
  induction fuel with
  | zero =>
      intro q r hq_v hr_v hlen
      unfold bivMonicDivModFuel
      dsimp only
      have ⟨_, _, _, hrt_e, hrt_last⟩ := M.trimBivAux_spec hr_v
      refine ⟨hq_v, hr_v, rfl, ?_, fun _ _ hqR hrR => ⟨hqR, hrR⟩⟩
      by_cases hr0 : M.bivToF r = 0
      · exact Or.inl hr0
      · right
        have hrt_ne : trimBivAux E r ≠ [] := fun h => hr0 (hrt_e.mp h)
        have hdeg := (hrt_last hrt_ne).2.1
        have hpos : 0 < (trimBivAux E r).length := List.length_pos_iff.mpr hrt_ne
        omega
  | succ fuel ih =>
      intro q r hq_v hr_v hlen
      unfold bivMonicDivModFuel
      dsimp only
      set rt := r.foldr (fun c acc => if acc.isEmpty && polyIsZero E c then [] else c :: acc) []
      have ⟨hrt_v, hrt_eq, _, hrt_e, hrt_last⟩ := M.trimBivAux_spec hr_v
      have ⟨hqt_v, hqt_eq, _, _, _⟩ := M.trimBivAux_spec hq_v
      change M.BivValid rt at hrt_v
      change M.bivToF rt = M.bivToF r at hrt_eq
      change rt = [] ↔ M.bivToF r = 0 at hrt_e
      change rt ≠ [] → M.polyToF (rt.getLastD []) ≠ 0 ∧ (M.bivToF r).natDegree = rt.length - 1 ∧
        (M.bivToF r).leadingCoeff = M.polyToF (rt.getLastD []) at hrt_last
      change rt.length ≤ dg + (fuel + 1) at hlen
      split_ifs with hrt_empty hlt
      · have hr0 : M.bivToF r = 0 := hrt_e.mp (List.isEmpty_iff.mp hrt_empty)
        refine ⟨hqt_v, fun _ h => absurd h (List.not_mem_nil),
          by change M.bivToF (trimBivAux E q) * M.bivToF G + M.bivToF [] = _; rw [hqt_eq, bivToF_nil, hr0],
          Or.inl rfl,
          fun R _ hqR _ => ⟨M.trimBivAux_inSubring hqR, fun _ h => absurd h (List.not_mem_nil)⟩⟩
      · have hrt_ne : rt ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hrt_empty)
        have ⟨_, hr_deg, _⟩ := hrt_last hrt_ne
        refine ⟨hqt_v, hrt_v,
          by change M.bivToF (trimBivAux E q) * M.bivToF G + M.bivToF rt = _; rw [hqt_eq, hrt_eq],
          Or.inr (by change (M.bivToF rt).natDegree < dg; rw [hrt_eq, hr_deg]; exact hlt),
          fun R _ hqR hrR => ⟨M.trimBivAux_inSubring hqR, M.trimBivAux_inSubring hrR⟩⟩
      · have hrt_ne : rt ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hrt_empty)
        have ⟨hlc_ne, hr_deg, hr_lc⟩ := hrt_last hrt_ne
        have hge_dg : dg ≤ rt.length - 1 := by
          change ¬ rt.length - 1 < dg at hlt; omega
        · set lcR := rt.getLastD []
          set shift := rt.length - 1 - dg
          have hlcR_mem : lcR ∈ rt := by
            cases hrt : rt with
            | nil => exact absurd hrt hrt_ne
            | cons a as =>
                simp only [lcR, hrt, List.getLastD]
                exact List.getLast_mem (List.cons_ne_nil a as)
          have hlcR_v : M.PolyValid lcR := hrt_v lcR hlcR_mem
          have hshift_biv : ∀ (k : ℕ) (p : Poly (Poly α)), M.BivValid p →
              M.BivValid (List.replicate k ([] : Poly α) ++ p) ∧
              M.bivToF (List.replicate k ([] : Poly α) ++ p) = Polynomial.X ^ k * M.bivToF p := by
            intro k p hp_v
            induction k with
            | zero => exact ⟨hp_v, by simp⟩
            | succ k' ihk =>
                refine ⟨fun c hc => ?_, ?_⟩
                · simp only [List.replicate_succ, List.cons_append, List.mem_cons] at hc
                  rcases hc with rfl | hc
                  · exact M.polyValid_nil
                  · exact ihk.1 c hc
                · simp only [List.replicate_succ, List.cons_append, bivToF_cons, polyToF_nil,
                    map_zero, zero_add, ihk.2, pow_succ']
                  ring
          have htermQ_spec := hshift_biv shift [lcR] (fun c hc => by
            simp only [List.mem_singleton] at hc; subst hc; exact hlcR_v)
          have hGmul_v : M.BivValid (G.map (polyMul E lcR)) := fun c hc => by
            rw [List.mem_map] at hc; obtain ⟨a, ha, rfl⟩ := hc
            exact M.polyValid_mul hlcR_v (hG_v a ha)
          have hGmul_eq : M.bivToF (G.map (polyMul E lcR)) =
              Polynomial.C (M.polyToF lcR) * M.bivToF G := by
            clear ih htermQ_spec hGmul_v hG_mon hdg hlen
            induction G with
            | nil => simp [bivToF]
            | cons a rest ihg =>
                simp only [List.map_cons, bivToF_cons, M.polyToF_mul hlcR_v (hG_v a (by simp)),
                  ihg (fun c hc => hG_v c (by simp [hc])), map_mul]
                ring
          have htermR_spec := hshift_biv shift (G.map (polyMul E lcR)) hGmul_v
          rw [hGmul_eq] at htermR_spec
          have hadd_q := M.addBiv_spec (addBiv := bivMonicDivModFuel.addBiv E)
            (fun p q => by cases p <;> cases q <;> rfl) hq_v htermQ_spec.1
          have hneg_termR_v : M.BivValid ((List.replicate shift [] ++ G.map (polyMul E lcR)).map (polyNeg E)) := by
            intro c hc; rw [List.mem_map] at hc; obtain ⟨a, ha, rfl⟩ := hc
            exact M.polyValid_neg (htermR_spec.1 a ha)
          have hneg_biv : ∀ p : Poly (Poly α), M.BivValid p →
              M.bivToF (p.map (polyNeg E)) = -M.bivToF p := by
            intro p hp_v
            induction p with
            | nil => simp [bivToF]
            | cons a tl iht =>
                simp only [List.map_cons, bivToF_cons, M.polyToF_neg (hp_v a (by simp)),
                  iht (fun c hc => hp_v c (by simp [hc])), map_neg]
                ring
          have hsub_r := M.addBiv_spec (addBiv := bivMonicDivModFuel.addBiv E)
            (fun p q => by cases p <;> cases q <;> rfl) hrt_v hneg_termR_v
          rw [hneg_biv _ htermR_spec.1, hrt_eq, htermR_spec.2] at hsub_r
          set q1 := bivMonicDivModFuel.addBiv E q (List.replicate shift [] ++ [lcR])
          set r1 := bivMonicDivModFuel.addBiv E rt ((List.replicate shift [] ++ G.map (polyMul E lcR)).map (polyNeg E))
          have hstep_eq : M.bivToF q1 * M.bivToF G + M.bivToF r1 =
              M.bivToF q * M.bivToF G + M.bivToF r := by
            rw [hadd_q.2, htermQ_spec.2, hsub_r.2]
            have hlc_biv : M.bivToF [lcR] = Polynomial.C (M.polyToF lcR) := by simp [bivToF]
            rw [hlc_biv]; ring
          -- Degree strictly drops: `(trimBivAux E r1).length ≤ dg + fuel`!
          have hr1_len : (trimBivAux E r1).length ≤ dg + fuel := by
            have ⟨_, _, _, hr1_e, hr1_last⟩ := M.trimBivAux_spec hsub_r.1
            by_cases hr10 : trimBivAux E r1 = []
            · rw [hr10]; simp
            · have hr1_deg := (hr1_last hr10).2.1
              have hr1_nz : M.bivToF r1 ≠ 0 := fun h0 => hr10 (hr1_e.mpr h0)
              have hr1_lt : (M.bivToF r1).natDegree < rt.length - 1 := by
                have hzero : ∀ k, rt.length - 1 ≤ k → (M.bivToF r1).coeff k = 0 := by
                  intro k hk
                  rw [hsub_r.2, ← sub_eq_add_neg, Polynomial.coeff_sub, ← mul_assoc,
                    mul_comm (Polynomial.X ^ shift), mul_assoc, Polynomial.coeff_C_mul,
                    Polynomial.coeff_X_pow_mul']
                  by_cases heq : k = rt.length - 1
                  · subst heq
                    rw [if_pos (by omega : shift ≤ rt.length - 1)]
                    have hsub : rt.length - 1 - shift = (M.bivToF G).natDegree := by omega
                    rw [hsub, ← Polynomial.leadingCoeff, hG_mon.leadingCoeff, mul_one,
                      ← hr_deg, ← Polynomial.leadingCoeff, hr_lc, sub_self]
                  · have hgt : (M.bivToF r).natDegree < k := by omega
                    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                    split_ifs with hge
                    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_self]
                    · rw [mul_zero, sub_self]
                have hle : (M.bivToF r1).natDegree ≤ rt.length - 1 :=
                  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => hzero k (by omega))
                have hne : (M.bivToF r1).natDegree ≠ rt.length - 1 := by
                  intro heq
                  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hr1_nz
                  rw [Polynomial.leadingCoeff, heq] at hlc
                  exact hlc (hzero _ (le_refl _))
                omega
              have hpos : 0 < (trimBivAux E r1).length := List.length_pos_iff.mpr hr10
              omega
          have hih := ih q1 r1 hadd_q.1 hsub_r.1 hr1_len
          refine ⟨hih.1, hih.2.1, by rw [hih.2.2.1, hstep_eq], hih.2.2.2.1, ?_⟩
          intro R hGR hqR hrR
          have hrtR : M.BivInSubring R rt := M.trimBivAux_inSubring hrR
          have hlcR_R : M.PolyInSubring R lcR := hrtR lcR hlcR_mem
          have hadd_inR : ∀ p q, M.BivValid p → M.BivValid q → M.BivInSubring R p → M.BivInSubring R q →
              M.BivInSubring R (bivMonicDivModFuel.addBiv E p q) := by
            intro p
            induction p with
            | nil => intro q _ _ _ hq; cases q <;> exact hq
            | cons x xs ihp =>
                intro q hp_v hq_v hp hq
                cases q with
                | nil => exact hp
                | cons y ys =>
                    intro c hc
                    simp only [bivMonicDivModFuel.addBiv, List.mem_cons] at hc
                    rcases hc with rfl | hc
                    · exact M.polyInSubring_add (hp_v x (by simp)) (hq_v y (by simp))
                        (hp x (by simp)) (hq y (by simp))
                    · exact ihp ys (fun z hz => hp_v z (by simp [hz])) (fun z hz => hq_v z (by simp [hz]))
                        (fun z hz => hp z (by simp [hz])) (fun z hz => hq z (by simp [hz])) c hc
          have hq1R : M.BivInSubring R q1 := by
            apply hadd_inR _ _ hq_v htermQ_spec.1 hqR
            intro c hc
            rw [List.mem_append] at hc
            rcases hc with h1 | h2
            · rw [List.mem_replicate] at h1; rw [h1.2]; intro _ h; exact absurd h (List.not_mem_nil)
            · simp only [List.mem_singleton] at h2; subst h2; exact hlcR_R
          have hr1R : M.BivInSubring R r1 := by
            apply hadd_inR _ _ hrt_v hneg_termR_v hrtR
            intro c hc
            rw [List.mem_map] at hc
            obtain ⟨a, ha, rfl⟩ := hc
            apply M.polyInSubring_neg (htermR_spec.1 a ha)
            rw [List.mem_append] at ha
            rcases ha with h1 | h2
            · rw [List.mem_replicate] at h1; rw [h1.2]; intro _ h; exact absurd h (List.not_mem_nil)
            · rw [List.mem_map] at h2; obtain ⟨g, hg, rfl⟩ := h2
              exact M.polyInSubring_mul hlcR_v (hG_v g hg) hlcR_R (hGR g hg)
          exact hih.2.2.2.2 R hGR hq1R hr1R

/-- Exact division test `bivExactDiv?` is both sound and complete for monic `G`. -/
lemma bivExactDiv?_spec {P G : Poly (Poly α)} (hP_v : M.BivValid P) (hG_v : M.BivValid G)
    (hG_mon : (M.bivToF G).Monic) (hG_len : G.length = (M.bivToF G).natDegree + 1) :
    (∀ Q, bivExactDiv? E P G = some Q →
      M.BivValid Q ∧ M.bivToF Q * M.bivToF G = M.bivToF P) ∧
    (bivExactDiv? E P G = none → ¬ (M.bivToF G ∣ M.bivToF P)) := by
  unfold bivExactDiv?
  dsimp only
  have hdg : G.length - 1 = (M.bivToF G).natDegree := by omega
  by_cases hdg0 : (G.length - 1 == 0) = true
  · simp only [hdg0, ↓reduceIte]
    have hG_deg0 : (M.bivToF G).natDegree = 0 := by rw [← hdg]; exact beq_iff_eq.mp hdg0
    have hG1 : M.bivToF G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG_mon hG_deg0
    exact ⟨fun Q hQ => by simp only [Option.some.injEq] at hQ; subst hQ; exact ⟨hP_v, by rw [hG1, mul_one]⟩,
      fun h => by simp at h⟩
  · simp only [hdg0, Bool.false_eq_true, ↓reduceIte]
    have hlen : (trimBivAux E P).length ≤ (G.length - 1) + (P.length + 1) := by
      have := (M.trimBivAux_spec hP_v).2.2.1; omega
    have hspec := M.bivMonicDivModFuel_spec hG_v hG_mon (G.length - 1) hdg (P.length + 1) [] P
      (fun _ h => absurd h (List.not_mem_nil)) hP_v hlen
    rcases hdm : bivMonicDivModFuel E G (G.length - 1) (P.length + 1) [] P with ⟨q, r⟩
    rw [hdm] at hspec
    dsimp only at hspec ⊢
    obtain ⟨hq_v, hr_v, hdiv_eq, hr_deg, hR_sub⟩ := hspec
    simp only [bivToF_nil, zero_mul, zero_add] at hdiv_eq
    have hall_zero_iff : r.all (polyIsZero E) = true ↔ M.bivToF r = 0 := by
      clear hdiv_eq hr_deg hR_sub hdm hlen
      induction r with
      | nil => simp [bivToF]
      | cons a rest ih =>
          have ha_v : M.PolyValid a := hr_v a (by simp)
          have hrest_v : M.BivValid rest := fun c hc => hr_v c (by simp [hc])
          simp only [List.all_cons, Bool.and_eq_true, ih hrest_v, bivToF_cons]
          constructor
          · rintro ⟨ha0, hrest0⟩
            have h1 : M.polyToF a = 0 := (M.polyToF_eq_zero_iff ha_v).mpr (List.isEmpty_iff.mp ha0)
            rw [h1, hrest0, map_zero, mul_zero, add_zero]
          · intro h0
            have hc0 := congrArg (fun p => p.coeff 0) h0
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
              add_zero, Polynomial.coeff_zero] at hc0
            have hrest0 : M.bivToF rest = 0 := by
              apply Polynomial.ext
              intro k
              have hck := congrArg (fun p => p.coeff (k + 1)) h0
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
                Polynomial.coeff_X_mul, Polynomial.coeff_zero] at hck
              exact hck
            exact ⟨List.isEmpty_iff.mpr ((M.polyToF_eq_zero_iff ha_v).mp hc0), hrest0⟩
    by_cases hall : r.all (polyIsZero E) = true
    · simp only [hall, ↓reduceIte]
      have hr0 : M.bivToF r = 0 := hall_zero_iff.mp hall
      exact ⟨fun Q hQ => by
        simp only [Option.some.injEq] at hQ; subst hQ
        rw [hr0, add_zero] at hdiv_eq; exact ⟨hq_v, hdiv_eq⟩,
        fun h => by simp at h⟩
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      have hr_nz : M.bivToF r ≠ 0 := fun h0 => hall (hall_zero_iff.mpr h0)
      have hr_lt : (M.bivToF r).natDegree < (M.bivToF G).natDegree := by
        rcases hr_deg with h0 | hlt
        · exact absurd h0 hr_nz
        · omega
      refine ⟨fun _ h => by simp at h, fun _ hdvd => ?_⟩
      obtain ⟨w, hw⟩ := hdvd
      have hdiff : M.bivToF r = (w - M.bivToF q) * M.bivToF G := by linear_combination hdiv_eq + hw
      have hne : w - M.bivToF q ≠ 0 := fun h0 => hr_nz (by rw [hdiff, h0, zero_mul])
      have hdeg := congrArg Polynomial.natDegree hdiff
      rw [Polynomial.natDegree_mul hne hG_mon.ne_zero] at hdeg
      omega

/-! ## Section 2: `geomFactorAux_spec` and `geomFactor_spec` -/

/-- Helper: if `sub_Ω` is a sublist of `xs.map f`, then `sub_Ω = sub.map f` for some sublist `sub` of `xs`. -/
lemma exists_sublist_map_eq {β γ : Type*} {f : β → γ} :
    ∀ {xs : List β} {ys : List γ}, ys.Sublist (xs.map f) →
      ∃ sub : List β, sub.Sublist xs ∧ sub.map f = ys
  | [], _, hsub => by
      simp only [List.map_nil] at hsub
      have := List.eq_nil_of_sublist_nil hsub
      subst this; exact ⟨[], List.Sublist.slnil, rfl⟩
  | x :: xs, ys, hsub => by
      simp only [List.map_cons] at hsub
      cases hsub with
      | cons _ hsub' =>
          obtain ⟨sub, hsub_xs, hmap⟩ := exists_sublist_map_eq hsub'
          exact ⟨sub, hsub_xs.cons x, hmap⟩
      | cons_cons _ hsub' =>
          obtain ⟨sub, hsub_xs, hmap⟩ := exists_sublist_map_eq hsub'
          exact ⟨x :: sub, hsub_xs.cons_cons x, by simp [hmap]⟩

/-- Helper: `shiftXHom a` induces a ring automorphism of `Ω[X][Z]` (sending `X ↦ X + a`). -/
noncomputable def shiftXEquiv {Ω : Type*} [Field Ω] (a : Ω) :
    Polynomial (Polynomial Ω) ≃+* Polynomial (Polynomial Ω) :=
  Polynomial.mapEquiv
    { toFun := shiftXHom a
      invFun := shiftXHom (-a)
      left_inv := shiftXHom_neg_left a
      right_inv := shiftXHom_neg_right a
      map_mul' := map_mul (shiftXHom a)
      map_add' := map_add (shiftXHom a) }

lemma shiftXHom_comm_map {Ω : Type*} [Field Ω] (ι : F →+* Ω) (a : F) (p : Polynomial F) :
    (shiftXHom a p).map ι = shiftXHom (ι a) (p.map ι) := by
  rw [shiftXHom_comp, shiftXHom_comp, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]

/-- **Main Specification of `geomFactorAux`**:
Recursively factors a monic `P ∈ F[T][Z]` of degree `n = lifts.length ≥ 1` with `T`-degree `< prec`
into monic factors whose product is `P`, each **geometrically irreducible** (irreducible in
`Ω[T][Z]` for EVERY field extension `Ω` of `F`). -/
theorem geomFactorAux_spec.{u_Ω} (prec : ℕ) (hprec : 1 ≤ prec) :
    ∀ (fuel : ℕ) (P : Poly (Poly α)) (lifts : List (ℕ × Poly α)),
      M.BivValid P → (M.bivToF P).Monic →
      (M.bivToF P).natDegree = lifts.length → 1 ≤ lifts.length →
      (∀ j, ((M.bivToF P).coeff j).natDegree < prec) →
      (∀ x ∈ lifts, M.PolyValid x.2) →
      (lifts.map fun x => (M.polyToF x.2).coeff 0).Nodup →
      (lifts.map Prod.fst).Nodup →
      (∀ x ∈ lifts, Polynomial.X ^ prec ∣ (M.bivToF P).eval (M.polyToF x.2)) →
      lifts.length < fuel →
      let fs := geomFactorAux E prec fuel P lifts
      (∀ g ∈ fs, M.BivValid g ∧ (M.bivToF g).Monic ∧ 1 ≤ (M.bivToF g).natDegree ∧
        ∀ (Ω : Type u_Ω) [Field Ω] (ι : F →+* Ω),
          Irreducible ((M.bivToF g).map (Polynomial.mapRingHom ι))) ∧
      (fs.map M.bivToF).prod = M.bivToF P := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
      intro P lifts hP_v hP_mon hP_deg hlen_pos hP_xDeg hlifts_v hnodup_r hnodup_id hroots hfuel
      unfold geomFactorAux
      dsimp only
      by_cases hle1 : lifts.length ≤ 1
      · simp only [hle1, ↓reduceIte]
        have hdeg1 : (M.bivToF P).natDegree = 1 := by omega
        refine ⟨fun g hg => ?_, by simp⟩
        simp only [List.mem_singleton] at hg; subst g
        refine ⟨hP_v, hP_mon, by omega, fun Ω _ ι => ?_⟩
        -- Any monic degree-1 polynomial in `Ω[T][Z]` is irreducible!
        have hmon_Ω : ((M.bivToF P).map (Polynomial.mapRingHom ι)).Monic := hP_mon.map _
        have hdeg1_Ω : ((M.bivToF P).map (Polynomial.mapRingHom ι)).natDegree = 1 := by
          rw [hP_mon.natDegree_map, hdeg1]
        have hlin : (M.bivToF P).map (Polynomial.mapRingHom ι) =
            Polynomial.X - Polynomial.C (-(((M.bivToF P).map (Polynomial.mapRingHom ι)).coeff 0)) := by
          have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one
            (p := (M.bivToF P).map (Polynomial.mapRingHom ι)) (by omega)
          have hc1 : ((M.bivToF P).map (Polynomial.mapRingHom ι)).coeff 1 = 1 := by
            rw [← hdeg1_Ω]; exact hmon_Ω.leadingCoeff
          rw [hc1, map_one, one_mul] at h1
          conv_lhs => rw [h1]
          rw [map_neg, sub_neg_eq_add]
        rw [hlin]
        exact Polynomial.irreducible_X_sub_C _
      · simp only [hle1, ↓reduceIte]
        set n := lifts.length
        set found? := (List.range (n / 2)).findSome? fun k =>
          (subsetsOfSize (k + 1) lifts).findSome? fun sub =>
            match bivExactDiv? E P (prodLinearPS E prec (sub.map Prod.snd)) with
            | some Q =>
                some (prodLinearPS E prec (sub.map Prod.snd), Q, sub,
                  lifts.filter fun (id, _) => !(sub.map Prod.fst).contains id)
            | none => none
        have hgoal_split : ∀ r : Option (Poly (Poly α) × Poly (Poly α) × List (ℕ × Poly α) × List (ℕ × Poly α)),
            found? = r →
            (∀ g ∈ (match r with
              | none => [P]
              | some (G, Q, sub, remLifts) =>
                  geomFactorAux E prec fuel G sub ++ geomFactorAux E prec fuel Q remLifts),
              M.BivValid g ∧ (M.bivToF g).Monic ∧ 1 ≤ (M.bivToF g).natDegree ∧
              ∀ (Ω : Type u_Ω) [Field Ω] (ι : F →+* Ω),
                Irreducible ((M.bivToF g).map (Polynomial.mapRingHom ι))) ∧
            (((match r with
              | none => [P]
              | some (G, Q, sub, remLifts) =>
                  geomFactorAux E prec fuel G sub ++ geomFactorAux E prec fuel Q remLifts).map M.bivToF).prod =
              M.bivToF P) := by
          intro res hfound
          cases res with
          | none =>
            refine ⟨fun g hg => ?_, by simp⟩
            simp only [List.mem_singleton] at hg; subst g
            refine ⟨hP_v, hP_mon, by omega, fun Ω _ ι => ?_⟩
            set F_Ω := (M.bivToF P).map (Polynomial.mapRingHom ι)
            have hF_Ω_mon : F_Ω.Monic := hP_mon.map _
            have hF_Ω_deg : F_Ω.natDegree = n := by rw [hP_mon.natDegree_map, hP_deg]
            have hF_Ω_xDeg : ∀ j, (F_Ω.coeff j).natDegree ≤ prec - 1 := fun j => by
              rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
                Polynomial.natDegree_map_eq_of_injective ι.injective]
              have := hP_xDeg j; omega
            set β_Ω := lifts.map fun x => (M.polyToF x.2).map ι
            have hβ_len : β_Ω.length = F_Ω.natDegree := by simp [β_Ω, hF_Ω_deg, n]
            have hβ_nodup : (β_Ω.map fun b => b.coeff 0).Nodup := by
              have heq : (β_Ω.map fun b => b.coeff 0) =
                  (lifts.map fun x => (M.polyToF x.2).coeff 0).map ι := by
                simp only [β_Ω, List.map_map]
                apply List.map_congr_left
                intro x _; simp [Function.comp_apply]
              rw [heq]
              exact hnodup_r.map ι.injective
            have hβ_roots : ∀ b ∈ β_Ω, Polynomial.X ^ (prec - 1 + 1) ∣ F_Ω.eval b := by
              intro b hb
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
              have h1 := hroots x hx
              have hmap := map_dvd (Polynomial.mapRingHom ι) h1
              rw [map_pow, ← Polynomial.eval_map_apply, Polynomial.coe_mapRingHom,
                Polynomial.map_X] at hmap
              rw [Nat.sub_add_cancel hprec]
              exact hmap
            apply irred_of_hensel_no_div (D := prec - 1) hF_Ω_mon (by omega) hF_Ω_xDeg
              hβ_len hβ_nodup hβ_roots
            intro sub_Ω hsub_Ω hsz1 hsz2 G_Ω hG_Ω_xDeg hG_Ω_mod hdvd_Ω
            obtain ⟨sub, hsub_lifts, hsub_map⟩ := exists_sublist_map_eq hsub_Ω
            have hsub_len : sub.length = sub_Ω.length := by rw [← hsub_map, List.length_map]
            have hsub_v : ∀ b ∈ sub.map Prod.snd, M.PolyValid b := fun b hb => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
              exact hlifts_v x (hsub_lifts.subset hx)
            set G := prodLinearPS E prec (sub.map Prod.snd)
            have ⟨hG_v, hG_len, hG_mon, hG_deg, hG_xDeg, hG_mod⟩ :=
              M.prodLinearPS_spec prec hprec (sub.map Prod.snd) hsub_v
            -- From `found? = none`, `bivExactDiv? E P G = none`, so `¬ (M.bivToF G ∣ M.bivToF P)`:
            have hdiv_none : bivExactDiv? E P G = none := by
              by_contra hne
              cases hq : bivExactDiv? E P G with
              | none => exact hne hq
              | some Q =>
                  have hk_mem : sub.length - 1 ∈ List.range (n / 2) := by
                    rw [List.mem_range]; omega
                  have hsub_mem : sub ∈ subsetsOfSize (sub.length - 1 + 1) lifts := by
                    rw [subsetsOfSize_mem_iff]
                    exact ⟨by omega, hsub_lifts⟩
                  have hsome : ∃ y, found? = some y := by
                    have hinner : ((subsetsOfSize (sub.length - 1 + 1) lifts).findSome? fun s =>
                        let G' := prodLinearPS E prec (s.map Prod.snd)
                        match bivExactDiv? E P G' with
                        | some Q' =>
                            let subIds := s.map Prod.fst
                            let remLifts := lifts.filter fun (id, _) => !subIds.contains id
                            some (G', Q', s, remLifts)
                        | none => none).isSome := by
                      rw [Option.isSome_iff_ne_none, ne_eq, List.findSome?_eq_none_iff]
                      intro hall
                      have h1 := hall sub hsub_mem
                      dsimp only at h1
                      simp only [G] at hq
                      rw [hq] at h1
                      simp at h1
                    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hinner
                    have houter : found?.isSome := by
                      rw [Option.isSome_iff_ne_none, ne_eq, List.findSome?_eq_none_iff]
                      intro hall
                      have h1 := hall (sub.length - 1) hk_mem
                      rw [hy] at h1; simp at h1
                    exact Option.isSome_iff_exists.mp houter
                  obtain ⟨y, hy⟩ := hsome
                  rw [hfound] at hy; simp at hy
            have hnot_dvd_F : ¬ (M.bivToF G ∣ M.bivToF P) :=
              (M.bivExactDiv?_spec hP_v hG_v hG_mon (by rw [hG_len, hG_deg])).2 hdiv_none
            -- Show `G_Ω = (M.bivToF G).map (Polynomial.mapRingHom ι)`:
            have hG_eq : G_Ω = (M.bivToF G).map (Polynomial.mapRingHom ι) := by
              ext j k
              by_cases hk : k < prec
              · have h1 := hG_Ω_mod j
                have h2 := map_dvd (Polynomial.mapRingHom ι) (hG_mod j)
                rw [map_pow, ← Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_list_prod,
                  List.map_map, Polynomial.coe_mapRingHom, Polynomial.map_X] at h2
                have hprod_eq :
                    ((sub.map Prod.snd).map (Polynomial.map (Polynomial.mapRingHom ι) ∘
                      fun b => Polynomial.X - Polynomial.C (M.polyToF b))).prod =
                    (sub_Ω.map fun b => Polynomial.X - Polynomial.C b).prod := by
                  rw [← hsub_map, List.map_map, List.map_map]
                  congr 1; apply List.map_congr_left
                  intro x _; simp [Function.comp_apply]
                rw [hprod_eq] at h2
                have hdiff : Polynomial.X ^ prec ∣
                    (G_Ω - (M.bivToF G).map (Polynomial.mapRingHom ι)).coeff j := by
                  have : (G_Ω - (M.bivToF G).map (Polynomial.mapRingHom ι)).coeff j =
                      (G_Ω - (sub_Ω.map fun b => Polynomial.X - Polynomial.C b).prod).coeff j -
                      ((M.bivToF G).map (Polynomial.mapRingHom ι) -
                        (sub_Ω.map fun b => Polynomial.X - Polynomial.C b).prod).coeff j := by
                    simp only [Polynomial.coeff_sub]; ring
                  rw [this]
                  rw [Nat.sub_add_cancel hprec] at h1
                  exact dvd_sub h1 h2
                have hc0 := (X_pow_dvd_iff_coeff_zero _ prec).mp hdiff k hk
                rw [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hc0
                exact hc0
              · have h1 : (G_Ω.coeff j).coeff k = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG_Ω_xDeg j) (by omega))
                have h2 : (((M.bivToF G).map (Polynomial.mapRingHom ι)).coeff j).coeff k = 0 := by
                  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
                  rcases hG_xDeg j with hlt | h0
                  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (Nat.le_of_not_lt hk)),
                      map_zero]
                  · rw [h0, Polynomial.coeff_zero, map_zero]
                rw [h1, h2]
            -- Since `G` is monic in `Z`, `G_Ω ∣ F_Ω` in `Ω[T][Z]` implies `M.bivToF G ∣ M.bivToF P`!
            rw [hG_eq] at hdvd_Ω
            have hdiv_F := Polynomial.modByMonic_add_div (M.bivToF P) (M.bivToF G)
            set rF := M.bivToF P %ₘ M.bivToF G
            set qF := M.bivToF P /ₘ M.bivToF G
            have hrF_ne : rF ≠ 0 := by
              intro h0
              rw [h0, zero_add] at hdiv_F
              exact hnot_dvd_F ⟨qF, hdiv_F.symm⟩
            have hrF_deg : rF.natDegree < (M.bivToF G).natDegree := by
              have hlt := Polynomial.degree_modByMonic_lt (M.bivToF P) hG_mon
              rw [Polynomial.degree_eq_natDegree hrF_ne,
                Polynomial.degree_eq_natDegree hG_mon.ne_zero] at hlt
              exact_mod_cast hlt
            have hmap_div := congrArg (Polynomial.map (Polynomial.mapRingHom ι)) hdiv_F
            rw [Polynomial.map_add, Polynomial.map_mul] at hmap_div
            obtain ⟨w_Ω, hw_Ω⟩ := hdvd_Ω
            have hr_eq : rF.map (Polynomial.mapRingHom ι) =
                ((M.bivToF G).map (Polynomial.mapRingHom ι)) *
                  (w_Ω - qF.map (Polynomial.mapRingHom ι)) := by
              linear_combination hmap_div + hw_Ω
            have hinj : Function.Injective (Polynomial.mapRingHom ι) :=
              Polynomial.map_injective ι ι.injective
            have hr_Ω_ne : rF.map (Polynomial.mapRingHom ι) ≠ 0 := fun h0 =>
              hrF_ne (Polynomial.map_injective _ hinj (by rw [h0, Polynomial.map_zero]))
            have hwq_ne : w_Ω - qF.map (Polynomial.mapRingHom ι) ≠ 0 := fun h0 =>
              hr_Ω_ne (by rw [hr_eq, h0, mul_zero])
            have hdeg_r := congrArg Polynomial.natDegree hr_eq
            rw [Polynomial.natDegree_map_eq_of_injective hinj,
              Polynomial.natDegree_mul (hG_mon.map _).ne_zero hwq_ne,
              hG_mon.natDegree_map] at hdeg_r
            dsimp only [G] at hrF_deg
            omega
          | some res =>
            rcases res with ⟨G, Q, sub, remLifts⟩
            obtain ⟨_, k, _, hrange_eq, hinner_some, _⟩ := List.findSome?_eq_some_iff.mp hfound
            have hk_lt : k < n / 2 := List.mem_range.mp (by rw [hrange_eq]; simp)
            obtain ⟨_, sub', _, hsubs_eq, hsub_some, _⟩ := List.findSome?_eq_some_iff.mp hinner_some
            have hsub'_mem : sub' ∈ subsetsOfSize (k + 1) lifts := by rw [hsubs_eq]; simp
            have ⟨hsub'_len, hsub'_sub⟩ := (subsetsOfSize_mem_iff (k + 1) lifts sub').mp hsub'_mem
            cases hdiv : bivExactDiv? E P (prodLinearPS E prec (sub'.map Prod.snd)) with
            | none => rw [hdiv] at hsub_some; simp at hsub_some
            | some Q' =>
                rw [hdiv] at hsub_some
                simp only [Option.some.injEq, Prod.mk.injEq] at hsub_some
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hsub_some
                have hsub_v : ∀ b ∈ sub'.map Prod.snd, M.PolyValid b := fun b hb => by
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
                  exact hlifts_v x (hsub'_sub.subset hx)
                have ⟨hG_v, hG_len, hG_mon, hG_deg, hG_xDeg, hG_mod⟩ :=
                  M.prodLinearPS_spec prec hprec (sub'.map Prod.snd) hsub_v
                have ⟨hQ_v, hQP_eq⟩ :=
                  (M.bivExactDiv?_spec hP_v hG_v hG_mon (by rw [hG_len, hG_deg])).1 Q' hdiv
                -- `Q'` is monic and `deg G + deg Q' = n`:
                have hQ_mon : (M.bivToF Q').Monic := by
                  have hlc := congrArg Polynomial.leadingCoeff hQP_eq
                  rw [Polynomial.leadingCoeff_mul, hG_mon.leadingCoeff, mul_one,
                    hP_mon.leadingCoeff] at hlc
                  exact hlc
                have hGQ_deg : (M.bivToF Q').natDegree + (M.bivToF (prodLinearPS E prec (sub'.map Prod.snd))).natDegree =
                    (M.bivToF P).natDegree := by
                  rw [← Polynomial.natDegree_mul hQ_mon.ne_zero hG_mon.ne_zero, hQP_eq]
                -- `remLifts` length = `n - sub'.length`:
                set subIds := sub'.map Prod.fst
                set rem := lifts.filter fun (id, _) => !subIds.contains id
                have hrem_sub : rem.Sublist lifts := List.filter_sublist
                have hsub_in_ids : ∀ x ∈ lifts,
                    subIds.contains x.1 = true ↔ x ∈ sub' := by
                  intro x hx
                  simp only [subIds, List.contains_iff_mem, List.mem_map]
                  constructor
                  · rintro ⟨y, hy, hyx⟩
                    -- Since `(lifts.map Prod.fst).Nodup` and both `x, y ∈ lifts` have `y.1 = x.1`:
                    have hy_lifts : y ∈ lifts := hsub'_sub.subset hy
                    have heq : y = x := by
                      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy_lifts
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                      have hij : i = j := by
                        have hnd := List.nodup_iff_injective_getElem.mp hnodup_id
                        have hfi : (lifts.map Prod.fst)[i]'(by simpa using hi) =
                            (lifts.map Prod.fst)[j]'(by simpa using hj) := by
                          simpa using hyx
                        exact Fin.mk.inj (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hfi)
                      subst hij; rfl
                    rw [← heq]; exact hy
                  · intro hx_sub; exact ⟨x, hx_sub, rfl⟩
                have hrem_len : rem.length + sub'.length = lifts.length := by
                  have hpart : (lifts.filter fun (id, _) => subIds.contains id).length +
                      rem.length = lifts.length := by
                    have h : ∀ (p : (ℕ × Poly α) → Bool) (l : List (ℕ × Poly α)),
                        (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
                      intro p l
                      induction l with
                      | nil => simp
                      | cons a tl ihl => cases hp : p a <;> simp [hp] <;> omega
                    exact h _ lifts
                  -- Show `lifts.filter (subIds.contains ·.1) = sub'`:
                  have hfilt_eq : (lifts.filter fun (id, _) => subIds.contains id).length = sub'.length := by
                    have hperm : (lifts.filter fun (id, _) => subIds.contains id).Perm sub' := by
                      rw [List.perm_ext_iff_of_nodup ((hnodup_id.of_map Prod.fst).filter _)
                        ((hnodup_id.of_map Prod.fst).sublist hsub'_sub)]
                      intro x
                      simp only [List.mem_filter]
                      constructor
                      · rintro ⟨hx, hcx⟩; exact (hsub_in_ids x hx).mp hcx
                      · intro hx; exact ⟨hsub'_sub.subset hx, (hsub_in_ids x (hsub'_sub.subset hx)).mpr hx⟩
                    exact hperm.length_eq
                  omega
                have hQ_deg : (M.bivToF Q').natDegree = rem.length := by
                  rw [List.length_map] at hG_deg; omega
                -- X-degree `< prec` for both `G` and `Q'`:
                have hG_xDeg' : ∀ j, ((M.bivToF (prodLinearPS E prec (sub'.map Prod.snd))).coeff j).natDegree < prec :=
                  fun j => by
                    rcases hG_xDeg j with hlt | h0
                    · exact hlt
                    · rw [h0, Polynomial.natDegree_zero]; omega
                have hQ_xDeg : ∀ j, ((M.bivToF Q').coeff j).natDegree < prec := fun j => by
                  have hle := xDeg_le_of_mul_xDeg_le hQ_mon.ne_zero hG_mon.ne_zero
                    (D := prec - 1) (fun k => by rw [hQP_eq]; have := hP_xDeg k; omega) j
                  omega
                -- Roots for `G`: every `x ∈ sub'` satisfies `T^prec ∣ G(T, x.2)`:
                have hG_roots : ∀ x ∈ sub', Polynomial.X ^ prec ∣
                    (M.bivToF (prodLinearPS E prec (sub'.map Prod.snd))).eval (M.polyToF x.2) := by
                  intro x hx
                  set Psub := ((sub'.map Prod.snd).map fun b => Polynomial.X - Polynomial.C (M.polyToF b)).prod
                  have hPsub_eval : Psub.eval (M.polyToF x.2) = 0 := by
                    have hdvd : Polynomial.X - Polynomial.C (M.polyToF x.2) ∣ Psub :=
                      List.dvd_prod (List.mem_map.mpr ⟨x.2, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)
                    obtain ⟨w, hw⟩ := hdvd
                    rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                      Polynomial.eval_C, sub_self, zero_mul]
                  have hdiff : (M.bivToF (prodLinearPS E prec (sub'.map Prod.snd))).eval (M.polyToF x.2) =
                      (M.bivToF (prodLinearPS E prec (sub'.map Prod.snd)) - Psub).eval (M.polyToF x.2) := by
                    rw [Polynomial.eval_sub, hPsub_eval, sub_zero]
                  rw [hdiff, Polynomial.eval_eq_sum_range]
                  have hGm : ∀ j, Polynomial.X ^ prec ∣
                      (M.bivToF (prodLinearPS E prec (sub'.map Prod.snd)) - Psub).coeff j := hG_mod
                  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hGm j) _
                -- Roots for `Q'`: every `x ∈ rem` satisfies `T^prec ∣ Q'(T, x.2)`:
                have hQ_roots : ∀ x ∈ rem, Polynomial.X ^ prec ∣
                    (M.bivToF Q').eval (M.polyToF x.2) := by
                  intro x hx
                  have ⟨hx_lifts, hx_not_sub⟩ := List.mem_filter.mp hx
                  have hx_not : x ∉ sub' := fun h => by
                    have hc := (hsub_in_ids x hx_lifts).mpr h
                    simp at hx_not_sub
                    exact hx_not_sub (List.contains_iff_mem.mp hc)
                  -- `G(0, x.2(0)) ≠ 0`:
                  have hG_coeff0_ne : ((M.bivToF (prodLinearPS E prec (sub'.map Prod.snd))).eval
                      (M.polyToF x.2)).coeff 0 ≠ 0 := by
                    set Psub := ((sub'.map Prod.snd).map fun b => Polynomial.X - Polynomial.C (M.polyToF b)).prod
                    have hdiff_dvd : Polynomial.X ^ prec ∣
                        (M.bivToF (prodLinearPS E prec (sub'.map Prod.snd)) - Psub).eval (M.polyToF x.2) := by
                      rw [Polynomial.eval_eq_sum_range]
                      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (by simpa [Psub] using hG_mod j) _
                    have h0_eq : ((M.bivToF (prodLinearPS E prec (sub'.map Prod.snd))).eval
                        (M.polyToF x.2)).coeff 0 = (Psub.eval (M.polyToF x.2)).coeff 0 := by
                      have h0 := (X_pow_dvd_iff_coeff_zero _ prec).mp hdiff_dvd 0 (by omega)
                      rw [Polynomial.eval_sub, Polynomial.coeff_sub, sub_eq_zero] at h0
                      exact h0
                    rw [h0_eq, eval_biv_coeff_zero]
                    have hPsub_ev0 : Psub.map (Polynomial.evalRingHom 0) =
                        (sub'.map fun y => Polynomial.X - Polynomial.C ((M.polyToF y.2).coeff 0)).prod := by
                      simp only [Psub, Polynomial.map_list_prod, List.map_map]
                      congr 1; apply List.map_congr_left
                      intro y _; simp [Function.comp_apply, Polynomial.coeff_zero_eq_eval_zero]
                    rw [hPsub_ev0, Polynomial.eval_list_prod]
                    intro h0
                    rw [List.prod_eq_zero_iff] at h0
                    obtain ⟨_, hmem, hz⟩ := List.mem_map.mp h0
                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
                    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                      sub_eq_zero] at hz
                    have hy_lifts : y ∈ lifts := hsub'_sub.subset hy
                    have heq : x = y := by
                      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_lifts
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy_lifts
                      have hij : i = j := by
                        have hnd := List.nodup_iff_injective_getElem.mp hnodup_r
                        have hfi : (lifts.map fun z => (M.polyToF z.2).coeff 0)[i]'(by simpa using hi) =
                            (lifts.map fun z => (M.polyToF z.2).coeff 0)[j]'(by simpa using hj) := by
                          simpa using hz
                        exact Fin.mk.inj (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hfi)
                      subst hij; rfl
                    exact hx_not (heq ▸ hy)
                  have hcop : IsCoprime (Polynomial.X ^ prec)
                      ((M.bivToF (prodLinearPS E prec (sub'.map Prod.snd))).eval (M.polyToF x.2)) := by
                    apply IsCoprime.pow_left
                    refine Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun hdvd => hG_coeff0_ne ?_
                    obtain ⟨w, hw⟩ := hdvd
                    rw [hw, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
                  have hPx : Polynomial.X ^ prec ∣ (M.bivToF Q').eval (M.polyToF x.2) *
                      (M.bivToF (prodLinearPS E prec (sub'.map Prod.snd))).eval (M.polyToF x.2) := by
                    rw [← Polynomial.eval_mul, hQP_eq]; exact hroots x hx_lifts
                  exact hcop.dvd_of_dvd_mul_right hPx
                -- Apply `ih` to both `(G, sub')` and `(Q', rem)`!
                have hihG := ih (prodLinearPS E prec (sub'.map Prod.snd)) sub' hG_v hG_mon
                  (by rw [hG_deg, List.length_map]) (by omega) hG_xDeg'
                  (fun x hx => hlifts_v x (hsub'_sub.subset hx))
                  (hnodup_r.sublist (hsub'_sub.map _))
                  (hnodup_id.sublist (hsub'_sub.map _))
                  hG_roots (by omega)
                have hihQ := ih Q' rem hQ_v hQ_mon hQ_deg (by omega) hQ_xDeg
                  (fun x hx => hlifts_v x (hrem_sub.subset hx))
                  (hnodup_r.sublist (hrem_sub.map _))
                  (hnodup_id.sublist (hrem_sub.map _))
                  hQ_roots (by omega)
                refine ⟨fun g hg => ?_, ?_⟩
                · rcases List.mem_append.mp hg with h1 | h2
                  · exact hihG.1 g h1
                  · exact hihQ.1 g h2
                · rw [List.map_append, List.prod_append, hihG.2, hihQ.2, mul_comm, hQP_eq]
        exact hgoal_split found? rfl

/-- **Main Specification of `geomFactor`**:
Factors a monic `P ∈ F[X][Z]` of degree `n ≥ 1` (given the `n` distinct roots `roots` of
`P(a₀, Z)`) into monic **geometrically irreducible** factors in `F[X][Z]`. -/
theorem geomFactor_spec {P : Poly (Poly α)} (hP_v : M.BivValid P) (hP_mon : (M.bivToF P).Monic)
    (hP_deg_pos : 1 ≤ (M.bivToF P).natDegree)
    {a₀ : α} (ha₀ : M.valid a₀)
    {roots : List α} (hroots_v : ∀ r ∈ roots, M.valid r)
    (hroots_nodup : (roots.map M.toF).Nodup)
    (hP_a₀ : (M.bivToF P).map (Polynomial.evalRingHom (M.toF a₀)) =
      (roots.map fun r => Polynomial.X - Polynomial.C (M.toF r)).prod) :
    let fs := geomFactor E P a₀ roots
    (∀ g ∈ fs, M.BivValid g ∧ (M.bivToF g).Monic ∧ 1 ≤ (M.bivToF g).natDegree ∧
      ∀ (Ω : Type*) [Field Ω] (ι : F →+* Ω),
        Irreducible ((M.bivToF g).map (Polynomial.mapRingHom ι))) ∧
    (fs.map M.bivToF).prod = M.bivToF P := by
  unfold geomFactor
  dsimp only
  set Fshift := bivShiftVar E a₀ P
  set maxDegX := Fshift.foldl (fun acc c => max acc (polyDeg E c)) 0
  set prec := maxDegX + 1
  set lifts := (roots.zipIdx).map fun (r, i) => (i, henselLift E Fshift r prec)
  have ⟨hFs_v, hFs_eq⟩ := M.bivShiftVar_spec ha₀ hP_v
  have hFs_mon : (M.bivToF Fshift).Monic := by rw [hFs_eq]; exact hP_mon.map _
  have hFs_deg : (M.bivToF Fshift).natDegree = (M.bivToF P).natDegree := by
    rw [hFs_eq, hP_mon.natDegree_map]
  -- `roots.length = (M.bivToF P).natDegree`:
  have hroots_len : roots.length = (M.bivToF P).natDegree := by
    have hdeg := congrArg Polynomial.natDegree hP_a₀
    rw [hP_mon.natDegree_map] at hdeg
    have hpd : ∀ ls : List α,
        (ls.map fun r => Polynomial.X - Polynomial.C (M.toF r)).prod.natDegree = ls.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons a tl iht =>
          have hrm : (tl.map fun r => Polynomial.X - Polynomial.C (M.toF r)).prod.Monic := by
            clear iht
            induction tl with
            | nil => exact Polynomial.monic_one
            | cons b tl' i => simp only [List.map_cons, List.prod_cons]; exact (Polynomial.monic_X_sub_C _).mul i
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hrm.ne_zero,
            Polynomial.natDegree_X_sub_C, iht]; omega
    rw [hpd] at hdeg; exact hdeg.symm
  -- `Fshift(0, Z) = P(a₀, Z)`:
  have hFs_0 : (M.bivToF Fshift).map (Polynomial.evalRingHom 0) =
      (roots.map fun r => Polynomial.X - Polynomial.C (M.toF r)).prod := by
    rw [hFs_eq, Polynomial.map_map, ← hP_a₀]
    congr 1
    apply Polynomial.ringHom_ext'
    · ext c; simp [shiftXHom]
    · simp [shiftXHom]
  -- Every `r ∈ roots` is a simple root of `Fshift(0, Z)`:
  have hFs_simple : ∀ r ∈ roots,
      ((M.bivToF Fshift).map (Polynomial.evalRingHom 0)).eval (M.toF r) = 0 ∧
      ((Polynomial.derivative (M.bivToF Fshift)).map (Polynomial.evalRingHom 0)).eval (M.toF r) ≠ 0 := by
    intro r hr
    rw [hFs_0]
    have hprod_eval0 : ((roots.map fun x => Polynomial.X - Polynomial.C (M.toF x)).prod).eval (M.toF r) = 0 := by
      have hdvd : Polynomial.X - Polynomial.C (M.toF r) ∣
          (roots.map fun x => Polynomial.X - Polynomial.C (M.toF x)).prod :=
        List.dvd_prod (List.mem_map.mpr ⟨r, hr, rfl⟩)
      obtain ⟨w, hw⟩ := hdvd
      rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul]
    refine ⟨hprod_eval0, ?_⟩
    rw [← Polynomial.derivative_map, hFs_0]
    -- Since `(roots.map M.toF).Nodup`, `M.toF r` is a simple root of `∏ (X - C (M.toF x))`!
    have hperm : ∃ rest : List F, (roots.map M.toF).Perm (M.toF r :: rest) ∧ M.toF r ∉ rest := by
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [hl]; exact List.perm_middle
      · rw [hl] at hroots_nodup
        have hnd := (List.perm_middle.nodup_iff.mp hroots_nodup)
        exact (List.nodup_cons.mp hnd).1
    obtain ⟨rest, hperm, hnot_mem⟩ := hperm
    have hprod_eq : (roots.map fun x => Polynomial.X - Polynomial.C (M.toF x)).prod =
        (Polynomial.X - Polynomial.C (M.toF r)) *
          (rest.map fun c => Polynomial.X - Polynomial.C c).prod := by
      have h1 : (roots.map fun x => Polynomial.X - Polynomial.C (M.toF x)) =
          (roots.map M.toF).map fun c => Polynomial.X - Polynomial.C c := by
        rw [List.map_map]; rfl
      rw [h1, (hperm.map _).prod_eq, List.map_cons, List.prod_cons]
    rw [hprod_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      Polynomial.eval_list_prod]
    intro h0
    rw [List.prod_eq_zero_iff] at h0
    obtain ⟨_, hmem, hz⟩ := List.mem_map.mp h0
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    exact hnot_mem (hz ▸ hc)
  -- `T`-degree of `Fshift` is `< prec`:
  have hFs_xDeg : ∀ j, ((M.bivToF Fshift).coeff j).natDegree < prec := by
    have hfold_le : ∀ (ls : List (Poly α)) (init : ℕ),
        M.BivValid ls → init ≤ ls.foldl (fun acc c => max acc (polyDeg E c)) init ∧
        ∀ c ∈ ls, (M.polyToF c).natDegree ≤ ls.foldl (fun acc c => max acc (polyDeg E c)) init := by
      intro ls
      induction ls with
      | nil => intro init _; exact ⟨le_refl _, fun _ h => absurd h (List.not_mem_nil)⟩
      | cons c rest ihl =>
          intro init hls
          have hc_v : M.PolyValid c := hls c (by simp)
          have hrest_v : M.BivValid rest := fun x hx => hls x (by simp [hx])
          have ⟨h1, h2⟩ := ihl (max init (polyDeg E c)) hrest_v
          refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · rw [M.polyToF_natDegree hc_v]; exact le_trans (le_max_right _ _) h1
          · exact h2 x hx
    intro j
    rw [M.bivToF_coeff]
    cases h : Fshift[j]? with
    | none => simp [prec]
    | some c =>
        dsimp only
        have hle : (M.polyToF c).natDegree ≤ maxDegX :=
          (hfold_le Fshift 0 hFs_v).2 c (List.mem_of_getElem? h)
        omega
  -- Check all hypotheses of `geomFactorAux_spec` for `Fshift` and `lifts`:
  have hlifts_len : lifts.length = roots.length := by simp [lifts]
  have hlifts_spec : ∀ x ∈ lifts,
      M.PolyValid x.2 ∧
      (M.polyToF x.2).coeff 0 ∈ roots.map M.toF ∧
      Polynomial.X ^ prec ∣ (M.bivToF Fshift).eval (M.polyToF x.2) := by
    intro x hx
    obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.mp hx
    have hr : r ∈ roots := by
      have ⟨k, hk, hkeq⟩ := List.getElem_of_mem hri
      have hlt : k < roots.length := by simpa using hk
      rw [List.getElem_zipIdx] at hkeq
      simp only [Nat.zero_add, Prod.mk.injEq] at hkeq
      rw [← hkeq.1]
      exact List.getElem_mem hlt
    have ⟨hsim1, hsim2⟩ := hFs_simple r hr
    have ⟨hβ_v, hβ0, hβ_dvd⟩ := M.henselLift_spec hFs_v (hroots_v r hr) hsim1 hsim2 prec (by omega)
    exact ⟨hβ_v, by rw [hβ0]; exact List.mem_map.mpr ⟨r, hr, rfl⟩, hβ_dvd⟩
  have hlifts_c0_eq : (lifts.map fun x => (M.polyToF x.2).coeff 0) = roots.map M.toF := by
    apply List.ext_getElem (by simp [lifts])
    intro i hi1 hi2
    have hi : i < roots.length := by simpa [lifts] using hi1
    simp only [lifts, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have hr : roots[i]'hi ∈ roots := List.getElem_mem hi
    have ⟨hsim1, hsim2⟩ := hFs_simple (roots[i]'hi) hr
    exact (M.henselLift_spec hFs_v (hroots_v _ hr) hsim1 hsim2 prec (by omega)).2.1
  have hlifts_id_eq : lifts.map Prod.fst = List.range roots.length := by
    apply List.ext_getElem (by simp [lifts])
    intro i hi1 hi2
    simp [lifts]
  have ⟨haux_mem, haux_prod⟩ := M.geomFactorAux_spec prec (by omega) (roots.length + 1) Fshift lifts
    hFs_v hFs_mon (by rw [hFs_deg, hlifts_len, hroots_len]) (by omega) hFs_xDeg
    (fun x hx => (hlifts_spec x hx).1)
    (by rw [hlifts_c0_eq]; exact hroots_nodup)
    (by rw [hlifts_id_eq]; exact List.nodup_range)
    (fun x hx => (hlifts_spec x hx).2.2)
    (by omega)
  -- Shift back `T ↦ X - a₀`:
  have hnega₀_v : M.valid (E.neg a₀) := M.valid_neg ha₀
  have hnega₀_eq : M.toF (E.neg a₀) = -M.toF a₀ := M.toF_neg ha₀
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    have ⟨hh_v, hh_mon, hh_deg, hh_irred⟩ := haux_mem h hh
    have ⟨hgs_v, hgs_eq⟩ := M.bivShiftVar_spec hnega₀_v hh_v
    rw [hnega₀_eq] at hgs_eq
    refine ⟨hgs_v, by rw [hgs_eq]; exact hh_mon.map _, by rw [hgs_eq, hh_mon.natDegree_map]; exact hh_deg,
      fun Ω _ ι => ?_⟩
    have hmap_eq : (M.bivToF (bivShiftVar E (E.neg a₀) h)).map (Polynomial.mapRingHom ι) =
        shiftXEquiv (-ι (M.toF a₀)) ((M.bivToF h).map (Polynomial.mapRingHom ι)) := by
      rw [hgs_eq, Polynomial.map_map]
      have hsh : ∀ Q : Polynomial (Polynomial Ω),
          shiftXEquiv (-ι (M.toF a₀)) Q = Q.map (shiftXHom (-ι (M.toF a₀))) := fun _ => rfl
      rw [hsh, Polynomial.map_map]
      congr 1
      apply Polynomial.ringHom_ext'
      · ext c; simp [shiftXHom]
      · simp [shiftXHom]
    rw [hmap_eq]
    exact (MulEquiv.irreducible_iff (shiftXEquiv (-ι (M.toF a₀))).toMulEquiv).mpr (hh_irred Ω ι)
  · have hmap_prod :
        ((geomFactorAux E prec (roots.length + 1) Fshift lifts).map (bivShiftVar E (E.neg a₀))).map M.bivToF =
        ((geomFactorAux E prec (roots.length + 1) Fshift lifts).map M.bivToF).map
          (Polynomial.map (shiftXHom (-M.toF a₀))) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro h hh
      have ⟨_, hgs_eq⟩ := M.bivShiftVar_spec hnega₀_v (haux_mem h hh).1
      rw [hnega₀_eq] at hgs_eq
      exact hgs_eq
    rw [hmap_prod, ← Polynomial.map_list_prod, haux_prod, hFs_eq, Polynomial.map_map]
    have hcomp_id : (shiftXHom (-M.toF a₀)).comp (shiftXHom (M.toF a₀)) = RingHom.id _ := by
      apply Polynomial.ringHom_ext'
      · ext c; simp [shiftXHom]
      · simp [shiftXHom]
    rw [hcomp_id, Polynomial.map_id]

/-! ## Section 3: Subring Lifting & `ostrowskiWitnesses_spec` -/

/-- Lift a polynomial `p : Poly α` with coefficients in `R ≤ F` to `Polynomial R`. -/
noncomputable def polyToR (R : Subring F) : (p : Poly α) → M.PolyInSubring R p → Polynomial R
  | [], _ => 0
  | a :: rest, h => Polynomial.C ⟨M.toF a, h a (by simp)⟩ +
      Polynomial.X * polyToR R rest (fun c hc => h c (by simp [hc]))

lemma polyToR_map_subtype {R : Subring F} (p : Poly α) (hp : M.PolyInSubring R p) :
    (M.polyToR R p hp).map R.subtype = M.polyToF p := by
  induction p with
  | nil => simp [polyToR, polyToF]
  | cons a rest ih =>
      rw [polyToR, polyToF_cons, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
        Polynomial.map_X, ih (fun c hc => hp c (by simp [hc]))]
      rfl

/-- Lift a bivariate polynomial `P : Poly (Poly α)` with coefficients in `R ≤ F` to `Polynomial (Polynomial R)`. -/
noncomputable def bivToR (R : Subring F) :
    (P : Poly (Poly α)) → M.BivInSubring R P → Polynomial (Polynomial R)
  | [], _ => 0
  | c :: rest, h => Polynomial.C (M.polyToR R c (h c (by simp))) +
      Polynomial.X * bivToR R rest (fun x hx => h x (by simp [hx]))

lemma bivToR_map_subtype {R : Subring F} (P : Poly (Poly α)) (hP : M.BivInSubring R P) :
    (M.bivToR R P hP).map (Polynomial.mapRingHom R.subtype) = M.bivToF P := by
  induction P with
  | nil => simp [bivToR, bivToF]
  | cons c rest ih =>
      rw [bivToR, bivToF_cons, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.coe_mapRingHom, M.polyToR_map_subtype,
        ih (fun x hx => hP x (by simp [hx]))]

lemma henselLiftAux_inSubring {R : Subring F} {P : Poly (Poly α)} (hP_v : M.BivValid P)
    (hP_R : M.BivInSubring R P) {invFy : α} (hinv_v : M.valid invFy) (hinv_R : M.toF invFy ∈ R) :
    ∀ (steps m : ℕ) (β : Poly α), M.PolyValid β → M.PolyInSubring R β →
      M.PolyInSubring R (henselLiftAux E P invFy m steps β) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ hβR; exact hβR
  | succ steps ih =>
      intro m β hβ_v hβR
      unfold henselLiftAux
      dsimp only
      -- `evalBivPS` only uses `polyTrunc`, `polyAdd`, `psMul` -> stays in `R`!
      have heval_R : ∀ (Q : Poly (Poly α)), M.BivValid Q → M.BivInSubring R Q →
          M.PolyInSubring R (evalBivPS E (m + 1) Q β) := by
        intro Q hQv hQR
        induction Q with
        | nil => intro _ h; exact absurd h (List.not_mem_nil)
        | cons c rest ihq =>
            have hc_v := hQv c (by simp)
            have hrest_v : M.BivValid rest := fun x hx => hQv x (by simp [hx])
            have hacc_v := (M.evalBivPS_spec (m + 1) hrest_v hβ_v).1
            have hacc_R := ihq hrest_v (fun x hx => hQR x (by simp [hx]))
            unfold evalBivPS; simp only [List.foldr_cons]
            have hps_v := (M.psMul_spec (m + 1) hβ_v hacc_v).1
            have hps_R : M.PolyInSubring R (psMul E (m + 1) β (evalBivPS E (m + 1) rest β)) :=
              M.polyInSubring_trim (fun x hx => M.polyValid_mul hβ_v hacc_v x (List.mem_of_mem_take hx))
                (fun x hx => M.polyInSubring_mul hβ_v hacc_v hβR hacc_R x (List.mem_of_mem_take hx))
            exact M.polyInSubring_trim
              (fun x hx => M.polyValid_add hc_v hps_v x (List.mem_of_mem_take hx))
              (fun x hx => M.polyInSubring_add hc_v hps_v (hQR c (by simp)) hps_R x
                (List.mem_of_mem_take hx))
      have hval_v := (M.evalBivPS_spec (m + 1) hP_v hβ_v).1
      have hval_R := heval_R P hP_v hP_R
      have hcm_v : M.valid (polyCoeff E (evalBivPS E (m + 1) P β) m) := by
        unfold polyCoeff
        cases h : (evalBivPS E (m + 1) P β).drop m with
        | nil => exact M.valid_zero
        | cons a _ => exact hval_v a (List.mem_of_mem_drop (by rw [h]; simp))
      have hcm_R : M.toF (polyCoeff E (evalBivPS E (m + 1) P β) m) ∈ R := by
        unfold polyCoeff
        cases h : (evalBivPS E (m + 1) P β).drop m with
        | nil => rw [M.toF_zero]; exact R.zero_mem
        | cons a _ => exact hval_R a (List.mem_of_mem_drop (by rw [h]; simp))
      set nextCoeff := E.neg (E.mul invFy (polyCoeff E (evalBivPS E (m + 1) P β) m))
      have hnc_v : M.valid nextCoeff := M.valid_neg (M.valid_mul hinv_v hcm_v)
      have hnc_R : M.toF nextCoeff ∈ R := by
        rw [M.toF_neg (M.valid_mul hinv_v hcm_v), M.toF_mul hinv_v hcm_v]
        exact R.neg_mem (R.mul_mem hinv_R hcm_R)
      have hβ'_v : M.PolyValid (polyAdd E β (polyShift E m (polyC E nextCoeff))) :=
        M.polyValid_add hβ_v (M.polyValid_shift (M.polyValid_C hnc_v))
      have hβ'_R : M.PolyInSubring R (polyAdd E β (polyShift E m (polyC E nextCoeff))) :=
        M.polyInSubring_add hβ_v (M.polyValid_shift (M.polyValid_C hnc_v)) hβR
          (M.polyInSubring_shift m (M.polyValid_C hnc_v) (fun c hc => by
            unfold polyC at hc; split_ifs at hc
            · simp at hc
            · simp only [List.mem_singleton] at hc; subst c; exact hnc_R))
      exact ih (m + 1) _ hβ'_v hβ'_R

lemma prodLinearPS_inSubring {R : Subring F} (prec : ℕ) (hprec : 1 ≤ prec)
    (βs : List (Poly α)) (hβs_v : ∀ b ∈ βs, M.PolyValid b) (hβs_R : ∀ b ∈ βs, M.PolyInSubring R b) :
    M.BivInSubring R (prodLinearPS E prec βs) := by
  have hstep_R : ∀ (acc : Poly (Poly α)) (b : Poly α),
      M.BivValid acc → M.BivInSubring R acc → M.PolyValid b → M.PolyInSubring R b →
      M.BivInSubring R (prodLinearPS.mulLin E prec acc b) := by
    intro acc b hacc_v hacc_R hb_v hb_R
    unfold prodLinearPS.mulLin; dsimp only
    have hadd_R : ∀ p q, M.BivValid p → M.BivValid q → M.BivInSubring R p → M.BivInSubring R q →
        M.BivInSubring R (prodLinearPS.mulLin.addBiv E p q) := by
      intro p
      induction p with
      | nil => intro q _ _ _ hq; cases q <;> exact hq
      | cons x xs ihp =>
          intro q hp_v hq_v hp hq
          cases q with
          | nil => exact hp
          | cons y ys =>
              intro c hc
              simp only [prodLinearPS.mulLin.addBiv, List.mem_cons] at hc
              rcases hc with rfl | hc
              · exact M.polyInSubring_add (hp_v x (by simp)) (hq_v y (by simp))
                  (hp x (by simp)) (hq y (by simp))
              · exact ihp ys (fun z hz => hp_v z (by simp [hz])) (fun z hz => hq_v z (by simp [hz]))
                  (fun z hz => hp z (by simp [hz])) (fun z hz => hq z (by simp [hz])) c hc
    have hzg_v : M.BivValid ([] :: acc) := fun c hc => by
      simp only [List.mem_cons] at hc; rcases hc with rfl | hc
      · exact M.polyValid_nil
      · exact hacc_v c hc
    have hzg_R : M.BivInSubring R ([] :: acc) := fun c hc => by
      simp only [List.mem_cons] at hc; rcases hc with rfl | hc
      · intro _ h; exact absurd h (List.not_mem_nil)
      · exact hacc_R c hc
    have hbg_v : M.BivValid (acc.map fun c => polyNeg E (psMul E prec b c)) := fun c hc => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact M.polyValid_neg (M.psMul_spec prec hb_v (hacc_v a ha)).1
    have hbg_R : M.BivInSubring R (acc.map fun c => polyNeg E (psMul E prec b c)) := fun c hc => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact M.polyInSubring_neg (M.psMul_spec prec hb_v (hacc_v a ha)).1
        (M.polyInSubring_trim (fun x hx => M.polyValid_mul hb_v (hacc_v a ha) x (List.mem_of_mem_take hx))
          (fun x hx => M.polyInSubring_mul hb_v (hacc_v a ha) hb_R (hacc_R a ha) x (List.mem_of_mem_take hx)))
    exact hadd_R _ _ hzg_v hbg_v hzg_R hbg_R
  have hfold : ∀ (ls : List (Poly α)) (acc : Poly (Poly α)),
      (∀ b ∈ ls, M.PolyValid b) → (∀ b ∈ ls, M.PolyInSubring R b) →
      M.BivValid acc → M.BivInSubring R acc →
      M.BivInSubring R (ls.foldl (prodLinearPS.mulLin E prec) acc) := by
    intro ls
    induction ls with
    | nil => intro acc _ _ _ haccR; exact haccR
    | cons b rest ih =>
        intro acc hlv hlR hacc_v hacc_R
        have hb_v := hlv b (by simp)
        have hstep_v : M.BivValid (prodLinearPS.mulLin E prec acc b) := by
          unfold prodLinearPS.mulLin; dsimp only
          have hzg_v : M.BivValid ([] :: acc) := fun c hc => by
            simp only [List.mem_cons] at hc; rcases hc with rfl | hc
            · exact M.polyValid_nil
            · exact hacc_v c hc
          have hbg_v : M.BivValid (acc.map fun c => polyNeg E (psMul E prec b c)) := fun c hc => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
            exact M.polyValid_neg (M.psMul_spec prec hb_v (hacc_v a ha)).1
          exact (M.addBiv_spec (addBiv := prodLinearPS.mulLin.addBiv E)
            (fun p q => by cases p <;> cases q <;> rfl) hzg_v hbg_v).1
        exact ih _ (fun x hx => hlv x (by simp [hx])) (fun x hx => hlR x (by simp [hx]))
          hstep_v (hstep_R acc b hacc_v hacc_R hb_v (hlR b (by simp)))
  have h1_v : M.BivValid [polyOne E] := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; exact M.polyValid_one
  have h1_R : M.BivInSubring R [polyOne E] := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc
    rw [polyInSubring_iff_coeff]; intro k
    rw [M.polyToF_one, Polynomial.coeff_one]
    split_ifs <;> simp [R.one_mem, R.zero_mem]
  exact hfold βs [polyOne E] hβs_v hβs_R h1_v h1_R

/-- **Main Specification of `ostrowskiWitnesses`**:
1. Every witness `w ∈ ostrowskiWitnesses E P a₀ roots` is valid and nonzero in `F`.
2. **Effective Ostrowski Specialization**: if `P` is irreducible in `F[X][Z]`, `R ≤ F` is any
   subring containing `P`, `a₀`, `roots`, and `(P_Z(a₀, r))⁻¹`, and `φ : R →+* Ω` is any ring hom
   to a field `Ω` (of ANY characteristic!) sending `roots` to distinct elements and every witness
   `w` to a nonzero element, then `(M.bivToR R P hP_R).map (Polynomial.mapRingHom φ)` is
   **irreducible in `Ω[X][Z]`**! -/
theorem ostrowskiWitnesses_spec {P : Poly (Poly α)} (hP_v : M.BivValid P)
    (hP_mon : (M.bivToF P).Monic) (hP_deg_pos : 1 ≤ (M.bivToF P).natDegree)
    {a₀ : α} (ha₀ : M.valid a₀)
    {roots : List α} (hroots_v : ∀ r ∈ roots, M.valid r)
    (hroots_nodup : (roots.map M.toF).Nodup)
    (hP_a₀ : (M.bivToF P).map (Polynomial.evalRingHom (M.toF a₀)) =
      (roots.map fun r => Polynomial.X - Polynomial.C (M.toF r)).prod) :
    let ws := ostrowskiWitnesses E P a₀ roots
    (∀ w ∈ ws, M.valid w ∧ M.toF w ≠ 0) ∧
    (Irreducible (M.bivToF P) →
      ∀ (R : Subring F) (hP_R : M.BivInSubring R P) (ha₀_R : M.toF a₀ ∈ R)
        (hroots_R : ∀ r ∈ roots, M.toF r ∈ R)
        (hinv_R : ∀ r ∈ roots, (((Polynomial.derivative (M.bivToF P)).map
          (Polynomial.evalRingHom (M.toF a₀))).eval (M.toF r))⁻¹ ∈ R)
        (Ω : Type*) [Field Ω] (φ : R →+* Ω),
        (roots.attach.map fun ⟨r, hr⟩ => φ ⟨M.toF r, hroots_R r hr⟩).Nodup →
        (∀ w ∈ ws, ∃ hw : M.toF w ∈ R, φ ⟨M.toF w, hw⟩ ≠ 0) →
        Irreducible ((M.bivToR R P hP_R).map (Polynomial.mapRingHom φ))) := by
  unfold ostrowskiWitnesses
  dsimp only
  set Fshift := bivShiftVar E a₀ P
  set maxDegX := Fshift.foldl (fun acc c => max acc (polyDeg E c)) 0
  set prec := maxDegX + 1
  set lifts := roots.map (henselLift E Fshift · prec)
  have ⟨hFs_v, hFs_eq⟩ := M.bivShiftVar_spec ha₀ hP_v
  have hFs_mon : (M.bivToF Fshift).Monic := by rw [hFs_eq]; exact hP_mon.map _
  have hFs_deg : (M.bivToF Fshift).natDegree = (M.bivToF P).natDegree := by
    rw [hFs_eq, hP_mon.natDegree_map]
  have hroots_len : roots.length = (M.bivToF P).natDegree := by
    have hdeg := congrArg Polynomial.natDegree hP_a₀
    rw [hP_mon.natDegree_map] at hdeg
    have hpd : ∀ ls : List α,
        (ls.map fun r => Polynomial.X - Polynomial.C (M.toF r)).prod.natDegree = ls.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons a tl iht =>
          have hrm : (tl.map fun r => Polynomial.X - Polynomial.C (M.toF r)).prod.Monic := by
            clear iht
            induction tl with
            | nil => exact Polynomial.monic_one
            | cons b tl' i => simp only [List.map_cons, List.prod_cons]; exact (Polynomial.monic_X_sub_C _).mul i
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hrm.ne_zero,
            Polynomial.natDegree_X_sub_C, iht]; omega
    rw [hpd] at hdeg; exact hdeg.symm
  have hFs_0 : (M.bivToF Fshift).map (Polynomial.evalRingHom 0) =
      (roots.map fun r => Polynomial.X - Polynomial.C (M.toF r)).prod := by
    rw [hFs_eq, Polynomial.map_map, ← hP_a₀]
    congr 1
    apply Polynomial.ringHom_ext'
    · ext c; simp [shiftXHom]
    · simp [shiftXHom]
  have hFs_simple : ∀ r ∈ roots,
      ((M.bivToF Fshift).map (Polynomial.evalRingHom 0)).eval (M.toF r) = 0 ∧
      ((Polynomial.derivative (M.bivToF Fshift)).map (Polynomial.evalRingHom 0)).eval (M.toF r) ≠ 0 := by
    intro r hr
    rw [hFs_0]
    have hprod_eval0 : ((roots.map fun x => Polynomial.X - Polynomial.C (M.toF x)).prod).eval (M.toF r) = 0 := by
      have hdvd : Polynomial.X - Polynomial.C (M.toF r) ∣
          (roots.map fun x => Polynomial.X - Polynomial.C (M.toF x)).prod :=
        List.dvd_prod (List.mem_map.mpr ⟨r, hr, rfl⟩)
      obtain ⟨w, hw⟩ := hdvd
      rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul]
    refine ⟨hprod_eval0, ?_⟩
    rw [← Polynomial.derivative_map, hFs_0]
    have hperm : ∃ rest : List F, (roots.map M.toF).Perm (M.toF r :: rest) ∧ M.toF r ∉ rest := by
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [hl]; exact List.perm_middle
      · rw [hl] at hroots_nodup
        exact (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hroots_nodup)).1
    obtain ⟨rest, hperm, hnot_mem⟩ := hperm
    have hprod_eq : (roots.map fun x => Polynomial.X - Polynomial.C (M.toF x)).prod =
        (Polynomial.X - Polynomial.C (M.toF r)) *
          (rest.map fun c => Polynomial.X - Polynomial.C c).prod := by
      have h1 : (roots.map fun x => Polynomial.X - Polynomial.C (M.toF x)) =
          (roots.map M.toF).map fun c => Polynomial.X - Polynomial.C c := by rw [List.map_map]; rfl
      rw [h1, (hperm.map _).prod_eq, List.map_cons, List.prod_cons]
    rw [hprod_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      Polynomial.eval_list_prod]
    intro h0
    rw [List.prod_eq_zero_iff] at h0
    obtain ⟨_, hmem, hz⟩ := List.mem_map.mp h0
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    exact hnot_mem (hz ▸ hc)
  have hlifts_v : ∀ b ∈ lifts, M.PolyValid b := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    have ⟨hs1, hs2⟩ := hFs_simple r hr
    exact (M.henselLift_spec hFs_v (hroots_v r hr) hs1 hs2 prec (by omega)).1
  have hFs_xDeg : ∀ j, ((M.bivToF Fshift).coeff j).natDegree < prec := by
    have hfold_le : ∀ (ls : List (Poly α)) (init : ℕ),
        M.BivValid ls → init ≤ ls.foldl (fun acc c => max acc (polyDeg E c)) init ∧
        ∀ c ∈ ls, (M.polyToF c).natDegree ≤ ls.foldl (fun acc c => max acc (polyDeg E c)) init := by
      intro ls
      induction ls with
      | nil => intro init _; exact ⟨le_refl _, fun _ h => absurd h (List.not_mem_nil)⟩
      | cons c rest ihl =>
          intro init hls
          have hc_v := hls c (by simp)
          have hrest_v : M.BivValid rest := fun x hx => hls x (by simp [hx])
          have ⟨h1, h2⟩ := ihl (max init (polyDeg E c)) hrest_v
          refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · rw [M.polyToF_natDegree hc_v]; exact le_trans (le_max_right _ _) h1
          · exact h2 x hx
    intro j
    rw [M.bivToF_coeff]
    cases h : Fshift[j]? with
    | none => simp [prec]
    | some c =>
        dsimp only
        have hle : (M.polyToF c).natDegree ≤ maxDegX :=
          (hfold_le Fshift 0 hFs_v).2 c (List.mem_of_getElem? h)
        omega
  constructor
  · -- Part 1: every witness `w ∈ ws` is valid and nonzero!
    intro w hw
    split_ifs at hw with hle1
    · simp at hw
    · rw [List.mem_flatMap] at hw
      obtain ⟨k, _, hw2⟩ := hw
      rw [List.mem_filterMap] at hw2
      obtain ⟨sub, hsub_mem, hfind⟩ := hw2
      have ⟨_, hsub_sub⟩ := (subsetsOfSize_mem_iff (k + 1) lifts sub).mp hsub_mem
      have hsub_v : ∀ b ∈ sub, M.PolyValid b := fun b hb => hlifts_v b (hsub_sub.subset hb)
      have ⟨hG_v, hG_len, hG_mon, hG_deg, _, _⟩ := M.prodLinearPS_spec prec (by omega) sub hsub_v
      set G := prodLinearPS E prec sub
      have hdm := M.bivMonicDivModFuel_spec hG_v hG_mon (G.length - 1)
        (by have hgl : G.length = sub.length + 1 := hG_len; have hgd : (M.bivToF G).natDegree = sub.length := hG_deg; omega)
        (Fshift.length + 1) [] Fshift (fun _ h => absurd h (List.not_mem_nil)) hFs_v
        (by have hfl : (trimBivAux E Fshift).length ≤ Fshift.length := (M.trimBivAux_spec hFs_v).2.2.1; omega)
      rcases hdm_eq : bivMonicDivModFuel E G (G.length - 1) (Fshift.length + 1) [] Fshift with ⟨q, r⟩
      rw [hdm_eq] at hdm hfind
      dsimp only at hdm hfind
      obtain ⟨_, hr_v, _, _, _⟩ := hdm
      obtain ⟨_, coeffX, _, hr_eq, hcf_find, _⟩ := List.findSome?_eq_some_iff.mp hfind
      have hcoeffX_mem : coeffX ∈ r := by rw [hr_eq]; simp
      have hcoeffX_v : M.PolyValid coeffX := hr_v coeffX hcoeffX_mem
      obtain ⟨hw_nz_b, _, _, hcf_eq, _⟩ := List.find?_eq_some_iff_append.mp hcf_find
      have hw_mem : w ∈ coeffX := by rw [hcf_eq]; simp
      have hw_v : M.valid w := hcoeffX_v w hw_mem
      refine ⟨hw_v, fun h0 => ?_⟩
      have hz := (M.isZero_iff hw_v).mpr h0
      simp [hz] at hw_nz_b
  · -- Part 2: Effective Ostrowski specialization!
    intro hP_irred R hP_R ha₀_R hroots_R hinv_R Ω _ φ hφ_nodup hws_nz
    by_cases hle1 : lifts.length ≤ 1
    · -- Degree 1: monic linear polynomial in `Ω[X][Z]` is automatically irreducible!
      have hdeg1 : (M.bivToF P).natDegree = 1 := by
        have : lifts.length = roots.length := by simp [lifts]
        omega
      have hPR_mon : (M.bivToR R P hP_R).Monic := by
        have hinj : Function.Injective (Polynomial.mapRingHom R.subtype) :=
          Polynomial.map_injective R.subtype Subtype.val_injective
        have h1 := hP_mon
        rw [← M.bivToR_map_subtype P hP_R] at h1
        apply hinj
        rw [← Polynomial.leadingCoeff_map_of_injective hinj, h1.leadingCoeff, map_one]
      have hPΩ_mon : ((M.bivToR R P hP_R).map (Polynomial.mapRingHom φ)).Monic := hPR_mon.map _
      have hPΩ_deg1 : ((M.bivToR R P hP_R).map (Polynomial.mapRingHom φ)).natDegree = 1 := by
        rw [hPR_mon.natDegree_map]
        have h1 := hPR_mon.natDegree_map (Polynomial.mapRingHom R.subtype)
        rw [M.bivToR_map_subtype] at h1
        omega
      have hlin : (M.bivToR R P hP_R).map (Polynomial.mapRingHom φ) =
          Polynomial.X - Polynomial.C (-(((M.bivToR R P hP_R).map (Polynomial.mapRingHom φ)).coeff 0)) := by
        have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one
          (p := (M.bivToR R P hP_R).map (Polynomial.mapRingHom φ)) (by omega)
        have hc1 : ((M.bivToR R P hP_R).map (Polynomial.mapRingHom φ)).coeff 1 = 1 := by
          rw [← hPΩ_deg1]; exact hPΩ_mon.leadingCoeff
        rw [hc1, map_one, one_mul] at h1
        conv_lhs => rw [h1]
        rw [map_neg, sub_neg_eq_add]
      rw [hlin]
      exact Polynomial.irreducible_X_sub_C _
    · -- General case `n = lifts.length ≥ 2`: apply `irred_of_hensel_no_div` over `Ω`!
      have hFs_R : M.BivInSubring R Fshift := fun c hc => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        apply M.polyInSubring_comp (hP_v p hp) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ha₀
          · exact M.valid_one) (hP_R p hp)
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ha₀_R
        · rw [M.toF_one]; exact R.one_mem
      -- Every `b ∈ lifts` lies in `R`!
      have hlifts_R : ∀ b ∈ lifts, M.PolyInSubring R b := by
        intro b hb
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
        unfold henselLift
        have hprec0 : (prec == 0) = false := by simp [prec]
        simp only [hprec0, Bool.false_eq_true, ↓reduceIte]
        set F0 := Fshift.map fun c => polyCoeff E c 0
        have hF0_v : M.PolyValid F0 := fun c hc => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
          unfold polyCoeff
          cases h : p.drop 0 with
          | nil => exact M.valid_zero
          | cons a _ => exact hFs_v p hp a (List.mem_of_mem_drop (by rw [h]; simp))
        have hF0_eq : M.polyToF F0 = (M.bivToF Fshift).map (Polynomial.evalRingHom 0) := by
          have hgen : ∀ Q : Poly (Poly α),
              M.polyToF (Q.map fun c => polyCoeff E c 0) = (M.bivToF Q).map (Polynomial.evalRingHom 0) := by
            intro Q
            induction Q with
            | nil => simp [bivToF, polyToF]
            | cons c rest ihf =>
                have hc0 : M.toF (polyCoeff E c 0) = (M.polyToF c).eval 0 := by
                  rw [← Polynomial.coeff_zero_eq_eval_zero, M.polyToF_coeff]
                  cases c <;> simp [polyCoeff, M.toF_zero]
                simp only [List.map_cons, polyToF_cons, bivToF_cons, Polynomial.map_add,
                  Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, Polynomial.coe_evalRingHom,
                  hc0, ihf]
          exact hgen Fshift
        have ⟨hfy0_eq_raw, hfy0_v⟩ := M.polyToF_eval (M.polyValid_deriv hF0_v) (hroots_v r hr)
        have hinv_toF : M.toF (E.inv (polyEval E (polyDeriv E F0) r)) =
            (((Polynomial.derivative (M.bivToF P)).map (Polynomial.evalRingHom (M.toF a₀))).eval
              (M.toF r))⁻¹ := by
          rw [M.toF_inv hfy0_v, hfy0_eq_raw, M.polyToF_deriv hF0_v, hF0_eq,
            Polynomial.derivative_map, hFs_eq, ← Polynomial.derivative_map, Polynomial.map_map]
          congr 2
          rw [Polynomial.derivative_map]
          congr 1
          apply Polynomial.ringHom_ext'
          · ext c; simp [shiftXHom]
          · simp [shiftXHom]
        apply M.henselLiftAux_inSubring hFs_v hFs_R (M.valid_inv hfy0_v)
          (by rw [hinv_toF]; exact hinv_R r hr) (prec - 1) 1 (polyC E r)
          (M.polyValid_C (hroots_v r hr))
        intro c hc; unfold polyC at hc; split_ifs at hc
        · simp at hc
        · simp only [List.mem_singleton] at hc; subst c; exact hroots_R r hr
      -- Define `Fshift_Ω := (M.bivToR R Fshift hFs_R).map (Polynomial.mapRingHom φ)`:
      set Fshift_Ω := (M.bivToR R Fshift hFs_R).map (Polynomial.mapRingHom φ)
      have hinjR : Function.Injective (Polynomial.mapRingHom R.subtype) :=
        Polynomial.map_injective R.subtype Subtype.val_injective
      have hFsR_mon : (M.bivToR R Fshift hFs_R).Monic := by
        have h1 := hFs_mon; rw [← M.bivToR_map_subtype Fshift hFs_R] at h1
        apply hinjR
        rw [← Polynomial.leadingCoeff_map_of_injective hinjR, h1.leadingCoeff, map_one]
      have hFsΩ_mon : Fshift_Ω.Monic := hFsR_mon.map _
      have hFsΩ_deg : Fshift_Ω.natDegree = (M.bivToF P).natDegree := by
        rw [show Fshift_Ω = (M.bivToR R Fshift hFs_R).map (Polynomial.mapRingHom φ) from rfl,
          hFsR_mon.natDegree_map]
        have h1 := hFsR_mon.natDegree_map (Polynomial.mapRingHom R.subtype)
        rw [M.bivToR_map_subtype] at h1; omega
      have hFsΩ_xDeg : ∀ j, (Fshift_Ω.coeff j).natDegree ≤ prec - 1 := fun j => by
        rw [show Fshift_Ω = (M.bivToR R Fshift hFs_R).map (Polynomial.mapRingHom φ) from rfl,
          Polynomial.coeff_map, Polynomial.coe_mapRingHom]
        apply le_trans Polynomial.natDegree_map_le
        have h1 : ((M.bivToR R Fshift hFs_R).coeff j).natDegree = ((M.bivToF Fshift).coeff j).natDegree := by
          have hsub := congrArg (fun p => p.coeff j) (M.bivToR_map_subtype Fshift hFs_R)
          rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom] at hsub
          rw [← hsub, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
        rw [h1]; have := hFs_xDeg j; omega
      set β_Ω : List (Polynomial Ω) := lifts.attach.map fun ⟨b, hb⟩ =>
        (M.polyToR R b (hlifts_R b hb)).map φ
      have hβ_len : β_Ω.length = Fshift_Ω.natDegree := by
        simp [β_Ω, lifts, hFsΩ_deg, hroots_len]
      have hβ_nodup : (β_Ω.map fun b => b.coeff 0).Nodup := by
        have heq : (β_Ω.map fun b => b.coeff 0) =
            roots.attach.map fun ⟨r, hr⟩ => φ ⟨M.toF r, hroots_R r hr⟩ := by
          apply List.ext_getElem (by simp [β_Ω, lifts])
          intro i hi1 hi2
          simp only [β_Ω, List.getElem_map, List.getElem_attach, Polynomial.coeff_map]
          have hr_mem : roots[i]'(by simpa [β_Ω, lifts] using hi1) ∈ roots := List.getElem_mem _
          have ⟨hs1, hs2⟩ := hFs_simple _ hr_mem
          have hlift0 := (M.henselLift_spec hFs_v (hroots_v _ hr_mem) hs1 hs2 prec (by omega)).2.1
          congr 1; apply Subtype.ext
          have hsub := congrArg (fun p => p.coeff 0)
            (M.polyToR_map_subtype (lifts[i]'(by simpa [β_Ω] using hi1)) (hlifts_R _ (List.getElem_mem _)))
          rw [Polynomial.coeff_map] at hsub
          change R.subtype ((M.polyToR R (lifts[i]'(by simpa [β_Ω] using hi1)) _).coeff 0) =
            M.toF (roots[i]'(by simpa [β_Ω, lifts] using hi1))
          rw [hsub]
          simpa [lifts] using hlift0
        rw [heq]; exact hφ_nodup
      have hβ_roots : ∀ b ∈ β_Ω, Polynomial.X ^ (prec - 1 + 1) ∣ Fshift_Ω.eval b := by
        intro b hb
        obtain ⟨⟨b', hb'⟩, _, rfl⟩ := List.mem_map.mp hb
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb'
        have ⟨hs1, hs2⟩ := hFs_simple r hr
        have hF_dvd := (M.henselLift_spec hFs_v (hroots_v r hr) hs1 hs2 prec (by omega)).2.2
        have hR_dvd : Polynomial.X ^ prec ∣
            (M.bivToR R Fshift hFs_R).eval (M.polyToR R (henselLift E Fshift r prec) (hlifts_R _ hb')) := by
          rw [X_pow_dvd_iff_coeff_zero] at hF_dvd ⊢
          intro k hk
          apply Subtype.ext
          have h1 := hF_dvd k hk
          have hev : ((M.bivToR R Fshift hFs_R).eval
              (M.polyToR R (henselLift E Fshift r prec) (hlifts_R _ hb'))).map R.subtype =
              (M.bivToF Fshift).eval (M.polyToF (henselLift E Fshift r prec)) := by
            rw [← M.bivToR_map_subtype Fshift hFs_R, ← M.polyToR_map_subtype _ (hlifts_R _ hb')]
            exact (Polynomial.eval_map_apply (Polynomial.mapRingHom R.subtype) _).symm
          have h2 := congrArg (fun p => p.coeff k) hev
          rw [Polynomial.coeff_map] at h2
          change R.subtype (((M.bivToR R Fshift hFs_R).eval _).coeff k) = 0
          rw [h2]; exact h1
        have hmap := map_dvd (Polynomial.mapRingHom φ) hR_dvd
        have hmap_ev : ((M.bivToR R Fshift hFs_R).eval
            (M.polyToR R (henselLift E Fshift r prec) (hlifts_R _ hb'))).map φ =
            Fshift_Ω.eval ((M.polyToR R (henselLift E Fshift r prec) (hlifts_R _ hb')).map φ) :=
          (Polynomial.eval_map_apply (Polynomial.mapRingHom φ) _).symm
        dsimp only
        rw [map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X, hmap_ev] at hmap
        rw [Nat.sub_add_cancel (by omega : 1 ≤ prec)]
        exact hmap
      -- Show `Irreducible Fshift_Ω` via `irred_of_hensel_no_div`:
      have hFsΩ_irred : Irreducible Fshift_Ω := by
        apply irred_of_hensel_no_div (D := prec - 1) hFsΩ_mon (by omega) hFsΩ_xDeg
          hβ_len hβ_nodup hβ_roots
        intro sub_Ω hsub_Ω hsz1 hsz2 G_Ω hG_Ω_xDeg hG_Ω_mod hdvd_Ω
        obtain ⟨subA, hsubA_att, hsubA_map⟩ := exists_sublist_map_eq hsub_Ω
        let sub : List (Poly α) := subA.map Subtype.val
        have hsub_sub : sub.Sublist lifts := by
          have h1 := hsubA_att.map Subtype.val
          simpa [sub] using h1
        have hsub_len : sub.length = sub_Ω.length := by
          rw [← hsubA_map]; simp [sub]
        have hsub_v : ∀ b ∈ sub, M.PolyValid b := fun b hb => hlifts_v b (hsub_sub.subset hb)
        have hsub_R : ∀ b ∈ sub, M.PolyInSubring R b := fun b hb => hlifts_R b (hsub_sub.subset hb)
        set G := prodLinearPS E prec sub
        have ⟨hG_v, hG_len, hG_mon, hG_deg, hG_xDeg, hG_mod⟩ :=
          M.prodLinearPS_spec prec (by omega) sub hsub_v
        have hG_R : M.BivInSubring R G := M.prodLinearPS_inSubring prec (by omega) sub hsub_v hsub_R
        -- Run `bivMonicDivModFuel E G (G.length - 1) (Fshift.length + 1) [] Fshift`:
        have hdm := M.bivMonicDivModFuel_spec hG_v hG_mon (G.length - 1)
          (by have hgl : G.length = sub.length + 1 := hG_len; have hgd : (M.bivToF G).natDegree = sub.length := hG_deg; omega)
          (Fshift.length + 1) [] Fshift (fun _ h => absurd h (List.not_mem_nil)) hFs_v
          (by have hfl : (trimBivAux E Fshift).length ≤ Fshift.length := (M.trimBivAux_spec hFs_v).2.2.1; omega)
        rcases hdm_eq : bivMonicDivModFuel E G (G.length - 1) (Fshift.length + 1) [] Fshift with ⟨q, r⟩
        rw [hdm_eq] at hdm
        dsimp only at hdm
        obtain ⟨hq_v, hr_v, hdiv_eq, hr_deg, hdm_R⟩ := hdm
        simp only [bivToF_nil, zero_mul, zero_add] at hdiv_eq
        have ⟨hq_R, hr_R⟩ := hdm_R R hG_R (fun _ h => absurd h (List.not_mem_nil)) hFs_R
        have hFs_irred : Irreducible (M.bivToF Fshift) := by
          rw [hFs_eq]
          exact (MulEquiv.irreducible_iff (shiftXEquiv (M.toF a₀)).toMulEquiv).mpr hP_irred
        have hr_nz : M.bivToF r ≠ 0 := by
          intro hr0
          rw [hr0, add_zero] at hdiv_eq
          rcases hFs_irred.isUnit_or_isUnit hdiv_eq.symm with hqu | hgu
          · have hq_deg0 : (M.bivToF q).natDegree = 0 := by
              obtain ⟨u, hu⟩ := hqu
              have h1 : M.bivToF q * u.inv = 1 := by rw [← hu]; exact u.val_inv
              have hne : (u.inv : Polynomial (Polynomial F)) ≠ 0 := fun h0 => by
                rw [h0, mul_zero] at h1; exact zero_ne_one h1
              have hne_q : M.bivToF q ≠ 0 := fun h0 => by
                rw [h0, zero_mul] at h1; exact zero_ne_one h1
              have hdeg := congrArg Polynomial.natDegree h1
              rw [Polynomial.natDegree_mul hne_q hne, Polynomial.natDegree_one] at hdeg; omega
            have hdeg := congrArg Polynomial.natDegree hdiv_eq
            have hq_ne : M.bivToF q ≠ 0 := fun h0 => hFs_mon.ne_zero (by rw [← hdiv_eq, h0, zero_mul])
            rw [Polynomial.natDegree_mul hq_ne hG_mon.ne_zero, hq_deg0, zero_add, hG_deg, hFs_deg] at hdeg
            omega
          · have hG_deg0 : (M.bivToF G).natDegree = 0 := by
              obtain ⟨u, hu⟩ := hgu
              have h1 : M.bivToF G * u.inv = 1 := by rw [← hu]; exact u.val_inv
              have hne : (u.inv : Polynomial (Polynomial F)) ≠ 0 := fun h0 => by
                rw [h0, mul_zero] at h1; exact zero_ne_one h1
              have hdeg := congrArg Polynomial.natDegree h1
              rw [Polynomial.natDegree_mul hG_mon.ne_zero hne, Polynomial.natDegree_one] at hdeg; omega
            rw [hG_deg] at hG_deg0; omega
        have hr_find : ∃ w, (r.findSome? fun coeffX => coeffX.find? fun c => !E.isZero c) = some w := by
          apply Option.isSome_iff_exists.mp
          rw [Option.isSome_iff_ne_none, ne_eq, List.findSome?_eq_none_iff]
          intro hall
          apply hr_nz
          apply Polynomial.ext; intro j
          apply Polynomial.ext; intro k
          rw [M.bivToF_coeff, Polynomial.coeff_zero, Polynomial.coeff_zero]
          cases hj : r[j]? with
          | none => simp
          | some coeffX =>
              have hcoeffX_mem : coeffX ∈ r := List.mem_of_getElem? hj
              have hnone := hall coeffX hcoeffX_mem
              rw [List.find?_eq_none] at hnone
              rw [M.polyToF_coeff]
              cases hk : coeffX[k]? with
              | none => rfl
              | some c =>
                  have hc_mem : c ∈ coeffX := List.mem_of_getElem? hk
                  have hnot := hnone c hc_mem
                  have hz : E.isZero c = true := by simpa using hnot
                  exact (M.isZero_iff (hr_v coeffX hcoeffX_mem c hc_mem)).mp hz
        obtain ⟨w, hw_find⟩ := hr_find
        have hw_in_ws : w ∈ (if lifts.length ≤ 1 then [] else
            (List.range (lifts.length - 1)).flatMap fun k =>
              (subsetsOfSize (k + 1) lifts).filterMap fun s =>
                let G' := prodLinearPS E prec s
                let (_, r') := bivMonicDivModFuel E G' (G'.length - 1) (Fshift.length + 1) [] Fshift
                r'.findSome? fun coeffX => coeffX.find? fun c => !E.isZero c) := by
          simp only [hle1, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_filterMap]
          have hlen_lifts : lifts.length = (M.bivToF P).natDegree := by simp [lifts, hroots_len]
          refine ⟨sub.length - 1, by omega, sub, (subsetsOfSize_mem_iff _ _ _).mpr ⟨by omega, hsub_sub⟩, ?_⟩
          simpa [G, hdm_eq] using hw_find
        obtain ⟨hw_R, hw_φ_nz⟩ := hws_nz w hw_in_ws
        -- Hence `r_Ω ≠ 0`!
        set G_Ω' := (M.bivToR R G hG_R).map (Polynomial.mapRingHom φ)
        set q_Ω := (M.bivToR R q hq_R).map (Polynomial.mapRingHom φ)
        set r_Ω := (M.bivToR R r hr_R).map (Polynomial.mapRingHom φ)
        have hr_Ω_nz : r_Ω ≠ 0 := by
          obtain ⟨_, coeffX, _, hr_eq, hcf_find, _⟩ := List.findSome?_eq_some_iff.mp hw_find
          have hcoeffX_mem : coeffX ∈ r := by rw [hr_eq]; simp
          obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hcoeffX_mem
          have hw_mem : w ∈ coeffX := List.mem_of_find?_eq_some hcf_find
          obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hw_mem
          intro h0
          have hc := congrArg (fun p => (p.coeff j).coeff k) h0
          rw [Polynomial.coeff_zero, Polynomial.coeff_zero, Polynomial.coeff_map,
            Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hc
          have hval : (((M.bivToR R r hr_R).coeff j).coeff k : F) = M.toF w := by
            have h1 := congrArg (fun p => (p.coeff j).coeff k) (M.bivToR_map_subtype r hr_R)
            rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
              M.bivToF_coeff, List.getElem?_eq_getElem hj, hcj, M.polyToF_coeff,
              List.getElem?_eq_getElem hk, hwk] at h1
            exact h1
          have hsub_eq : ((M.bivToR R r hr_R).coeff j).coeff k = ⟨M.toF w, hw_R⟩ :=
            Subtype.ext hval
          rw [hsub_eq] at hc
          exact hw_φ_nz hc
        -- Pull `q * G + r = Fshift` back to `R[T][Z]` and map to `Ω[T][Z]`:
        have hdiv_Ω : q_Ω * G_Ω' + r_Ω = Fshift_Ω := by
          have hdiv_R : M.bivToR R q hq_R * M.bivToR R G hG_R + M.bivToR R r hr_R =
              M.bivToR R Fshift hFs_R := by
            apply Polynomial.map_injective (Polynomial.mapRingHom R.subtype) hinjR
            simp only [Polynomial.map_add, Polynomial.map_mul, M.bivToR_map_subtype]
            exact hdiv_eq
          have := congrArg (Polynomial.map (Polynomial.mapRingHom φ)) hdiv_R
          simpa [q_Ω, G_Ω', r_Ω, Fshift_Ω] using this
        have hGR_mon : (M.bivToR R G hG_R).Monic := by
          have h1 := hG_mon; rw [← M.bivToR_map_subtype G hG_R] at h1
          apply hinjR
          rw [← Polynomial.leadingCoeff_map_of_injective hinjR, h1.leadingCoeff, map_one]
        have hG_Ω'_mon : G_Ω'.Monic := hGR_mon.map _
        have hG_Ω'_deg : G_Ω'.natDegree = sub.length := by
          rw [show G_Ω' = (M.bivToR R G hG_R).map (Polynomial.mapRingHom φ) from rfl,
            hGR_mon.natDegree_map]
          have h1 := hGR_mon.natDegree_map (Polynomial.mapRingHom R.subtype)
          rw [M.bivToR_map_subtype] at h1
          have hgd : (M.bivToF G).natDegree = sub.length := hG_deg
          omega
        have hr_Ω_deg : r_Ω.natDegree < G_Ω'.natDegree := by
          rw [show r_Ω = (M.bivToR R r hr_R).map (Polynomial.mapRingHom φ) from rfl]
          apply lt_of_le_of_lt Polynomial.natDegree_map_le
          have h1 : (M.bivToR R r hr_R).natDegree = (M.bivToF r).natDegree := by
            rw [← M.bivToR_map_subtype r hr_R, Polynomial.natDegree_map_eq_of_injective hinjR]
          rw [h1, hG_Ω'_deg]
          rcases hr_deg with h0 | hlt
          · exact absurd h0 hr_nz
          · have hgl : G.length = sub.length + 1 := hG_len
            omega
        -- Show `G_Ω = G_Ω'` (both have `T`-deg `< prec` and agree mod `T^prec`):
        have hG_eq : G_Ω = G_Ω' := by
          apply Polynomial.ext; intro j
          apply Polynomial.ext; intro k
          by_cases hk : k < prec
          · have h1 := hG_Ω_mod j
            rw [Nat.sub_add_cancel (by omega : 1 ≤ prec)] at h1
            have hR_mod : Polynomial.X ^ prec ∣
                (M.bivToR R G hG_R - (subA.map fun x =>
                  Polynomial.X - Polynomial.C (M.polyToR R x.1 (hlifts_R x.1 x.2))).prod).coeff j := by
              rw [X_pow_dvd_iff_coeff_zero]
              intro t ht
              apply Subtype.ext
              have h2 := (X_pow_dvd_iff_coeff_zero _ prec).mp (hG_mod j) t ht
              have hmap_sub :
                  ((M.bivToR R G hG_R - (subA.map fun x =>
                    Polynomial.X - Polynomial.C (M.polyToR R x.1 (hlifts_R x.1 x.2))).prod).map
                    (Polynomial.mapRingHom R.subtype)) =
                  M.bivToF G - (sub.map fun b => Polynomial.X - Polynomial.C (M.polyToF b)).prod := by
                rw [Polynomial.map_sub, M.bivToR_map_subtype, Polynomial.map_list_prod, List.map_map]
                congr 1
                simp only [sub, List.map_map]
                congr 1; apply List.map_congr_left
                intro x _; simp [Function.comp_apply, M.polyToR_map_subtype]
              have h3 := congrArg (fun p => (p.coeff j).coeff t) hmap_sub
              rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map] at h3
              change R.subtype (((M.bivToR R G hG_R - (subA.map fun x =>
                Polynomial.X - Polynomial.C (M.polyToR R x.1 (hlifts_R x.1 x.2))).prod).coeff j).coeff t) = 0
              rw [h3]; exact h2
            have h2 := map_dvd (Polynomial.mapRingHom φ) hR_mod
            rw [map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X] at h2
            have h2' : Polynomial.X ^ prec ∣
                (G_Ω' - (sub_Ω.map fun b => Polynomial.X - Polynomial.C b).prod).coeff j := by
              have heq2 : (G_Ω' - (sub_Ω.map fun b => Polynomial.X - Polynomial.C b).prod).coeff j =
                  ((M.bivToR R G hG_R - (subA.map fun x =>
                    Polynomial.X - Polynomial.C (M.polyToR R x.1 (hlifts_R x.1 x.2))).prod).coeff j).map φ := by
                rw [← Polynomial.coe_mapRingHom φ, ← Polynomial.coeff_map, Polynomial.map_sub,
                  Polynomial.map_list_prod, List.map_map]
                congr 2
                rw [← hsubA_map, List.map_map]
                congr 1; congr 1; apply List.map_congr_left
                intro ⟨b, hb⟩ _; simp [Function.comp_apply]
              rw [heq2]; exact h2
            have hdiff : Polynomial.X ^ prec ∣ (G_Ω - G_Ω').coeff j := by
              have : (G_Ω - G_Ω').coeff j =
                  (G_Ω - (sub_Ω.map fun b => Polynomial.X - Polynomial.C b).prod).coeff j -
                  (G_Ω' - (sub_Ω.map fun b => Polynomial.X - Polynomial.C b).prod).coeff j := by
                simp only [Polynomial.coeff_sub]; ring
              rw [this]; exact dvd_sub h1 h2'
            have hc0 := (X_pow_dvd_iff_coeff_zero _ prec).mp hdiff k hk
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hc0
            exact hc0
          · have h1 : (G_Ω.coeff j).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG_Ω_xDeg j) (by omega))
            have h2 : (G_Ω'.coeff j).coeff k = 0 := by
              rw [show G_Ω' = (M.bivToR R G hG_R).map (Polynomial.mapRingHom φ) from rfl,
                Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
              have hR0 : ((M.bivToR R G hG_R).coeff j).coeff k = 0 := by
                apply Subtype.ext
                have h3 := congrArg (fun p => (p.coeff j).coeff k) (M.bivToR_map_subtype G hG_R)
                rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map] at h3
                change R.subtype (((M.bivToR R G hG_R).coeff j).coeff k) = 0
                rw [h3]
                have hGx : ((M.bivToF G).coeff j).natDegree < prec ∨ (M.bivToF G).coeff j = 0 := hG_xDeg j
                rcases hGx with hlt | h0
                · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                · rw [h0, Polynomial.coeff_zero]
              rw [hR0, map_zero]
            rw [h1, h2]
        -- Contradiction with `hdvd_Ω : G_Ω ∣ Fshift_Ω`!
        rw [hG_eq] at hdvd_Ω
        obtain ⟨w_Ω, hw_Ω⟩ := hdvd_Ω
        have hr_eq : r_Ω = (w_Ω - q_Ω) * G_Ω' := by linear_combination hdiv_Ω + hw_Ω
        have hwq_ne : w_Ω - q_Ω ≠ 0 := fun h0 => hr_Ω_nz (by rw [hr_eq, h0, zero_mul])
        have hdeg := congrArg Polynomial.natDegree hr_eq
        rw [Polynomial.natDegree_mul hwq_ne hG_Ω'_mon.ne_zero] at hdeg
        omega
      -- Finally, `Fshift_Ω = shiftXEquiv (φ a₀) P_Ω`, so `Irreducible P_Ω`!
      have hshift_eq : Fshift_Ω =
          shiftXEquiv (φ ⟨M.toF a₀, ha₀_R⟩) ((M.bivToR R P hP_R).map (Polynomial.mapRingHom φ)) := by
        have hR_shift : M.bivToR R Fshift hFs_R =
            (M.bivToR R P hP_R).map (Polynomial.eval₂RingHom Polynomial.C
              (Polynomial.X + Polynomial.C ⟨M.toF a₀, ha₀_R⟩)) := by
          apply Polynomial.map_injective (Polynomial.mapRingHom R.subtype) hinjR
          rw [M.bivToR_map_subtype, Polynomial.map_map, hFs_eq, ← M.bivToR_map_subtype P hP_R,
            Polynomial.map_map]
          congr 1
          apply Polynomial.ringHom_ext'
          · ext c; simp [shiftXHom]
          · simp [shiftXHom]
        rw [show Fshift_Ω = (M.bivToR R Fshift hFs_R).map (Polynomial.mapRingHom φ) from rfl,
          hR_shift, Polynomial.map_map]
        have hsh : ∀ Q : Polynomial (Polynomial Ω),
            shiftXEquiv (φ ⟨M.toF a₀, ha₀_R⟩) Q = Q.map (shiftXHom (φ ⟨M.toF a₀, ha₀_R⟩)) := fun _ => rfl
        rw [hsh, Polynomial.map_map]
        congr 1
        apply Polynomial.ringHom_ext'
        · ext c; simp [shiftXHom]
        · simp [shiftXHom]
      rw [hshift_eq] at hFsΩ_irred
      exact (MulEquiv.irreducible_iff (shiftXEquiv (φ ⟨M.toF a₀, ha₀_R⟩)).toMulEquiv).mp hFsΩ_irred

end CompFieldModel

end FODecide.FinFields
