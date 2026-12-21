/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpCompBound

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Unperturbed Uniform Clopen-Partition Bound (`expPoly_unperturbed_clopen_bound`)

In any model `M ⊨ mwSardAxioms`, for any `n ≥ 1`, any `P : MvPolynomial (Fin (n + n)) M` of total
degree `≤ d`, and any `B > 0`, if `C_0, ..., C_{r-1}` are `r` pairwise disjoint nonempty definable
closed subsets partitioning `{ x ∈ [-B, B]^n | P(x, e^x) = 0 } ⊆ (-B, B)^n`, then
`r ≤ khovanskiiBound' n n (2 * d + 2)`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section UnpertBound

variable {M : Type*} [ringUnaryLang.Structure M]

private lemma defPred_true (n : ℕ) : DefPred M n (fun _ => True) :=
  ⟨0, .imp .bot .bot, rfl, rfl, Fin.elim0, fun _ => by simp [REForm.eval]⟩

/-- Helper: `DefPred M (n + n)` for `∀ k : Fin n, |v (castAdd n k) - v (natAdd n k)| ≤ δ`. -/
private lemma defPred_linf_le (hM : ModelsMW M) {n : ℕ} (δ : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M (n + n) (fun v : Fin (n + n) → M =>
      ∀ k : Fin n, |v (Fin.castAdd n k) - v (Fin.natAdd n k)| ≤ δ) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have hfin : ∀ s : Finset (Fin n),
      DefPred M (n + n) (fun v => ∀ k ∈ s, |v (Fin.castAdd n k) - v (Fin.natAdd n k)| ≤ δ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (defPred_true (n + n)).iff fun _ => by simp
    | @insert k s _ ih =>
        have hk1 := DefPred.le_terms hM (n := n + n) (m := 1)
          (.add (.bvar (Fin.castAdd n k).1) (.neg (.bvar (Fin.natAdd n k).1)))
          (.bvar (n + n))
          (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt]) rfl rfl (fun _ => δ)
        have hk2 := DefPred.le_terms hM (n := n + n) (m := 1)
          (.add (.bvar (Fin.natAdd n k).1) (.neg (.bvar (Fin.castAdd n k).1)))
          (.bvar (n + n))
          (by simp [RETerm.lcAt]; omega) (by simp [RETerm.lcAt]) rfl rfl (fun _ => δ)
        have hk : DefPred M (n + n) (fun v => |v (Fin.castAdd n k) - v (Fin.natAdd n k)| ≤ δ) := by
          refine (hk1.and hk2).iff fun v => ?_
          have hget : ∀ (j : Fin (n + n)),
              (RETerm.bvar j.1).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => δ)) = v j := fun j => by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2),
              List.getElem?_ofFn, dif_pos j.2]; rfl
          have hgetd : (RETerm.bvar (n + n)).eval (M := M) (fun _ => mZero)
              (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => δ)) = δ := by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self,
              List.getElem?_ofFn, dif_pos Nat.zero_lt_one]; rfl
          have he1 : (RETerm.add (.bvar (Fin.castAdd n k).1) (.neg (.bvar (Fin.natAdd n k).1))).eval (M := M)
              (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => δ)) =
              v (Fin.castAdd n k) - v (Fin.natAdd n k) := by
            change mAdd ((RETerm.bvar (Fin.castAdd n k).1).eval (M := M) _ _)
              (mNeg ((RETerm.bvar (Fin.natAdd n k).1).eval (M := M) _ _)) = _
            rw [hget, hget]; change v (Fin.castAdd n k) + -(v (Fin.natAdd n k)) = _; ring
          have he2 : (RETerm.add (.bvar (Fin.natAdd n k).1) (.neg (.bvar (Fin.castAdd n k).1))).eval (M := M)
              (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => δ)) =
              v (Fin.natAdd n k) - v (Fin.castAdd n k) := by
            change mAdd ((RETerm.bvar (Fin.natAdd n k).1).eval (M := M) _ _)
              (mNeg ((RETerm.bvar (Fin.castAdd n k).1).eval (M := M) _ _)) = _
            rw [hget, hget]; change v (Fin.natAdd n k) + -(v (Fin.castAdd n k)) = _; ring
          rw [he1, he2, hgetd, abs_le]
          exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, by linarith⟩⟩
        exact (hk.and ih).iff fun v => by simp
  exact (hfin Finset.univ).iff fun v => by simp

/-- Helper: `DefPred M (n + n)` for `∃ k : Fin n, δ ≤ |v (castAdd n k) - v (natAdd n k)|`. -/
private lemma defPred_linf_ge (hM : ModelsMW M) {n : ℕ} (δ : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M (n + n) (fun v : Fin (n + n) → M =>
      ∃ k : Fin n, δ ≤ |v (Fin.castAdd n k) - v (Fin.natAdd n k)|) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have hfin : ∀ s : Finset (Fin n),
      DefPred M (n + n) (fun v => ∃ k ∈ s, δ ≤ |v (Fin.castAdd n k) - v (Fin.natAdd n k)|) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (defPred_true (n + n)).not.iff fun _ => by simp
    | @insert k s _ ih =>
        have hk1 := DefPred.le_terms hM (n := n + n) (m := 1)
          (.bvar (n + n))
          (.add (.bvar (Fin.castAdd n k).1) (.neg (.bvar (Fin.natAdd n k).1)))
          (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]; omega) rfl rfl (fun _ => δ)
        have hk2 := DefPred.le_terms hM (n := n + n) (m := 1)
          (.bvar (n + n))
          (.add (.bvar (Fin.natAdd n k).1) (.neg (.bvar (Fin.castAdd n k).1)))
          (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]; omega) rfl rfl (fun _ => δ)
        have hk : DefPred M (n + n) (fun v => δ ≤ |v (Fin.castAdd n k) - v (Fin.natAdd n k)|) := by
          refine (hk1.or hk2).iff fun v => ?_
          have hget : ∀ (j : Fin (n + n)),
              (RETerm.bvar j.1).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => δ)) = v j := fun j => by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2),
              List.getElem?_ofFn, dif_pos j.2]; rfl
          have hgetd : (RETerm.bvar (n + n)).eval (M := M) (fun _ => mZero)
              (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => δ)) = δ := by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self,
              List.getElem?_ofFn, dif_pos Nat.zero_lt_one]; rfl
          have he1 : (RETerm.add (.bvar (Fin.castAdd n k).1) (.neg (.bvar (Fin.natAdd n k).1))).eval (M := M)
              (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => δ)) =
              v (Fin.castAdd n k) - v (Fin.natAdd n k) := by
            change mAdd ((RETerm.bvar (Fin.castAdd n k).1).eval (M := M) _ _)
              (mNeg ((RETerm.bvar (Fin.natAdd n k).1).eval (M := M) _ _)) = _
            rw [hget, hget]; change v (Fin.castAdd n k) + -(v (Fin.natAdd n k)) = _; ring
          have he2 : (RETerm.add (.bvar (Fin.natAdd n k).1) (.neg (.bvar (Fin.castAdd n k).1))).eval (M := M)
              (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => δ)) =
              v (Fin.natAdd n k) - v (Fin.castAdd n k) := by
            change mAdd ((RETerm.bvar (Fin.natAdd n k).1).eval (M := M) _ _)
              (mNeg ((RETerm.bvar (Fin.castAdd n k).1).eval (M := M) _ _)) = _
            rw [hget, hget]; change v (Fin.natAdd n k) + -(v (Fin.castAdd n k)) = _; ring
          rw [he1, he2, hgetd, le_abs]
          exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr (by linarith)),
            fun h => h.elim Or.inl (fun h2 => Or.inr (by linarith))⟩
        exact (hk.or ih).iff fun v => by simp
  exact (hfin Finset.univ).iff fun v => by simp

/-- Helper: `DefPred M (n + 1)` for `∀ k : Fin n, w (castAdd 1 k) = xt k + w (natAdd n 0) * (B - xt k)`. -/
private lemma defPred_seg_eq (hM : ModelsMW M) {n : ℕ} (xt : Fin n → M) (B : M) :
    letI := mwField hM
    DefPred M (n + 1) (fun w : Fin (n + 1) → M =>
      ∀ k : Fin n, w (Fin.castAdd 1 k) = xt k + w (Fin.natAdd n 0) * (B - xt k)) := by
  letI := mwField hM
  have hfin : ∀ s : Finset (Fin n),
      DefPred M (n + 1) (fun w => ∀ k ∈ s, w (Fin.castAdd 1 k) = xt k + w (Fin.natAdd n 0) * (B - xt k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (defPred_true (n + 1)).iff fun _ => by simp
    | @insert k s _ ih =>
        let tL : RETerm := .bvar k.1
        let tR : RETerm := .add (.bvar (n + 1)) (.mul (.bvar n) (.add (.bvar (n + 2)) (.neg (.bvar (n + 1)))))
        let ps : Fin 2 → M := ![xt k, B]
        have hk : DefPred M (n + 1) (fun w => w (Fin.castAdd 1 k) = xt k + w (Fin.natAdd n 0) * (B - xt k)) := by
          refine ⟨2, .eq tL tR, by simp [tL, tR, REForm.lcAt, RETerm.lcAt]; omega,
            by simp [tL, tR, REForm.maxFVar, RETerm.maxFVar], ps, fun w => ?_⟩
          have hget : ∀ (j : Fin (n + 1)),
              (RETerm.bvar j.1).eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn ps) = w j := fun j => by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact j.2),
              List.getElem?_ofFn, dif_pos j.2]; rfl
          have hp0 : (RETerm.bvar (n + 1)).eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn ps) = xt k := by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self,
              List.getElem?_ofFn, dif_pos (by omega)]; rfl
          have hp1 : (RETerm.bvar (n + 2)).eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn ps) = B := by
            simp only [RETerm.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
              show n + 2 - (n + 1) = 1 from by omega, List.getElem?_ofFn, dif_pos (by omega)]; rfl
          have hL : tL.eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn ps) = w (Fin.castAdd 1 k) :=
            hget (Fin.castAdd 1 k)
          have hR : tR.eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn ps) =
              xt k + w (Fin.natAdd n 0) * (B - xt k) := by
            change mAdd ((RETerm.bvar (n + 1)).eval (M := M) _ _)
              (mMul ((RETerm.bvar n).eval (M := M) _ _)
                (mAdd ((RETerm.bvar (n + 2)).eval (M := M) _ _)
                  (mNeg ((RETerm.bvar (n + 1)).eval (M := M) _ _)))) = _
            have hgn : (RETerm.bvar n).eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn ps) =
                w (Fin.natAdd n 0) := by
              simpa using hget (Fin.natAdd n 0)
            rw [hp0, hp1, hgn]
            change xt k + w (Fin.natAdd n 0) * (B + -xt k) = _; ring
          change (w (Fin.castAdd 1 k) = xt k + w (Fin.natAdd n 0) * (B - xt k)) ↔
            tL.eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn ps) =
              tR.eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn ps)
          rw [hL, hR]
        exact (hk.and ih).iff fun w => by simp
  exact (hfin Finset.univ).iff fun w => by simp

/-- Helper: `IsDefClosed` for the product `A × B` in `M^{n+n}`. -/
private lemma isDefClosed_prod (hM : ModelsMW M) {n : ℕ}
    {A B : (Fin n → M) → Prop} (hA : IsDefClosed hM A) (hB : IsDefClosed hM B) :
    IsDefClosed hM (fun v : Fin (n + n) → M =>
      A (fun i => v (Fin.castAdd n i)) ∧ B (fun i => v (Fin.natAdd n i))) := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro v hv
  refine ⟨hA _ fun ε hε => ?_, hB _ fun ε hε => ?_⟩
  · obtain ⟨w, ⟨hwA, _⟩, hdist⟩ := hv ε hε
    exact ⟨fun i => w (Fin.castAdd n i), hwA, fun i => hdist (Fin.castAdd n i)⟩
  · obtain ⟨w, ⟨_, hwB⟩, hdist⟩ := hv ε hε
    exact ⟨fun i => w (Fin.natAdd n i), hwB, fun i => hdist (Fin.natAdd n i)⟩

/-- **Unperturbed Uniform Clopen-Partition Bound**:
In any model `M ⊨ mwSardAxioms`, for any `n ≥ 1`, any `P : MvPolynomial (Fin (n + n)) M` of total
degree `≤ d`, and any `B > 0`, any `r` pairwise disjoint nonempty definable closed subsets
partitioning `{ x ∈ [-B, B]^n | P(x, e^x) = 0 } ⊆ (-B, B)^n` satisfy
`r ≤ khovanskiiBound' n n (2 * d + 2)`. -/
theorem expPoly_unperturbed_clopen_bound
    (hM : ∀ idx φ, mwSardAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv []) :
    let hMW : ModelsMW M := fun idx φ h =>
      hM (2 * (2 * idx)) φ (mwFullAxioms_subset_mwSardAxioms _ _ (mwAxioms_subset_mwFullAxioms idx φ h))
    letI := mwField hMW; letI := mwLinearOrder hMW
    ∀ {n d : ℕ} (hn : 0 < n)
      (P : MvPolynomial (Fin (n + n)) M)
      (_hdeg : P.totalDegree ≤ d)
      (B : M), 0 < B →
      ∀ {r : ℕ} (C : Fin r → (Fin n → M) → Prop),
        (∀ t, DefPred M n (C t)) →
        (∀ t, IsDefClosed hMW (C t)) →
        (∀ t, ∃ x, C t x) →
        (∀ t₁ t₂, t₁ ≠ t₂ → ∀ x, ¬ (C t₁ x ∧ C t₂ x)) →
        (∀ t x, C t x → (∀ k, |x k| < B) ∧ aeval (expLiftRing (mExp (M := M)) n x) P = 0) →
        (∀ x, (∀ k, |x k| ≤ B) → aeval (expLiftRing (mExp (M := M)) n x) P = 0 → ∃ t, C t x) →
        r ≤ khovanskiiBound' n n (2 * d + 2) := by
  classical
  intro hMW
  letI := mwField hMW; letI := mwLinearOrder hMW
  haveI := mwIsStrictOrderedRing hMW
  intro n d hn P hdeg B hB_pos r C hC_def hC_cl hC_ne hC_disj hC_sub hC_cov
  by_cases hr0 : r = 0
  · subst hr0; exact Nat.zero_le _
  let i0 : Fin n := ⟨0, hn⟩
  let Q : MvPolynomial (Fin (n + n)) M := P * P
  have hQ_deg : Q.totalDegree ≤ 2 * d := by
    have h1 : Q.totalDegree ≤ P.totalDegree + P.totalDegree := MvPolynomial.totalDegree_mul P P
    omega
  have hQ_eval : ∀ x : Fin n → M,
      aeval (expLiftRing (mExp (M := M)) n x) Q =
        (aeval (expLiftRing (mExp (M := M)) n x) P) ^ 2 := fun x => by
    dsimp only [Q]; rw [map_mul, sq]
  -- Step 1: Uniform boundary margin `m_tk > 0` such that `C t x → |x k| + m_tk ≤ B`.
  have hmargin_tk : ∀ (t : Fin r) (k : Fin n),
      ∃ m : M, 0 < m ∧ ∀ x, C t x → |x k| + m ≤ B := fun t k => by
    have hCt_bdd : ∃ R : M, ∀ x, C t x → ∀ l, |x l| ≤ R :=
      ⟨B, fun x hx l => le_of_lt ((hC_sub t x hx).1 l)⟩
    let G1 : MvPolynomial (Fin (n + n)) M := MvPolynomial.C B - MvPolynomial.X (Fin.castAdd n k)
    let G2 : MvPolynomial (Fin (n + n)) M := MvPolynomial.C B + MvPolynomial.X (Fin.castAdd n k)
    obtain ⟨x1, hx1C, hx1_min⟩ :=
      exists_min_expPoly_on_closed_bdd hMW (hC_def t) (hC_ne t) (hC_cl t) hCt_bdd G1
    obtain ⟨x2, hx2C, hx2_min⟩ :=
      exists_min_expPoly_on_closed_bdd hMW (hC_def t) (hC_ne t) (hC_cl t) hCt_bdd G2
    have h1_pos : 0 < B - x1 k := by
      have := (abs_lt.mp ((hC_sub t x1 hx1C).1 k)).2; linarith
    have h2_pos : 0 < B + x2 k := by
      have := (abs_lt.mp ((hC_sub t x2 hx2C).1 k)).1; linarith
    refine ⟨min (B - x1 k) (B + x2 k), lt_min h1_pos h2_pos, fun x hx => ?_⟩
    have hm1 : B - x1 k ≤ B - x k := by
      simpa [G1, expLiftRing, k.2] using hx1_min x hx
    have hm2 : B + x2 k ≤ B + x k := by
      simpa [G2, expLiftRing, k.2] using hx2_min x hx
    have hle1 : min (B - x1 k) (B + x2 k) ≤ B - x k := le_trans (min_le_left _ _) hm1
    have hle2 : min (B - x1 k) (B + x2 k) ≤ B + x k := le_trans (min_le_right _ _) hm2
    have habs : |x k| ≤ B - min (B - x1 k) (B + x2 k) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  -- Step 2: Uniform pairwise separation `d_{t,s} > 0` for `t ≠ s`.
  have hsep_ts : ∀ (t s : Fin r), t ≠ s →
      ∃ d0 : M, 0 < d0 ∧ ∀ x y, C t x → C s y → ∃ k : Fin n, d0 < |x k - y k| := fun t s hts => by
    let ProdTS : (Fin (n + n) → M) → Prop := fun v =>
      C t (fun i => v (Fin.castAdd n i)) ∧ C s (fun i => v (Fin.natAdd n i))
    have hP_def : DefPred M (n + n) ProdTS :=
      ((hC_def t).comp_fin (Fin.castAdd n)).and ((hC_def s).comp_fin (Fin.natAdd n))
    have hP_cl : IsDefClosed hMW ProdTS := isDefClosed_prod hMW (hC_cl t) (hC_cl s)
    obtain ⟨xt, hxt⟩ := hC_ne t
    obtain ⟨xs, hxs⟩ := hC_ne s
    have hP_ne : ∃ v, ProdTS v :=
      ⟨Fin.append xt xs, by
        refine ⟨?_, ?_⟩
        · have hL : (fun i => Fin.append xt xs (Fin.castAdd n i)) = xt :=
            funext fun i => Fin.append_left xt xs i
          rw [hL]; exact hxt
        · have hR : (fun i => Fin.append xt xs (Fin.natAdd n i)) = xs :=
            funext fun i => Fin.append_right xt xs i
          rw [hR]; exact hxs⟩
    have hP_bdd : ∃ R : M, ∀ v, ProdTS v → ∀ l : Fin (n + n), |v l| ≤ R := by
      refine ⟨B, fun v ⟨hvt, hvs⟩ l => ?_⟩
      refine Fin.addCases (fun a => ?_) (fun b => ?_) l
      · exact le_of_lt ((hC_sub t _ hvt).1 a)
      · exact le_of_lt ((hC_sub s _ hvs).1 b)
    let Dpoly : MvPolynomial (Fin ((n + n) + (n + n))) M :=
      ∑ k : Fin n,
        (MvPolynomial.X (Fin.castAdd (n + n) (Fin.castAdd n k)) -
          MvPolynomial.X (Fin.castAdd (n + n) (Fin.natAdd n k))) ^ 2
    obtain ⟨v0, hv0, hv0_min⟩ :=
      exists_min_expPoly_on_closed_bdd hMW hP_def hP_ne hP_cl hP_bdd Dpoly
    have hD_eval : ∀ v : Fin (n + n) → M,
        aeval (expLiftRing (mExp (M := M)) (n + n) v) Dpoly =
          ∑ k : Fin n, (v (Fin.castAdd n k) - v (Fin.natAdd n k)) ^ 2 := fun v => by
      dsimp only [Dpoly]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_pow, map_sub, aeval_X, aeval_X]
      have h1 : expLiftRing (mExp (M := M)) (n + n) v (Fin.castAdd (n + n) (Fin.castAdd n k)) =
          v (Fin.castAdd n k) := by
        dsimp only [expLiftRing]
        rw [dif_pos (by simp; omega : (Fin.castAdd (n + n) (Fin.castAdd n k)).1 < n + n)]; rfl
      have h2 : expLiftRing (mExp (M := M)) (n + n) v (Fin.castAdd (n + n) (Fin.natAdd n k)) =
          v (Fin.natAdd n k) := by
        dsimp only [expLiftRing]
        rw [dif_pos (by simp : (Fin.castAdd (n + n) (Fin.natAdd n k)).1 < n + n)]; rfl
      rw [h1, h2]
    have hv0_pos : 0 < ∑ k : Fin n, (v0 (Fin.castAdd n k) - v0 (Fin.natAdd n k)) ^ 2 := by
      have hne_vec : (fun i => v0 (Fin.castAdd n i)) ≠ (fun i => v0 (Fin.natAdd n i)) := by
        intro heq
        exact hC_disj t s hts _ ⟨hv0.1, heq ▸ hv0.2⟩
      have hex_k : ∃ k : Fin n, v0 (Fin.castAdd n k) ≠ v0 (Fin.natAdd n k) := by
        by_contra hall; push Not at hall; exact hne_vec (funext hall)
      obtain ⟨k0, hk0⟩ := hex_k
      have hsq_pos : 0 < (v0 (Fin.castAdd n k0) - v0 (Fin.natAdd n k0)) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hk0)
      have hle_sum : (v0 (Fin.castAdd n k0) - v0 (Fin.natAdd n k0)) ^ 2 ≤
          ∑ k : Fin n, (v0 (Fin.castAdd n k) - v0 (Fin.natAdd n k)) ^ 2 :=
        Finset.single_le_sum (f := fun k => (v0 (Fin.castAdd n k) - v0 (Fin.natAdd n k)) ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ k0)
      linarith
    set dsq := ∑ k : Fin n, (v0 (Fin.castAdd n k) - v0 (Fin.natAdd n k)) ^ 2
    let d0 : M := min 1 (dsq / (2 * (n : M)))
    have hn_pos : (0 : M) < (n : M) := Nat.cast_pos.mpr hn
    have hd0_pos : 0 < d0 := lt_min zero_lt_one (div_pos hv0_pos (by linarith))
    refine ⟨d0, hd0_pos, fun x y hx hy => ?_⟩
    have hv_mem : ProdTS (Fin.append x y) := by
      refine ⟨?_, ?_⟩
      · have hL : (fun i => Fin.append x y (Fin.castAdd n i)) = x := funext fun i => Fin.append_left x y i
        rw [hL]; exact hx
      · have hR : (fun i => Fin.append x y (Fin.natAdd n i)) = y := funext fun i => Fin.append_right x y i
        rw [hR]; exact hy
    have hmin_xy := hv0_min (Fin.append x y) hv_mem
    rw [hD_eval, hD_eval] at hmin_xy
    have hxy_ge : dsq ≤ ∑ k : Fin n, (x k - y k) ^ 2 := by
      have hcongr : ∑ k : Fin n, (Fin.append x y (Fin.castAdd n k) - Fin.append x y (Fin.natAdd n k)) ^ 2 =
          ∑ k : Fin n, (x k - y k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => by rw [Fin.append_left, Fin.append_right]
      linarith
    by_contra hall
    push Not at hall
    have hsum_le : ∑ k : Fin n, (x k - y k) ^ 2 ≤ (n : M) * d0 ^ 2 := by
      calc ∑ k : Fin n, (x k - y k) ^ 2
          ≤ ∑ _k : Fin n, d0 ^ 2 := Finset.sum_le_sum fun k _ => by
              rw [← sq_abs (x k - y k)]
              exact sq_le_sq' (by linarith [abs_nonneg (x k - y k), hall k]) (hall k)
        _ = (n : M) * d0 ^ 2 := by simp
    have hd0_sq : d0 ^ 2 ≤ d0 := by
      have h1 : d0 ≤ 1 := min_le_left _ _
      nlinarith
    have hd0_le : (n : M) * d0 ≤ dsq / 2 := by
      have h1 : d0 ≤ dsq / (2 * (n : M)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
      have h3 : (n : M) * (dsq / (2 * (n : M))) = dsq / 2 := by
        field_simp [ne_of_gt hn_pos]
      linarith
    nlinarith
  -- Step 3: Combine into a single `δ > 0`.
  have hδ_ex : ∃ δ : M, 0 < δ ∧
      (∀ t x, C t x → ∀ k, |x k| + 2 * δ < B) ∧
      (∀ t s, t ≠ s → ∀ x y, C t x → C s y → ∃ k, 2 * δ < |x k - y k|) := by
    choose m_tk hm_pos hm_le using hmargin_tk
    have hfin_m : ∃ m0 : M, 0 < m0 ∧ ∀ (t : Fin r) (k : Fin n), m0 ≤ m_tk t k := by
      have hrec : ∀ (a : ℕ) (ha : a ≤ r * n),
          ∃ m0 : M, 0 < m0 ∧ ∀ (t : Fin r) (k : Fin n), t.1 * n + k.1 < a → m0 ≤ m_tk t k := by
        intro a; induction a with
        | zero => intro _; exact ⟨1, zero_lt_one, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ a ih =>
            intro ha
            obtain ⟨m1, hm1_pos, hm1⟩ := ih (Nat.le_of_succ_le ha)
            let t0 : Fin r := ⟨a / n, Nat.div_lt_of_lt_mul (mul_comm r n ▸ ha)⟩
            let k0 : Fin n := ⟨a % n, Nat.mod_lt a hn⟩
            refine ⟨min m1 (m_tk t0 k0), lt_min hm1_pos (hm_pos t0 k0), fun t k hlt => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact le_trans (min_le_left _ _) (hm1 t k h1)
            · have ht : t = t0 := Fin.ext (by
                dsimp only [t0]; rw [← h2, Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt k.2, add_zero])
              have hk : k = k0 := Fin.ext (by
                dsimp only [k0]; rw [← h2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2])
              rw [ht, hk]; exact min_le_right _ _
      obtain ⟨m0, hm0_pos, hm0⟩ := hrec (r * n) (le_refl _)
      refine ⟨m0, hm0_pos, fun t k => hm0 t k ?_⟩
      have h1 : (t.1 + 1) * n ≤ r * n := Nat.mul_le_mul_right n t.2
      nlinarith [k.2]
    obtain ⟨m0, hm0_pos, hm0_le⟩ := hfin_m
    have hfin_d : ∃ d0 : M, 0 < d0 ∧
        ∀ (t s : Fin r), t ≠ s → ∀ x y, C t x → C s y → ∃ k, d0 < |x k - y k| := by
      have hrec : ∀ (a : ℕ) (ha : a ≤ r * r),
          ∃ d0 : M, 0 < d0 ∧ ∀ (t s : Fin r), t.1 * r + s.1 < a → t ≠ s →
            ∀ x y, C t x → C s y → ∃ k, d0 < |x k - y k| := by
        intro a; induction a with
        | zero => intro _; exact ⟨1, zero_lt_one, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ a ih =>
            intro ha
            obtain ⟨d1, hd1_pos, hd1⟩ := ih (Nat.le_of_succ_le ha)
            have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
            let t0 : Fin r := ⟨a / r, Nat.div_lt_of_lt_mul (mul_comm r r ▸ ha)⟩
            let s0 : Fin r := ⟨a % r, Nat.mod_lt a hr_pos⟩
            by_cases hts0 : t0 = s0
            · refine ⟨d1, hd1_pos, fun t s hlt hne x y hx hy => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · exact hd1 t s h1 hne x y hx hy
              · have ht : t = t0 := Fin.ext (by
                  dsimp only [t0]; rw [← h2, Nat.mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt s.2, add_zero])
                have hs : s = s0 := Fin.ext (by
                  dsimp only [s0]; rw [← h2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2])
                exact absurd (ht.trans (hts0.trans hs.symm)) hne
            · obtain ⟨d2, hd2_pos, hd2⟩ := hsep_ts t0 s0 hts0
              refine ⟨min d1 d2, lt_min hd1_pos hd2_pos, fun t s hlt hne x y hx hy => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · obtain ⟨k, hk⟩ := hd1 t s h1 hne x y hx hy
                exact ⟨k, lt_of_le_of_lt (min_le_left _ _) hk⟩
              · have ht : t = t0 := Fin.ext (by
                  dsimp only [t0]; rw [← h2, Nat.mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt s.2, add_zero])
                have hs : s = s0 := Fin.ext (by
                  dsimp only [s0]; rw [← h2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2])
                rw [ht] at hx; rw [hs] at hy
                obtain ⟨k, hk⟩ := hd2 x y hx hy
                exact ⟨k, lt_of_le_of_lt (min_le_right _ _) hk⟩
      obtain ⟨d0, hd0_pos, hd0⟩ := hrec (r * r) (le_refl _)
      refine ⟨d0, hd0_pos, fun t s hne x y hx hy => hd0 t s ?_ hne x y hx hy⟩
      have h1 : (t.1 + 1) * r ≤ r * r := Nat.mul_le_mul_right r t.2
      nlinarith [s.2]
    obtain ⟨d0, hd0_pos, hd0_spec⟩ := hfin_d
    refine ⟨min (m0 / 4) (d0 / 4), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · intro t x hx k
      have h1 := hm_le t k x hx
      have h2 := hm0_le t k
      have h3 : min (m0 / 4) (d0 / 4) ≤ m0 / 4 := min_le_left _ _
      linarith
    · intro t s hts x y hx hy
      obtain ⟨k, hk⟩ := hd0_spec t s hts x y hx hy
      have h3 : min (m0 / 4) (d0 / 4) ≤ d0 / 4 := min_le_right _ _
      exact ⟨k, by linarith⟩
  obtain ⟨δ, hδ_pos, hδ_box, hδ_sep⟩ := hδ_ex
  -- Step 4: Define closed `δ`-neighborhoods `U t` and outer compact set `K_out`.
  let U : Fin r → (Fin n → M) → Prop := fun t z =>
    ∃ x : Fin n → M, C t x ∧ ∀ k : Fin n, |z k - x k| ≤ δ
  have hU_def : ∀ t : Fin r, DefPred M n (U t) := fun t => by
    let P_t : (Fin (n + n) → M) → Prop := fun v =>
      C t (fun i => v (Fin.castAdd n i)) ∧ ∀ k : Fin n, |v (Fin.castAdd n k) - v (Fin.natAdd n k)| ≤ δ
    have hPt_def : DefPred M (n + n) P_t :=
      ((hC_def t).comp_fin (Fin.castAdd n)).and (defPred_linf_le hMW δ)
    refine (DefPred.exists_vec n n hPt_def).iff fun z => ?_
    constructor
    · rintro ⟨x, hxC, hxz⟩
      have hL : (fun i => Fin.append x z (Fin.castAdd n i)) = x := funext fun i => Fin.append_left x z i
      rw [hL] at hxC
      exact ⟨x, hxC, fun k => by
        have hk := hxz k; rw [Fin.append_left, Fin.append_right, abs_sub_comm] at hk; exact hk⟩
    · rintro ⟨x, hxC, hxz⟩
      have hL : (fun i => Fin.append x z (Fin.castAdd n i)) = x := funext fun i => Fin.append_left x z i
      exact ⟨x, hL.symm ▸ hxC, fun k => by
        rw [Fin.append_left, Fin.append_right, abs_sub_comm]; exact hxz k⟩
  have hU_cl : ∀ t : Fin r, IsDefClosed hMW (U t) := fun t => by
    let P_t : (Fin (n + n) → M) → Prop := fun v =>
      C t (fun i => v (Fin.natAdd n i)) ∧ ∀ k : Fin n, |v (Fin.castAdd n k) - v (Fin.natAdd n k)| ≤ δ
    have hPt_def : DefPred M (n + n) P_t :=
      ((hC_def t).comp_fin (Fin.natAdd n)).and (defPred_linf_le hMW δ)
    have hPt_cl : IsDefClosed hMW P_t := by
      intro v hv
      refine ⟨hC_cl t _ fun ε hε => ?_, fun k => ?_⟩
      · obtain ⟨w, ⟨hwC, _⟩, hwv⟩ := hv ε hε
        exact ⟨fun i => w (Fin.natAdd n i), hwC, fun i => hwv (Fin.natAdd n i)⟩
      · by_contra hgt; push Not at hgt
        let η : M := (|v (Fin.castAdd n k) - v (Fin.natAdd n k)| - δ) / 4
        have hη : 0 < η := by dsimp only [η]; linarith
        obtain ⟨w, ⟨_, hwd⟩, hwv⟩ := hv η hη
        have htri : |v (Fin.castAdd n k) - v (Fin.natAdd n k)| ≤
            |w (Fin.castAdd n k) - v (Fin.castAdd n k)| +
            |w (Fin.castAdd n k) - w (Fin.natAdd n k)| +
            |w (Fin.natAdd n k) - v (Fin.natAdd n k)| := by
          have h1 := abs_add_le (v (Fin.castAdd n k) - w (Fin.castAdd n k))
            (w (Fin.castAdd n k) - v (Fin.natAdd n k))
          have h2 := abs_add_le (w (Fin.castAdd n k) - w (Fin.natAdd n k))
            (w (Fin.natAdd n k) - v (Fin.natAdd n k))
          rw [sub_add_sub_cancel] at h1 h2
          rw [abs_sub_comm (v (Fin.castAdd n k)) (w (Fin.castAdd n k))] at h1
          linarith
        have hη_def : η = (|v (Fin.castAdd n k) - v (Fin.natAdd n k)| - δ) / 4 := rfl
        linarith [hwd k, hwv (Fin.castAdd n k), hwv (Fin.natAdd n k)]
    have hPt_bdd : ∃ R : M, ∀ v, P_t v → ∀ l : Fin (n + n), |v l| ≤ R := by
      refine ⟨B + δ, fun v ⟨hvC, hvd⟩ l => ?_⟩
      refine Fin.addCases (fun a => ?_) (fun b => ?_) l
      · have hxb : |v (Fin.natAdd n a)| < B := (hC_sub t _ hvC).1 a
        have htri : |v (Fin.castAdd n a)| ≤ |v (Fin.castAdd n a) - v (Fin.natAdd n a)| + |v (Fin.natAdd n a)| := by
          have := abs_add_le (v (Fin.castAdd n a) - v (Fin.natAdd n a)) (v (Fin.natAdd n a))
          rwa [sub_add_cancel] at this
        linarith [hvd a]
      · linarith [(hC_sub t _ hvC).1 b]
    have hcl := DefPred.isClosed_proj hMW hPt_def hPt_cl hPt_bdd
    intro z hz
    have hmem := hcl z fun ε hε => by
      obtain ⟨w, ⟨x, hxC, hwx⟩, hzw⟩ := hz ε hε
      have hR : (fun i => Fin.append w x (Fin.natAdd n i)) = x := funext fun i => Fin.append_right w x i
      exact ⟨w, ⟨x, hR.symm ▸ hxC, fun k => by
        rw [Fin.append_left, Fin.append_right]; exact hwx k⟩, hzw⟩
    obtain ⟨x, hxC, hzx⟩ := hmem
    have hR : (fun i => Fin.append z x (Fin.natAdd n i)) = x := funext fun i => Fin.append_right z x i
    rw [hR] at hxC
    exact ⟨x, hxC, fun k => by
      have hk := hzx k; rw [Fin.append_left, Fin.append_right] at hk; exact hk⟩
  have hU_int : ∀ t z, U t z → ∀ k, |z k| < B := fun t z ⟨x, hxC, hxz⟩ k => by
    have hxb := hδ_box t x hxC k
    have htri : |z k| ≤ |z k - x k| + |x k| := by
      have := abs_add_le (z k - x k) (x k); rwa [sub_add_cancel] at this
    linarith [hxz k]
  have hU_disj : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ z, ¬ (U t₁ z ∧ U t₂ z) := fun t₁ t₂ hne z ⟨⟨x₁, hx₁, hd₁⟩, ⟨x₂, hx₂, hd₂⟩⟩ => by
    obtain ⟨k, hk⟩ := hδ_sep t₁ t₂ hne x₁ x₂ hx₁ hx₂
    have htri : |x₁ k - x₂ k| ≤ |z k - x₁ k| + |z k - x₂ k| := by
      have := abs_add_le (x₁ k - z k) (z k - x₂ k)
      rw [sub_add_sub_cancel, abs_sub_comm (x₁ k) (z k)] at this
      exact this
    linarith [hd₁ k, hd₂ k]
  -- Define `K_out`.
  let K_out : (Fin n → M) → Prop := fun z =>
    (∀ k, |z k| ≤ B) ∧ ∀ t : Fin r, ∀ x : Fin n → M, C t x → ∃ k : Fin n, δ ≤ |z k - x k|
  have hKout_def : DefPred M n K_out := by
    have hbox : DefPred M n (fun z => ∀ k, |z k| ≤ B) := defPred_box hMW B
    have hall_t : ∀ s : Finset (Fin r),
        DefPred M n (fun z => ∀ t ∈ s, ∀ x, C t x → ∃ k, δ ≤ |z k - x k|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact (defPred_true n).iff fun _ => by simp
      | @insert t s _ ih =>
          have hbad : DefPred M (n + n) (fun v =>
              C t (fun i => v (Fin.castAdd n i)) ∧ ¬ ∃ k : Fin n, δ ≤ |v (Fin.castAdd n k) - v (Fin.natAdd n k)|) :=
            ((hC_def t).comp_fin (Fin.castAdd n)).and (defPred_linf_ge hMW δ).not
          have ht_def : DefPred M n (fun z => ∀ x, C t x → ∃ k, δ ≤ |z k - x k|) := by
            refine (DefPred.exists_vec n n hbad).not.iff fun z => ?_
            constructor
            · intro hno x hx
              by_contra hnot
              apply hno
              have hL : (fun i => Fin.append x z (Fin.castAdd n i)) = x := funext fun i => Fin.append_left x z i
              refine ⟨x, hL.symm ▸ hx, ?_⟩
              rintro ⟨k, hk⟩
              rw [Fin.append_left, Fin.append_right, abs_sub_comm] at hk
              exact hnot ⟨k, hk⟩
            · intro h
              rintro ⟨x', hx', hnot⟩
              have hL : (fun i => Fin.append x' z (Fin.castAdd n i)) = x' := funext fun i => Fin.append_left x' z i
              rw [hL] at hx'
              obtain ⟨k, hk⟩ := h x' hx'
              exact hnot ⟨k, by rw [Fin.append_left, Fin.append_right, abs_sub_comm]; exact hk⟩
          exact (ht_def.and ih).iff fun z => by simp
    exact (hbox.and (hall_t Finset.univ)).iff fun z => by simp [K_out]
  have hKout_cl : IsDefClosed hMW K_out := by
    intro z hz
    refine ⟨isDefClosed_box hMW B z fun ε hε => by
      obtain ⟨w, ⟨hwB, _⟩, hzw⟩ := hz ε hε; exact ⟨w, hwB, hzw⟩, ?_⟩
    intro t x hx
    by_contra hnot
    push Not at hnot
    have hη_ex : ∃ η : M, 0 < η ∧ ∀ k : Fin n, |z k - x k| + η < δ := by
      have hrec : ∀ (m : ℕ) (hm : m ≤ n), ∃ η : M, 0 < η ∧ ∀ k : Fin n, k.1 < m → |z k - x k| + η < δ := by
        intro m; induction m with
        | zero => intro _; exact ⟨1, zero_lt_one, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ m ih =>
            intro hm
            obtain ⟨η₁, hη₁_pos, hη₁⟩ := ih (Nat.le_of_succ_le hm)
            let km : Fin n := ⟨m, hm⟩
            let η₂ : M := (δ - |z km - x km|) / 2
            have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; linarith [hnot km]
            refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun k hk => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | h2
            · linarith [hη₁ k h1, min_le_left η₁ η₂]
            · rw [show k = km from Fin.ext h2]
              have hη₂_def : η₂ = (δ - |z km - x km|) / 2 := rfl
              linarith [min_le_right η₁ η₂, hnot km]
      obtain ⟨η, hη_pos, hη⟩ := hrec n (le_refl n)
      exact ⟨η, hη_pos, fun k => hη k k.2⟩
    obtain ⟨η, hη_pos, hη⟩ := hη_ex
    obtain ⟨w, ⟨_, hw_out⟩, hzw⟩ := hz η hη_pos
    obtain ⟨k, hk⟩ := hw_out t x hx
    have htri : |w k - x k| ≤ |w k - z k| + |z k - x k| := by
      have := abs_add_le (w k - z k) (z k - x k); rwa [sub_add_sub_cancel] at this
    linarith [hzw k, hη k]
  have hKout_ne : ∃ z, K_out z := by
    refine ⟨fun _ => B, fun _ => by rw [abs_of_pos hB_pos], fun t x hx => ⟨i0, ?_⟩⟩
    have h1 := hδ_box t x hx i0
    have h2 : x i0 ≤ |x i0| := le_abs_self _
    have h3 : B - x i0 ≤ |B - x i0| := le_abs_self _
    linarith
  have hKout_bdd : ∃ R : M, ∀ z, K_out z → ∀ k, |z k| ≤ R := ⟨B, fun z hz => hz.1⟩
  obtain ⟨z0, hz0_mem, hz0_min⟩ :=
    exists_min_expPoly_on_closed_bdd hMW hKout_def hKout_ne hKout_cl hKout_bdd Q
  have hm_out_pos : 0 < aeval (expLiftRing (mExp (M := M)) n z0) Q := by
    rw [hQ_eval]
    refine sq_pos_of_ne_zero fun hP0 => ?_
    obtain ⟨t, ht⟩ := hC_cov z0 hz0_mem.1 hP0
    obtain ⟨k, hk⟩ := hz0_mem.2 t z0 ht
    rw [sub_self, abs_zero] at hk
    linarith
  set m_out := aeval (expLiftRing (mExp (M := M)) n z0) Q
  -- Step 5: Apply `expPoly_perturbed_clopen_bound` to `Q` centered at `(m_out / 3, 0, ..., 0)`!
  let ε0 : M := m_out / 3
  have hε0_pos : 0 < ε0 := by dsimp only [ε0]; linarith
  let y0 : Fin n → M := fun i => if i = i0 then ε0 else 0
  let r0 : M := min (ε0 / 2) (ε0 / (4 * (n : M) * B + 4))
  have hden_pos : 0 < 4 * (n : M) * B + 4 := by
    have hn_nn : (0 : M) ≤ (n : M) := Nat.cast_nonneg n
    nlinarith
  have hr0_pos : 0 < r0 := lt_min (by linarith) (div_pos hε0_pos hden_pos)
  obtain ⟨a, ha_near, ha_bound⟩ :=
    expPoly_perturbed_clopen_bound hM hn Q hQ_deg y0 B r0 hB_pos hr0_pos
  let Qa : MvPolynomial (Fin (n + n)) M :=
    Q - MvPolynomial.C (a i0) -
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i0,
        (MvPolynomial.C (a j) : MvPolynomial (Fin (n + n)) M) * MvPolynomial.X (Fin.castAdd n j)
  have hlin_bound : ∀ z : Fin n → M, (∀ k, |z k| ≤ B) →
      |∑ j ∈ (Finset.univ : Finset (Fin n)).erase i0, a j * z j| ≤ ε0 / 4 := fun z hzB => by
    have h1 : |∑ j ∈ (Finset.univ : Finset (Fin n)).erase i0, a j * z j| ≤
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i0, |a j * z j| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i0, |a j * z j| ≤
        ∑ _j ∈ (Finset.univ : Finset (Fin n)).erase i0, r0 * B := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjne : j ≠ i0 := (Finset.mem_erase.mp hj).1
      have haj : |a j| < r0 := by
        have h := ha_near j
        simpa [y0, hjne] using h
      rw [abs_mul]
      exact mul_le_mul (le_of_lt haj) (hzB j) (abs_nonneg _) (le_of_lt hr0_pos)
    have h3 : ∑ _j ∈ (Finset.univ : Finset (Fin n)).erase i0, r0 * B ≤ (n : M) * (r0 * B) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (((Finset.univ : Finset (Fin n)).erase i0).card : M) ≤ (n : M) := by
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset i0 Finset.univ)).trans (by simp)
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (le_of_lt hr0_pos) (le_of_lt hB_pos))
    have h4 : (n : M) * (r0 * B) ≤ ε0 / 4 := by
      have hr0_le : r0 ≤ ε0 / (4 * (n : M) * B + 4) := min_le_right _ _
      have hnb_nn : (0 : M) ≤ (n : M) * B := mul_nonneg (Nat.cast_nonneg n) (le_of_lt hB_pos)
      have hmul : ((n : M) * B) * r0 ≤ ((n : M) * B) * (ε0 / (4 * (n : M) * B + 4)) :=
        mul_le_mul_of_nonneg_left hr0_le hnb_nn
      have hfrac : ((n : M) * B) * (ε0 / (4 * (n : M) * B + 4)) ≤ ε0 / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ hden_pos (by norm_num : (0 : M) < 4)]
        nlinarith
      linarith
    linarith
  have ha0_lo : ε0 / 2 < a i0 := by
    have h := (abs_lt.mp (ha_near i0)).1
    have hy : y0 i0 = ε0 := by simp [y0]
    have hr : r0 ≤ ε0 / 2 := min_le_left _ _
    linarith
  have ha0_hi : a i0 < 3 * ε0 / 2 := by
    have h := (abs_lt.mp (ha_near i0)).2
    have hy : y0 i0 = ε0 := by simp [y0]
    have hr : r0 ≤ ε0 / 2 := min_le_left _ _
    linarith
  have hQa_eval : ∀ z : Fin n → M,
      aeval (expLiftRing (mExp (M := M)) n z) Qa =
        aeval (expLiftRing (mExp (M := M)) n z) Q - a i0 -
          ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i0, a j * z j := fun z => by
    dsimp only [Qa]
    rw [map_sub, map_sub, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, aeval_X]
    simp [expLiftRing, j.2]
  have hQa_pos_Kout : ∀ z, K_out z → 0 < aeval (expLiftRing (mExp (M := M)) n z) Qa := fun z hz => by
    rw [hQa_eval]
    have hQge : m_out ≤ aeval (expLiftRing (mExp (M := M)) n z) Q := hz0_min z hz
    have hlin := (abs_le.mp (hlin_bound z hz.1)).2
    have hε0_def : ε0 = m_out / 3 := rfl
    linarith
  have hQa_neg_C : ∀ t x, C t x → aeval (expLiftRing (mExp (M := M)) n x) Qa < 0 := fun t x hx => by
    rw [hQa_eval, hQ_eval, (hC_sub t x hx).2, zero_pow two_ne_zero]
    have hlin := (abs_le.mp (hlin_bound x (fun k => le_of_lt ((hC_sub t x hx).1 k)))).1
    linarith
  -- Step 6: Define `D t z := U t z ∧ Qa(z) = 0` and verify all hypotheses of `ha_bound`!
  let D : Fin r → (Fin n → M) → Prop := fun t z =>
    U t z ∧ aeval (expLiftRing (mExp (M := M)) n z) Qa = 0
  have hQa_def : DefPred M n (fun z => aeval (expLiftRing (mExp (M := M)) n z) Qa = 0) :=
    defPred_expPoly_eq_zero hMW Qa
  have hQa_cl : IsDefClosed hMW (fun z => aeval (expLiftRing (mExp (M := M)) n z) Qa = 0) :=
    isDefClosed_expPoly_zero hMW Qa
  have hD_def : ∀ t, DefPred M n (D t) := fun t => (hU_def t).and hQa_def
  have hD_cl : ∀ t, IsDefClosed hMW (D t) := fun t => isDefClosed_and hMW (hU_cl t) hQa_cl
  have hD_disj : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ z, ¬ (D t₁ z ∧ D t₂ z) := fun t₁ t₂ hne z ⟨h1, h2⟩ =>
    hU_disj t₁ t₂ hne z ⟨h1.1, h2.1⟩
  have hD_sub : ∀ t z, D t z → (∀ k, |z k| < B) ∧ aeval (expLiftRing (mExp (M := M)) n z) Qa = 0 :=
    fun t z ⟨hUz, hQ0⟩ => ⟨hU_int t z hUz, hQ0⟩
  have hD_cov : ∀ z, (∀ k, |z k| ≤ B) → aeval (expLiftRing (mExp (M := M)) n z) Qa = 0 → ∃ t, D t z := by
    intro z hzB hQ0
    have hnot_out : ¬ K_out z := fun hko => ne_of_gt (hQa_pos_Kout z hko) hQ0
    have hex_t : ∃ t : Fin r, ∃ x : Fin n → M, C t x ∧ ∀ k : Fin n, |z k - x k| < δ := by
      by_contra hno
      apply hnot_out
      refine ⟨hzB, fun t x hx => ?_⟩
      by_contra hall
      push Not at hall
      exact hno ⟨t, x, hx, hall⟩
    obtain ⟨t, x, hxC, hdist⟩ := hex_t
    exact ⟨t, ⟨x, hxC, fun k => le_of_lt (hdist k)⟩, hQ0⟩
  have hD_ne : ∀ t, ∃ z, D t z := fun t => by
    obtain ⟨xt, hxt⟩ := hC_ne t
    let yb : Fin n → M := fun _ => B
    let γ : M → Fin n → M := fun s k => xt k + s * (yb k - xt k)
    have hEq_def := defPred_seg_eq hMW xt B
    have hUγ_def : DefPred M 1 (fun v => U t (γ (v 0))) := by
      have hU_lift : DefPred M (n + 1) (fun w => U t (fun k => w (Fin.castAdd 1 k))) :=
        (hU_def t).comp_fin (Fin.castAdd 1)
      refine (DefPred.exists_vec n 1 (hU_lift.and hEq_def)).iff fun v => ?_
      constructor
      · rintro ⟨z, hUz, hzeq⟩
        have hL : (fun k => Fin.append z v (Fin.castAdd 1 k)) = z := funext fun k => Fin.append_left z v k
        rw [hL] at hUz
        have hz : z = γ (v 0) := funext fun k => by
          have hk := hzeq k; rw [Fin.append_left, Fin.append_right] at hk; exact hk
        rwa [← hz]
      · intro hU
        have hL : (fun k => Fin.append (γ (v 0)) v (Fin.castAdd 1 k)) = γ (v 0) :=
          funext fun k => Fin.append_left (γ (v 0)) v k
        refine ⟨γ (v 0), hL.symm ▸ hU, fun k => ?_⟩
        rw [Fin.append_left, Fin.append_right]
    have hA_def : DefPred M 1 (fun v => 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ ∀ u : M, 0 ≤ u → u ≤ v 0 → U t (γ u)) := by
      have h0le := DefPred.le_terms hMW (n := 1) (m := 0) .zero (.bvar 0)
        rfl (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
      have hle1 := DefPred.le_terms hMW (n := 1) (m := 0) (.bvar 0) .one
        (by simp [RETerm.lcAt]) rfl rfl rfl Fin.elim0
      have h0le' : DefPred M 1 (fun v => 0 ≤ v 0) := h0le.iff fun v => by
        have h0 : (RETerm.bvar 0).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn Fin.elim0) = v 0 := by
          simp [RETerm.eval, List.getD_eq_getElem?_getD]
        have hz : RETerm.zero.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn Fin.elim0) = (0 : M) := rfl
        rw [h0, hz]
      have hle1' : DefPred M 1 (fun v => v 0 ≤ 1) := hle1.iff fun v => by
        have h0 : (RETerm.bvar 0).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn Fin.elim0) = v 0 := by
          simp [RETerm.eval, List.getD_eq_getElem?_getD]
        have ho : RETerm.one.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn Fin.elim0) = (1 : M) := rfl
        rw [h0, ho]
      -- `w : Fin (1 + 1) → M` with `w 0 = u` (quantified) and `w 1 = v 0` (free)
      have hbad2 : DefPred M (1 + 1) (fun w => 0 ≤ w 0 ∧ w 0 ≤ w 1 ∧ ¬ U t (γ (w 0))) := by
        have h1 := DefPred.le_terms hMW (n := 2) (m := 0) .zero (.bvar 0)
          rfl (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
        have h2 := DefPred.le_terms hMW (n := 2) (m := 0) (.bvar 0) (.bvar 1)
          (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
        have h1' : DefPred M 2 (fun w => 0 ≤ w 0) := h1.iff fun w => by
          have hb0 : (RETerm.bvar 0).eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = w 0 := by
            simp [RETerm.eval, List.getD_eq_getElem?_getD]
          have hz : RETerm.zero.eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = (0 : M) := rfl
          rw [hb0, hz]
        have h2' : DefPred M 2 (fun w => w 0 ≤ w 1) := h2.iff fun w => by
          have hb0 : (RETerm.bvar 0).eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = w 0 := by
            simp [RETerm.eval, List.getD_eq_getElem?_getD]
          have hb1 : (RETerm.bvar 1).eval (M := M) (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = w 1 := by
            simp [RETerm.eval, List.getD_eq_getElem?_getD]
          rw [hb0, hb1]
        have hU2 : DefPred M 2 (fun w => U t (γ (w 0))) :=
          (hUγ_def.comp_fin (fun _ : Fin 1 => (0 : Fin 2)))
        exact h1'.and (h2'.and hU2.not)
      have hall : DefPred M 1 (fun v => ∀ u : M, 0 ≤ u → u ≤ v 0 → U t (γ u)) := by
        refine (DefPred.exists_vec 1 1 hbad2).not.iff fun v => ?_
        constructor
        · intro hno u h0u huv
          by_contra hnot
          apply hno
          refine ⟨fun _ => u, ?_⟩
          have hu0 : Fin.append (fun _ : Fin 1 => u) v 0 = u := Fin.append_left (fun _ : Fin 1 => u) v 0
          have hu1 : Fin.append (fun _ : Fin 1 => u) v 1 = v 0 := Fin.append_right (fun _ : Fin 1 => u) v 0
          rw [hu0, hu1]
          exact ⟨h0u, huv, hnot⟩
        · intro hall ⟨u, hu⟩
          have hu0 : Fin.append u v 0 = u 0 := Fin.append_left u v 0
          have hu1 : Fin.append u v 1 = v 0 := Fin.append_right u v 0
          rw [hu0, hu1] at hu
          exact hu.2.2 (hall (u 0) hu.1 hu.2.1)
      exact h0le'.and (hle1'.and hall)
    -- Apply `DefPred.exists_lub` to `A`!
    have hA_ne : ({ s : M | 0 ≤ s ∧ s ≤ 1 ∧ ∀ u, 0 ≤ u → u ≤ s → U t (γ u) }).Nonempty := by
      refine ⟨0, le_refl 0, zero_le_one, fun u h0u hu0 => ?_⟩
      have hu : u = 0 := le_antisymm hu0 h0u; subst hu
      exact ⟨xt, hxt, fun k => by simp [γ, le_of_lt hδ_pos]⟩
    have hA_ub : BddAbove { s : M | 0 ≤ s ∧ s ≤ 1 ∧ ∀ u, 0 ≤ u → u ≤ s → U t (γ u) } :=
      ⟨1, fun _ h => h.2.1⟩
    obtain ⟨sstar, hs_lub⟩ := DefPred.exists_lub hMW hA_def hA_ne hA_ub
    have hs_ub' : ∀ s, (0 ≤ s ∧ s ≤ 1 ∧ ∀ u, 0 ≤ u → u ≤ s → U t (γ u)) → s ≤ sstar :=
      fun s hs => hs_lub.1 hs
    have hs_lub' : ∀ b, (∀ s, (0 ≤ s ∧ s ≤ 1 ∧ ∀ u, 0 ≤ u → u ≤ s → U t (γ u)) → s ≤ b) → sstar ≤ b :=
      fun b hb => hs_lub.2 hb
    have hs0 : 0 ≤ sstar := hs_ub' 0 ⟨le_refl 0, zero_le_one, fun u h0u hu0 => by
      have hu : u = 0 := le_antisymm hu0 h0u; subst hu
      exact ⟨xt, hxt, fun k => by simp [γ, le_of_lt hδ_pos]⟩⟩
    have hs1 : sstar ≤ 1 := hs_lub' 1 (fun s hs => hs.2.1)
    have hU_lt : ∀ u : M, 0 ≤ u → u < sstar → U t (γ u) := fun u h0u hus => by
      by_contra hnot
      have hle : sstar ≤ u := hs_lub' u fun s hs => by
        by_contra hgt; push Not at hgt
        exact hnot (hs.2.2 u h0u (le_of_lt hgt))
      linarith
    have hU_sstar : U t (γ sstar) := by
      by_cases h0 : sstar = 0
      · subst h0; exact ⟨xt, hxt, fun k => by simp [γ, le_of_lt hδ_pos]⟩
      · have hs_pos : 0 < sstar := lt_of_le_of_ne hs0 (Ne.symm h0)
        apply hU_cl t (γ sstar)
        intro ε hε
        let L : M := 2 * B + 1
        have hL_pos : 0 < L := by dsimp only [L]; linarith
        let η : M := min (sstar / 2) (ε / L)
        have hη_pos : 0 < η := lt_min (half_pos hs_pos) (div_pos hε hL_pos)
        refine ⟨γ (sstar - η), hU_lt (sstar - η) (by linarith [min_le_left (sstar / 2) (ε / L)])
          (by linarith), fun k => ?_⟩
        have hdiff : γ (sstar - η) k - γ sstar k = -η * (yb k - xt k) := by dsimp only [γ]; ring
        rw [hdiff, abs_mul, abs_neg, abs_of_pos hη_pos]
        have hbx : |yb k - xt k| ≤ L := by
          have h1 := (hC_sub t xt hxt).1 k
          have htri : |B - xt k| ≤ |B| + |xt k| := abs_sub B (xt k)
          rw [abs_of_pos hB_pos] at htri
          dsimp only [yb, L]; linarith
        have hηL : η * L ≤ ε := by
          have h1 : η ≤ ε / L := min_le_right _ _
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hL_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hL_pos)] at h2
        exact le_trans (mul_le_mul_of_nonneg_left hbx (le_of_lt hη_pos)) hηL
    have hγs_Kout : K_out (γ sstar) := by
      have hγs_box : ∀ k, |γ sstar k| ≤ B := fun k => le_of_lt (hU_int t _ hU_sstar k)
      refine ⟨hγs_box, fun s_idx x hx => ?_⟩
      by_contra hnot
      push Not at hnot
      have hUs : U s_idx (γ sstar) := ⟨x, hx, fun k => le_of_lt (hnot k)⟩
      have hst : s_idx = t := by
        by_contra hne; exact hU_disj s_idx t hne (γ sstar) ⟨hUs, hU_sstar⟩
      rw [hst] at hx
      have hs_lt1 : sstar < 1 := by
        refine lt_of_le_of_ne hs1 fun h1 => ?_
        rw [h1] at hU_sstar
        have hγ1 : γ 1 = yb := funext fun k => by dsimp only [γ]; ring
        rw [hγ1] at hU_sstar
        have hltB := hU_int t yb hU_sstar i0
        simp [yb, abs_of_pos hB_pos] at hltB
      have hη_ex : ∃ η : M, 0 < η ∧ sstar + η ≤ 1 ∧ ∀ k : Fin n, |γ sstar k - x k| + η * (2 * B + 1) ≤ δ := by
        have hrec : ∀ (m : ℕ) (hm : m ≤ n), ∃ η : M, 0 < η ∧ sstar + η ≤ 1 ∧
            ∀ k : Fin n, k.1 < m → |γ sstar k - x k| + η * (2 * B + 1) ≤ δ := by
          intro m; induction m with
          | zero => intro _; exact ⟨1 - sstar, by linarith, by linarith, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          | succ m ih =>
              intro hm
              obtain ⟨η₁, hη₁_pos, hη₁_le, hη₁⟩ := ih (Nat.le_of_succ_le hm)
              let km : Fin n := ⟨m, hm⟩
              let L : M := 2 * B + 1
              have hL_pos : 0 < L := by dsimp only [L]; linarith
              let η₂ : M := (δ - |γ sstar km - x km|) / L
              have hη₂_pos : 0 < η₂ := div_pos (by linarith [hnot km]) hL_pos
              refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, by linarith [min_le_left η₁ η₂], fun k hk => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | h2
              · have := hη₁ k h1; nlinarith [min_le_left η₁ η₂]
              · rw [show k = km from Fin.ext h2]
                have hle : min η₁ η₂ * L ≤ η₂ * L := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hL_pos)
                have heq : η₂ * L = δ - |γ sstar km - x km| := div_mul_cancel₀ _ (ne_of_gt hL_pos)
                dsimp only [L] at hle heq; linarith
        obtain ⟨η, hη_pos, hη_le, hη⟩ := hrec n (le_refl n)
        exact ⟨η, hη_pos, hη_le, fun k => hη k k.2⟩
      obtain ⟨η, hη_pos, hη_le, hη⟩ := hη_ex
      have hmem_plus : sstar + η ≤ sstar := hs_ub' (sstar + η) ⟨by linarith, hη_le, fun u h0u hu => by
        by_cases hus : u < sstar
        · exact hU_lt u h0u hus
        · push Not at hus
          refine ⟨x, hx, fun k => ?_⟩
          have hdiff : γ u k - γ sstar k = (u - sstar) * (yb k - xt k) := by dsimp only [γ]; ring
          have htri : |γ u k - x k| ≤ |γ u k - γ sstar k| + |γ sstar k - x k| := by
            have := abs_add_le (γ u k - γ sstar k) (γ sstar k - x k); rwa [sub_add_sub_cancel] at this
          rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hus)] at htri
          have hbx : |yb k - xt k| ≤ 2 * B + 1 := by
            have h1 := (hC_sub t xt hxt).1 k
            have h2 : |B - xt k| ≤ |B| + |xt k| := abs_sub B (xt k)
            rw [abs_of_pos hB_pos] at h2; dsimp only [yb]; linarith
          have hprod : (u - sstar) * |yb k - xt k| ≤ η * (2 * B + 1) :=
            mul_le_mul (by linarith) hbx (abs_nonneg _) (le_of_lt hη_pos)
          have hηk := hη k
          linarith⟩
      linarith
    -- Now apply `DefPred.ivt` to `f(s) := Qa(γ s)` on `[0, sstar]`!
    let f : M → M := fun s => aeval (expLiftRing (mExp (M := M)) n (γ s)) Qa
    have hf0 : f 0 ≤ 0 := by
      dsimp only [f]
      have hγ0 : γ 0 = xt := funext fun k => by simp [γ]
      rw [hγ0]; exact le_of_lt (hQa_neg_C t xt hxt)
    have hfs : 0 ≤ f sstar := le_of_lt (hQa_pos_Kout (γ sstar) hγs_Kout)
    have hf_def : DefPred M 1 (fun v => f (v 0) ≤ 0) := by
      have hzero_le : DefPred M n (fun z => aeval (expLiftRing (mExp (M := M)) n z) Qa ≤ 0) := by
        have h0 : DefPred M (n + 1) (fun v => aeval (expLiftRing (mExp (M := M)) n (fun k => v k.succ)) Qa ≤ v 0) :=
          defPred_expPoly_le_head hMW Qa
        have heq0 : DefPred M (n + 1) (fun v => v 0 = 0) := by
          refine ⟨0, .eq (.bvar 0) .zero, by simp [REForm.lcAt, RETerm.lcAt], rfl, Fin.elim0, fun v => ?_⟩
          have h0' : (RETerm.bvar 0).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn Fin.elim0) = v 0 := by
            simp [RETerm.eval, List.getD_eq_getElem?_getD]
          have hz : RETerm.zero.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn Fin.elim0) = (0 : M) := rfl
          simp only [REForm.eval, h0', hz]
        refine (h0.and heq0).exists_head.iff fun z => ?_
        constructor
        · rintro ⟨y, hy1, hy2⟩
          have hy0 : y = 0 := hy2
          subst hy0; simpa using hy1
        · intro hz; exact ⟨0, by simpa using hz, rfl⟩
      have hle_lift : DefPred M (n + 1) (fun w => aeval (expLiftRing (mExp (M := M)) n (fun k => w (Fin.castAdd 1 k))) Qa ≤ 0) :=
        hzero_le.comp_fin (Fin.castAdd 1)
      refine (DefPred.exists_vec n 1 (hle_lift.and hEq_def)).iff fun v => ?_
      constructor
      · rintro ⟨z, hle, hzeq⟩
        have hL : (fun k => Fin.append z v (Fin.castAdd 1 k)) = z := funext fun k => Fin.append_left z v k
        rw [hL] at hle
        have hz : z = γ (v 0) := funext fun k => by
          have hk := hzeq k; rw [Fin.append_left, Fin.append_right] at hk; exact hk
        dsimp only [f]; rwa [← hz]
      · intro hle
        have hL : (fun k => Fin.append (γ (v 0)) v (Fin.castAdd 1 k)) = γ (v 0) :=
          funext fun k => Fin.append_left (γ (v 0)) v k
        refine ⟨γ (v 0), hL.symm ▸ hle, fun k => ?_⟩
        rw [Fin.append_left, Fin.append_right]
    have hf_cont : ∀ s : M, ∀ ε : M, 0 < ε → ∃ η : M, 0 < η ∧ ∀ u : M, |u - s| ≤ η → |f u - f s| ≤ ε := by
      intro s ε hε
      obtain ⟨δ', hδ'_pos, hδ'⟩ := isDefContinuous_expPoly hMW Qa (γ s) ε hε
      let L : M := 2 * B + 1
      have hL_pos : 0 < L := by dsimp only [L]; linarith
      refine ⟨δ' / L, div_pos hδ'_pos hL_pos, fun u hu => hδ' (γ u) fun k => ?_⟩
      have hdiff : γ u k - γ s k = (u - s) * (yb k - xt k) := by dsimp only [γ]; ring
      rw [hdiff, abs_mul]
      have hbx : |yb k - xt k| ≤ L := by
        have h1 := (hC_sub t xt hxt).1 k
        have h2 : |B - xt k| ≤ |B| + |xt k| := abs_sub B (xt k)
        rw [abs_of_pos hB_pos] at h2; dsimp only [yb, L]; linarith
      have hmul : |u - s| * L ≤ δ' := by
        have h1 := mul_le_mul_of_nonneg_right hu (le_of_lt hL_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hL_pos)] at h1
      exact le_trans (mul_le_mul_of_nonneg_left hbx (abs_nonneg _)) hmul
    obtain ⟨s0, h0s0, hs0s, hf0_eq⟩ := DefPred.ivt hMW hs0 hf_def hf_cont hf0 hfs
    refine ⟨γ s0, ?_, hf0_eq⟩
    rcases lt_or_eq_of_le hs0s with hlt | heq
    · exact hU_lt s0 h0s0 hlt
    · rwa [heq]
  exact ha_bound D hD_def hD_cl hD_ne hD_disj hD_sub hD_cov

end UnpertBound

end FODecide.RealExp
