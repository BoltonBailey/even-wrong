/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RCF
public import EvenWrong.Tactics.Languages

/-!
# Euclidean plane geometry: betweenness and equidistance

Tarski's reduction to real closed fields. A point of `ℝ²` is a pair of reals, so a formula about
points becomes a formula about their coordinates: `dist a b = dist c d` is a polynomial equation,
and betweenness is quantifier-free too (`wbtw_iff`):

  `Wbtw ℝ x y z ↔ (y - x) × (z - x) = 0 ∧ 0 ≤ (y - x) · (z - y)`.

A quantifier over points is two quantifiers over reals, eliminated by `RCF.exElim`.
-/

@[expose] public section

namespace FODecide.Tarski

open FirstOrder FirstOrder.Language Structure FODecide.LinearQE FODecide.ACF FODecide.RCF
  FODecide.Theories

/-- The plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

theorem wbtw_iff (x y z : E) : Wbtw ℝ x y z ↔
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0 ∧
      0 ≤ (y 0 - x 0) * (z 0 - y 0) + (y 1 - x 1) * (z 1 - y 1) := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    refine ⟨by ring, ?_⟩
    have : (t * (z 0 - x 0) + x 0 - x 0) * (z 0 - (t * (z 0 - x 0) + x 0)) +
        (t * (z 1 - x 1) + x 1 - x 1) * (z 1 - (t * (z 1 - x 1) + x 1)) =
        t * (1 - t) * ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) := by ring
    rw [this]
    have := mul_nonneg ht0 (sub_nonneg.2 ht1)
    positivity
  · rintro ⟨hc, hd⟩
    by_cases hz : (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 = 0
    · have h0 : z 0 = x 0 := by nlinarith [sq_nonneg (z 0 - x 0), sq_nonneg (z 1 - x 1)]
      have h1 : z 1 = x 1 := by nlinarith [sq_nonneg (z 0 - x 0), sq_nonneg (z 1 - x 1)]
      rw [h0, h1] at hd
      have g0 : y 0 = x 0 := by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
      have g1 : y 1 = x 1 := by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
      have ey : y = x := by ext i; fin_cases i <;> simp [g0, g1]
      have ez : z = x := by ext i; fin_cases i <;> simp [h0, h1]
      rw [ey, ez]
      exact wbtw_self_left ℝ x x
    · have hD : 0 < (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hz)
      set t := ((y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1)) /
        ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) with ht
      have e0 : y 0 - x 0 = t * (z 0 - x 0) := by
        rw [ht, div_mul_eq_mul_div, eq_div_iff hz]
        linear_combination (z 1 - x 1) * hc
      have e1 : y 1 - x 1 = t * (z 1 - x 1) := by
        rw [ht, div_mul_eq_mul_div, eq_div_iff hz]
        linear_combination -(z 0 - x 0) * hc
      have htt : 0 ≤ t * (1 - t) := by
        have : (y 0 - x 0) * (z 0 - y 0) + (y 1 - x 1) * (z 1 - y 1) =
            t * (1 - t) * ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) := by
          rw [show z 0 - y 0 = (z 0 - x 0) - (y 0 - x 0) by ring,
            show z 1 - y 1 = (z 1 - x 1) - (y 1 - x 1) by ring, e0, e1]
          ring
        rw [this] at hd
        exact nonneg_of_mul_nonneg_left hd hD
      refine ⟨t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      ext i
      fin_cases i <;>
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        simp
        linarith

theorem dist_eq_iff (a b c d : E) : dist a b = dist c d ↔
    (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    Real.sqrt_inj (by positivity) (by positivity)]
  simp only [Real.dist_eq, sq_abs]

theorem pt_eq_iff (a b : E) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]

/-! ### Coordinates -/

/-- The environment of the coordinates of a tuple of points: the coordinates of the `k`-th last
point are the variables `2k` and `2k + 1`. -/
noncomputable def envP {n : ℕ} (xs : Fin n → E) : ℕ → ℝ :=
  fun k => if h : k / 2 < n then xs ⟨n - 1 - k / 2, by omega⟩ (if k % 2 = 0 then 0 else 1)
    else 0

theorem envP_snoc {n : ℕ} (xs : Fin n → E) (p : E) :
    envP (Fin.snoc xs p : Fin (n + 1) → E) = cons (p 0) (cons (p 1) (envP xs)) := by
  funext k
  rcases k with _ | _ | k
  · simp [envP, cons, Fin.snoc]
  · simp [envP, cons, Fin.snoc]
  · have e1 : (k + 2) / 2 = k / 2 + 1 := by omega
    have e2 : (k + 2) % 2 = k % 2 := by omega
    by_cases h : k / 2 < n
    · have h1 : n + 1 - 1 - (k / 2 + 1) < n := by omega
      simp only [envP, cons, e1, e2, Fin.snoc, h, dite_true, Nat.add_lt_add_iff_right, h1,
        cast_eq]
      exact congrArg (fun j => (xs j) (if k % 2 = 0 then 0 else 1))
        (Fin.ext (by simp only [Fin.coe_castLT]; omega))
    · simp [envP, cons, h, e1]

theorem envP_zero : envP (default : Fin 0 → E) = fun _ => 0 := by
  funext k
  simp [envP]

/-- A coordinate of a term (a variable). -/
def co {n : ℕ} : tarskiLang.Term (Empty ⊕ Fin n) → ℕ → ACF.Poly
  | .var (.inl e), _ => e.elim
  | .var (.inr i), j => Poly.var (2 * (n - 1 - i) + j)
  | .func f _, _ => Empty.elim f

theorem co_zero {n : ℕ} (t : tarskiLang.Term (Empty ⊕ Fin n)) (xs : Fin n → E) :
    (co t 0).eval (envP xs) = t.realize (Sum.elim Empty.elim xs) 0 := by
  rcases t with (e | i) | ⟨f, _⟩
  · exact e.elim
  · simp only [co, Poly.eval_var, envP, Term.realize_var, Sum.elim_inr]
    rw [dif_pos (by omega)]
    simp only [add_zero, Nat.mul_mod_right, ↓reduceIte]
    exact congrArg (fun j => (xs j) 0) (Fin.ext (by simp only; omega))
  · exact Empty.elim f

theorem co_one {n : ℕ} (t : tarskiLang.Term (Empty ⊕ Fin n)) (xs : Fin n → E) :
    (co t 1).eval (envP xs) = t.realize (Sum.elim Empty.elim xs) 1 := by
  rcases t with (e | i) | ⟨f, _⟩
  · exact e.elim
  · simp only [co, Poly.eval_var, envP, Term.realize_var, Sum.elim_inr]
    rw [dif_pos (by omega)]
    simp only [show (2 * (n - 1 - i) + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    exact congrArg (fun j => (xs j) 1) (Fin.ext (by simp only; omega))
  · exact Empty.elim f

/-! ### Translation -/

/-- `P - Q`. -/
def sub (P Q : ACF.Poly) : ACF.Poly := P.add Q.neg

@[simp] theorem eval_sub (P Q : ACF.Poly) (ρ : ℕ → ℝ) : (sub P Q).eval ρ = P.eval ρ - Q.eval ρ := by
  simp [sub, sub_eq_add_neg]

/-- An atomic formula. -/
def relF {n : ℕ} : {l : ℕ} → TarskiRel l → (Fin l → tarskiLang.Term (Empty ⊕ Fin n)) → RFR
  | _, .betw, ts =>
    let x := ts 0
    let y := ts 1
    let z := ts 2
    .and (.eq (sub ((sub (co y 0) (co x 0)).mul (sub (co z 1) (co x 1)))
        ((sub (co y 1) (co x 1)).mul (sub (co z 0) (co x 0)))))
      (.not (.pos (((sub (co y 0) (co x 0)).mul (sub (co z 0) (co y 0))).add
        ((sub (co y 1) (co x 1)).mul (sub (co z 1) (co y 1)))).neg))
  | _, .cong, ts =>
    let a := ts 0
    let b := ts 1
    let c := ts 2
    let d := ts 3
    .eq (sub (((sub (co a 0) (co b 0)).mul (sub (co a 0) (co b 0))).add
        ((sub (co a 1) (co b 1)).mul (sub (co a 1) (co b 1))))
      (((sub (co c 0) (co d 0)).mul (sub (co c 0) (co d 0))).add
        ((sub (co c 1) (co d 1)).mul (sub (co c 1) (co d 1)))))

/-- Translate a formula, eliminating its quantifiers. -/
def qe : ∀ {n}, tarskiLang.BoundedFormula Empty n → RFR
  | _, .falsum => .ff
  | _, .equal t₁ t₂ => .and (.eq (sub (co t₁ 0) (co t₂ 0))) (.eq (sub (co t₁ 1) (co t₂ 1)))
  | _, .rel R ts => relF R ts
  | _, .imp φ ψ => .or (.not (qe φ)) (qe ψ)
  | _, .all φ => .not (exElim (exElim (.not (qe φ))))

theorem relF_iff {n l : ℕ} (R : TarskiRel l) (ts : Fin l → tarskiLang.Term (Empty ⊕ Fin n))
    (xs : Fin n → E) :
    (relF R ts).eval (envP xs) ↔
      RelMap (L := tarskiLang) R fun i => (ts i).realize (Sum.elim Empty.elim xs) := by
  cases R with
  | betw =>
    change _ ↔ Wbtw ℝ _ _ _
    rw [wbtw_iff]
    simp only [relF, RFR.eval, Poly.eval_mul, Poly.eval_add, Poly.eval_neg, eval_sub, co_zero,
      co_one, not_lt, neg_nonpos]
  | cong =>
    change _ ↔ dist _ _ = dist _ _
    rw [dist_eq_iff]
    simp only [relF, RFR.eval, Poly.eval_mul, Poly.eval_add, eval_sub, co_zero, co_one,
      sub_eq_zero, sq]

theorem qe_iff {n : ℕ} (φ : tarskiLang.BoundedFormula Empty n) (xs : Fin n → E) :
    (qe φ).eval (envP xs) ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum => simp [qe, RFR.eval, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [qe, RFR.eval, eval_sub, co_zero, co_one, sub_eq_zero, BoundedFormula.Realize]
    exact (pt_eq_iff _ _).symm
  | rel R ts =>
    simp only [qe, BoundedFormula.realize_rel]
    exact relF_iff R ts xs
  | imp φ ψ ihφ ihψ =>
    simp only [qe, RFR.eval, ihφ, ihψ, BoundedFormula.realize_imp]
    tauto
  | all φ ih =>
    simp only [qe, RFR.eval, exElim_iff, BoundedFormula.realize_all, ← ih, envP_snoc]
    constructor
    · intro h p
      by_contra hp
      exact h ⟨p 1, p 0, hp⟩
    · rintro h ⟨y, x, hxy⟩
      have := h (!₂[x, y])
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at this
      exact hxy this

theorem realize_iff_evalZ (φ : tarskiLang.Sentence) : E ⊨ φ ↔ (qe φ).evalZ = true := by
  rw [RFR.evalZ_iff, ← envP_zero]
  refine Iff.trans ?_ (qe_iff φ default).symm
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

/-- The decision procedure for the Euclidean plane. -/
def dp : DecisionProcedure tarskiLang E where
  run φ := some (qe φ).evalZ
  sound φ b hb := by
    cases hb
    exact realize_iff_evalZ φ

theorem dp_isComplete : dp.IsComplete := fun _ => by simp [dp]

end FODecide.Tarski
