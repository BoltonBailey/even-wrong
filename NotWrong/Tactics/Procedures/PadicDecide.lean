module

public import NotWrong.Tactics.Procedures.PadicQEComplete
public import EvenWrong.Tactics.Languages
public import EvenWrong.Tactics.DecisionProcedure

/-!
# Computable Decision Procedure for `Th(ℚ_[p])`

Thin wrapper translating `valuedFieldLang.Sentence` (`RingFunc`, `DvdRel`) to `PasForm` and
assembling `FODecide.Padic.dp` and `FODecide.Padic.dp_isComplete`.
-/

@[expose] public section

namespace FODecide.Padic

open FirstOrder Language FODecide.Theories

/-- Translate a `valuedFieldLang.Term (Empty ⊕ Fin n)` to a `PPoly`, mapping `i : Fin n` to
    de Bruijn variable `n - 1 - i.val` (so `Fin.snoc` corresponds to `PasForm.consEnv`). -/
def termToPPoly {n : ℕ} : valuedFieldLang.Term (Empty ⊕ Fin n) → PPoly
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => ppolyVar (n - 1 - i.val)
  | .func .zero _ => ppolyZero
  | .func .one _ => ppolyConst 1
  | .func .add ts => ppolyAdd (termToPPoly (ts 0)) (termToPPoly (ts 1))
  | .func .mul ts => ppolyMul (termToPPoly (ts 0)) (termToPPoly (ts 1))
  | .func .neg ts => ppolyNeg (termToPPoly (ts 0))

/-- Translate a `valuedFieldLang.BoundedFormula Empty n` to a `PasForm`. -/
def formulaToPas : {n : ℕ} → valuedFieldLang.BoundedFormula Empty n → PasForm
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .atom (.eq0 (ppolySub (termToPPoly t₁) (termToPPoly t₂)))
  | _, .rel .dvd ts =>
    let f := termToPPoly (ts 0)
    let g := termToPPoly (ts 1)
    PasForm.or (.atom (.eq0 g))
      (PasForm.and (PasForm.not (.atom (.eq0 f))) (.atom (.vle (.valOf f) (.valOf g))))
  | _, .imp φ ψ => .imp (formulaToPas φ) (formulaToPas ψ)
  | _, .all φ => PasForm.not (.exK (PasForm.not (formulaToPas φ)))

/-- Environment mapping de Bruijn index `k` to `xs ⟨n - 1 - k, _⟩` for `k < n`. -/
def envOfFin {α : Type*} [Zero α] {n : ℕ} (xs : Fin n → α) : ℕ → α :=
  fun k => if h : k < n then xs ⟨n - 1 - k, by omega⟩ else 0

theorem envOfFin_snoc {α : Type*} [Zero α] {n : ℕ} (xs : Fin n → α) (a : α) :
    envOfFin (Fin.snoc xs a) = PasForm.consEnv a (envOfFin xs) := by
  funext k
  cases k with
  | zero =>
    simp only [envOfFin, PasForm.consEnv, Nat.zero_lt_succ, ↓reduceDIte]
    have hlast : (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    rw [hlast, Fin.snoc_last]
  | succ k =>
    simp only [envOfFin, PasForm.consEnv, Nat.succ_lt_succ_iff]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      have hidx : (⟨n + 1 - 1 - (k + 1), by omega⟩ : Fin (n + 1)) = (⟨n - 1 - k, by omega⟩ : Fin n).castSucc := by
        ext; simp; omega
      rw [hidx, Fin.snoc_castSucc]
    · simp only [hk, ↓reduceDIte]

theorem eval_termToPPoly {p : ℕ} [Fact p.Prime] {n : ℕ}
    (t : valuedFieldLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℚ_[p]) :
    evalPPoly (termToPPoly t) (envOfFin xs) = Term.realize (Sum.elim Empty.elim xs) t := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · simp only [termToPPoly, evalPPoly_var, envOfFin, Term.realize, Sum.elim_inr]
      have hlt : n - 1 - i.val < n := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1; ext; simp; omega
  | func f ts ih =>
    cases f with
    | zero => simp [termToPPoly, ppolyZero, evalPPoly, Term.realize, Structure.funMap]
    | one => simp [termToPPoly, evalPPoly_const, Term.realize, Structure.funMap]
    | add =>
      simp only [termToPPoly, evalPPoly_add, Term.realize, Structure.funMap, ih 0, ih 1]
    | mul =>
      simp only [termToPPoly, evalPPoly_mul, Term.realize, Structure.funMap, ih 0, ih 1]
    | neg =>
      simp only [termToPPoly, evalPPoly_neg, Term.realize, Structure.funMap, ih 0]

theorem padic_norm_le_iff {p : ℕ} [hp : Fact p.Prime] (x y : ℚ_[p]) :
    ‖y‖ ≤ ‖x‖ ↔ y = 0 ∨ (x ≠ 0 ∧ x.valuation ≤ y.valuation) := by
  by_cases hy : y = 0
  · subst hy; simp
  · simp only [hy, false_or]
    by_cases hx : x = 0
    · subst hx
      simp only [norm_zero, ne_eq, not_true_eq_false, false_and, iff_false, not_le]
      exact norm_pos_iff.2 hy
    · simp only [hx, ne_eq, not_false_eq_true, true_and]
      rw [Padic.norm_eq_zpow_neg_valuation hy, Padic.norm_eq_zpow_neg_valuation hx]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      rw [zpow_le_zpow_iff_right₀ hp1]
      omega

theorem eval_formulaToPas {p : ℕ} [Fact p.Prime] :
    ∀ {n : ℕ} (φ : valuedFieldLang.BoundedFormula Empty n) (xs : Fin n → ℚ_[p]) (ν : ℕ → ℤ),
      (formulaToPas φ).eval (envOfFin xs) ν ↔
        φ.Realize (Empty.elim : Empty → ℚ_[p]) xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, xs, _ => by
    simp only [formulaToPas, PasForm.eval, evalPasAtom, evalPPoly_sub,
      eval_termToPPoly, BoundedFormula.Realize, sub_eq_zero]
  | _, .rel .dvd ts, xs, _ => by
    simp only [formulaToPas, PasForm.eval_or, PasForm.eval_and, PasForm.eval_not,
      PasForm.eval, evalPasAtom, evalVTerm, eval_termToPPoly,
      BoundedFormula.Realize, Structure.RelMap]
    exact (padic_norm_le_iff _ _).symm
  | _, .imp φ ψ, xs, ν => by
    simp only [formulaToPas, PasForm.eval, BoundedFormula.Realize,
      eval_formulaToPas φ xs ν, eval_formulaToPas ψ xs ν]
  | _, .all φ, xs, ν => by
    simp only [formulaToPas, PasForm.eval_not, PasForm.eval, BoundedFormula.Realize]
    constructor
    · intro h a
      by_contra ha
      apply h
      refine ⟨a, ?_⟩
      rw [← envOfFin_snoc, eval_formulaToPas φ (Fin.snoc xs a) ν]
      exact ha
    · rintro hall ⟨a, ha⟩
      rw [← envOfFin_snoc, eval_formulaToPas φ (Fin.snoc xs a) ν] at ha
      exact ha (hall a)

/-- Computable decision procedure for `Th(ℚ_[p])` as a valued field. -/
def dp (p : ℕ) [Fact p.Prime] : DecisionProcedure valuedFieldLang ℚ_[p] where
  run φ := some (decidePas p (formulaToPas φ))
  sound φ b h := by
    cases h
    have henv : (fun _ : ℕ => (0 : ℚ_[p])) = envOfFin (default : Fin 0 → ℚ_[p]) := by
      funext k; simp [envOfFin]
    rw [decidePas_iff, henv, eval_formulaToPas]
    simp only [Sentence.Realize, Formula.Realize]
    apply iff_of_eq
    congr 1 <;> exact Subsingleton.elim _ _

theorem dp_isComplete (p : ℕ) [Fact p.Prime] : (dp p).IsComplete := by
  intro φ; rfl

end FODecide.Padic
