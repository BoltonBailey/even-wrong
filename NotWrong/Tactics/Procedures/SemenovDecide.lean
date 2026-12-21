module

public import EvenWrong.Tactics.DecisionProcedure
public import EvenWrong.Tactics.Languages
public import NotWrong.Tactics.Procedures.SemenovQEProof

/-!
# Semenov Arithmetic Decision Procedure (`addUnaryLang`, `ℕ` with `2 ^ ·`)

Thin wrapper translating `FirstOrder.Language.BoundedFormula addUnaryLang Empty n` into
`FODecide.Semenov.SemForm` and exposing `FODecide.Semenov.dp` and `FODecide.Semenov.dp_isComplete`.
-/

@[expose] public section

namespace FODecide.Semenov

open FirstOrder Language FODecide.Theories

/-- Translate an `addUnaryLang` term with `n` bound variables (de Bruijn indices reversed so
innermost bound variable `Fin.last n` is index `0`) into `SemTerm`. -/
def trTerm {n : Nat} : addUnaryLang.Term (Empty ⊕ Fin n) → SemTerm
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (n - 1 - i.val)
  | .func AddUnaryFunc.zero _ => .const 0
  | .func AddUnaryFunc.one _ => .const 1
  | .func AddUnaryFunc.add ts => .add (trTerm (ts 0)) (trTerm (ts 1))
  | .func AddUnaryFunc.f ts => .exp (trTerm (ts 0))

/-- Translate an `addUnaryLang.BoundedFormula Empty n` into `SemForm`. -/
def trFormula : {n : Nat} → addUnaryLang.BoundedFormula Empty n → SemForm
  | _, .falsum => .ff
  | _, .equal t₁ t₂ => .dvd 0 ((trTerm t₁).sub (trTerm t₂))
  | _, .rel r _ => Empty.elim r
  | _, .imp φ ψ => .or (.not (trFormula φ)) (trFormula ψ)
  | _, .all φ => .not (.ex (.not (trFormula φ)))

/-- Environment `Nat → Int` corresponding to `xs : Fin n → ℕ` (with `Fin.last` at index 0). -/
def envOfFin {n : Nat} (xs : Fin n → ℕ) : Nat → Int :=
  fun k => if h : k < n then (xs ⟨n - 1 - k, by omega⟩ : Int) else 0

theorem envOfFin_snoc {n : Nat} (xs : Fin n → ℕ) (x : ℕ) :
    envOfFin (Fin.snoc xs x) = envCons x (envOfFin xs) := by
  funext k
  cases k with
  | zero =>
      simp only [envOfFin, envCons, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_zero]
      have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [this, Fin.snoc_last]
  | succ k' =>
      simp only [envOfFin, envCons]
      by_cases hk : k' < n
      · have hk1 : k' + 1 < n + 1 := Nat.succ_lt_succ hk
        simp only [hk1, hk, ↓reduceDIte]
        have heq : (⟨n + 1 - 1 - (k' + 1), by omega⟩ : Fin (n + 1)) =
            Fin.castSucc ⟨n - 1 - k', by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [heq, Fin.snoc_castSucc]
      · have hk1 : ¬ (k' + 1 < n + 1) := by omega
        simp only [hk1, hk, ↓reduceDIte]

theorem trTerm_eval {n : Nat} (xs : Fin n → ℕ) :
    ∀ t : addUnaryLang.Term (Empty ⊕ Fin n),
      letI := addUnaryStructure (2 ^ ·)
      (trTerm t).eval (envOfFin xs) = ((Term.realize (M := ℕ) (Sum.elim Empty.elim xs) t : ℕ) : Int)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => by
      simp only [trTerm, SemTerm.eval, envOfFin, Term.realize, Sum.elim_inr]
      have hlt : n - 1 - i.val < n := by omega
      simp only [hlt, ↓reduceDIte]
      have heq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
        apply Fin.ext; simp; omega
      rw [heq]
  | .func AddUnaryFunc.zero _ => rfl
  | .func AddUnaryFunc.one _ => rfl
  | .func AddUnaryFunc.add ts => by
      letI := addUnaryStructure (2 ^ ·)
      simp only [trTerm, SemTerm.eval, Term.realize]
      rw [trTerm_eval xs (ts 0), trTerm_eval xs (ts 1)]
      exact (Int.natCast_add _ _).symm
  | .func AddUnaryFunc.f ts => by
      letI := addUnaryStructure (2 ^ ·)
      simp only [trTerm, SemTerm.eval, Term.realize]
      rw [trTerm_eval xs (ts 0)]
      change (if 0 ≤ _ then (2 ^ _ : Int) else 0) = ((2 ^ _ : ℕ) : Int)
      simp

theorem trFormula_iff :
    ∀ {n : Nat} (φ : addUnaryLang.BoundedFormula Empty n) (xs : Fin n → ℕ),
      letI := addUnaryStructure (2 ^ ·)
      (trFormula φ).eval (envOfFin xs) ↔ φ.Realize Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
      letI := addUnaryStructure (2 ^ ·)
      simp only [trFormula, SemForm.eval, ↓reduceIte, SemTerm.eval_sub, BoundedFormula.Realize]
      rw [trTerm_eval xs t₁, trTerm_eval xs t₂]
      omega
  | _, .rel r _, _ => Empty.elim r
  | _, .imp φ ψ, xs => by
      let _ := addUnaryStructure (2 ^ ·)
      simp only [trFormula, SemForm.eval, BoundedFormula.Realize]
      rw [trFormula_iff φ xs, trFormula_iff ψ xs]
      exact imp_iff_not_or.symm
  | _, .all φ, xs => by
      let _ := addUnaryStructure (2 ^ ·)
      simp only [trFormula, SemForm.eval, BoundedFormula.Realize]
      constructor
      · intro h x
        have h' : ¬ ¬ (trFormula φ).eval (envCons x (envOfFin xs)) := fun hn => h ⟨x, hn⟩
        rw [← envOfFin_snoc] at h'
        exact (trFormula_iff φ (Fin.snoc xs x)).mp (Classical.not_not.mp h')
      · rintro h ⟨x, hx⟩
        rw [← envOfFin_snoc] at hx
        exact hx ((trFormula_iff φ (Fin.snoc xs x)).mpr (h x))

theorem check_iff (φ : addUnaryLang.Sentence) :
    decideSem (trFormula φ) = true ↔ letI := addUnaryStructure (2 ^ ·); ℕ ⊨ φ := by
  letI := addUnaryStructure (2 ^ ·)
  rw [decideSem_iff]
  have htr := trFormula_iff φ (default : Fin 0 → ℕ)
  have henv : envOfFin (default : Fin 0 → ℕ) = fun _ => 0 := by
    funext k; simp [envOfFin]
  rw [henv] at htr
  rw [htr]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

/-- Computable decision procedure for Semenov arithmetic `Th(ℕ, 0, 1, +, 2^·)`. -/
def dp :
    letI := addUnaryStructure (2 ^ ·)
    DecisionProcedure addUnaryLang ℕ :=
  letI := addUnaryStructure (2 ^ ·)
  ⟨fun φ => some (decideSem (trFormula φ)),
   fun φ _ h => by cases h; exact (check_iff φ).symm⟩

theorem dp_isComplete :
    letI := addUnaryStructure (2 ^ ·)
    dp.IsComplete :=
  fun _ => rfl

end FODecide.Semenov
