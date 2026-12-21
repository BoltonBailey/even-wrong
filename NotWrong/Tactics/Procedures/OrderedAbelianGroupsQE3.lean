module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsQE2

/-!
# Complete Group Quantifier Elimination (`elimOneG` and `elimAllG`)

This file implements:
1. Metadata collectors (`collectCenters`, `collectPrimeExps`, `collectCongrQueries`,
   `collectPlusModQueries`, `collectMaxStep`) and `scale0` invariants;
2. `rewriteY`: rewrites every `y`-atom (even under nested `exS`/`exJ` quantifiers) to a
   `y`-free formula given a geometric + spine configuration;
3. `elimOneG` and `elimAllG`: eliminates all `exG` quantifiers from any `OAGForm n m`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

/-! ## Section 1: `scale0` Invariants and Metadata Collectors -/

section QE3Meta

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Every `y`-atom in `φ` has `t 0 ∈ {0, 1}` (true after `scale0`). -/
def OAGAtom.headUnit {n m : ℕ} : OAGAtom (n + 1) m → Prop
  | .eq0 t => t 0 = 0 ∨ t 0 = 1
  | .lt0 t => t 0 = 0 ∨ t 0 = 1
  | .congr t _ _ _ _ => t 0 = 0 ∨ t 0 = 1
  | .congrPlus t _ _ _ => t 0 = 0 ∨ t 0 = 1
  | .congrPlusMod t _ _ _ _ => t 0 = 0 ∨ t 0 = 1
  | .discPos t _ _ => t 0 = 0 ∨ t 0 = 1
  | _ => True

def OAGForm.headUnit : ∀ {n m : ℕ}, OAGForm (n + 1) m → Prop
  | _, _, .atom a => a.headUnit
  | _, _, .falsum => True
  | _, _, .imp φ ψ => φ.headUnit ∧ ψ.headUnit
  | _, _, .exG _ => True
  | _, _, .exS _ φ => φ.headUnit
  | _, _, .exJ φ => φ.headUnit

theorem LinTerm.scaleHead_zero_unit {n : ℕ} (t : LinTerm (n + 1)) (M : ℕ) :
    t.scaleHead M 0 = 0 ∨ t.scaleHead M 0 = 1 := by
  unfold LinTerm.scaleHead
  by_cases h0 : t 0 = 0
  · left; simp [h0]
  · right; simp [h0]

theorem OAGAtom.headUnit_scale0 {n m : ℕ} (M : ℕ) (a : OAGAtom (n + 1) m) :
    (a.scale0 M).headUnit := by
  cases a with
  | eq0 t => simp only [scale0, OAGForm.headUnit, OAGAtom.headUnit]; exact t.scaleHead_zero_unit M
  | lt0 t =>
    simp only [scale0]; split_ifs
    · simp only [OAGForm.headUnit, OAGAtom.headUnit]; exact t.scaleHead_zero_unit M
    · simp only [OAGForm.and, OAGForm.not, OAGForm.headUnit, OAGAtom.headUnit]
      exact ⟨⟨⟨t.scaleHead_zero_unit M, trivial⟩, ⟨⟨t.scaleHead_zero_unit M, trivial⟩, trivial⟩⟩, trivial⟩
  | congr t s k p e =>
    simp only [scale0]; by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.headUnit, OAGAtom.headUnit]
    · simp only [h0, ↓reduceIte, OAGForm.headUnit, OAGAtom.headUnit]; exact t.scaleHead_zero_unit M
  | congrPlus t s p e =>
    simp only [scale0]; by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.headUnit, OAGAtom.headUnit]
    · simp only [h0, ↓reduceIte, OAGForm.headUnit, OAGAtom.headUnit]; exact t.scaleHead_zero_unit M
  | congrPlusMod t s p k e =>
    simp only [scale0]; by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.headUnit, OAGAtom.headUnit]
    · simp only [h0, ↓reduceIte, OAGForm.headUnit, OAGAtom.headUnit]; exact t.scaleHead_zero_unit M
  | discPos t s k =>
    simp only [scale0]; by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.headUnit, OAGAtom.headUnit]
    · simp only [h0, ↓reduceIte]; split_ifs
      · simp only [OAGForm.headUnit, OAGAtom.headUnit]; exact t.scaleHead_zero_unit M
      · simp only [OAGForm.and, OAGForm.not, OAGForm.headUnit, OAGAtom.headUnit]
        exact ⟨⟨⟨t.scaleHead_zero_unit M, trivial⟩, ⟨⟨t.scaleHead_zero_unit M, trivial⟩, trivial⟩⟩, trivial⟩
      · simp only [OAGForm.and, OAGForm.not, OAGForm.headUnit, OAGAtom.headUnit]
        exact ⟨⟨trivial, ⟨⟨⟨⟨t.scaleHead_zero_unit M, trivial⟩,
          ⟨⟨t.scaleHead_zero_unit M, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩
  | _ => simp [scale0, OAGForm.headUnit, OAGAtom.headUnit]

theorem OAGForm.headUnit_scale0 {n : ℕ} (M : ℕ) :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), (φ.scale0 M).headUnit
  | _, .atom a => by simp only [scale0]; exact a.headUnit_scale0 M
  | _, .falsum => by simp only [scale0, headUnit]
  | _, .imp φ ψ => by simp only [scale0, headUnit]; exact ⟨headUnit_scale0 M φ, headUnit_scale0 M ψ⟩
  | _, .exG _ => by simp only [scale0, headUnit]
  | _, .exS _ φ => by simp only [scale0, headUnit]; exact headUnit_scale0 M φ
  | _, .exJ φ => by simp only [scale0, headUnit]; exact headUnit_scale0 M φ

theorem OAGAtom.primesValid_scale0 {n m : ℕ} (M : ℕ) (a : OAGAtom (n + 1) m) (hp : a.primesValid) :
    (a.scale0 M).primesValid := by
  cases a with
  | eq0 t => trivial
  | lt0 t =>
    simp only [scale0]; split_ifs <;> simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.and, OAGForm.not]
  | congr t s k p e =>
    simp only [scale0]; by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte]; exact hp
    · simp only [h0, ↓reduceIte, OAGForm.primesValid, OAGAtom.primesValid]
      intro hne; apply hp; intro he0; simp [he0] at hne
  | congrPlus t s p e =>
    simp only [scale0]; by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte]; exact hp
    · simp only [h0, ↓reduceIte, OAGForm.primesValid, OAGAtom.primesValid]
      intro hne; apply hp; intro he0; simp [he0] at hne
  | congrPlusMod t s p k e =>
    simp only [scale0]; by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte]; exact hp
    · simp only [h0, ↓reduceIte, OAGForm.primesValid, OAGAtom.primesValid]
      intro hne; apply hp; intro he0; simp [he0] at hne
  | discPos t s k =>
    simp only [scale0]; split_ifs <;> simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.and, OAGForm.not]
  | subLt _ _ => trivial
  | subEq _ _ => trivial
  | isDisc _ => trivial
  | hasDim _ _ _ _ => exact hp
  | hasJumpDim _ _ _ => exact hp
  | hasQuotDim _ _ _ _ _ => exact hp

theorem OAGForm.primesValid_scale0 {n : ℕ} (M : ℕ) :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.primesValid → (φ.scale0 M).primesValid
  | _, .atom a, hp => by simp only [scale0]; exact a.primesValid_scale0 M hp
  | _, .falsum, _ => by simp only [scale0, primesValid]
  | _, .imp φ ψ, hp => by
    simp only [scale0, primesValid] at hp ⊢
    exact ⟨primesValid_scale0 M φ hp.1, primesValid_scale0 M ψ hp.2⟩
  | _, .exG _, hp => by simp only [scale0]; exact hp
  | _, .exS _ φ, hp => by
    simp only [scale0, primesValid] at hp ⊢
    exact ⟨hp.1, primesValid_scale0 M φ hp.2⟩
  | _, .exJ φ, hp => by simp only [scale0, primesValid] at hp ⊢; exact primesValid_scale0 M φ hp

theorem OAGAtom.congrPlusModValid_scale0 {n m : ℕ} (M : ℕ) (a : OAGAtom (n + 1) m)
    (hc : a.congrPlusModValid) : (a.scale0 M).congrPlusModValid := by
  cases a with
  | eq0 _ => simp [scale0, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
  | lt0 _ =>
    simp only [scale0]; split_ifs <;>
      simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.and, OAGForm.not]
  | congr _ _ _ _ _ =>
    simp only [scale0]; split_ifs <;> simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
  | congrPlus _ _ _ _ =>
    simp only [scale0]; split_ifs <;> simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
  | congrPlusMod t s p k e =>
    simp only [scale0]; by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte]; exact hc
    · simp only [h0, ↓reduceIte, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
      intro hne
      have he0 : e ≠ 0 := by intro h; simp [h] at hne
      have hek : e ≤ k := hc he0
      have hk0 : k ≠ 0 := by omega
      simp only [he0, hk0, ↓reduceIte]
      omega
  | discPos _ _ _ =>
    simp only [scale0]; split_ifs <;>
      simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.and, OAGForm.not]
  | _ => simp [scale0, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]

theorem OAGForm.congrPlusModValid_scale0 {n : ℕ} (M : ℕ) :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.congrPlusModValid → (φ.scale0 M).congrPlusModValid
  | _, .atom a, hc => by simp only [scale0]; exact a.congrPlusModValid_scale0 M hc
  | _, .falsum, _ => by simp only [scale0, congrPlusModValid]
  | _, .imp φ ψ, hc => by
    simp only [scale0, congrPlusModValid] at hc ⊢
    exact ⟨congrPlusModValid_scale0 M φ hc.1, congrPlusModValid_scale0 M ψ hc.2⟩
  | _, .exG _, hc => by simp only [scale0]; exact hc
  | _, .exS _ φ, hc => by
    simp only [scale0, congrPlusModValid] at hc ⊢
    exact congrPlusModValid_scale0 M φ hc
  | _, .exJ φ, hc => by
    simp only [scale0, congrPlusModValid] at hc ⊢
    exact congrPlusModValid_scale0 M φ hc

theorem OAGAtom.isGroupQF_scale0 {n m : ℕ} (M : ℕ) (a : OAGAtom (n + 1) m) :
    (a.scale0 M).isGroupQF = true := by
  cases a <;> simp only [scale0] <;> (try split_ifs) <;>
    simp [OAGForm.isGroupQF, OAGForm.and, OAGForm.not]

theorem OAGForm.isGroupQF_scale0 {n : ℕ} (M : ℕ) :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.isGroupQF = true → (φ.scale0 M).isGroupQF = true
  | _, .atom a, _ => by simp only [scale0]; exact a.isGroupQF_scale0 M
  | _, .falsum, _ => by simp only [scale0, isGroupQF]
  | _, .imp φ ψ, hqf => by
    simp only [scale0, isGroupQF, Bool.and_eq_true] at hqf ⊢
    exact ⟨isGroupQF_scale0 M φ hqf.1, isGroupQF_scale0 M ψ hqf.2⟩
  | _, .exG _, hqf => by simp [isGroupQF] at hqf
  | _, .exS _ φ, hqf => by simp only [scale0, isGroupQF] at hqf ⊢; exact isGroupQF_scale0 M φ hqf
  | _, .exJ φ, hqf => by simp only [scale0, isGroupQF] at hqf ⊢; exact isGroupQF_scale0 M φ hqf

/-- For a `LinTerm (n + 1)` with `t 0 = 1`, extract the `y`-free center `a : LinTerm n`
    such that `t.eval (Fin.cons y xs) = y - a.eval xs`. -/
def LinTerm.centerOfHead1 {n : ℕ} (t : LinTerm (n + 1)) : LinTerm n :=
  t.tail.neg

theorem LinTerm.eval_centerOfHead1 {n : ℕ} (t : LinTerm (n + 1)) (h1 : t 0 = 1)
    (y : G) (xs : Fin n → G) :
    t.eval (Fin.cons y xs) = y - (t.centerOfHead1).eval xs := by
  change t 0 • (Fin.cons y xs : Fin (n + 1) → G) 0 +
      t.tail.eval (fun i => (Fin.cons y xs : Fin (n + 1) → G) i.succ) =
    y - t.tail.neg.eval xs
  simp only [Fin.cons_zero, Fin.cons_succ, h1, one_zsmul, LinTerm.eval_neg]
  abel

/-- For a `LinTerm (n + 1)` with `t 0 = 0`, drop variable `0`. -/
def LinTerm.dropHead {n : ℕ} (t : LinTerm (n + 1)) : LinTerm n :=
  t.tail

theorem LinTerm.eval_dropHead {n : ℕ} (t : LinTerm (n + 1)) (h0 : t 0 = 0)
    (y : G) (xs : Fin n → G) :
    t.eval (Fin.cons y xs) = (t.dropHead).eval xs := by
  change t 0 • (Fin.cons y xs : Fin (n + 1) → G) 0 +
      t.tail.eval (fun i => (Fin.cons y xs : Fin (n + 1) → G) i.succ) =
    t.tail.eval xs
  simp [h0]

/-- Convert a `LinTerm n` to `List ℤ` for decidable equality / deduplication. -/
def LinTerm.toList {n : ℕ} (t : LinTerm n) : List ℤ :=
  (List.finRange n).map t

instance instDecidableEqLinTerm {n : ℕ} : DecidableEq (LinTerm n) :=
  fun a b =>
    if h : a.toList = b.toList then
      isTrue (funext fun i => by
        have := congrArg (fun l => l[i.val]?) h
        simp [LinTerm.toList] at this
        exact this)
    else
      isFalse (fun hab => h (by rw [hab]))

/-- Collect all `y`-centers `a` (for `t 0 = 1`) from an `OAGAtom (n + 1) m`. -/
def OAGAtom.yCenters {n m : ℕ} : OAGAtom (n + 1) m → List (LinTerm n)
  | .eq0 t => if t 0 = 1 then [t.centerOfHead1] else []
  | .lt0 t => if t 0 = 1 then [t.centerOfHead1] else []
  | .congr t _ _ _ _ => if t 0 = 1 then [t.centerOfHead1] else []
  | .congrPlus t _ _ _ => if t 0 = 1 then [t.centerOfHead1] else []
  | .congrPlusMod t _ _ _ _ => if t 0 = 1 then [t.centerOfHead1] else []
  | .discPos t _ _ => if t 0 = 1 then [t.centerOfHead1] else []
  | _ => []

def OAGForm.yCenters {n : ℕ} : ∀ {m : ℕ}, OAGForm (n + 1) m → List (LinTerm n)
  | _, .atom a => a.yCenters
  | _, .falsum => []
  | _, .imp φ ψ => φ.yCenters ++ ψ.yCenters
  | _, .exG _ => []
  | _, .exS _ φ => φ.yCenters
  | _, .exJ φ => φ.yCenters

/-- Collect all `(a, p, e)` congruence queries (`t 0 = 1`, `e ≥ 1`) from an atom / formula. -/
def OAGAtom.yCongrQueries {n m : ℕ} : OAGAtom (n + 1) m → List (LinTerm n × ℕ × ℕ)
  | .congr t _ _ p e => if t 0 = 1 ∧ e ≠ 0 then [(t.centerOfHead1, p, e)] else []
  | .congrPlus t _ p e => if t 0 = 1 ∧ e ≠ 0 then [(t.centerOfHead1, p, e)] else []
  | .congrPlusMod t _ p _ e => if t 0 = 1 ∧ e ≠ 0 then [(t.centerOfHead1, p, e)] else []
  | _ => []

def OAGForm.yCongrQueries {n : ℕ} : ∀ {m : ℕ}, OAGForm (n + 1) m → List (LinTerm n × ℕ × ℕ)
  | _, .atom a => a.yCongrQueries
  | _, .falsum => []
  | _, .imp φ ψ => φ.yCongrQueries ++ ψ.yCongrQueries
  | _, .exG _ => []
  | _, .exS _ φ => φ.yCongrQueries
  | _, .exJ φ => φ.yCongrQueries

/-- Collect all `(a, p, k, e)` `congrPlusMod` queries (`t 0 = 1`, `e ≠ 0`) from an atom / formula. -/
def OAGAtom.yPlusModQueries {n m : ℕ} : OAGAtom (n + 1) m → List (LinTerm n × ℕ × ℕ × ℕ)
  | .congrPlusMod t _ p k e => if t 0 = 1 ∧ e ≠ 0 then [(t.centerOfHead1, p, k, e)] else []
  | _ => []

def OAGForm.yPlusModQueries {n : ℕ} : ∀ {m : ℕ}, OAGForm (n + 1) m → List (LinTerm n × ℕ × ℕ × ℕ)
  | _, .atom a => a.yPlusModQueries
  | _, .falsum => []
  | _, .imp φ ψ => φ.yPlusModQueries ++ ψ.yPlusModQueries
  | _, .exG _ => []
  | _, .exS _ φ => φ.yPlusModQueries
  | _, .exJ φ => φ.yPlusModQueries

/-- Collect max `|k|` in `e = 0` `congr` and `discPos` atoms with `t 0 = 1`. -/
def OAGAtom.yMaxStep {n m : ℕ} : OAGAtom (n + 1) m → ℕ
  | .congr t _ k _ e => if t 0 = 1 ∧ e = 0 then k.natAbs else 0
  | .discPos t _ k => if t 0 = 1 then k.natAbs else 0
  | _ => 0

def OAGForm.yMaxStep {n : ℕ} : ∀ {m : ℕ}, OAGForm (n + 1) m → ℕ
  | _, .atom a => a.yMaxStep
  | _, .falsum => 0
  | _, .imp φ ψ => max φ.yMaxStep ψ.yMaxStep
  | _, .exG _ => 0
  | _, .exS _ φ => φ.yMaxStep
  | _, .exJ φ => φ.yMaxStep

/-- Merge a list of `(p, e)` pairs into a deduplicated list of `(p, max_e)`. -/
def mergePrimeExps : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (p, e) :: tl =>
    let rest := mergePrimeExps tl
    if rest.any (fun pe => pe.1 = p) then
      rest.map fun pe => if pe.1 = p then (p, max pe.2 e) else pe
    else
      (p, e) :: rest

theorem mergePrimeExps_spec (l : List (ℕ × ℕ)) :
    (mergePrimeExps l).Pairwise (fun a b => a.1 ≠ b.1) ∧
    (∀ pe ∈ mergePrimeExps l, ∃ e0, (pe.1, e0) ∈ l ∧ e0 ≤ pe.2) ∧
    (∀ pe ∈ l, ∃ E, (pe.1, E) ∈ mergePrimeExps l ∧ pe.2 ≤ E) ∧
    (∀ pe ∈ mergePrimeExps l, ∀ pe' ∈ l, pe.1 = pe'.1 → pe'.2 ≤ pe.2) ∧
    (∀ pe ∈ mergePrimeExps l, ∃ pe' ∈ l, pe.1 = pe'.1 ∧ pe.2 = pe'.2) := by
  induction l with
  | nil => simp [mergePrimeExps]
  | cons a tl ih =>
    rcases a with ⟨p, e⟩
    rcases ih with ⟨hpw, hex1, hex2, hmax, hval⟩
    unfold mergePrimeExps
    dsimp only
    by_cases hany : (mergePrimeExps tl).any (fun pe => pe.1 = p) = true
    · simp only [hany, ↓reduceIte]
      have hpw' : ((mergePrimeExps tl).map fun pe => if pe.1 = p then (p, max pe.2 e) else pe).Pairwise
          (fun a b => a.1 ≠ b.1) := by
        rw [List.pairwise_map]
        refine hpw.imp fun {x y} hxy => ?_
        split_ifs with hx hy hy <;> simp_all
      refine ⟨hpw', ?_, ?_, ?_, ?_⟩
      · intro pe hpe
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hpe
        obtain ⟨e0, he0, hle⟩ := hex1 x hx
        split_ifs with hxp
        · subst hxp; exact ⟨e0, List.mem_cons_of_mem _ he0, le_trans hle (le_max_left _ _)⟩
        · exact ⟨e0, List.mem_cons_of_mem _ he0, hle⟩
      · intro pe hpe
        rcases List.mem_cons.1 hpe with rfl | htl
        · obtain ⟨x, hx, hxp⟩ := List.any_eq_true.1 hany
          have hxp' : x.1 = p := of_decide_eq_true hxp
          refine ⟨max x.2 e, List.mem_map.2 ⟨x, hx, by simp [hxp']⟩, le_max_right _ _⟩
        · obtain ⟨E, hE, hle⟩ := hex2 pe htl
          by_cases hpep : pe.1 = p
          · refine ⟨max E e, List.mem_map.2 ⟨(pe.1, E), hE, by simp [hpep]⟩, le_trans hle (le_max_left _ _)⟩
          · refine ⟨E, List.mem_map.2 ⟨(pe.1, E), hE, by simp [hpep]⟩, hle⟩
      · intro pe hpe pe' hpe' heq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hpe
        rcases List.mem_cons.1 hpe' with rfl | htl
        · split_ifs at heq ⊢ with hxp
          · exact le_max_right _ _
          · exact absurd heq hxp
        · split_ifs at heq ⊢ with hxp
          · exact le_trans (hmax x hx pe' htl (by omega)) (le_max_left _ _)
          · exact hmax x hx pe' htl heq
      · intro pe hpe
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hpe
        split_ifs with hxp
        · rcases le_total x.2 e with hle | hge
          · rw [max_eq_right hle]; exact ⟨(p, e), List.mem_cons_self, rfl, rfl⟩
          · rw [max_eq_left hge]
            obtain ⟨pe', hpe', h1, h2⟩ := hval x hx
            exact ⟨pe', List.mem_cons_of_mem _ hpe', by omega, h2⟩
        · obtain ⟨pe', hpe', h1, h2⟩ := hval x hx
          exact ⟨pe', List.mem_cons_of_mem _ hpe', h1, h2⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hnot : ∀ x ∈ mergePrimeExps tl, x.1 ≠ p := by
        intro x hx heq
        apply hany
        exact List.any_eq_true.2 ⟨x, hx, decide_eq_true heq⟩
      refine ⟨List.pairwise_cons.2 ⟨fun x hx => (hnot x hx).symm, hpw⟩, ?_, ?_, ?_, ?_⟩
      · intro pe hpe
        rcases List.mem_cons.1 hpe with rfl | htl
        · exact ⟨e, List.mem_cons_self, le_refl e⟩
        · obtain ⟨e0, he0, hle⟩ := hex1 pe htl
          exact ⟨e0, List.mem_cons_of_mem _ he0, hle⟩
      · intro pe hpe
        rcases List.mem_cons.1 hpe with rfl | htl
        · exact ⟨e, List.mem_cons_self, le_refl e⟩
        · obtain ⟨E, hE, hle⟩ := hex2 pe htl
          exact ⟨E, List.mem_cons_of_mem _ hE, hle⟩
      · intro pe hpe pe' hpe' heq
        rcases List.mem_cons.1 hpe with rfl | htl
        · rcases List.mem_cons.1 hpe' with rfl | htl'
          · exact le_refl e
          · exfalso
            obtain ⟨E, hE, _⟩ := hex2 pe' htl'
            exact hnot (pe'.1, E) hE heq.symm
        · rcases List.mem_cons.1 hpe' with rfl | htl'
          · exact absurd heq (hnot pe htl)
          · exact hmax pe htl pe' htl' heq
      · intro pe hpe
        rcases List.mem_cons.1 hpe with rfl | htl
        · exact ⟨(p, e), List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨pe', hpe', h1, h2⟩ := hval pe htl
          exact ⟨pe', List.mem_cons_of_mem _ hpe', h1, h2⟩

end QE3Meta

/-! ## Section 2: `rewriteY` (Eliminating `y` under Nested Spine Quantifiers) -/

section QE3Rewrite

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- For `0 < e`, `0 < k • e ↔ 0 < k`. -/
theorem zsmul_pos_iff_of_pos {e : G} (he : 0 < e) (k : ℤ) : 0 < k • e ↔ 0 < k := by
  constructor
  · intro hk
    by_contra hle; push Not at hle
    have hnonneg : 0 ≤ (-k) • e := zsmul_nonneg (le_of_lt he) (by omega)
    rw [neg_zsmul] at hnonneg
    exact not_lt_of_ge (neg_nonneg.1 hnonneg) hk
  · intro hk; exact zsmul_pos he hk

/-- Two minimal positive steps above `H` differ by an element of `H`. -/
theorem isStep_diff_mem {H : CSub G} {e1 e2 : G} (h1 : IsStep H e1) (h2 : IsStep H e2) :
    e1 - e2 ∈ H := by
  have d1 := h1.2.2 e2 h2.1 h2.2.1
  have d2 := h2.2.2 e1 h1.1 h1.2.1
  rcases d1 with hle1 | hmem1
  · rcases d2 with hle2 | hmem2
    · have heq : e1 = e2 := le_antisymm (sub_nonpos.1 hle1) (sub_nonpos.1 hle2)
      rw [heq, sub_self]; exact H.zero_mem
    · have : -(e2 - e1) ∈ H := H.neg_mem hmem2
      rwa [neg_sub] at this
  · exact hmem1

/-- If `IsStep H e`, then `k • e ∈ H ↔ k = 0`. -/
theorem zsmul_step_mem_iff {H : CSub G} {e : G} (he : IsStep H e) (k : ℤ) :
    k • e ∈ H ↔ k = 0 := by
  constructor
  · intro hmem
    by_contra hk
    have hpos : (1 : ℕ) ≤ k.natAbs := Int.natAbs_pos.2 hk
    have habs_mem : (k.natAbs : ℤ) • e ∈ H := by
      rcases le_total 0 k with h0 | h0
      · rwa [Int.natAbs_of_nonneg h0]
      · have hneg : (-k) • e ∈ H := by rw [neg_zsmul]; exact H.neg_mem hmem
        rwa [Int.ofNat_natAbs_of_nonpos h0]
    have hle : e ≤ (k.natAbs : ℤ) • e := by
      have h1 : (0 : ℤ) ≤ (k.natAbs : ℤ) - 1 := by omega
      have hdiff : 0 ≤ ((k.natAbs : ℤ) - 1) • e := zsmul_nonneg (le_of_lt he.1) h1
      rw [sub_zsmul, one_zsmul] at hdiff
      exact le_of_sub_nonneg (by simpa [sub_eq_add_neg] using hdiff)
    exact he.2.1 (H.convex' (le_of_lt he.1) hle habs_mem)
  · rintro rfl; simp [H.zero_mem]

/-- If `IsStep H e` and `0 < N`, then `k • e ∈ H + N • G ↔ (N : ℤ) ∣ k`. -/
theorem zsmul_step_mem_add_nsmul_iff {H : CSub G} {e : G} (he : IsStep H e) {N : ℕ} (hN : 0 < N)
    (k : ℤ) :
    (∃ h ∈ H, ∃ g : G, k • e = h + N • g) ↔ (N : ℤ) ∣ k := by
  constructor
  · rintro ⟨h, hh, g, hkg⟩
    set r : ℤ := k % (N : ℤ)
    set q : ℤ := k / (N : ℤ)
    have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have hr0 : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hNpos)
    have hrlt : r < (N : ℤ) := Int.emod_lt_of_pos k hNpos
    have hkq : k = (N : ℤ) * q + r := (Int.mul_ediv_add_emod k (N : ℤ)).symm
    set g' : G := g - q • e
    have hrg : r • e = h + N • g' := by
      have h1 : k • e = ((N : ℤ) * q) • e + r • e := by rw [hkq, add_zsmul]
      have h2 : N • g' = N • g - ((N : ℤ) * q) • e := by
        simp only [g', smul_sub]
        congr 1
        rw [mul_zsmul, natCast_zsmul]
      have h3 : r • e = k • e - ((N : ℤ) * q) • e := by rw [h1]; abel
      rw [h3, hkg, h2]; abel
    by_cases hr : r = 0
    · exact Int.dvd_of_emod_eq_zero hr
    · exfalso
      have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hr_not : r • e ∉ H := by rw [zsmul_step_mem_iff he]; exact hr
      have hr_pos : 0 < r • e := zsmul_pos he.1 hrpos
      have hNg'_pos : 0 < N • g' := by
        by_contra hle; push Not at hle
        have hle_h : r • e ≤ h := by
          have : r • e - h = N • g' := by rw [hrg]; abel
          exact sub_nonpos.1 (this.symm ▸ hle)
        exact hr_not (H.convex' (le_of_lt hr_pos) hle_h hh)
      have hg'_pos : 0 < g' := by
        by_contra hle; push Not at hle
        have : N • g' ≤ 0 := nsmul_nonpos hle N
        exact not_lt_of_ge this hNg'_pos
      have hg'_not : g' ∉ H := by
        intro hg'H
        have : N • g' ∈ H := H.nsmul_mem hg'H N
        exact hr_not (hrg ▸ H.add_mem hh this)
      rcases he.2.2 g' hg'_pos hg'_not with hle | hdiff
      · have hleN : (N : ℤ) • (e - g') ≤ 0 := by
          rw [natCast_zsmul]; exact nsmul_nonpos hle N
        have h1 : ((N : ℤ) - r) • e ≤ -h := by
          have hident : ((N : ℤ) - r) • e - (-h) = (N : ℤ) • (e - g') := by
            rw [sub_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hrg]; abel
          exact sub_nonpos.1 (hident ▸ hleN)
        have hstep_le : e ≤ ((N : ℤ) - r) • e := by
          have h1' : (0 : ℤ) ≤ ((N : ℤ) - r) - 1 := by omega
          have := zsmul_nonneg (le_of_lt he.1) h1'
          rw [sub_zsmul, one_zsmul] at this
          exact le_of_sub_nonneg (by simpa [sub_eq_add_neg] using this)
        exact he.2.1 (H.convex' (le_of_lt he.1) (le_trans hstep_le h1) (H.neg_mem hh))
      · have hNdiff : (N : ℤ) • (e - g') ∈ H := by
          rw [natCast_zsmul]; exact H.nsmul_mem hdiff N
        have hNr_mem : ((N : ℤ) - r) • e ∈ H := by
          have hident : ((N : ℤ) - r) • e = (N : ℤ) • (e - g') - h := by
            rw [sub_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hrg]; abel
          rw [hident]; exact H.sub_mem hNdiff hh
        have := (zsmul_step_mem_iff he _).1 hNr_mem
        omega
  · rintro ⟨q, rfl⟩
    refine ⟨0, H.zero_mem, q • e, ?_⟩
    rw [zero_add, ← natCast_zsmul, ← mul_zsmul]

/-- If `IsStep H e` and `H < H'`, then `e ∈ H'`. -/
theorem step_mem_of_lt' {H H' : CSub G} {e : G} (he : IsStep H e) (hlt : H < H') : e ∈ H' := by
  have hne : e ≠ 0 := ne_of_gt he.1
  rw [mem_csub_iff_archLower_lt hne, archLower_eq_of_isStep he]
  exact hlt

/-- If `v - u ∈ H` and `u ∉ H`, then `0 < v ↔ 0 < u`. -/
theorem pos_iff_of_diff_mem {H : CSub G} {v u : G} (hdiff : v - u ∈ H) (hu : u ∉ H) :
    0 < v ↔ 0 < u := by
  constructor
  · intro hv
    by_contra hle; push Not at hle
    have hv_le : v ≤ v - u := by
      have : 0 ≤ -u := neg_nonneg.2 hle
      simpa [sub_eq_add_neg] using add_le_add_left this v
    have hvH : v ∈ H := H.convex' (le_of_lt hv) hv_le hdiff
    have : u = v - (v - u) := by abel
    exact hu (this ▸ H.sub_mem hvH hdiff)
  · intro hu_pos
    by_contra hle; push Not at hle
    have hu_le : u ≤ u - v := by
      have : 0 ≤ -v := neg_nonneg.2 hle
      simpa [sub_eq_add_neg] using add_le_add_left this u
    have hneg : u - v ∈ H := by
      have := H.neg_mem hdiff
      rwa [neg_sub] at this
    exact hu (H.convex' (le_of_lt hu_pos) hu_le hneg)

/-- Mode describing how `v = y - a` behaves for all `e = 0` atoms (`eq0`, `lt0`, `congr ... 0`,
    `congrPlus ... 0`, `discPos`). -/
inductive ZeroMode (n m : ℕ) : Type
  | equivFree (u : LinTerm n) : ZeroMode n m
  | atJumpExact (H0 : SubTerm m) (j : ℤ) : ZeroMode n m
  | atJumpWide (H0 : SubTerm m) (pos : Bool) (K : ℕ) : ZeroMode n m

def ZeroMode.shiftS {n m : ℕ} : ZeroMode n m → ZeroMode n (m + 1)
  | .equivFree u => .equivFree u
  | .atJumpExact H0 j => .atJumpExact H0.shift j
  | .atJumpWide H0 pos K => .atJumpWide H0.shift pos K

/-- Validity of `ZeroMode` for `v : G` under `(xs, Hs)`. -/
def ZeroMode.Holds {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G) (v : G) :
    ZeroMode n m → Prop
  | .equivFree u => u.eval xs ≠ 0 ∧ v - u.eval xs ∈ archLower (u.eval xs)
  | .atJumpExact H0 j =>
      j ≠ 0 ∧ ∃ step0 : G, IsStep (H0.eval Hs) step0 ∧ v - j • step0 ∈ H0.eval Hs
  | .atJumpWide H0 pos K =>
      v ≠ 0 ∧ archLower v = H0.eval Hs ∧ (pos = true ↔ 0 < v) ∧
      ∀ step0 : G, IsStep (H0.eval Hs) step0 → ∀ k : ℤ, k.natAbs ≤ K →
        v - k • step0 ∉ H0.eval Hs ∧ (0 < v - k • step0 ↔ pos = true)

theorem ZeroMode.holds_shiftS {n m : ℕ} (xs : Fin n → G) (H1 : CSub G) (Hs : Fin m → CSub G)
    (v : G) (zm : ZeroMode n m) :
    zm.shiftS.Holds xs (Fin.cons H1 Hs) v ↔ zm.Holds xs Hs v := by
  cases zm <;> simp [ZeroMode.shiftS, ZeroMode.Holds]

/-- Mode describing how `v = y - a` behaves for all `e ≥ 1` atoms at `(a, p, e)`. -/
inductive CongrChoice (m : ℕ) : Type
  | div : CongrChoice m
  | nonDiv (S : SubTerm m) (r : ℕ) (plusBools : List (ℕ × Bool)) : CongrChoice m

def CongrChoice.shiftS {m : ℕ} : CongrChoice m → CongrChoice (m + 1)
  | .div => .div
  | .nonDiv S r pbs => .nonDiv S.shift r pbs

/-- Validity of `CongrChoice` for `(v, p, e)` under `Hs`. -/
def CongrChoice.Holds {m : ℕ} (Hs : Fin m → CSub G) (v : G) (p e : ℕ) : CongrChoice m → Prop
  | .div => ∃ g : G, v = (p ^ e) • g
  | .nonDiv S r pbs =>
      (¬ ∃ h ∈ S.eval Hs, ∃ g : G, v = h + (p ^ e) • g) ∧
      (∀ H' : CSub G, S.eval Hs < H' → ∃ h ∈ H', ∃ g : G, v = h + (p ^ e) • g) ∧
      (IsDiscreteAt (S.eval Hs) →
        1 ≤ r ∧ r < p ^ e ∧
        ∃ step0 : G, IsStep (S.eval Hs) step0 ∧
          ∃ h ∈ S.eval Hs, ∃ g : G, v - (r : ℤ) • step0 = h + (p ^ e) • g) ∧
      (∀ k b, pbs.find? (fun kb => kb.1 == k) = some (k, b) →
        (b = true ↔ ∃ w : G,
          (∀ H' : CSub G, S.eval Hs < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k) • g) ∧
          ∃ g : G, v = w + (p ^ e) • g))

theorem CongrChoice.holds_shiftS {m : ℕ} (H1 : CSub G) (Hs : Fin m → CSub G) (v : G) (p e : ℕ)
    (cc : CongrChoice m) :
    cc.shiftS.Holds (Fin.cons H1 Hs) v p e ↔ cc.Holds Hs v p e := by
  cases cc <;> simp [CongrChoice.shiftS, CongrChoice.Holds]

/-- Configuration passed to `rewriteY` to eliminate `y` (variable `0`) from a scaled formula. -/
structure RewriteCfg (n m : ℕ) where
  zeroMode : LinTerm n → ZeroMode n m
  congrChoice : LinTerm n → ℕ → ℕ → CongrChoice m

def RewriteCfg.shiftS {n m : ℕ} (cfg : RewriteCfg n m) : RewriteCfg n (m + 1) where
  zeroMode a := (cfg.zeroMode a).shiftS
  congrChoice a p e := (cfg.congrChoice a p e).shiftS

/-- Rewrite a single `OAGAtom (n + 1) m` to a `y`-free `OAGForm n m` using `cfg`. -/
def rewriteAtomY {n m : ℕ} (cfg : RewriteCfg n m) : OAGAtom (n + 1) m → OAGForm n m
  | .eq0 t =>
      if t 0 = 0 then .atom (.eq0 t.dropHead)
      else match cfg.zeroMode t.centerOfHead1 with
        | .equivFree u => .atom (.eq0 u)
        | .atJumpExact _ _ => .falsum
        | .atJumpWide _ _ _ => .falsum
  | .lt0 t =>
      if t 0 = 0 then .atom (.lt0 t.dropHead)
      else match cfg.zeroMode t.centerOfHead1 with
        | .equivFree u => .atom (.lt0 u)
        | .atJumpExact _ j => if 0 < j then .tru else .falsum
        | .atJumpWide _ pos _ => if pos then .tru else .falsum
  | .congr t s k p e =>
      if t 0 = 0 then .atom (.congr t.dropHead s k p e)
      else if e = 0 then
        match cfg.zeroMode t.centerOfHead1 with
        | .equivFree u => .atom (.congr u s k p 0)
        | .atJumpExact H0 j =>
            if k = 0 then .atom (.subLt H0 s)
            else if k = j then .atom (.subEq s H0)
            else .falsum
        | .atJumpWide H0 _ _ =>
            if k = 0 then .atom (.subLt H0 s)
            else .falsum
      else
        match cfg.congrChoice t.centerOfHead1 p e with
        | .div =>
            if k = 0 then .tru
            else if ((p ^ e : ℤ) ∣ k) then .atom (.isDisc s)
            else .falsum
        | .nonDiv S r _ =>
            if k = 0 then .atom (.subLt S s)
            else if ((p ^ e : ℤ) ∣ k) then .and (.atom (.isDisc s)) (.atom (.subLt S s))
            else if k % (p ^ e : ℤ) = (r : ℤ) then .and (.atom (.subEq s S)) (.atom (.isDisc S))
            else .falsum
  | .congrPlus t s p e =>
      if t 0 = 0 then .atom (.congrPlus t.dropHead s p e)
      else if e = 0 then
        match cfg.zeroMode t.centerOfHead1 with
        | .equivFree u => .atom (.congrPlus u s p 0)
        | .atJumpExact H0 _ => .or (.atom (.subLt H0 s)) (.atom (.subEq H0 s))
        | .atJumpWide H0 _ _ => .or (.atom (.subLt H0 s)) (.atom (.subEq H0 s))
      else
        match cfg.congrChoice t.centerOfHead1 p e with
        | .div => .tru
        | .nonDiv S _ _ => .or (.atom (.subLt S s)) (.atom (.subEq S s))
  | .congrPlusMod t s p k e =>
      if t 0 = 0 then .atom (.congrPlusMod t.dropHead s p k e)
      else if e = 0 then .tru
      else
        match cfg.congrChoice t.centerOfHead1 p e with
        | .div => .tru
        | .nonDiv S _ pbs =>
            match pbs.find? (fun kb => kb.1 == k) with
            | some (_, true) => .or (.atom (.subLt S s)) (.atom (.subEq S s))
            | _ => .atom (.subLt S s)
  | .discPos t s k =>
      if t 0 = 0 then .atom (.discPos t.dropHead s k)
      else match cfg.zeroMode t.centerOfHead1 with
        | .equivFree u => .atom (.discPos u s k)
        | .atJumpExact H0 j =>
            if k = 0 then
              if 0 < j then .or (.atom (.subLt s H0)) (.atom (.subEq s H0)) else .falsum
            else
              .and (.atom (.isDisc s))
                (.or (if 0 < j then .atom (.subLt s H0) else .falsum)
                  (.or (if k < j then .atom (.subEq s H0) else .falsum)
                    (if k < 0 then .atom (.subLt H0 s) else .falsum)))
        | .atJumpWide H0 pos _ =>
            if k = 0 then
              if pos then .or (.atom (.subLt s H0)) (.atom (.subEq s H0)) else .falsum
            else
              .and (.atom (.isDisc s))
                (.or (if pos then .or (.atom (.subLt s H0)) (.atom (.subEq s H0)) else .falsum)
                  (if k < 0 then .atom (.subLt H0 s) else .falsum))
  | .subLt s1 s2 => .atom (.subLt s1 s2)
  | .subEq s1 s2 => .atom (.subEq s1 s2)
  | .isDisc s => .atom (.isDisc s)
  | .hasDim p s1 s2 r => .atom (.hasDim p s1 s2 r)
  | .hasJumpDim p s r => .atom (.hasJumpDim p s r)
  | .hasQuotDim p s k1 k2 r => .atom (.hasQuotDim p s k1 k2 r)

/-- Rewrite a group-QF `OAGForm (n + 1) m` to a `y`-free `OAGForm n m` using `cfg`. -/
def rewriteY {n : ℕ} : ∀ {m : ℕ}, RewriteCfg n m → OAGForm (n + 1) m → OAGForm n m
  | _, cfg, .atom a => rewriteAtomY cfg a
  | _, _, .falsum => .falsum
  | _, cfg, .imp φ ψ => .imp (rewriteY cfg φ) (rewriteY cfg ψ)
  | _, _, .exG _ => .falsum
  | _, cfg, .exS p φ => .exS p (rewriteY cfg.shiftS φ)
  | _, cfg, .exJ φ => .exJ (rewriteY cfg.shiftS φ)

theorem isGroupQF_rewriteAtomY {n m : ℕ} (cfg : RewriteCfg n m) (a : OAGAtom (n + 1) m) :
    (rewriteAtomY cfg a).isGroupQF = true := by
  cases a with
  | eq0 t =>
    simp only [rewriteAtomY]; split_ifs
    · rfl
    · cases cfg.zeroMode t.centerOfHead1 <;> rfl
  | lt0 t =>
    simp only [rewriteAtomY]; split_ifs
    · rfl
    · cases cfg.zeroMode t.centerOfHead1 with
      | equivFree _ => rfl
      | atJumpExact _ _ => dsimp only; split_ifs <;> simp [OAGForm.isGroupQF, OAGForm.tru]
      | atJumpWide _ pos _ => cases pos <;> simp [OAGForm.isGroupQF, OAGForm.tru]
  | congr t s k p e =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.isGroupQF]
    · simp only [h0, ↓reduceIte]
      by_cases he0 : e = 0
      · simp only [he0, ↓reduceIte]
        cases cfg.zeroMode t.centerOfHead1 <;> dsimp only <;> (try split_ifs) <;> rfl
      · simp only [he0, ↓reduceIte]
        cases cfg.congrChoice t.centerOfHead1 p e <;> dsimp only <;> (try split_ifs) <;>
          simp [OAGForm.isGroupQF, OAGForm.tru, OAGForm.and, OAGForm.not]
  | congrPlus t s p e =>
    simp only [rewriteAtomY]; split_ifs
    · rfl
    · cases cfg.zeroMode t.centerOfHead1 <;>
        simp [OAGForm.isGroupQF, OAGForm.or, OAGForm.not]
    · cases cfg.congrChoice t.centerOfHead1 p e <;>
        simp [OAGForm.isGroupQF, OAGForm.tru, OAGForm.or, OAGForm.not]
  | congrPlusMod t s p k e =>
    simp only [rewriteAtomY]; split_ifs
    · rfl
    · simp [OAGForm.isGroupQF, OAGForm.tru]
    · cases cfg.congrChoice t.centerOfHead1 p e with
      | div => simp [OAGForm.isGroupQF, OAGForm.tru]
      | nonDiv S r pbs =>
        dsimp only
        cases pbs.find? (fun kb => kb.1 == k) with
        | none => rfl
        | some kb => rcases kb with ⟨_, b⟩; cases b <;> simp [OAGForm.isGroupQF, OAGForm.or, OAGForm.not]
  | discPos t s k =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.isGroupQF]
    · simp only [h0, ↓reduceIte]
      cases cfg.zeroMode t.centerOfHead1 with
      | equivFree _ => rfl
      | atJumpExact _ _ =>
        dsimp only
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]; split_ifs <;> simp [OAGForm.isGroupQF, OAGForm.or, OAGForm.not]
        · simp only [hk0, ↓reduceIte, OAGForm.isGroupQF, OAGForm.and, OAGForm.or, OAGForm.not]
          repeat (split_ifs <;> simp [OAGForm.isGroupQF])
      | atJumpWide _ pos _ =>
        cases pos <;> (dsimp only; split_ifs <;> simp [OAGForm.isGroupQF, OAGForm.and, OAGForm.or, OAGForm.not])
  | _ => rfl

theorem isGroupQF_rewriteY {n : ℕ} :
    ∀ {m : ℕ} (cfg : RewriteCfg n m) (φ : OAGForm (n + 1) m),
      (rewriteY cfg φ).isGroupQF = true
  | _, cfg, .atom a => by simp only [rewriteY]; exact isGroupQF_rewriteAtomY cfg a
  | _, _, .falsum => by simp [rewriteY, OAGForm.isGroupQF]
  | _, cfg, .imp φ ψ => by
    simp [rewriteY, OAGForm.isGroupQF, isGroupQF_rewriteY cfg φ, isGroupQF_rewriteY cfg ψ]
  | _, _, .exG _ => by simp [rewriteY, OAGForm.isGroupQF]
  | _, cfg, .exS _ φ => by simp only [rewriteY, OAGForm.isGroupQF]; exact isGroupQF_rewriteY cfg.shiftS φ
  | _, cfg, .exJ φ => by simp only [rewriteY, OAGForm.isGroupQF]; exact isGroupQF_rewriteY cfg.shiftS φ

theorem primesValid_rewriteAtomY {n m : ℕ} (cfg : RewriteCfg n m) (a : OAGAtom (n + 1) m)
    (hp : a.primesValid) : (rewriteAtomY cfg a).primesValid := by
  cases a with
  | eq0 t =>
    simp only [rewriteAtomY]; split_ifs
    · trivial
    · cases cfg.zeroMode t.centerOfHead1 <;> trivial
  | lt0 t =>
    simp only [rewriteAtomY]; split_ifs
    · trivial
    · cases cfg.zeroMode t.centerOfHead1 with
      | equivFree _ => trivial
      | atJumpExact _ _ => dsimp only; split_ifs <;> simp [OAGForm.primesValid, OAGForm.tru]
      | atJumpWide _ pos _ => cases pos <;> simp [OAGForm.primesValid, OAGForm.tru]
  | congr t s k p e =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte]; exact hp
    · simp only [h0, ↓reduceIte]
      by_cases he0 : e = 0
      · simp only [he0, ↓reduceIte]
        cases cfg.zeroMode t.centerOfHead1 <;> dsimp only <;> (try split_ifs) <;>
          simp [OAGForm.primesValid, OAGAtom.primesValid]
      · simp only [he0, ↓reduceIte]
        cases cfg.congrChoice t.centerOfHead1 p e <;> dsimp only <;> (try split_ifs) <;>
          simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.tru, OAGForm.and, OAGForm.not]
  | congrPlus t s p e =>
    simp only [rewriteAtomY]; split_ifs
    · exact hp
    · cases cfg.zeroMode t.centerOfHead1 <;>
        simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.or, OAGForm.not]
    · cases cfg.congrChoice t.centerOfHead1 p e <;>
        simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.tru, OAGForm.or, OAGForm.not]
  | congrPlusMod t s p k e =>
    simp only [rewriteAtomY]; split_ifs
    · exact hp
    · simp [OAGForm.primesValid, OAGForm.tru]
    · cases cfg.congrChoice t.centerOfHead1 p e with
      | div => simp [OAGForm.primesValid, OAGForm.tru]
      | nonDiv S r pbs =>
        dsimp only
        cases pbs.find? (fun kb => kb.1 == k) with
        | none => simp [OAGForm.primesValid, OAGAtom.primesValid]
        | some kb => rcases kb with ⟨_, b⟩; cases b <;> simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.or, OAGForm.not]
  | discPos t s k =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.primesValid, OAGAtom.primesValid]
    · simp only [h0, ↓reduceIte]
      cases cfg.zeroMode t.centerOfHead1 with
      | equivFree _ => trivial
      | atJumpExact _ _ =>
        dsimp only
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]; split_ifs <;>
            simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.or, OAGForm.not]
        · simp only [hk0, ↓reduceIte, OAGForm.primesValid, OAGAtom.primesValid,
            OAGForm.and, OAGForm.or, OAGForm.not]
          repeat (split_ifs <;> simp [OAGForm.primesValid, OAGAtom.primesValid])
      | atJumpWide _ pos _ =>
        cases pos <;> (dsimp only; split_ifs <;>
          simp [OAGForm.primesValid, OAGAtom.primesValid, OAGForm.and, OAGForm.or, OAGForm.not])
  | subLt _ _ => trivial
  | subEq _ _ => trivial
  | isDisc _ => trivial
  | hasDim _ _ _ _ => exact hp
  | hasJumpDim _ _ _ => exact hp
  | hasQuotDim _ _ _ _ _ => exact hp

theorem primesValid_rewriteY {n : ℕ} :
    ∀ {m : ℕ} (cfg : RewriteCfg n m) (φ : OAGForm (n + 1) m),
      φ.primesValid → (rewriteY cfg φ).primesValid
  | _, cfg, .atom a, hp => by simp only [rewriteY]; exact primesValid_rewriteAtomY cfg a hp
  | _, _, .falsum, _ => by simp [rewriteY, OAGForm.primesValid]
  | _, cfg, .imp φ ψ, hp => by
    simp only [rewriteY, OAGForm.primesValid] at hp ⊢
    exact ⟨primesValid_rewriteY cfg φ hp.1, primesValid_rewriteY cfg ψ hp.2⟩
  | _, _, .exG _, _ => by simp [rewriteY, OAGForm.primesValid]
  | _, cfg, .exS _ φ, hp => by
    simp only [rewriteY, OAGForm.primesValid] at hp ⊢
    exact ⟨hp.1, primesValid_rewriteY cfg.shiftS φ hp.2⟩
  | _, cfg, .exJ φ, hp => by
    simp only [rewriteY, OAGForm.primesValid] at hp ⊢
    exact primesValid_rewriteY cfg.shiftS φ hp

theorem congrPlusModValid_rewriteAtomY {n m : ℕ} (cfg : RewriteCfg n m) (a : OAGAtom (n + 1) m)
    (hc : a.congrPlusModValid) : (rewriteAtomY cfg a).congrPlusModValid := by
  cases a with
  | eq0 t =>
    simp only [rewriteAtomY]; split_ifs
    · trivial
    · cases cfg.zeroMode t.centerOfHead1 <;> trivial
  | lt0 t =>
    simp only [rewriteAtomY]; split_ifs
    · trivial
    · cases cfg.zeroMode t.centerOfHead1 with
      | equivFree _ => trivial
      | atJumpExact _ _ => dsimp only; split_ifs <;> simp [OAGForm.congrPlusModValid, OAGForm.tru]
      | atJumpWide _ pos _ => cases pos <;> simp [OAGForm.congrPlusModValid, OAGForm.tru]
  | congr t s k p e =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
    · simp only [h0, ↓reduceIte]
      by_cases he0 : e = 0
      · simp only [he0, ↓reduceIte]
        cases cfg.zeroMode t.centerOfHead1 <;> dsimp only <;> (try split_ifs) <;>
          simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
      · simp only [he0, ↓reduceIte]
        cases cfg.congrChoice t.centerOfHead1 p e <;> dsimp only <;> (try split_ifs) <;>
          simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.tru, OAGForm.and, OAGForm.not]
  | congrPlus t s p e =>
    simp only [rewriteAtomY]; split_ifs
    · trivial
    · cases cfg.zeroMode t.centerOfHead1 <;>
        simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.or, OAGForm.not]
    · cases cfg.congrChoice t.centerOfHead1 p e <;>
        simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.tru, OAGForm.or, OAGForm.not]
  | congrPlusMod t s p k e =>
    simp only [rewriteAtomY]; split_ifs
    · exact hc
    · simp [OAGForm.congrPlusModValid, OAGForm.tru]
    · cases cfg.congrChoice t.centerOfHead1 p e with
      | div => simp [OAGForm.congrPlusModValid, OAGForm.tru]
      | nonDiv S r pbs =>
        dsimp only
        cases pbs.find? (fun kb => kb.1 == k) with
        | none => simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
        | some kb => rcases kb with ⟨_, b⟩; cases b <;> simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.or, OAGForm.not]
  | discPos t s k =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid]
    · simp only [h0, ↓reduceIte]
      cases cfg.zeroMode t.centerOfHead1 with
      | equivFree _ => trivial
      | atJumpExact _ _ =>
        dsimp only
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]; split_ifs <;>
            simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.or, OAGForm.not]
        · simp only [hk0, ↓reduceIte, OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid,
            OAGForm.and, OAGForm.or, OAGForm.not]
          repeat (split_ifs <;> simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid])
      | atJumpWide _ pos _ =>
        cases pos <;> (dsimp only; split_ifs <;>
          simp [OAGForm.congrPlusModValid, OAGAtom.congrPlusModValid, OAGForm.and, OAGForm.or, OAGForm.not])
  | _ => trivial

theorem congrPlusModValid_rewriteY {n : ℕ} :
    ∀ {m : ℕ} (cfg : RewriteCfg n m) (φ : OAGForm (n + 1) m),
      φ.congrPlusModValid → (rewriteY cfg φ).congrPlusModValid
  | _, cfg, .atom a, hc => by simp only [rewriteY]; exact congrPlusModValid_rewriteAtomY cfg a hc
  | _, _, .falsum, _ => by simp [rewriteY, OAGForm.congrPlusModValid]
  | _, cfg, .imp φ ψ, hc => by
    simp only [rewriteY, OAGForm.congrPlusModValid] at hc ⊢
    exact ⟨congrPlusModValid_rewriteY cfg φ hc.1, congrPlusModValid_rewriteY cfg ψ hc.2⟩
  | _, _, .exG _, _ => by simp [rewriteY, OAGForm.congrPlusModValid]
  | _, cfg, .exS _ φ, hc => by
    simp only [rewriteY, OAGForm.congrPlusModValid] at hc ⊢
    exact congrPlusModValid_rewriteY cfg.shiftS φ hc
  | _, cfg, .exJ φ, hc => by
    simp only [rewriteY, OAGForm.congrPlusModValid] at hc ⊢
    exact congrPlusModValid_rewriteY cfg.shiftS φ hc

/-- Semantic validity of `cfg` for `(y, xs, Hs)` on a formula `φ` (with step bound `K`). -/
def RewriteCfg.Holds {n m : ℕ} (cfg : RewriteCfg n m) (K : ℕ) (y : G)
    (xs : Fin n → G) (Hs : Fin m → CSub G) (φ : OAGForm (n + 1) m) : Prop :=
  (∀ c ∈ φ.yCenters, (cfg.zeroMode c).Holds xs Hs (y - c.eval xs) ∧
    ∀ H0 pos K', cfg.zeroMode c = .atJumpWide H0 pos K' → K ≤ K') ∧
  (∀ q ∈ φ.yCongrQueries, (cfg.congrChoice q.1 q.2.1 q.2.2).Holds Hs (y - q.1.eval xs) q.2.1 q.2.2) ∧
  (∀ q ∈ φ.yPlusModQueries, ∀ S r pbs,
    cfg.congrChoice q.1 q.2.1 q.2.2.2 = .nonDiv S r pbs →
    ∃ b, pbs.find? (fun kb => kb.1 == q.2.2.1) = some (q.2.2.1, b))

theorem RewriteCfg.holds_shiftS {n m : ℕ} {cfg : RewriteCfg n m} {K : ℕ} {y : G}
    {xs : Fin n → G} {Hs : Fin m → CSub G} {φ : OAGForm (n + 1) (m + 1)}
    (H1 : CSub G)
    (hZ : ∀ c ∈ φ.yCenters, (cfg.zeroMode c).Holds xs Hs (y - c.eval xs) ∧
      ∀ H0 pos K', cfg.zeroMode c = .atJumpWide H0 pos K' → K ≤ K')
    (hC : ∀ q ∈ φ.yCongrQueries,
      (cfg.congrChoice q.1 q.2.1 q.2.2).Holds Hs (y - q.1.eval xs) q.2.1 q.2.2)
    (hP : ∀ q ∈ φ.yPlusModQueries, ∀ S r pbs,
      cfg.congrChoice q.1 q.2.1 q.2.2.2 = .nonDiv S r pbs →
      ∃ b, pbs.find? (fun kb => kb.1 == q.2.2.1) = some (q.2.2.1, b)) :
    cfg.shiftS.Holds K y xs (Fin.cons H1 Hs) φ := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨h1, h2⟩ := hZ c hc
    refine ⟨(ZeroMode.holds_shiftS xs H1 Hs _ _).2 h1, ?_⟩
    intro H0 pos K' heq
    cases hm : cfg.zeroMode c with
    | equivFree _ => simp [RewriteCfg.shiftS, ZeroMode.shiftS, hm] at heq
    | atJumpExact _ _ => simp [RewriteCfg.shiftS, ZeroMode.shiftS, hm] at heq
    | atJumpWide H0' pos' K'' =>
      simp [RewriteCfg.shiftS, ZeroMode.shiftS, hm] at heq
      rcases heq with ⟨_, _, rfl⟩
      exact h2 H0' pos' K'' hm
  · intro q hq
    exact (CongrChoice.holds_shiftS H1 Hs _ _ _ _).2 (hC q hq)
  · intro q hq S r pbs heq
    cases hc : cfg.congrChoice q.1 q.2.1 q.2.2.2 with
    | div => simp [RewriteCfg.shiftS, CongrChoice.shiftS, hc] at heq
    | nonDiv S' r' pbs' =>
      simp [RewriteCfg.shiftS, CongrChoice.shiftS, hc] at heq
      rcases heq with ⟨_, _, rfl⟩
      exact hP q hq S' r' pbs' hc

/-- Helper: if `v - u ∈ archLower u` and `u ≠ 0`, then `v ∈ H ↔ u ∈ H`. -/
theorem mem_csub_iff_of_diff_mem_archLower {v u : G} (hu : u ≠ 0)
    (hdiff : v - u ∈ archLower u) (H : CSub G) : v ∈ H ↔ u ∈ H := by
  rcases le_or_gt (archLower u) H with hle | hlt
  · have hH : v - u ∈ H := hle _ hdiff
    constructor
    · intro hv
      have heq : u = v - (v - u) := by abel
      rw [heq]; exact H.sub_mem hv hH
    · intro huH
      have heq : v = u + (v - u) := by abel
      rw [heq]; exact H.add_mem huH hH
  · have hu_not : u ∉ H := fun huH =>
      not_lt_of_ge (le_of_lt ((mem_csub_iff_archLower_lt hu H).1 huH)) hlt
    have hv_not : v ∉ H := by
      intro hvH
      have hv_arch : v ∈ archLower u := (le_of_lt hlt) _ hvH
      have heq : v - (v - u) = u := by abel
      have hmem : v - (v - u) ∈ archLower u := (archLower u).sub_mem hv_arch hdiff
      rw [heq] at hmem
      exact not_mem_archLower hu hmem
    simp [hu_not, hv_not]

/-- Main semantic lemma for `rewriteAtomY`. -/
theorem realize_rewriteAtomY {n m : ℕ} (cfg : RewriteCfg n m) (K : ℕ) (y : G)
    (xs : Fin n → G) (Hs : Fin m → CSub G) (a : OAGAtom (n + 1) m)
    (hu : a.headUnit) (hp : a.primesValid) (hc : a.congrPlusModValid)
    (hK : a.yMaxStep ≤ K)
    (hcfg : cfg.Holds K y xs Hs (.atom a)) :
    (rewriteAtomY cfg a).Realize xs Hs ↔ a.Realize (Fin.cons y xs) Hs := by
  rcases hcfg with ⟨hZ, hC, hP⟩
  cases a with
  | eq0 t =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_dropHead t h0]
    · have h1 : t 0 = 1 := hu.resolve_left h0
      have hv : t.eval (Fin.cons y xs) = y - t.centerOfHead1.eval xs :=
        LinTerm.eval_centerOfHead1 t h1 y xs
      have hzm := (hZ t.centerOfHead1 (by simp [OAGForm.yCenters, OAGAtom.yCenters, h1])).1
      simp only [h0, ↓reduceIte]
      cases hm : cfg.zeroMode t.centerOfHead1 with
      | equivFree u =>
        rw [hm] at hzm
        rcases hzm with ⟨hu_ne, hdiff⟩
        simp only [OAGForm.Realize, OAGAtom.Realize, hv]
        have hvne : y - t.centerOfHead1.eval xs ≠ 0 := by
          intro hzero
          rw [hzero, zero_sub] at hdiff
          have := (archLower (u.eval xs)).neg_mem hdiff
          rw [neg_neg] at this
          exact not_mem_archLower hu_ne this
        simp [hu_ne, hvne]
      | atJumpExact H0 j =>
        rw [hm] at hzm
        rcases hzm with ⟨hj, step0, hstep0, hdiff⟩
        have h1 : (y - t.centerOfHead1.eval xs) - j • step0 ∈ H0.eval Hs := hdiff
        have hzero_not : y - t.centerOfHead1.eval xs ≠ 0 := by
          intro hzero
          rw [hzero, zero_sub] at h1
          have := (H0.eval Hs).neg_mem h1
          rw [neg_neg, zsmul_step_mem_iff hstep0] at this
          exact hj this
        simp only [OAGForm.Realize, OAGAtom.Realize, hv, false_iff]
        exact hzero_not
      | atJumpWide H0 pos K' =>
        rw [hm] at hzm
        simp only [OAGForm.Realize, OAGAtom.Realize, hv, false_iff]
        exact hzm.1
  | lt0 t =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_dropHead t h0]
    · have h1 : t 0 = 1 := hu.resolve_left h0
      have hv : t.eval (Fin.cons y xs) = y - t.centerOfHead1.eval xs :=
        LinTerm.eval_centerOfHead1 t h1 y xs
      have hzm := (hZ t.centerOfHead1 (by simp [OAGForm.yCenters, OAGAtom.yCenters, h1])).1
      simp only [h0, ↓reduceIte]
      cases hm : cfg.zeroMode t.centerOfHead1 with
      | equivFree u =>
        rw [hm] at hzm
        simp only [OAGForm.Realize, OAGAtom.Realize, hv]
        exact (pos_iff_of_diff_mem hzm.2 (not_mem_archLower hzm.1)).symm
      | atJumpExact H0 j =>
        rw [hm] at hzm
        rcases hzm with ⟨hj, step0, hstep0, hdiff⟩
        have hj_not : j • step0 ∉ H0.eval Hs := by
          rw [zsmul_step_mem_iff hstep0]; exact hj
        have hpos_iff : 0 < y - t.centerOfHead1.eval xs ↔ 0 < j := by
          rw [pos_iff_of_diff_mem hdiff hj_not, zsmul_pos_iff_of_pos hstep0.1]
        simp only [OAGAtom.Realize, hv, hpos_iff]
        split_ifs with hlt <;> simp [OAGForm.Realize, hlt]
      | atJumpWide H0 pos K' =>
        rw [hm] at hzm
        simp only [OAGAtom.Realize, hv, ← hzm.2.2.1]
        cases pos <;> simp [OAGForm.Realize]
  | congr t s k p e =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_dropHead t h0]
    · have h1 : t 0 = 1 := hu.resolve_left h0
      have hv : t.eval (Fin.cons y xs) = y - t.centerOfHead1.eval xs :=
        LinTerm.eval_centerOfHead1 t h1 y xs
      simp only [h0, ↓reduceIte]
      by_cases he0 : e = 0
      · subst he0
        simp only [↓reduceIte]
        have hzm_pair := hZ t.centerOfHead1 (by simp [OAGForm.yCenters, OAGAtom.yCenters, h1])
        have hzm := hzm_pair.1
        cases hm : cfg.zeroMode t.centerOfHead1 with
        | equivFree u =>
          rw [hm] at hzm
          rcases hzm with ⟨hu_ne, hdiff⟩
          simp only [OAGForm.Realize, OAGAtom.Realize, hv, ↓reduceIte]
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]
            exact (mem_csub_iff_of_diff_mem_archLower hu_ne hdiff (s.eval Hs)).symm
          · simp only [hk0, ↓reduceIte]
            apply exists_congr; intro step
            apply and_congr_right; intro hstep
            rcases le_or_gt (archLower (u.eval xs)) (s.eval Hs) with hle | hlt
            · have hH : (y - t.centerOfHead1.eval xs) - u.eval xs ∈ s.eval Hs := hle _ hdiff
              constructor
              · intro hu_mem
                have : (y - t.centerOfHead1.eval xs) - k • step =
                    (u.eval xs - k • step) + ((y - t.centerOfHead1.eval xs) - u.eval xs) := by abel
                rw [this]; exact (s.eval Hs).add_mem hu_mem hH
              · intro hv_mem
                have : u.eval xs - k • step =
                    ((y - t.centerOfHead1.eval xs) - k • step) - ((y - t.centerOfHead1.eval xs) - u.eval xs) := by abel
                rw [this]; exact (s.eval Hs).sub_mem hv_mem hH
            · have hstep_in : k • step ∈ archLower (u.eval xs) :=
                (archLower (u.eval xs)).zsmul_mem (step_mem_of_lt' hstep hlt) k
              have hu_not : u.eval xs - k • step ∉ s.eval Hs := by
                intro hmem
                have heq : (u.eval xs - k • step) + k • step = u.eval xs := by abel
                have hmem' : (u.eval xs - k • step) + k • step ∈ archLower (u.eval xs) :=
                  (archLower (u.eval xs)).add_mem ((le_of_lt hlt) _ hmem) hstep_in
                rw [heq] at hmem'
                exact not_mem_archLower hu_ne hmem'
              have hv_not : (y - t.centerOfHead1.eval xs) - k • step ∉ s.eval Hs := by
                intro hmem
                have heq : ((y - t.centerOfHead1.eval xs) - k • step) + k • step -
                    ((y - t.centerOfHead1.eval xs) - u.eval xs) = u.eval xs := by abel
                have hmem' : ((y - t.centerOfHead1.eval xs) - k • step) + k • step -
                    ((y - t.centerOfHead1.eval xs) - u.eval xs) ∈ archLower (u.eval xs) :=
                  (archLower (u.eval xs)).sub_mem
                    ((archLower (u.eval xs)).add_mem ((le_of_lt hlt) _ hmem) hstep_in) hdiff
                rw [heq] at hmem'
                exact not_mem_archLower hu_ne hmem'
              simp [hu_not, hv_not]
        | atJumpExact H0 j =>
          rw [hm] at hzm
          rcases hzm with ⟨hj, step0, hstep0, hdiff⟩
          have hv_ne : y - t.centerOfHead1.eval xs ≠ 0 := by
            intro hzero; rw [hzero, zero_sub] at hdiff
            have := (H0.eval Hs).neg_mem hdiff
            rw [neg_neg, zsmul_step_mem_iff hstep0] at this; exact hj this
          have hv_arch : archLower (y - t.centerOfHead1.eval xs) = H0.eval Hs :=
            (eq_archLower_of_step_congr0 hj ⟨step0, hstep0, hdiff⟩).2.symm
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize, hv]
            rw [mem_csub_iff_archLower_lt hv_ne, hv_arch]
          · simp only [hk0, ↓reduceIte, OAGAtom.Realize, hv]
            by_cases hkj : k = j
            · subst hkj
              simp only [↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
              constructor
              · intro heq; rw [heq]; exact ⟨step0, hstep0, hdiff⟩
              · rintro ⟨step, hstep, hmem⟩
                rw [(eq_archLower_of_step_congr0 hk0 ⟨step, hstep, hmem⟩).2, hv_arch]
            · simp only [hkj, ↓reduceIte, OAGForm.Realize, false_iff]
              rintro ⟨step, hstep, hmem⟩
              have heqH : s.eval Hs = H0.eval Hs := by
                rw [(eq_archLower_of_step_congr0 hk0 ⟨step, hstep, hmem⟩).2, hv_arch]
              rw [heqH] at hstep hmem
              have hstep_diff : step - step0 ∈ H0.eval Hs := isStep_diff_mem hstep hstep0
              have hjk : (j - k) • step0 ∈ H0.eval Hs := by
                have : (j - k) • step0 =
                    ((y - t.centerOfHead1.eval xs) - k • step) -
                    ((y - t.centerOfHead1.eval xs) - j • step0) +
                    k • (step - step0) := by rw [sub_zsmul, zsmul_sub]; abel
                rw [this]
                exact (H0.eval Hs).add_mem ((H0.eval Hs).sub_mem hmem hdiff) ((H0.eval Hs).zsmul_mem hstep_diff k)
              have := (zsmul_step_mem_iff hstep0 _).1 hjk
              exact hkj (by omega)
        | atJumpWide H0 pos K' =>
          rw [hm] at hzm
          rcases hzm with ⟨hv_ne, hv_arch, _, hwide⟩
          have hKK' : K ≤ K' := hzm_pair.2 H0 pos K' hm
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize, hv]
            rw [mem_csub_iff_archLower_lt hv_ne, hv_arch]
          · simp only [hk0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize, hv, false_iff]
            rintro ⟨step, hstep, hmem⟩
            have heqH : s.eval Hs = H0.eval Hs := by
              rw [(eq_archLower_of_step_congr0 hk0 ⟨step, hstep, hmem⟩).2, hv_arch]
            rw [heqH] at hstep hmem
            have hk_le : k.natAbs ≤ K' := le_trans (by simpa [OAGAtom.yMaxStep, h1] using hK) hKK'
            exact (hwide step hstep k hk_le).1 hmem
      · simp only [he0, ↓reduceIte]
        have hp_prime : Nat.Prime p := hp he0
        have hpe_pos : 0 < p ^ e := pow_pos hp_prime.pos e
        have hcc := hC (t.centerOfHead1, p, e) (by simp [OAGForm.yCongrQueries, OAGAtom.yCongrQueries, h1, he0])
        dsimp only at hcc
        cases hc_m : cfg.congrChoice t.centerOfHead1 p e with
        | div =>
          rw [hc_m] at hcc
          rcases hcc with ⟨g0, hg0⟩
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, OAGForm.realize_tru, OAGAtom.Realize, hv, he0, true_iff]
            exact ⟨0, (s.eval Hs).zero_mem, g0, by rw [zero_add, hg0]⟩
          · simp only [hk0, ↓reduceIte, OAGAtom.Realize, hv, he0]
            by_cases hdvd : (p ^ e : ℤ) ∣ k
            · simp only [hdvd, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
              constructor
              · rintro ⟨step, hstep⟩
                rcases hdvd with ⟨q, hq⟩
                refine ⟨step, hstep, 0, (s.eval Hs).zero_mem, g0 - q • step, ?_⟩
                have hqs : (p ^ e) • (q • step) = k • step := by
                  rw [hq, mul_zsmul, ← Nat.cast_pow, natCast_zsmul]
                rw [zero_add, smul_sub, ← hg0, hqs]
              · rintro ⟨step, hstep, _⟩; exact ⟨step, hstep⟩
            · simp only [hdvd, ↓reduceIte, OAGForm.Realize, false_iff]
              rintro ⟨step, hstep, h, hh, g, heq⟩
              apply hdvd
              rw [← Nat.cast_pow, ← zsmul_step_mem_add_nsmul_iff hstep hpe_pos]
              refine ⟨-h, (s.eval Hs).neg_mem hh, g0 - g, ?_⟩
              have hk_eq : k • step = (y - t.centerOfHead1.eval xs) - ((y - t.centerOfHead1.eval xs) - k • step) := by abel
              rw [hk_eq, heq, hg0, smul_sub]; abel
        | nonDiv S r pbs =>
          rw [hc_m] at hcc
          rcases hcc with ⟨hnot, hgt, hdisc, _⟩
          have hmem_iff : (∃ h ∈ s.eval Hs, ∃ g : G, y - t.centerOfHead1.eval xs = h + (p ^ e) • g) ↔
              S.eval Hs < s.eval Hs := by
            constructor
            · rintro ⟨h, hh, g, heq⟩
              by_contra hle; push Not at hle
              exact hnot ⟨h, hle _ hh, g, heq⟩
            · exact hgt (s.eval Hs)
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize, hv, he0]
            exact hmem_iff.symm
          · simp only [hk0, ↓reduceIte, OAGAtom.Realize, hv, he0]
            by_cases hdvd : (p ^ e : ℤ) ∣ k
            · simp only [hdvd, ↓reduceIte, OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize]
              rcases hdvd with ⟨q, hq⟩
              constructor
              · rintro ⟨⟨step, hstep⟩, hlt⟩
                obtain ⟨h, hh, g, heq⟩ := hgt (s.eval Hs) hlt
                refine ⟨step, hstep, h, hh, g - q • step, ?_⟩
                have hqs : (p ^ e) • (q • step) = k • step := by
                  rw [hq, mul_zsmul, ← Nat.cast_pow, natCast_zsmul]
                rw [smul_sub, hqs, heq]; abel
              · rintro ⟨step, hstep, h, hh, g, heq⟩
                refine ⟨⟨step, hstep⟩, hmem_iff.1 ⟨h, hh, g + q • step, ?_⟩⟩
                have hqs : (p ^ e) • (q • step) = k • step := by
                  rw [hq, mul_zsmul, ← Nat.cast_pow, natCast_zsmul]
                have : y - t.centerOfHead1.eval xs = ((y - t.centerOfHead1.eval xs) - k • step) + k • step := by abel
                rw [this, heq, smul_add, hqs]; abel
            · simp only [hdvd, ↓reduceIte]
              by_cases hmod : k % (p ^ e : ℤ) = (r : ℤ)
              · simp only [hmod, ↓reduceIte, OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize]
                constructor
                · rintro ⟨heqH, hdS⟩
                  rw [heqH]
                  obtain ⟨_, _, step0, hstep0, h, hh, g, heq⟩ := hdisc hdS
                  have hdvd_kr : (p ^ e : ℤ) ∣ (k - (r : ℤ)) := by
                    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod]
                    have hpe_pos' : (0 : ℤ) < (p ^ e : ℤ) := by exact_mod_cast hpe_pos
                    have hr_lt : (r : ℤ) < (p ^ e : ℤ) := by
                      have := (hdisc hdS).2.1; exact_mod_cast this
                    have hr_mod : (r : ℤ) % (p ^ e : ℤ) = (r : ℤ) :=
                      Int.emod_eq_of_lt (Int.natCast_nonneg r) hr_lt
                    rw [hr_mod, sub_self, Int.zero_emod]
                  rcases hdvd_kr with ⟨q, hq⟩
                  refine ⟨step0, hstep0, h, hh, g - q • step0, ?_⟩
                  have hqs : (p ^ e) • (q • step0) = (k - (r : ℤ)) • step0 := by
                    rw [hq, mul_zsmul, ← Nat.cast_pow, natCast_zsmul]
                  have hsub : (y - t.centerOfHead1.eval xs) - k • step0 =
                      ((y - t.centerOfHead1.eval xs) - (r : ℤ) • step0) - (k - (r : ℤ)) • step0 := by
                    rw [sub_zsmul]; abel
                  rw [hsub, heq, smul_sub, hqs]; abel
                · rintro ⟨step, hstep, h, hh, g, heq⟩
                  have heqH : s.eval Hs = S.eval Hs := by
                    rcases lt_trichotomy (s.eval Hs) (S.eval Hs) with hlt | heqS | hgtS
                    · exfalso
                      have hstepS : step ∈ S.eval Hs := step_mem_of_lt' hstep hlt
                      apply hnot
                      refine ⟨h + k • step, (S.eval Hs).add_mem ((le_of_lt hlt) _ hh) ((S.eval Hs).zsmul_mem hstepS k), g, ?_⟩
                      have : y - t.centerOfHead1.eval xs = ((y - t.centerOfHead1.eval xs) - k • step) + k • step := by abel
                      rw [this, heq]; abel
                    · exact heqS
                    · exfalso
                      obtain ⟨h', hh', g', heq'⟩ := hgt (s.eval Hs) hgtS
                      apply hdvd
                      rw [← Nat.cast_pow, ← zsmul_step_mem_add_nsmul_iff hstep hpe_pos]
                      refine ⟨h' - h, (s.eval Hs).sub_mem hh' hh, g' - g, ?_⟩
                      have hk_eq : k • step = (y - t.centerOfHead1.eval xs) - ((y - t.centerOfHead1.eval xs) - k • step) := by abel
                      rw [hk_eq, heq, heq', smul_sub]; abel
                  exact ⟨heqH, heqH ▸ ⟨step, hstep⟩⟩
              · simp only [hmod, ↓reduceIte, OAGForm.Realize, false_iff]
                rintro ⟨step, hstep, h, hh, g, heq⟩
                have heqH : s.eval Hs = S.eval Hs := by
                  rcases lt_trichotomy (s.eval Hs) (S.eval Hs) with hlt | heqS | hgtS
                  · exfalso
                    have hstepS : step ∈ S.eval Hs := step_mem_of_lt' hstep hlt
                    apply hnot
                    refine ⟨h + k • step, (S.eval Hs).add_mem ((le_of_lt hlt) _ hh) ((S.eval Hs).zsmul_mem hstepS k), g, ?_⟩
                    have : y - t.centerOfHead1.eval xs = ((y - t.centerOfHead1.eval xs) - k • step) + k • step := by abel
                    rw [this, heq]; abel
                  · exact heqS
                  · exfalso
                    obtain ⟨h', hh', g', heq'⟩ := hgt (s.eval Hs) hgtS
                    apply hdvd
                    rw [← Nat.cast_pow, ← zsmul_step_mem_add_nsmul_iff hstep hpe_pos]
                    refine ⟨h' - h, (s.eval Hs).sub_mem hh' hh, g' - g, ?_⟩
                    have hk_eq : k • step = (y - t.centerOfHead1.eval xs) - ((y - t.centerOfHead1.eval xs) - k • step) := by abel
                    rw [hk_eq, heq, heq', smul_sub]; abel
                rw [heqH] at hstep hh
                obtain ⟨_, hr_lt, step0, hstep0, h0', hh0', g0', heq0'⟩ := hdisc ⟨step, hstep⟩
                have hstep_diff : step - step0 ∈ S.eval Hs := isStep_diff_mem hstep hstep0
                have hdvd_kr : (p ^ e : ℤ) ∣ (k - (r : ℤ)) := by
                  rw [← Nat.cast_pow, ← zsmul_step_mem_add_nsmul_iff hstep0 hpe_pos]
                  refine ⟨h0' - h - k • (step - step0),
                    (S.eval Hs).sub_mem ((S.eval Hs).sub_mem hh0' hh) ((S.eval Hs).zsmul_mem hstep_diff k),
                    g0' - g, ?_⟩
                  have hkr : (k - (r : ℤ)) • step0 =
                      ((y - t.centerOfHead1.eval xs) - (r : ℤ) • step0) -
                      ((y - t.centerOfHead1.eval xs) - k • step) - k • (step - step0) := by
                    rw [sub_zsmul, zsmul_sub]; abel
                  rw [hkr, heq, heq0', smul_sub (p ^ e)]; abel
                apply hmod
                have hr_lt' : (r : ℤ) < (p ^ e : ℤ) := by exact_mod_cast hr_lt
                rcases hdvd_kr with ⟨q, hq⟩
                have hk_eq : k = (r : ℤ) + (p ^ e : ℤ) * q := by linarith
                rw [hk_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg r) hr_lt']
  | congrPlus t s p e =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_dropHead t h0]
    · have h1 : t 0 = 1 := hu.resolve_left h0
      have hv : t.eval (Fin.cons y xs) = y - t.centerOfHead1.eval xs :=
        LinTerm.eval_centerOfHead1 t h1 y xs
      simp only [h0, ↓reduceIte]
      by_cases he0 : e = 0
      · subst he0
        simp only [↓reduceIte]
        have hzm := (hZ t.centerOfHead1 (by simp [OAGForm.yCenters, OAGAtom.yCenters, h1])).1
        cases hm : cfg.zeroMode t.centerOfHead1 with
        | equivFree u =>
          rw [hm] at hzm
          simp only [OAGForm.Realize, OAGAtom.Realize, hv, ↓reduceIte]
          apply forall_congr'; intro H'
          apply imp_congr_right; intro _
          exact (mem_csub_iff_of_diff_mem_archLower hzm.1 hzm.2 H').symm
        | atJumpExact H0 j =>
          rw [hm] at hzm
          rcases hzm with ⟨hj, step0, hstep0, hdiff⟩
          have hv_ne : y - t.centerOfHead1.eval xs ≠ 0 := by
            intro hzero; rw [hzero, zero_sub] at hdiff
            have := (H0.eval Hs).neg_mem hdiff
            rw [neg_neg, zsmul_step_mem_iff hstep0] at this; exact hj this
          have hv_arch : archLower (y - t.centerOfHead1.eval xs) = H0.eval Hs :=
            (eq_archLower_of_step_congr0 hj ⟨step0, hstep0, hdiff⟩).2.symm
          simp only [OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize, hv, ↓reduceIte]
          constructor
          · intro hle H' hlt
            rw [mem_csub_iff_archLower_lt hv_ne, hv_arch]
            rcases hle with h | h
            · exact lt_trans h hlt
            · exact h ▸ hlt
          · intro hall
            rcases lt_or_ge (s.eval Hs) (H0.eval Hs) with hlt | hge
            · exfalso
              have := hall (H0.eval Hs) hlt
              rw [mem_csub_iff_archLower_lt hv_ne, hv_arch] at this
              exact lt_irrefl _ this
            · exact lt_or_eq_of_le hge
        | atJumpWide H0 pos K' =>
          rw [hm] at hzm
          rcases hzm with ⟨hv_ne, hv_arch, _, _⟩
          simp only [OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize, hv, ↓reduceIte]
          constructor
          · intro hle H' hlt
            rw [mem_csub_iff_archLower_lt hv_ne, hv_arch]
            rcases hle with h | h
            · exact lt_trans h hlt
            · exact h ▸ hlt
          · intro hall
            rcases lt_or_ge (s.eval Hs) (H0.eval Hs) with hlt | hge
            · exfalso
              have := hall (H0.eval Hs) hlt
              rw [mem_csub_iff_archLower_lt hv_ne, hv_arch] at this
              exact lt_irrefl _ this
            · exact lt_or_eq_of_le hge
      · simp only [he0, ↓reduceIte]
        have hcc := hC (t.centerOfHead1, p, e) (by simp [OAGForm.yCongrQueries, OAGAtom.yCongrQueries, h1, he0])
        dsimp only at hcc
        cases hc_m : cfg.congrChoice t.centerOfHead1 p e with
        | div =>
          rw [hc_m] at hcc
          rcases hcc with ⟨g0, hg0⟩
          simp only [OAGForm.realize_tru, OAGAtom.Realize, hv, he0, ↓reduceIte, true_iff]
          intro H' _
          exact ⟨0, H'.zero_mem, g0, by rw [zero_add, hg0]⟩
        | nonDiv S r pbs =>
          rw [hc_m] at hcc
          rcases hcc with ⟨hnot, hgt, _, _⟩
          simp only [OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize, hv, he0, ↓reduceIte]
          constructor
          · intro hle H' hlt
            apply hgt H'
            rcases hle with h | h
            · exact lt_trans h hlt
            · exact h ▸ hlt
          · intro hall
            rcases lt_or_ge (s.eval Hs) (S.eval Hs) with hlt | hge
            · exact absurd (hall (S.eval Hs) hlt) hnot
            · exact lt_or_eq_of_le hge
  | congrPlusMod t s p k e =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_dropHead t h0]
    · have h1 : t 0 = 1 := hu.resolve_left h0
      have hv : t.eval (Fin.cons y xs) = y - t.centerOfHead1.eval xs :=
        LinTerm.eval_centerOfHead1 t h1 y xs
      simp only [h0, ↓reduceIte]
      by_cases he0 : e = 0
      · simp [he0, OAGForm.realize_tru, OAGAtom.Realize]
      · simp only [he0, ↓reduceIte]
        have hek : e ≤ k := hc he0
        have hk0 : k ≠ 0 := by omega
        have hcc := hC (t.centerOfHead1, p, e) (by simp [OAGForm.yCongrQueries, OAGAtom.yCongrQueries, h1, he0])
        dsimp only at hcc
        cases hc_m : cfg.congrChoice t.centerOfHead1 p e with
        | div =>
          rw [hc_m] at hcc
          rcases hcc with ⟨g0, hg0⟩
          simp only [OAGForm.realize_tru, OAGAtom.Realize, hv, he0, hk0, ↓reduceIte, true_iff]
          refine ⟨0, fun H' _ => ⟨0, H'.zero_mem, 0, by simp⟩, g0, by rw [zero_add, hg0]⟩
        | nonDiv S r pbs =>
          rw [hc_m] at hcc
          rcases hcc with ⟨hnot, hgt, _, hpbs⟩
          obtain ⟨b, hb⟩ := hP (t.centerOfHead1, p, k, e)
            (by simp [OAGForm.yPlusModQueries, OAGAtom.yPlusModQueries, h1, he0]) S r pbs hc_m
          dsimp only at hb
          have hb_iff := hpbs k b hb
          dsimp only
          rw [hb]
          have hgt_case : S.eval Hs < s.eval Hs →
              ∃ w : G, (∀ H' : CSub G, s.eval Hs < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k) • g) ∧
                ∃ g : G, y - t.centerOfHead1.eval xs = w + (p ^ e) • g := by
            intro hlt
            obtain ⟨h, hh, g, heq⟩ := hgt (s.eval Hs) hlt
            exact ⟨h, fun H' hH' => ⟨h, (le_of_lt hH') _ hh, 0, by simp⟩, g, heq⟩
          have hlt_case : s.eval Hs < S.eval Hs →
              ¬ ∃ w : G, (∀ H' : CSub G, s.eval Hs < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k) • g) ∧
                ∃ g : G, y - t.centerOfHead1.eval xs = w + (p ^ e) • g := by
            intro hlt ⟨w, hw, g, heq⟩
            obtain ⟨h, hh, g', hwg⟩ := hw (S.eval Hs) hlt
            apply hnot
            refine ⟨h, hh, (p ^ (k - e)) • g' + g, ?_⟩
            have hpow : (p ^ e) • ((p ^ (k - e)) • g') = (p ^ k) • g' := by
              rw [← mul_nsmul', ← pow_add, Nat.add_sub_of_le hek]
            rw [heq, hwg, smul_add, hpow]; abel
          cases b
          · simp only [OAGForm.Realize, OAGAtom.Realize, hv, he0, hk0, ↓reduceIte]
            constructor
            · exact hgt_case
            · intro hex
              rcases lt_trichotomy (s.eval Hs) (S.eval Hs) with hlt | heqS | hgtS
              · exact absurd hex (hlt_case hlt)
              · rw [heqS] at hex
                exact absurd (hb_iff.2 hex) Bool.false_ne_true
              · exact hgtS
          · simp only [OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize, hv, he0, hk0, ↓reduceIte]
            constructor
            · rintro (hlt | heqS)
              · exact hgt_case hlt
              · rw [← heqS]; exact hb_iff.1 rfl
            · intro hex
              rcases lt_trichotomy (s.eval Hs) (S.eval Hs) with hlt | heqS | hgtS
              · exact absurd hex (hlt_case hlt)
              · right; exact heqS.symm
              · left; exact hgtS
  | discPos t s k =>
    simp only [rewriteAtomY]
    by_cases h0 : t 0 = 0
    · simp [h0, OAGForm.Realize, OAGAtom.Realize, LinTerm.eval_dropHead t h0]
    · have h1 : t 0 = 1 := hu.resolve_left h0
      have hv : t.eval (Fin.cons y xs) = y - t.centerOfHead1.eval xs :=
        LinTerm.eval_centerOfHead1 t h1 y xs
      have hzm_pair := hZ t.centerOfHead1 (by simp [OAGForm.yCenters, OAGAtom.yCenters, h1])
      have hzm := hzm_pair.1
      simp only [h0, ↓reduceIte]
      cases hm : cfg.zeroMode t.centerOfHead1 with
      | equivFree u =>
        rw [hm] at hzm
        rcases hzm with ⟨hu_ne, hdiff⟩
        simp only [OAGForm.Realize, OAGAtom.Realize, hv]
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]
          have hmem := mem_csub_iff_of_diff_mem_archLower hu_ne hdiff (s.eval Hs)
          have hpos := pos_iff_of_diff_mem hdiff (not_mem_archLower hu_ne)
          tauto
        · simp only [hk0, ↓reduceIte]
          apply exists_congr; intro step
          apply and_congr_right; intro hstep
          rcases le_or_gt (archLower (u.eval xs)) (s.eval Hs) with hle | hlt
          · have hH : (y - t.centerOfHead1.eval xs) - u.eval xs ∈ s.eval Hs := hle _ hdiff
            have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (u.eval xs - k • step) ∈ s.eval Hs := by
              have : ((y - t.centerOfHead1.eval xs) - k • step) - (u.eval xs - k • step) =
                  (y - t.centerOfHead1.eval xs) - u.eval xs := by abel
              rwa [this]
            have hmem : (y - t.centerOfHead1.eval xs) - k • step ∈ s.eval Hs ↔ u.eval xs - k • step ∈ s.eval Hs := by
              constructor
              · intro hv_m
                have : u.eval xs - k • step = ((y - t.centerOfHead1.eval xs) - k • step) -
                    (((y - t.centerOfHead1.eval xs) - k • step) - (u.eval xs - k • step)) := by abel
                rw [this]; exact (s.eval Hs).sub_mem hv_m hdiff'
              · intro hu_m
                have : (y - t.centerOfHead1.eval xs) - k • step = (u.eval xs - k • step) +
                    (((y - t.centerOfHead1.eval xs) - k • step) - (u.eval xs - k • step)) := by abel
                rw [this]; exact (s.eval Hs).add_mem hu_m hdiff'
            constructor
            · rintro ⟨hu_pos, hu_not⟩
              exact ⟨(pos_iff_of_diff_mem hdiff' hu_not).2 hu_pos, fun h => hu_not (hmem.1 h)⟩
            · rintro ⟨hv_pos, hv_not⟩
              have hu_not : u.eval xs - k • step ∉ s.eval Hs := fun h => hv_not (hmem.2 h)
              exact ⟨(pos_iff_of_diff_mem hdiff' hu_not).1 hv_pos, hu_not⟩
          · have hstep_in : k • step ∈ archLower (u.eval xs) :=
              (archLower (u.eval xs)).zsmul_mem (step_mem_of_lt' hstep hlt) k
            have hu_not_arch : u.eval xs - k • step ∉ archLower (u.eval xs) := by
              intro hmem
              have heq : (u.eval xs - k • step) + k • step = u.eval xs := by abel
              have hmem' : (u.eval xs - k • step) + k • step ∈ archLower (u.eval xs) :=
                (archLower (u.eval xs)).add_mem hmem hstep_in
              rw [heq] at hmem'
              exact not_mem_archLower hu_ne hmem'
            have hv_not_arch : (y - t.centerOfHead1.eval xs) - k • step ∉ archLower (u.eval xs) := by
              intro hmem
              have heq : u.eval xs - k • step = ((y - t.centerOfHead1.eval xs) - k • step) -
                  ((y - t.centerOfHead1.eval xs) - u.eval xs) := by abel
              exact hu_not_arch (by rw [heq]; exact (archLower (u.eval xs)).sub_mem hmem hdiff)
            have hu_not : u.eval xs - k • step ∉ s.eval Hs := fun h => hu_not_arch ((le_of_lt hlt) _ h)
            have hv_not : (y - t.centerOfHead1.eval xs) - k • step ∉ s.eval Hs := fun h => hv_not_arch ((le_of_lt hlt) _ h)
            have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (u.eval xs - k • step) ∈ archLower (u.eval xs) := by
              have : ((y - t.centerOfHead1.eval xs) - k • step) - (u.eval xs - k • step) =
                  (y - t.centerOfHead1.eval xs) - u.eval xs := by abel
              rwa [this]
            have hpos := pos_iff_of_diff_mem hdiff' hu_not_arch
            simp [hu_not, hv_not, hpos]
      | atJumpExact H0 j =>
        rw [hm] at hzm
        rcases hzm with ⟨hj, step0, hstep0, hdiff⟩
        have hv_ne : y - t.centerOfHead1.eval xs ≠ 0 := by
          intro hzero; rw [hzero, zero_sub] at hdiff
          have := (H0.eval Hs).neg_mem hdiff
          rw [neg_neg, zsmul_step_mem_iff hstep0] at this; exact hj this
        have hv_arch : archLower (y - t.centerOfHead1.eval xs) = H0.eval Hs :=
          (eq_archLower_of_step_congr0 hj ⟨step0, hstep0, hdiff⟩).2.symm
        have hj_not : j • step0 ∉ H0.eval Hs := by
          rw [zsmul_step_mem_iff hstep0]; exact hj
        have hv_pos_iff : 0 < y - t.centerOfHead1.eval xs ↔ 0 < j := by
          rw [pos_iff_of_diff_mem hdiff hj_not, zsmul_pos_iff_of_pos hstep0.1]
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte, OAGAtom.Realize, hv]
          have hnot_mem : y - t.centerOfHead1.eval xs ∉ s.eval Hs ↔ s.eval Hs ≤ H0.eval Hs := by
            rw [mem_csub_iff_archLower_lt hv_ne, hv_arch, not_lt]
          rw [hv_pos_iff, hnot_mem]
          split_ifs with hlt
          · simp [OAGForm.Realize, OAGAtom.Realize, hlt, le_iff_lt_or_eq]
          · simp [OAGForm.Realize, hlt]
        · simp only [hk0, ↓reduceIte, OAGForm.realize_and, OAGForm.realize_or, OAGAtom.Realize, hv]
          constructor
          · rintro ⟨⟨step, hstep⟩, hdisj⟩
            refine ⟨step, hstep, ?_⟩
            rcases hdisj with h1' | h2' | h3'
            · split_ifs at h1' with hjpos
              · simp only [OAGForm.Realize, OAGAtom.Realize] at h1'
                have hstep_in : k • step ∈ H0.eval Hs :=
                  (H0.eval Hs).zsmul_mem (step_mem_of_lt' hstep h1') k
                have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - j • step0 ∈ H0.eval Hs := by
                  have : ((y - t.centerOfHead1.eval xs) - k • step) - j • step0 =
                      ((y - t.centerOfHead1.eval xs) - j • step0) - k • step := by abel
                  rw [this]; exact (H0.eval Hs).sub_mem hdiff hstep_in
                have hnotH0 : (y - t.centerOfHead1.eval xs) - k • step ∉ H0.eval Hs := by
                  intro hmem
                  have : j • step0 = ((y - t.centerOfHead1.eval xs) - k • step) -
                      (((y - t.centerOfHead1.eval xs) - k • step) - j • step0) := by abel
                  exact hj_not (this ▸ (H0.eval Hs).sub_mem hmem hdiff')
                exact ⟨(pos_iff_of_diff_mem hdiff' hj_not).2 (zsmul_pos hstep0.1 hjpos),
                  fun h => hnotH0 ((le_of_lt h1') _ h)⟩
              · exact False.elim h1'
            · split_ifs at h2' with hkj
              · simp only [OAGForm.Realize, OAGAtom.Realize] at h2'
                rw [h2'] at hstep ⊢
                have hstep_diff : step - step0 ∈ H0.eval Hs := isStep_diff_mem hstep hstep0
                have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (j - k) • step0 ∈ H0.eval Hs := by
                  have : ((y - t.centerOfHead1.eval xs) - k • step) - (j - k) • step0 =
                      ((y - t.centerOfHead1.eval xs) - j • step0) - k • (step - step0) := by
                    rw [sub_zsmul, zsmul_sub]; abel
                  rw [this]; exact (H0.eval Hs).sub_mem hdiff ((H0.eval Hs).zsmul_mem hstep_diff k)
                have hjk_not : (j - k) • step0 ∉ H0.eval Hs := by
                  rw [zsmul_step_mem_iff hstep0]; omega
                have hnotH0 : (y - t.centerOfHead1.eval xs) - k • step ∉ H0.eval Hs := by
                  intro hmem
                  have : (j - k) • step0 = ((y - t.centerOfHead1.eval xs) - k • step) -
                      (((y - t.centerOfHead1.eval xs) - k • step) - (j - k) • step0) := by abel
                  exact hjk_not (this ▸ (H0.eval Hs).sub_mem hmem hdiff')
                exact ⟨(pos_iff_of_diff_mem hdiff' hjk_not).2 (zsmul_pos hstep0.1 (by omega)), hnotH0⟩
              · exact False.elim h2'
            · split_ifs at h3' with hkneg
              · simp only [OAGForm.Realize, OAGAtom.Realize] at h3'
                have hv_in : y - t.centerOfHead1.eval xs ∈ s.eval Hs := by
                  rw [mem_csub_iff_archLower_lt hv_ne, hv_arch]; exact h3'
                have hk_not : (-k) • step ∉ s.eval Hs := by
                  rw [zsmul_step_mem_iff hstep]; omega
                have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step ∈ s.eval Hs := by
                  have : ((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step =
                      y - t.centerOfHead1.eval xs := by rw [neg_zsmul]; abel
                  rwa [this]
                have hnot : (y - t.centerOfHead1.eval xs) - k • step ∉ s.eval Hs := by
                  intro hmem
                  have : (-k) • step = ((y - t.centerOfHead1.eval xs) - k • step) -
                      (((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step) := by abel
                  exact hk_not (this ▸ (s.eval Hs).sub_mem hmem hdiff')
                exact ⟨(pos_iff_of_diff_mem hdiff' hk_not).2 (zsmul_pos hstep.1 (by omega)), hnot⟩
              · exact False.elim h3'
          · rintro ⟨step, hstep, hpos, hnot⟩
            refine ⟨⟨step, hstep⟩, ?_⟩
            rcases lt_trichotomy (s.eval Hs) (H0.eval Hs) with hlt | heq | hgt
            · left
              have hstep_in : k • step ∈ H0.eval Hs :=
                (H0.eval Hs).zsmul_mem (step_mem_of_lt' hstep hlt) k
              have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - j • step0 ∈ H0.eval Hs := by
                have : ((y - t.centerOfHead1.eval xs) - k • step) - j • step0 =
                    ((y - t.centerOfHead1.eval xs) - j • step0) - k • step := by abel
                rw [this]; exact (H0.eval Hs).sub_mem hdiff hstep_in
              have hposj : 0 < j • step0 := (pos_iff_of_diff_mem hdiff' hj_not).1 hpos
              have hjpos : 0 < j := (zsmul_pos_iff_of_pos hstep0.1 j).1 hposj
              simp [hjpos, OAGForm.Realize, OAGAtom.Realize, hlt]
            · right; left
              rw [heq] at hstep hnot
              have hstep_diff : step - step0 ∈ H0.eval Hs := isStep_diff_mem hstep hstep0
              have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (j - k) • step0 ∈ H0.eval Hs := by
                have : ((y - t.centerOfHead1.eval xs) - k • step) - (j - k) • step0 =
                    ((y - t.centerOfHead1.eval xs) - j • step0) - k • (step - step0) := by
                  rw [sub_zsmul, zsmul_sub]; abel
                rw [this]; exact (H0.eval Hs).sub_mem hdiff ((H0.eval Hs).zsmul_mem hstep_diff k)
              have hjk_not : (j - k) • step0 ∉ H0.eval Hs := by
                intro hmem
                have : (y - t.centerOfHead1.eval xs) - k • step =
                    (((y - t.centerOfHead1.eval xs) - k • step) - (j - k) • step0) + (j - k) • step0 := by abel
                exact hnot (this ▸ (H0.eval Hs).add_mem hdiff' hmem)
              have hpos_jk : 0 < (j - k) • step0 := (pos_iff_of_diff_mem hdiff' hjk_not).1 hpos
              have hkj : k < j := by
                have := (zsmul_pos_iff_of_pos hstep0.1 (j - k)).1 hpos_jk; omega
              simp [hkj, OAGForm.Realize, OAGAtom.Realize, heq]
            · right; right
              have hv_in : y - t.centerOfHead1.eval xs ∈ s.eval Hs := by
                rw [mem_csub_iff_archLower_lt hv_ne, hv_arch]; exact hgt
              have hk_not : (-k) • step ∉ s.eval Hs := by
                rw [zsmul_step_mem_iff hstep]; omega
              have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step ∈ s.eval Hs := by
                have : ((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step =
                    y - t.centerOfHead1.eval xs := by rw [neg_zsmul]; abel
                rwa [this]
              have hpos_negk : 0 < (-k) • step := (pos_iff_of_diff_mem hdiff' hk_not).1 hpos
              have hkneg : k < 0 := by
                have := (zsmul_pos_iff_of_pos hstep.1 (-k)).1 hpos_negk; omega
              simp [hkneg, OAGForm.Realize, OAGAtom.Realize, hgt]
      | atJumpWide H0 pos K' =>
        rw [hm] at hzm
        rcases hzm with ⟨hv_ne, hv_arch, hpos_iff, hwide⟩
        have hKK' : K ≤ K' := hzm_pair.2 H0 pos K' hm
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte, OAGAtom.Realize, hv]
          have hnot_mem : y - t.centerOfHead1.eval xs ∉ s.eval Hs ↔ s.eval Hs ≤ H0.eval Hs := by
            rw [mem_csub_iff_archLower_lt hv_ne, hv_arch, not_lt]
          rw [← hpos_iff, hnot_mem]
          cases pos <;> simp [OAGForm.Realize, OAGAtom.Realize, le_iff_lt_or_eq]
        · simp only [hk0, ↓reduceIte, OAGForm.realize_and, OAGForm.realize_or, OAGAtom.Realize, hv]
          have hk_le : k.natAbs ≤ K' := le_trans (by simpa [OAGAtom.yMaxStep, h1] using hK) hKK'
          constructor
          · rintro ⟨⟨step, hstep⟩, hdisj⟩
            refine ⟨step, hstep, ?_⟩
            rcases hdisj with h1' | h2'
            · cases pos with
              | false => exact False.elim h1'
              | true =>
                have h1'' : s.eval Hs < H0.eval Hs ∨ s.eval Hs = H0.eval Hs := by
                  simpa only [↓reduceIte, OAGForm.realize_or, OAGForm.Realize, OAGAtom.Realize] using h1'
                rcases h1'' with hlt | heq
                · have hstep_in : k • step ∈ H0.eval Hs :=
                    (H0.eval Hs).zsmul_mem (step_mem_of_lt' hstep hlt) k
                  have hv_notH0 : y - t.centerOfHead1.eval xs ∉ H0.eval Hs := by
                    rw [← hv_arch]; exact not_mem_archLower hv_ne
                  have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (y - t.centerOfHead1.eval xs) ∈ H0.eval Hs := by
                    have : ((y - t.centerOfHead1.eval xs) - k • step) - (y - t.centerOfHead1.eval xs) = -(k • step) := by abel
                    rw [this]; exact (H0.eval Hs).neg_mem hstep_in
                  have hnotH0 : (y - t.centerOfHead1.eval xs) - k • step ∉ H0.eval Hs := by
                    intro hmem
                    have : y - t.centerOfHead1.eval xs = ((y - t.centerOfHead1.eval xs) - k • step) + k • step := by abel
                    exact hv_notH0 (this ▸ (H0.eval Hs).add_mem hmem hstep_in)
                  exact ⟨(pos_iff_of_diff_mem hdiff' hv_notH0).2 (hpos_iff.1 rfl), fun h => hnotH0 ((le_of_lt hlt) _ h)⟩
                · rw [heq] at hstep ⊢
                  have hw := hwide step hstep k hk_le
                  exact ⟨hw.2.2 rfl, hw.1⟩
            · split_ifs at h2' with hkneg
              · simp only [OAGForm.Realize, OAGAtom.Realize] at h2'
                have hv_in : y - t.centerOfHead1.eval xs ∈ s.eval Hs := by
                  rw [mem_csub_iff_archLower_lt hv_ne, hv_arch]; exact h2'
                have hk_not : (-k) • step ∉ s.eval Hs := by
                  rw [zsmul_step_mem_iff hstep]; omega
                have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step ∈ s.eval Hs := by
                  have : ((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step =
                      y - t.centerOfHead1.eval xs := by rw [neg_zsmul]; abel
                  rwa [this]
                have hnot : (y - t.centerOfHead1.eval xs) - k • step ∉ s.eval Hs := by
                  intro hmem
                  have : (-k) • step = ((y - t.centerOfHead1.eval xs) - k • step) -
                      (((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step) := by abel
                  exact hk_not (this ▸ (s.eval Hs).sub_mem hmem hdiff')
                exact ⟨(pos_iff_of_diff_mem hdiff' hk_not).2 (zsmul_pos hstep.1 (by omega)), hnot⟩
              · exact False.elim h2'
          · rintro ⟨step, hstep, hpos, hnot⟩
            refine ⟨⟨step, hstep⟩, ?_⟩
            rcases lt_trichotomy (s.eval Hs) (H0.eval Hs) with hlt | heq | hgt
            · left
              have hstep_in : k • step ∈ H0.eval Hs :=
                (H0.eval Hs).zsmul_mem (step_mem_of_lt' hstep hlt) k
              have hv_notH0 : y - t.centerOfHead1.eval xs ∉ H0.eval Hs := by
                rw [← hv_arch]; exact not_mem_archLower hv_ne
              have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (y - t.centerOfHead1.eval xs) ∈ H0.eval Hs := by
                have : ((y - t.centerOfHead1.eval xs) - k • step) - (y - t.centerOfHead1.eval xs) = -(k • step) := by abel
                rw [this]; exact (H0.eval Hs).neg_mem hstep_in
              have hvpos : 0 < y - t.centerOfHead1.eval xs := (pos_iff_of_diff_mem hdiff' hv_notH0).1 hpos
              have hpostrue : pos = true := hpos_iff.2 hvpos
              simp [hpostrue, OAGForm.Realize, OAGAtom.Realize, hlt]
            · left
              rw [heq] at hstep
              have hw := hwide step hstep k hk_le
              have hpostrue : pos = true := hw.2.1 hpos
              simp [hpostrue, OAGForm.Realize, OAGAtom.Realize, heq]
            · right
              have hv_in : y - t.centerOfHead1.eval xs ∈ s.eval Hs := by
                rw [mem_csub_iff_archLower_lt hv_ne, hv_arch]; exact hgt
              have hk_not : (-k) • step ∉ s.eval Hs := by
                rw [zsmul_step_mem_iff hstep]; omega
              have hdiff' : ((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step ∈ s.eval Hs := by
                have : ((y - t.centerOfHead1.eval xs) - k • step) - (-k) • step =
                    y - t.centerOfHead1.eval xs := by rw [neg_zsmul]; abel
                rwa [this]
              have hpos_negk : 0 < (-k) • step := (pos_iff_of_diff_mem hdiff' hk_not).1 hpos
              have hkneg : k < 0 := by
                have := (zsmul_pos_iff_of_pos hstep.1 (-k)).1 hpos_negk; omega
              simp [hkneg, OAGForm.Realize, OAGAtom.Realize, hgt]
  | subLt _ _ => rfl
  | subEq _ _ => rfl
  | isDisc _ => rfl
  | hasDim _ _ _ _ => rfl
  | hasJumpDim _ _ _ => rfl
  | hasQuotDim _ _ _ _ _ => rfl

/-- Main semantic theorem for `rewriteY`. -/
theorem realize_rewriteY {n : ℕ} :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m) (cfg : RewriteCfg n m) (K : ℕ) (y : G)
      (xs : Fin n → G) (Hs : Fin m → CSub G),
      φ.isGroupQF = true → φ.headUnit → φ.primesValid → φ.congrPlusModValid →
      φ.yMaxStep ≤ K → cfg.Holds K y xs Hs φ →
      ((rewriteY cfg φ).Realize xs Hs ↔ φ.Realize (Fin.cons y xs) Hs)
  | _, .atom a => fun cfg K y xs Hs _ hu hp hc hK hcfg => by
      simp only [OAGForm.headUnit, OAGForm.primesValid, OAGForm.congrPlusModValid,
        OAGForm.yMaxStep] at hu hp hc hK
      simp only [rewriteY, OAGForm.Realize]
      exact realize_rewriteAtomY cfg K y xs Hs a hu hp hc hK hcfg
  | _, .falsum => fun _ _ _ _ _ _ _ _ _ _ _ => by simp [rewriteY, OAGForm.Realize]
  | _, .imp φ ψ => fun cfg K y xs Hs hqf hu hp hc hK hcfg => by
      simp only [OAGForm.isGroupQF, Bool.and_eq_true] at hqf
      simp only [OAGForm.headUnit, OAGForm.primesValid, OAGForm.congrPlusModValid,
        OAGForm.yMaxStep, max_le_iff] at hu hp hc hK
      simp only [RewriteCfg.Holds, OAGForm.yCenters, OAGForm.yCongrQueries,
        OAGForm.yPlusModQueries] at hcfg
      have hcfg1 : cfg.Holds K y xs Hs φ :=
        ⟨fun c h => hcfg.1 c (List.mem_append_left _ h),
         fun q h => hcfg.2.1 q (List.mem_append_left _ h),
         fun q h => hcfg.2.2 q (List.mem_append_left _ h)⟩
      have hcfg2 : cfg.Holds K y xs Hs ψ :=
        ⟨fun c h => hcfg.1 c (List.mem_append_right _ h),
         fun q h => hcfg.2.1 q (List.mem_append_right _ h),
         fun q h => hcfg.2.2 q (List.mem_append_right _ h)⟩
      simp only [rewriteY, OAGForm.Realize]
      rw [realize_rewriteY φ cfg K y xs Hs hqf.1 hu.1 hp.1 hc.1 hK.1 hcfg1,
          realize_rewriteY ψ cfg K y xs Hs hqf.2 hu.2 hp.2 hc.2 hK.2 hcfg2]
  | _, .exG _ => fun _ _ _ _ _ hqf _ _ _ _ _ => by simp [OAGForm.isGroupQF] at hqf
  | _, .exS p φ => fun cfg K y xs Hs hqf hu hp hc hK hcfg => by
      simp only [OAGForm.isGroupQF, OAGForm.headUnit, OAGForm.primesValid,
        OAGForm.congrPlusModValid, OAGForm.yMaxStep] at hqf hu hp hc hK
      simp only [RewriteCfg.Holds, OAGForm.yCenters, OAGForm.yCongrQueries,
        OAGForm.yPlusModQueries] at hcfg
      simp only [rewriteY, OAGForm.Realize]
      apply exists_congr; intro H1
      apply and_congr_right; intro _
      exact realize_rewriteY φ cfg.shiftS K y xs (Fin.cons H1 Hs) hqf hu hp.2 hc hK
        (RewriteCfg.holds_shiftS H1 hcfg.1 hcfg.2.1 hcfg.2.2)
  | _, .exJ φ => fun cfg K y xs Hs hqf hu hp hc hK hcfg => by
      simp only [OAGForm.isGroupQF, OAGForm.headUnit, OAGForm.primesValid,
        OAGForm.congrPlusModValid, OAGForm.yMaxStep] at hqf hu hp hc hK
      simp only [RewriteCfg.Holds, OAGForm.yCenters, OAGForm.yCongrQueries,
        OAGForm.yPlusModQueries] at hcfg
      simp only [rewriteY, OAGForm.Realize]
      apply exists_congr; intro H1
      apply and_congr_right; intro _
      exact realize_rewriteY φ cfg.shiftS K y xs (Fin.cons H1 Hs) hqf hu hp hc hK
        (RewriteCfg.holds_shiftS H1 hcfg.1 hcfg.2.1 hcfg.2.2)

end QE3Rewrite

end FODecide.OrderedAbelianGroups
