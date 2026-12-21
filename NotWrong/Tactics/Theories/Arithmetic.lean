/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Undecidability of arithmetic

The first-order theory of any structure that interprets `(ℕ, +, ×)` is undecidable, because the
halting problem reduces to it.

* `ArithDef D` says that a family `D` of sets of tuples of natural numbers contains the graphs of
  `0`, `1`, `+`, `×` and equality, and is closed under Boolean operations, substitution of
  variables and existential quantification. For example `D` could be the sets definable in
  `(ℕ, 0, 1, +, ×)`, or the preimages of the sets definable in `(ℤ, 0, 1, +, ×)` under the
  inclusion `ℕ → ℤ`.
* Every such family contains the graph of every primitive recursive function (`dfn_of_primrec`).
  Recursion is handled by Gödel's `β` function (`Nat.beta`).
* The predicate "the program with code `c` halts on input `0`" is `∃ n, H n = c + 1` for a
  primitive recursive `H`. If the theory were decidable, then so would be the sentences
  `∃ x y, y = 1 + ⋯ + 1 ∧ H x = y`, and so would be the halting problem.
-/

@[expose] public section

namespace FODecide.Arith

open Function

/-- A family of sets of tuples of natural numbers that contains the graphs of `0`, `1`, `+`, `×`
and equality, and is closed under finite intersections and unions, substitutions of variables and
existential quantification. -/
structure PosDef (D : ∀ α : Type, Set (α → ℕ) → Prop) : Prop where
  eq {α : Type} [Finite α] (i j : α) : D α {v | v i = v j}
  zero {α : Type} [Finite α] (i : α) : D α {v | v i = 0}
  one {α : Type} [Finite α] (i : α) : D α {v | v i = 1}
  add {α : Type} [Finite α] (i j k : α) : D α {v | v i + v j = v k}
  mul {α : Type} [Finite α] (i j k : α) : D α {v | v i * v j = v k}
  iInter {α ι : Type} [Finite α] [Finite ι] {S : ι → Set (α → ℕ)} :
    (∀ i, D α (S i)) → D α (⋂ i, S i)
  union {α : Type} [Finite α] {S T : Set (α → ℕ)} : D α S → D α T → D α (S ∪ T)
  preimage {α β : Type} [Finite α] [Finite β] (f : α → β) {S : Set (α → ℕ)} :
    D α S → D β {v | v ∘ f ∈ S}
  proj {α β : Type} [Finite α] [Finite β] {S : Set (α ⊕ β → ℕ)} :
    D (α ⊕ β) S → D α {v | ∃ u, Sum.elim v u ∈ S}

/-- `PosDef`, closed under complements as well. -/
structure ArithDef (D : ∀ α : Type, Set (α → ℕ) → Prop) : Prop extends PosDef D where
  compl {α : Type} [Finite α] {S : Set (α → ℕ)} : D α S → D α Sᶜ

/-- A function on tuples is `D`-definable if its graph is in `D`. -/
def DFn (D : ∀ α : Type, Set (α → ℕ) → Prop) {α : Type} (f : (α → ℕ) → ℕ) : Prop :=
  D (α ⊕ Unit) {w | f (w ∘ Sum.inl) = w (Sum.inr ())}

namespace PosDef

variable {D : ∀ α : Type, Set (α → ℕ) → Prop} (hD : PosDef D)
include hD

omit hD in
theorem dcongr {α : Type} {S : Set (α → ℕ)} (h : D α S) {P : (α → ℕ) → Prop}
    (e : ∀ v, v ∈ S ↔ P v) : D α {v | P v} := by
  rwa [show S = {v | P v} from Set.ext e] at h

theorem inter {α : Type} [Finite α] {S T : Set (α → ℕ)} (hS : D α S) (hT : D α T) :
    D α (S ∩ T) := by
  have := hD.iInter (S := fun b : Bool => if b then S else T) (fun b => by cases b <;> simpa)
  refine dcongr this fun v => ?_
  simp only [Set.mem_iInter, Bool.forall_bool, ite_true]
  exact and_comm

theorem and {α : Type} [Finite α] {P Q : (α → ℕ) → Prop} (hP : D α {v | P v})
    (hQ : D α {v | Q v}) : D α {v | P v ∧ Q v} :=
  hD.inter hP hQ

theorem or {α : Type} [Finite α] {P Q : (α → ℕ) → Prop} (hP : D α {v | P v})
    (hQ : D α {v | Q v}) : D α {v | P v ∨ Q v} :=
  hD.union hP hQ

/-- Existential quantification over one new variable. -/
theorem ex {α : Type} [Finite α] {S : Set (α ⊕ Unit → ℕ)} (h : D (α ⊕ Unit) S)
    {P : (α → ℕ) → ℕ → Prop} (e : ∀ v y, Sum.elim v (fun _ => y) ∈ S ↔ P v y) :
    D α {v | ∃ y, P v y} := by
  refine dcongr (hD.proj h) fun v => ⟨fun ⟨u, hu⟩ => ⟨u (), ?_⟩, fun ⟨y, hy⟩ => ⟨_, (e v y).2 hy⟩⟩
  rw [← e]
  convert hu using 2

omit hD in
theorem dfn_congr {α : Type} {f g : (α → ℕ) → ℕ} (hf : DFn D f) (h : ∀ v, f v = g v) :
    DFn D g := by
  rwa [show f = g from funext h] at hf

theorem dfn_var {α : Type} [Finite α] (i : α) : DFn D fun v : α → ℕ => v i :=
  hD.eq (Sum.inl i) (Sum.inr ())

theorem dfn_zero {α : Type} [Finite α] : DFn D fun _ : α → ℕ => 0 :=
  dcongr (hD.zero (Sum.inr ())) fun _ => eq_comm

theorem dfn_one {α : Type} [Finite α] : DFn D fun _ : α → ℕ => 1 :=
  dcongr (hD.one (Sum.inr ())) fun _ => eq_comm

/-- Composition of definable functions. -/
theorem dfn_comp {α β : Type} [Finite α] [Finite β] {F : (β → ℕ) → ℕ}
    {g : β → (α → ℕ) → ℕ} (hF : DFn D F) (hg : ∀ i, DFn D (g i)) :
    DFn D fun v => F fun i => g i v := by
  let σ : β → α ⊕ Unit → (α ⊕ Unit) ⊕ β := fun i =>
    Sum.elim (fun a => Sum.inl (Sum.inl a)) fun _ => Sum.inr i
  let τ : β ⊕ Unit → (α ⊕ Unit) ⊕ β := Sum.elim Sum.inr fun _ => Sum.inl (Sum.inr ())
  have h := hD.proj (hD.inter (hD.iInter fun i => hD.preimage (σ i) (hg i))
    (hD.preimage τ hF))
  refine dcongr h fun w => ?_
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, hF⟩
    have : (fun i => g i (w ∘ Sum.inl)) = u := funext hu
    rw [this]
    exact hF
  · intro h
    exact ⟨fun i => g i (w ∘ Sum.inl), fun i => rfl, h⟩

theorem dfn_pre {α β : Type} [Finite α] [Finite β] {f : (α → ℕ) → ℕ} (hf : DFn D f)
    (σ : α → β) : DFn D fun w : β → ℕ => f (w ∘ σ) :=
  hD.dfn_comp hf fun i => hD.dfn_var (σ i)

theorem dfn_comp₁ {α : Type} [Finite α] {F : (Unit → ℕ) → ℕ} {g : (α → ℕ) → ℕ}
    (hF : DFn D F) (hg : DFn D g) : DFn D fun v => F fun _ => g v :=
  hD.dfn_comp hF fun _ => hg

theorem dfn_comp₂ {α : Type} [Finite α] {F : (Fin 2 → ℕ) → ℕ} {f g : (α → ℕ) → ℕ}
    (hF : DFn D F) (hf : DFn D f) (hg : DFn D g) : DFn D fun v => F ![f v, g v] := by
  refine dfn_congr (hD.dfn_comp (g := ![f, g]) hF (Fin.forall_fin_two.2 ⟨hf, hg⟩)) fun v => ?_
  congr 1
  funext i
  fin_cases i <;> rfl

theorem dfn_add {α : Type} [Finite α] {f g : (α → ℕ) → ℕ} (hf : DFn D f) (hg : DFn D g) :
    DFn D fun v => f v + g v :=
  hD.dfn_comp₂ (F := fun u => u 0 + u 1) (hD.add (Sum.inl 0) (Sum.inl 1) (Sum.inr ())) hf hg

theorem dfn_mul {α : Type} [Finite α] {f g : (α → ℕ) → ℕ} (hf : DFn D f) (hg : DFn D g) :
    DFn D fun v => f v * g v :=
  hD.dfn_comp₂ (F := fun u => u 0 * u 1) (hD.mul (Sum.inl 0) (Sum.inl 1) (Sum.inr ())) hf hg

/-- The set where two definable functions agree is definable. -/
theorem eqn {α : Type} [Finite α] {f g : (α → ℕ) → ℕ} (hf : DFn D f) (hg : DFn D g) :
    D α {v | f v = g v} := by
  refine dcongr (hD.proj (β := Unit) (hD.inter hf hg)) fun v => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨fun _ => g v, h, rfl⟩⟩

theorem lt {α : Type} [Finite α] {f g : (α → ℕ) → ℕ} (hf : DFn D f) (hg : DFn D g) :
    D α {v | f v < g v} := by
  have := hD.eqn (α := α ⊕ Unit) (hD.dfn_add (hD.dfn_add (hD.dfn_pre hf (Sum.inl : α → α ⊕ Unit))
    (hD.dfn_var (Sum.inr ()))) hD.dfn_one) (hD.dfn_pre hg Sum.inl)
  refine dcongr (hD.ex this (P := fun v y => f v + y + 1 = g v) fun _ _ => Iff.rfl) fun v => ?_
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy⟩ => by omega, fun h => ⟨g v - f v - 1, by omega⟩⟩

theorem le {α : Type} [Finite α] {f g : (α → ℕ) → ℕ} (hf : DFn D f) (hg : DFn D g) :
    D α {v | f v ≤ g v} :=
  dcongr (hD.lt hf (hD.dfn_add hg hD.dfn_one)) fun _ => Nat.lt_succ_iff

theorem dfn_pair {α : Type} [Finite α] {f g : (α → ℕ) → ℕ} (hf : DFn D f) (hg : DFn D g) :
    DFn D fun v => Nat.pair (f v) (g v) := by
  have h1 := hD.inter (hD.preimage (Sum.inl : α → α ⊕ Unit) (hD.lt hf hg))
    (hD.dfn_add (hD.dfn_mul hg hg) hf)
  have h2 := hD.inter (hD.preimage (Sum.inl : α → α ⊕ Unit) (hD.le hg hf))
    (hD.dfn_add (hD.dfn_add (hD.dfn_mul hf hf) hf) hg)
  refine dcongr (hD.union h1 h2) fun w => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.pair]
  split_ifs with h
  · exact ⟨fun h' => h'.elim (fun h' => h'.2) fun h' => absurd h h'.1.not_gt, fun h' => Or.inl ⟨h, h'⟩⟩
  · exact ⟨fun h' => h'.elim (fun h' => absurd h'.1 h) fun h' => h'.2,
      fun h' => Or.inr ⟨not_lt.1 h, h'⟩⟩

theorem dfn_unpair₁ {α : Type} [Finite α] {f : (α → ℕ) → ℕ} (hf : DFn D f) :
    DFn D fun v => (f v).unpair.1 := by
  have h := hD.eqn (hD.dfn_pair (hD.dfn_var (Sum.inl (Sum.inr ()))) (hD.dfn_var (Sum.inr ())))
    (hD.dfn_var (Sum.inl (Sum.inl ())))
  have base : DFn D fun u : Unit → ℕ => (u ()).unpair.1 := by
    refine dcongr (hD.ex h (P := fun w c => Nat.pair (w (Sum.inr ())) c = w (Sum.inl ()))
      fun _ _ => Iff.rfl) fun w => ?_
    simp only [Set.mem_ofPred_eq, comp_apply]
    constructor
    · rintro ⟨c, hc⟩
      rw [← hc, Nat.unpair_pair]
    · intro h
      exact ⟨(w (Sum.inl ())).unpair.2, by rw [← h, Nat.pair_unpair]⟩
  exact hD.dfn_comp₁ base hf

theorem dfn_unpair₂ {α : Type} [Finite α] {f : (α → ℕ) → ℕ} (hf : DFn D f) :
    DFn D fun v => (f v).unpair.2 := by
  have h := hD.eqn (hD.dfn_pair (hD.dfn_var (Sum.inr ())) (hD.dfn_var (Sum.inl (Sum.inr ()))))
    (hD.dfn_var (Sum.inl (Sum.inl ())))
  have base : DFn D fun u : Unit → ℕ => (u ()).unpair.2 := by
    refine dcongr (hD.ex h (P := fun w c => Nat.pair c (w (Sum.inr ())) = w (Sum.inl ()))
      fun _ _ => Iff.rfl) fun w => ?_
    simp only [Set.mem_ofPred_eq, comp_apply]
    constructor
    · rintro ⟨c, hc⟩
      rw [← hc, Nat.unpair_pair]
    · intro h
      exact ⟨(w (Sum.inl ())).unpair.1, by rw [← h, Nat.pair_unpair]⟩
  exact hD.dfn_comp₁ base hf

omit hD in
theorem mod_eq_iff' (x m r : ℕ) :
    x % m = r ↔ (m = 0 ∧ x = r) ∨ ((∃ q, q * m + r = x) ∧ r < m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · constructor
    · rintro rfl
      exact Or.inr ⟨⟨x / m, by rw [mul_comm]; exact Nat.div_add_mod x m⟩, Nat.mod_lt x hm⟩
    · rintro (⟨rfl, _⟩ | ⟨⟨q, rfl⟩, hr⟩)
      · omega
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem dfn_mod {α : Type} [Finite α] {f g : (α → ℕ) → ℕ} (hf : DFn D f) (hg : DFn D g) :
    DFn D fun v => f v % g v := by
  let x : (Fin 2 ⊕ Unit → ℕ) → ℕ := fun w => w (Sum.inl 0)
  let m : (Fin 2 ⊕ Unit → ℕ) → ℕ := fun w => w (Sum.inl 1)
  let r : (Fin 2 ⊕ Unit → ℕ) → ℕ := fun w => w (Sum.inr ())
  have hx : DFn D x := hD.dfn_var _
  have hm : DFn D m := hD.dfn_var _
  have hr : DFn D r := hD.dfn_var _
  have hq := hD.ex (hD.eqn (hD.dfn_add (hD.dfn_mul (hD.dfn_var (Sum.inr ())) (hD.dfn_pre hm
    Sum.inl)) (hD.dfn_pre hr Sum.inl)) (hD.dfn_pre hx Sum.inl))
    (P := fun w q => q * m w + r w = x w) fun _ _ => Iff.rfl
  have base : DFn D fun u : Fin 2 → ℕ => u 0 % u 1 :=
    dcongr (hD.or (hD.and (hD.eqn hm hD.dfn_zero) (hD.eqn hx hr)) (hD.and hq (hD.lt hr hm)))
      fun w => (mod_eq_iff' _ _ _).symm
  exact hD.dfn_comp₂ base hf hg

theorem dfn_beta {α : Type} [Finite α] {f g : (α → ℕ) → ℕ} (hf : DFn D f) (hg : DFn D g) :
    DFn D fun v => Nat.beta (f v) (g v) :=
  hD.dfn_mod (hD.dfn_unpair₁ hf)
    (hD.dfn_add (hD.dfn_mul (hD.dfn_add hg hD.dfn_one) (hD.dfn_unpair₂ hf)) hD.dfn_one)

end PosDef

/-- The values of a primitive recursion are those of any sequence (coded with `Nat.beta`) that
satisfies the recursion equations. -/
theorem rec_eq_iff (a : ℕ) (g : ℕ → ℕ → ℕ) (n b : ℕ) :
    Nat.rec a (fun y IH => g y IH) n = b ↔
      ∃ s, Nat.beta s 0 = a ∧ (∀ y, y < n → Nat.beta s (y + 1) = g y (Nat.beta s y)) ∧
        Nat.beta s n = b := by
  let R : ℕ → ℕ := fun i => Nat.rec a (fun y IH => g y IH) i
  constructor
  · rintro rfl
    let l := List.ofFn fun i : Fin (n + 1) => R i
    have hs : ∀ i, i ≤ n → Nat.beta (Nat.unbeta l) i = R i := fun i hi => by
      have := Nat.beta_unbeta_coe l ⟨i, by rw [List.length_ofFn]; omega⟩
      simpa only [l, Fin.getElem_fin, List.getElem_ofFn] using this
    exact ⟨Nat.unbeta l, hs 0 (Nat.zero_le _), fun y hy => by
      rw [hs _ hy, hs _ hy.le], hs n le_rfl⟩
  · rintro ⟨s, h0, hstep, rfl⟩
    have : ∀ i, i ≤ n → Nat.beta s i = R i := by
      intro i hi
      induction i with
      | zero => exact h0
      | succ i ih => rw [hstep i hi, ih (by omega)]
    exact (this n le_rfl).symm

namespace ArithDef

open PosDef

variable {D : ∀ α : Type, Set (α → ℕ) → Prop} (hD : ArithDef D)
include hD

theorem not {α : Type} [Finite α] {P : (α → ℕ) → Prop} (hP : D α {v | P v}) :
    D α {v | ¬P v} :=
  hD.compl hP

theorem imp {α : Type} [Finite α] {P Q : (α → ℕ) → Prop} (hP : D α {v | P v})
    (hQ : D α {v | Q v}) : D α {v | P v → Q v} :=
  dcongr (hD.or (hD.not hP) hQ) fun _ => imp_iff_not_or.symm

/-- Universal quantification over one new variable. -/
theorem all {α : Type} [Finite α] {S : Set (α ⊕ Unit → ℕ)} (h : D (α ⊕ Unit) S)
    {P : (α → ℕ) → ℕ → Prop} (e : ∀ v y, Sum.elim v (fun _ => y) ∈ S ↔ P v y) :
    D α {v | ∀ y, P v y} := by
  have := hD.compl (hD.ex (hD.compl h) (P := fun v y => ¬P v y) fun v y => by
    simp only [Set.mem_compl_iff, e])
  exact dcongr this fun v => by simp

theorem dfn_ite {α : Type} [Finite α] {p : (α → ℕ) → Prop} [DecidablePred p]
    {f g : (α → ℕ) → ℕ} (hp : D α {v | p v}) (hf : DFn D f) (hg : DFn D g) :
    DFn D fun v => if p v then f v else g v := by
  have hp' := hD.preimage (Sum.inl : α → α ⊕ Unit) hp
  refine dcongr (hD.union (hD.inter hp' hf) (hD.inter (hD.compl hp') hg)) fun w => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
  split_ifs with h <;> simp [h]

/-- The graph of a primitive recursive function is definable. -/
theorem dfn_of_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) : DFn D fun v : Unit → ℕ => f (v ()) := by
  induction hf with
  | zero => exact hD.dfn_zero
  | succ => exact hD.dfn_add (hD.dfn_var ()) hD.dfn_one
  | left => exact hD.dfn_unpair₁ (hD.dfn_var ())
  | right => exact hD.dfn_unpair₂ (hD.dfn_var ())
  | pair _ _ hf hg => exact hD.dfn_pair hf hg
  | comp _ _ hf hg => exact hD.dfn_comp₁ hf hg
  | @prec f g _ _ hf hg =>
    -- variables: `a` (the argument), `b` (the value), `s` (the sequence)
    let β := (Unit ⊕ Unit) ⊕ Unit
    let a : (β → ℕ) → ℕ := fun w => w (Sum.inl (Sum.inl ()))
    let b : (β → ℕ) → ℕ := fun w => w (Sum.inl (Sum.inr ()))
    let s : (β → ℕ) → ℕ := fun w => w (Sum.inr ())
    have ha : DFn D a := hD.dfn_var _
    have hb : DFn D b := hD.dfn_var _
    have hs : DFn D s := hD.dfn_var _
    have hz := hD.dfn_unpair₁ ha
    have hn := hD.dfn_unpair₂ ha
    have h1 := hD.eqn (hD.dfn_beta hs hD.dfn_zero) (hD.dfn_comp₁ hf hz)
    have h3 := hD.eqn (hD.dfn_beta hs hn) hb
    -- the recursion step, with a new variable `y`
    let ι : β → β ⊕ Unit := Sum.inl
    let y : (β ⊕ Unit → ℕ) → ℕ := fun w => w (Sum.inr ())
    have hy : DFn D y := hD.dfn_var _
    have hs' := hD.dfn_pre hs ι
    have hstep := hD.imp (hD.lt hy (hD.dfn_pre hn ι))
      (hD.eqn (hD.dfn_beta hs' (hD.dfn_add hy hD.dfn_one))
        (hD.dfn_comp₁ hg (hD.dfn_pair (hD.dfn_pre hz ι)
          (hD.dfn_pair hy (hD.dfn_beta hs' hy)))))
    have h2 := hD.all hstep (P := fun w t => t < (a w).unpair.2 →
      Nat.beta (s w) (t + 1) =
        g (Nat.pair (a w).unpair.1 (Nat.pair t (Nat.beta (s w) t)))) fun _ _ => Iff.rfl
    have hall := hD.ex (hD.and (hD.and h1 h2) h3)
      (P := fun w t => (Nat.beta t 0 = f (w (Sum.inl ())).unpair.1 ∧
        (∀ y, y < (w (Sum.inl ())).unpair.2 → Nat.beta t (y + 1) =
          g (Nat.pair (w (Sum.inl ())).unpair.1 (Nat.pair y (Nat.beta t y))))) ∧
        Nat.beta t (w (Sum.inl ())).unpair.2 = w (Sum.inr ())) fun _ _ => Iff.rfl
    refine dcongr hall fun w => ?_
    simp only [Set.mem_ofPred_eq, comp_apply, Nat.unpaired]
    rw [rec_eq_iff]
    simp only [and_assoc]

end ArithDef

/-! ### Interpreting `ℕ` in a structure -/

section Interp

open FirstOrder FirstOrder.Language Set

variable (L : FirstOrder.Language) {M : Type*} [L.Structure M] (ι : ℕ → M)

/-- The sets of tuples of natural numbers whose image under `ι` is definable in `M`. -/
def InterpDef (α : Type) (S : Set (α → ℕ)) : Prop :=
  (∅ : Set M).Definable L {w | ∃ v ∈ S, w = ι ∘ v}

variable {L ι}

/-- The set where two terms agree is definable. -/
theorem definable_term_eq {α : Type*} (t₁ t₂ : L.Term α) :
    (∅ : Set M).Definable L {v | t₁.realize v = t₂.realize v} :=
  t₁.definableFun_realize.ofPred_eq t₂.definableFun_realize

theorem mem_img (hι : Injective ι) {α : Type} {S : Set (α → ℕ)} (v : α → ℕ) :
    ι ∘ v ∈ {w | ∃ v ∈ S, w = ι ∘ v} ↔ v ∈ S :=
  ⟨fun ⟨_, h, e⟩ => (hι.comp_left e) ▸ h, fun h => ⟨v, h, rfl⟩⟩

theorem interpDef_of
    (hR : (∅ : Set M).Definable L {u : Fin 1 → M | u 0 ∈ range ι}) {α : Type} [Finite α]
    {S : Set (α → ℕ)} {T : Set (α → M)} (hT : (∅ : Set M).Definable L T)
    (e : ∀ v, ι ∘ v ∈ T ↔ v ∈ S) : InterpDef L ι α S := by
  have hRα : (∅ : Set M).Definable L {w : α → M | ∀ i, w i ∈ range ι} := by
    have := definable_iInter_of_finite (L := L) (A := (∅ : Set M))
      (f := fun i : α => {w : α → M | w ∘ (fun _ : Fin 1 => i) ∈ {u : Fin 1 → M | u 0 ∈ range ι}})
      fun i => hR.preimage_comp _
    convert this using 1
    ext w
    simp
  unfold InterpDef
  convert hRα.inter hT using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun i => ⟨v i, rfl⟩, (e v).2 hv⟩
  · rintro ⟨hr, ht⟩
    choose v hv using hr
    have : w = ι ∘ v := funext fun i => (hv i).symm
    subst this
    exact ⟨v, (e v).1 ht, rfl⟩

theorem arithDef_interp (hι : Injective ι)
    (hR : (∅ : Set M).Definable L {u : Fin 1 → M | u 0 ∈ range ι})
    (h0 : (∅ : Set M).Definable L {u : Fin 1 → M | u 0 = ι 0})
    (h1 : (∅ : Set M).Definable L {u : Fin 1 → M | u 0 = ι 1})
    (hadd : (∅ : Set M).Definable L
      {u : Fin 3 → M | ∃ a b, u 0 = ι a ∧ u 1 = ι b ∧ u 2 = ι (a + b)})
    (hmul : (∅ : Set M).Definable L
      {u : Fin 3 → M | ∃ a b, u 0 = ι a ∧ u 1 = ι b ∧ u 2 = ι (a * b)}) :
    ArithDef (InterpDef L ι) where
  eq i j := interpDef_of hR ((definableFun_var L i).ofPred_eq (definableFun_var L j))
    fun v => hι.eq_iff
  zero i := interpDef_of hR (h0.preimage_comp fun _ => i) fun v => hι.eq_iff
  one i := interpDef_of hR (h1.preimage_comp fun _ => i) fun v => hι.eq_iff
  add i j k := interpDef_of hR (hadd.preimage_comp ![i, j, k]) fun v => by
    change (∃ a b, ι (v i) = ι a ∧ ι (v j) = ι b ∧ ι (v k) = ι (a + b)) ↔ v i + v j = v k
    simp only [hι.eq_iff]
    constructor
    · rintro ⟨a, b, rfl, rfl, h⟩
      exact h.symm
    · intro h
      exact ⟨_, _, rfl, rfl, h.symm⟩
  mul i j k := interpDef_of hR (hmul.preimage_comp ![i, j, k]) fun v => by
    change (∃ a b, ι (v i) = ι a ∧ ι (v j) = ι b ∧ ι (v k) = ι (a * b)) ↔ v i * v j = v k
    simp only [hι.eq_iff]
    constructor
    · rintro ⟨a, b, rfl, rfl, h⟩
      exact h.symm
    · intro h
      exact ⟨_, _, rfl, rfl, h.symm⟩
  iInter h := interpDef_of hR (definable_iInter_of_finite h) fun v => by
    simp only [mem_iInter]
    exact forall_congr' fun i => mem_img hι v
  union hS hT := interpDef_of hR (hS.union hT) fun v => by
    simp only [mem_union]
    exact or_congr (mem_img hι v) (mem_img hι v)
  compl hS := interpDef_of hR hS.compl fun v => by
    simp only [mem_compl_iff]
    exact not_congr (mem_img hι v)
  preimage f _ hS := interpDef_of hR (hS.preimage_comp f) fun v => mem_img hι (v ∘ f)
  proj {α β} _ _ S hS := interpDef_of hR hS.exists_of_finite fun v => by
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨u, v', hv', e⟩
      refine ⟨v' ∘ Sum.inr, ?_⟩
      convert hv'
      funext x
      rcases x with a | b
      · exact hι (congrFun e (Sum.inl a))
      · rfl
    · rintro ⟨u, hu⟩
      exact ⟨ι ∘ u, Sum.elim v u, hu, (Sum.comp_elim ι v u).symm⟩

end Interp

/-! ### The halting problem -/

open Nat.Partrec (Code)

/-- `haltFn (pair k c) = c + 1` if the program with code `c` halts on input `0` within `k` steps,
and `0` otherwise. -/
def haltFn (n : ℕ) : ℕ :=
  bif (Code.evaln n.unpair.1 (Denumerable.ofNat Code n.unpair.2) 0).isSome then n.unpair.2 + 1
  else 0

theorem primrec_haltFn : Nat.Primrec haltFn := by
  have h1 : Primrec fun n : ℕ => ((n.unpair.1, Denumerable.ofNat Code n.unpair.2), (0 : ℕ)) :=
    (Primrec.pair (Primrec.fst.comp Primrec.unpair)
      ((Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.unpair))).pair (Primrec.const 0)
  have h2 := Primrec.option_isSome.comp (Code.primrec_evaln.comp h1)
  exact Primrec.nat_iff.1 (Primrec.cond h2 (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair))
    (Primrec.const 0))

theorem exists_haltFn_iff (c : ℕ) :
    (∃ n, haltFn n = c + 1) ↔ (Code.eval (Denumerable.ofNat Code c) 0).Dom := by
  constructor
  · rintro ⟨n, hn⟩
    unfold haltFn at hn
    cases h : (Code.evaln n.unpair.1 (Denumerable.ofNat Code n.unpair.2) 0) with
    | none => simp [h] at hn
    | some x =>
      simp only [h, Option.isSome_some, Bool.cond_true, Nat.add_right_cancel_iff] at hn
      rw [← hn]
      exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound h⟩
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hx
    refine ⟨Nat.pair k c, ?_⟩
    unfold haltFn
    simp only [Nat.unpair_pair]
    rw [Option.mem_def] at hk
    simp [hk]

/-! ### The reduction -/

section Reduction

open FirstOrder FirstOrder.Language Structure

variable {L : FirstOrder.Language} (z o : L.Functions 0) (a : L.Functions 2)

/-- The numeral `(⋯((0 + 1) + 1) ⋯) + 1`. -/
def numeral {n : ℕ} : ℕ → L.Term (Empty ⊕ Fin n)
  | 0 => Term.func z finZeroElim
  | k + 1 => Term.func a ![numeral k, Term.func o finZeroElim]

/-- The sentence `∃ x y, y = k ∧ φ(x, y)`. -/
def exNumeral (θ : L.BoundedFormula Empty 2) (k : ℕ) : L.Sentence :=
  BoundedFormula.ex (BoundedFormula.ex
    ((numeral z o a k).bdEqual (Term.var (Sum.inr 1)) ⊓ θ))

/-- The token list of `exNumeral θ k` is that of the numeral, between two fixed lists. -/
theorem listEncode_exNumeral (θ : L.BoundedFormula Empty 2) :
    ∃ P Q, ∀ k, (exNumeral z o a θ k).listEncode = P ++ Sum.inl ⟨2, numeral z o a k⟩ :: Q := by
  let T : ℕ → (Σ n, L.Term (Empty ⊕ Fin n)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ) :=
    fun i => Sum.inr (Sum.inr i)
  exact ⟨[T 0, T 1, T 0, T 0, T 1, T 0, T 0, T 0],
    Sum.inl ⟨2, Term.var (Sum.inr 1)⟩ :: T 0 :: (θ.listEncode ++ [T 4, T 4, T 4, T 3, T 3, T 2]),
    fun k => by
      simp [exNumeral, BoundedFormula.ex, BoundedFormula.not, BoundedFormula.listEncode, T, Min.min,
        Term.bdEqual]⟩

theorem encode_list_eq_map {β : Type*} [Encodable β] (l : List β) :
    Encodable.encode l = Encodable.encode (l.map Encodable.encode) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [Encodable.encode_list_cons, ih]

theorem listEncode_numeral_succ {n : ℕ} (k : ℕ) :
    (numeral z o a (k + 1) : L.Term (Empty ⊕ Fin n)).listEncode =
    Sum.inr ⟨2, a⟩ :: ((numeral z o a k).listEncode ++ [Sum.inr ⟨0, o⟩]) := by
  simp [numeral, Term.listEncode, List.finRange_succ]

variable [Encodable (Σ i, L.Functions i)]

/-- The codes of the tokens of the numeral `k`. -/
theorem map_encode_numeral {n : ℕ} (k : ℕ) :
    (numeral z o a k : L.Term (Empty ⊕ Fin n)).listEncode.map Encodable.encode =
      (fun l => Encodable.encode (Sum.inr ⟨2, a⟩ : (Empty ⊕ Fin n) ⊕ Σ i, L.Functions i) ::
        (l ++ [Encodable.encode (Sum.inr ⟨0, o⟩ : (Empty ⊕ Fin n) ⊕ Σ i, L.Functions i)]))^[k]
        [Encodable.encode (Sum.inr ⟨0, z⟩ : (Empty ⊕ Fin n) ⊕ Σ i, L.Functions i)] := by
  induction k with
  | zero => simp [numeral, Term.listEncode]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, listEncode_numeral_succ]
    simp

variable [Encodable (Σ i, L.Relations i)]

/-- If the token lists of a family of formulas differ only in a numeral, their Gödel numbers
are a primitive recursive function of the numeral. -/
theorem primrec_encode_of_numeral {n m : ℕ} (F : ℕ → L.BoundedFormula Empty m)
    (hF : ∃ P Q, ∀ k, (F k).listEncode =
      P ++ Sum.inl ⟨n, (numeral z o a k : L.Term (Empty ⊕ Fin n))⟩ :: Q) :
    Primrec fun k => Encodable.encode (F k).listEncode := by
  obtain ⟨P, Q, hPQ⟩ := hF
  let A := Encodable.encode (Sum.inr ⟨2, a⟩ : (Empty ⊕ Fin n) ⊕ Σ i, L.Functions i)
  let O := Encodable.encode (Sum.inr ⟨0, o⟩ : (Empty ⊕ Fin n) ⊕ Σ i, L.Functions i)
  let Z := Encodable.encode (Sum.inr ⟨0, z⟩ : (Empty ⊕ Fin n) ⊕ Σ i, L.Functions i)
  have hE : Primrec fun k : ℕ => (fun l => A :: (l ++ [O]))^[k] [Z] :=
    Primrec.nat_iterate Primrec.id (Primrec.const _)
      (Primrec.list_cons.comp (Primrec.const A)
        (Primrec.list_append.comp Primrec.snd (Primrec.const [O]))).to₂
  have hc : Primrec fun k : ℕ => Encodable.encode (P.map Encodable.encode ++
      (2 * Nat.pair n (Encodable.encode ((fun l => A :: (l ++ [O]))^[k] [Z]))) ::
        Q.map Encodable.encode) :=
    Primrec.encode.comp (Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_cons.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec₂.natPair.comp (Primrec.const n) (Primrec.encode.comp hE)))
        (Primrec.const _)))
  refine hc.of_eq fun k => ?_
  rw [hPQ, encode_list_eq_map (P ++ _), List.map_append, List.map_cons, Encodable.encode_inl,
    Encodable.encode_sigma_val, Encodable.encode_nat]
  rw [show Encodable.encode (numeral z o a k : L.Term (Empty ⊕ Fin n)) =
    Encodable.encode (numeral z o a k : L.Term (Empty ⊕ Fin n)).listEncode from rfl,
    encode_list_eq_map (numeral z o a k : L.Term (Empty ⊕ Fin n)).listEncode, map_encode_numeral]

/-- The Gödel number of `exNumeral θ k` is a primitive recursive function of `k`. -/
theorem primrec_encode_exNumeral (θ : L.BoundedFormula Empty 2) :
    Primrec fun k => Encodable.encode (exNumeral z o a θ k).listEncode :=
  primrec_encode_of_numeral z o a _ (listEncode_exNumeral z o a θ)

end Reduction

section Main

open FirstOrder FirstOrder.Language Structure Set

variable {L : FirstOrder.Language} {M : Type*} [L.Structure M] {ι : ℕ → M}
  {z o : L.Functions 0} {a : L.Functions 2}

theorem realize_numeral (hz : ∀ x, funMap z x = ι 0) (ho : ∀ x, funMap o x = ι 1)
    (ha : ∀ (x : Fin 2 → M) m, x 0 = ι m → x 1 = ι 1 → funMap a x = ι (m + 1))
    {n : ℕ} (v : Empty ⊕ Fin n → M) (k : ℕ) : (numeral z o a k).realize v = ι k := by
  induction k with
  | zero => exact hz _
  | succ k ih => exact ha _ k ih (ho _)

variable [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)]

/-- **Undecidability of arithmetic.** If `ℕ` is interpreted in `M` (via `ι`, with the closure
properties `ArithDef`), and `M` has a zero, a one and an addition (to write numerals), then the
theory of `M` is undecidable. -/
theorem not_computable_of_arithDef (hι : Injective ι) (hD : ArithDef (InterpDef L ι))
    (hz : ∀ x, funMap z x = ι 0) (ho : ∀ x, funMap o x = ι 1)
    (ha : ∀ (x : Fin 2 → M) m, x 0 = ι m → x 1 = ι 1 → funMap a x = ι (m + 1))
    (p : ℕ → Prop) (hp : ComputablePred p) :
    ¬∀ φ : L.Sentence, p (Encodable.encode φ.listEncode) ↔ M ⊨ φ := by
  intro hpφ
  obtain ⟨φ, hφ⟩ := empty_definable_iff.1 (hD.dfn_of_primrec primrec_haltFn)
  let g : Unit ⊕ Unit → Empty ⊕ Fin 2 := Sum.elim (fun _ => Sum.inr 0) fun _ => Sum.inr 1
  let θ : L.BoundedFormula Empty 2 := BoundedFormula.relabel g φ
  have hreal : ∀ u, φ.Realize u ↔ ∃ v : Unit ⊕ Unit → ℕ,
      haltFn (v (Sum.inl ())) = v (Sum.inr ()) ∧ u = ι ∘ v := fun u => by
    have := congrArg (u ∈ ·) hφ
    simp only [eq_iff_iff] at this
    exact this.symm
  have key : ∀ c, M ⊨ exNumeral z o a θ (c + 1) ↔
      (Code.eval (Denumerable.ofNat Code c) 0).Dom := by
    intro c
    rw [← exists_haltFn_iff]
    simp only [Sentence.Realize, Formula.Realize, exNumeral, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize_var, θ,
      BoundedFormula.realize_relabel, realize_numeral hz ho ha]
    have h0 : ∀ (u : Unit ⊕ Unit → M) (xs : Fin 0 → M), BoundedFormula.Realize φ u xs ↔
        φ.Realize u := fun u xs => by
      rw [Subsingleton.elim xs default]
      rfl
    simp only [h0, hreal]
    constructor
    · rintro ⟨x, y, hy, v, hv, he⟩
      have h1 : y = ι (v (Sum.inr ())) := congrFun he (Sum.inr ())
      have h2 : ι (c + 1) = y := hy
      rw [h1] at h2
      exact ⟨v (Sum.inl ()), hv.trans (hι h2).symm⟩
    · rintro ⟨n, hn⟩
      refine ⟨ι n, ι (c + 1), rfl, Sum.elim (fun _ => n) fun _ => c + 1, hn, ?_⟩
      funext u
      rcases u with ⟨⟩ | ⟨⟩ <;> rfl
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hp
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.2 ⟨fun c => f (Encodable.encode
    (exNumeral z o a θ (Encodable.encode c + 1)).listEncode), hf.comp
    ((primrec_encode_exNumeral z o a θ).to_comp.comp (Computable.succ.comp Computable.encode)),
    funext fun c => ?_⟩
  rw [eq_iff_iff, ← Denumerable.ofNat_encode c, ← key]
  simp only [Denumerable.ofNat_encode]
  exact (hpφ _).symm

end Main

/-! ### Rings in which the integers are definable -/

section Ring

open FirstOrder FirstOrder.Language Structure Set

variable {L : FirstOrder.Language} {R : Type*} [L.Structure R]

theorem definableFun_add' [Add R] (hadd : (∅ : Set R).DefinableFun L fun v : Fin 2 → R => v 0 + v 1)
    {α : Type*} {f g : (α → R) → R} (hf : (∅ : Set R).DefinableFun L f)
    (hg : (∅ : Set R).DefinableFun L g) : (∅ : Set R).DefinableFun L fun v => f v + g v :=
  hadd.comp (g := fun v => ![f v, g v]) (Fin.forall_fin_two.2 ⟨hf, hg⟩)

theorem definableFun_mul' [Mul R] (hmul : (∅ : Set R).DefinableFun L fun v : Fin 2 → R => v 0 * v 1)
    {α : Type*} {f g : (α → R) → R} (hf : (∅ : Set R).DefinableFun L f)
    (hg : (∅ : Set R).DefinableFun L g) : (∅ : Set R).DefinableFun L fun v => f v * g v :=
  hmul.comp (g := fun v => ![f v, g v]) (Fin.forall_fin_two.2 ⟨hf, hg⟩)

theorem definableFun_const' {c : R} (hc : (∅ : Set R).DefinableFun L fun _ : Fin 0 → R => c)
    {α : Type*} : (∅ : Set R).DefinableFun L fun _ : α → R => c :=
  hc.comp (g := fun _ => finZeroElim) finZeroElim

/-- In a ring of characteristic zero, the natural numbers are the sums of four squares of
integers. -/
theorem mem_range_natCast_iff [CommRing R] (x : R) :
    x ∈ range (Nat.cast : ℕ → R) ↔ ∃ w : Fin 4 → R, (∀ i, w i ∈ range (Int.cast : ℤ → R)) ∧
      x = w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3 := by
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
    refine ⟨![(a : R), b, c, d], fun i => ?_, ?_⟩
    · fin_cases i
      exacts [⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩, ⟨d, by simp⟩]
    · show ((n : ℕ) : R) = (a : R) * a + (b : R) * b + (c : R) * c + (d : R) * d
      rw [← h]
      push_cast
      ring
  · rintro ⟨w, hw, rfl⟩
    choose u hu using hw
    have hnn : 0 ≤ u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 := by
      linarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2),
        mul_self_nonneg (u 3)]
    refine ⟨(u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3).toNat, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, ← hu 0, ← hu 1, ← hu 2, ← hu 3]
    push_cast
    ring

/-- If the integers are definable in a commutative ring of characteristic zero, then so is `ℕ`
with its addition and multiplication. -/
theorem arithDef_of_ring [CommRing R] [CharZero R]
    (hzero : (∅ : Set R).DefinableFun L fun _ : Fin 0 → R => 0)
    (hone : (∅ : Set R).DefinableFun L fun _ : Fin 0 → R => 1)
    (hadd : (∅ : Set R).DefinableFun L fun v : Fin 2 → R => v 0 + v 1)
    (hmul : (∅ : Set R).DefinableFun L fun v : Fin 2 → R => v 0 * v 1)
    (hZ : (∅ : Set R).Definable L {u : Fin 1 → R | u 0 ∈ range (Int.cast : ℤ → R)}) :
    ArithDef (InterpDef L (Nat.cast : ℕ → R)) := by
  have var := fun {α : Type} (i : α) => definableFun_var (M := R) L i
  have hR : (∅ : Set R).Definable L {u : Fin 1 → R | u 0 ∈ range (Nat.cast : ℕ → R)} := by
    let sq := fun (i : Fin 4) =>
      definableFun_mul' hmul (var (Sum.inr i : Fin 1 ⊕ Fin 4)) (var (Sum.inr i))
    have hS := ((definable_iInter_of_finite fun i : Fin 4 =>
      hZ.preimage_comp fun _ => (Sum.inr i : Fin 1 ⊕ Fin 4)).inter
      ((var (Sum.inl 0 : Fin 1 ⊕ Fin 4)).ofPred_eq (definableFun_add' hadd
        (definableFun_add' hadd (definableFun_add' hadd (sq 0) (sq 1)) (sq 2)) (sq 3))))
    convert hS.exists_of_finite using 1
    ext u
    simp only [mem_ofPred_eq, mem_range_natCast_iff, mem_inter_iff, mem_iInter, mem_preimage,
      comp_apply, Sum.elim_inl, Sum.elim_inr]
  have hRi : ∀ {α : Type} (i : α), (∅ : Set R).Definable L
      {u : α → R | u i ∈ range (Nat.cast : ℕ → R)} := fun i => hR.preimage_comp fun _ => i
  refine arithDef_interp Nat.cast_injective hR ?_ ?_ ?_ ?_
  · convert (var (0 : Fin 1)).ofPred_eq (definableFun_const' hzero) using 1
    simp
  · convert (var (0 : Fin 1)).ofPred_eq (definableFun_const' hone) using 1
    simp
  · convert ((hRi 0).inter (hRi 1)).inter
      ((definableFun_add' hadd (var (0 : Fin 3)) (var 1)).ofPred_eq (var 2)) using 1
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_range]
    constructor
    · rintro ⟨a, b, h0, h1, h2⟩
      exact ⟨⟨⟨a, h0.symm⟩, ⟨b, h1.symm⟩⟩, by rw [h0, h1, h2]; push_cast; rfl⟩
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
      exact ⟨a, b, ha.symm, hb.symm, by rw [← h, ← ha, ← hb]; push_cast; rfl⟩
  · convert ((hRi 0).inter (hRi 1)).inter
      ((definableFun_mul' hmul (var (0 : Fin 3)) (var 1)).ofPred_eq (var 2)) using 1
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_range]
    constructor
    · rintro ⟨a, b, h0, h1, h2⟩
      exact ⟨⟨⟨a, h0.symm⟩, ⟨b, h1.symm⟩⟩, by rw [h0, h1, h2]; push_cast; rfl⟩
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
      exact ⟨a, b, ha.symm, hb.symm, by rw [← h, ← ha, ← hb]; push_cast; rfl⟩

variable [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)]

/-- **Undecidability for rings.** The theory of a commutative ring of characteristic zero in
which the integers are definable is undecidable. -/
theorem not_computable_of_ring [CommRing R] [CharZero R] {z o : L.Functions 0}
    {a : L.Functions 2} (hz : ∀ x, funMap z x = (0 : R)) (ho : ∀ x, funMap o x = (1 : R))
    (ha : ∀ x : Fin 2 → R, funMap a x = x 0 + x 1)
    (hmul : (∅ : Set R).DefinableFun L fun v : Fin 2 → R => v 0 * v 1)
    (hZ : (∅ : Set R).Definable L {u : Fin 1 → R | u 0 ∈ range (Int.cast : ℤ → R)})
    (p : ℕ → Prop) (hp : ComputablePred p) :
    ¬∀ φ : L.Sentence, p (Encodable.encode φ.listEncode) ↔ R ⊨ φ := by
  have hzero : (∅ : Set R).DefinableFun L fun _ : Fin 0 → R => 0 := by
    convert DefinableFun.fun_symbol (L := L) (M := R) z using 1
    funext x
    exact (hz x).symm
  have hone : (∅ : Set R).DefinableFun L fun _ : Fin 0 → R => 1 := by
    convert DefinableFun.fun_symbol (L := L) (M := R) o using 1
    funext x
    exact (ho x).symm
  have hadd : (∅ : Set R).DefinableFun L fun v : Fin 2 → R => v 0 + v 1 := by
    convert DefinableFun.fun_symbol (L := L) (M := R) a using 1
    funext x
    exact (ha x).symm
  exact not_computable_of_arithDef Nat.cast_injective
    (arithDef_of_ring hzero hone hadd hmul hZ) (fun x => by rw [hz]; simp)
    (fun x => by rw [ho]; simp) (fun x m h0 h1 => by rw [ha, h0, h1]; push_cast; rfl) p hp

end Ring

