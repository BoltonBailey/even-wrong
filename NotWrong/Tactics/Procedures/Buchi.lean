/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import EvenWrong.Tactics.DecisionProcedure
public import EvenWrong.Tactics.Languages

/-!
# Büchi arithmetic: `Th(ℕ, 0, 1, +, V_k)`

A tuple of numbers is written as a word over the alphabet of digit tuples, least significant digit
first. For every formula there is a finite automaton accepting exactly the words of the tuples
satisfying it (Büchi; Bruyère). Atomic relations are recognized directly: `x = y`, `x = 0`, `x = 1`,
`x + y = z` (with a carry) and `y = V_k x` (looking for the first nonzero digit of `x`). Boolean
connectives are products of automata and `∃` is a projection, determinized by the subset
construction. A projected variable may need more digits than the others, so a set of states accepts
when an accepting state is reachable from it along letters that are zero outside the projected
variable; this saturation is computed by iterating until it is stable.
-/

@[expose] public section

namespace FODecide.Buchi

/-! ### Lazy bounds

The bound on the number of states of an automaton is a tower of exponentials in the size of the
formula, far too large to compute. It is only used as fuel for a loop that stops at a fixpoint, so
it is a unary number of a type of its own (the kernel computes with `ℕ` in binary, which would
force the whole number), built by operations that produce a successor without evaluating their
arguments: the kernel then only unfolds as much of it as the loop uses. -/

/-- Unary natural numbers, evaluated lazily. -/
inductive Fuel
  | zero
  | succ (f : Fuel)

namespace Fuel

/-- The value. -/
def val : Fuel → ℕ
  | zero => 0
  | succ f => f.val + 1

/-- A small number. -/
def ofNat : ℕ → Fuel
  | 0 => zero
  | n + 1 => succ (ofNat n)

/-- Addition, by recursion on the second argument. -/
def add (a : Fuel) : Fuel → Fuel
  | zero => a
  | succ b => succ (add a b)

/-- Multiplication, by recursion on the second argument. -/
def mul (a : Fuel) : Fuel → Fuel
  | zero => zero
  | succ b => add (mul a b) a

/-- `2 ^ n - 1`. -/
def pow2m1 : Fuel → Fuel
  | zero => zero
  | succ n => succ (add (pow2m1 n) (pow2m1 n))

@[simp] theorem val_ofNat (n : ℕ) : (ofNat n).val = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, val, ih]

@[simp] theorem val_add (a b : Fuel) : (add a b).val = a.val + b.val := by
  induction b with
  | zero => rfl
  | succ b ih => simp [add, val, ih]; omega

@[simp] theorem val_mul (a b : Fuel) : (mul a b).val = a.val * b.val := by
  induction b with
  | zero => simp [mul, val]
  | succ b ih => simp [mul, val, ih, Nat.mul_succ]

theorem val_pow2m1 (n : Fuel) : (pow2m1 n).val + 1 = 2 ^ n.val := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow2m1, val, val_add, pow_succ]; omega

end Fuel

/-! ### Automata -/

/-- A complete deterministic finite automaton over the alphabet `α`, with a bound `size` on its
number of states. -/
structure DFA (α : Type) where
  /-- The states. -/
  σ : Type
  [dec : DecidableEq σ]
  [fin : Fintype σ]
  /-- A bound on the number of states. -/
  size : Fuel
  hsize : Fintype.card σ ≤ size.val
  /-- The initial state. -/
  start : σ
  /-- The transition function. -/
  step : σ → α → σ
  /-- The accepting states. -/
  acc : σ → Bool

attribute [instance] DFA.dec DFA.fin

namespace DFA

variable {α β : Type}

/-- The state reached from `s` after reading `w`. -/
def run (D : DFA α) (s : D.σ) (w : List α) : D.σ := w.foldl D.step s

/-- Whether `w` is accepted. -/
def accepts (D : DFA α) (w : List α) : Bool := D.acc (D.run D.start w)

@[simp] theorem run_nil (D : DFA α) (s : D.σ) : D.run s [] = s := rfl

@[simp] theorem run_cons (D : DFA α) (s : D.σ) (a : α) (w : List α) :
    D.run s (a :: w) = D.run (D.step s a) w := rfl

theorem run_append (D : DFA α) (s : D.σ) (u w : List α) :
    D.run s (u ++ w) = D.run (D.run s u) w := List.foldl_append

/-- The automaton accepting no word. -/
def empty : DFA α where
  σ := Unit
  size := .ofNat 1
  hsize := by simp
  start := ()
  step _ _ := ()
  acc _ := false

@[simp] theorem accepts_empty (w : List α) : (empty : DFA α).accepts w = false := rfl

/-- The product automaton, combining acceptance with `f`. -/
def prod (D E : DFA α) (f : Bool → Bool → Bool) : DFA α where
  σ := D.σ × E.σ
  size := D.size.mul E.size
  hsize := by rw [Fintype.card_prod, Fuel.val_mul]; exact Nat.mul_le_mul D.hsize E.hsize
  start := (D.start, E.start)
  step p a := (D.step p.1 a, E.step p.2 a)
  acc p := f (D.acc p.1) (E.acc p.2)

theorem run_prod (D E : DFA α) (f : Bool → Bool → Bool) (s : D.σ) (t : E.σ) (w : List α) :
    (D.prod E f).run (s, t) w = (D.run s w, E.run t w) := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih => exact ih _ _

@[simp] theorem accepts_prod (D E : DFA α) (f : Bool → Bool → Bool) (w : List α) :
    (D.prod E f).accepts w = f (D.accepts w) (E.accepts w) := by
  change (D.prod E f).acc ((D.prod E f).run (D.start, E.start) w) = _
  rw [run_prod]; rfl

/-- The complement. -/
def compl (D : DFA α) : DFA α where
  σ := D.σ
  size := D.size
  hsize := D.hsize
  start := D.start
  step := D.step
  acc s := !D.acc s

@[simp] theorem accepts_compl (D : DFA α) (w : List α) : D.compl.accepts w = !D.accepts w := rfl

/-- Relabelling the letters. -/
def comap (D : DFA α) (g : β → α) : DFA β where
  σ := D.σ
  size := D.size
  hsize := D.hsize
  start := D.start
  step s b := D.step s (g b)
  acc := D.acc

theorem run_comap (D : DFA α) (g : β → α) (s : D.σ) (w : List β) :
    (D.comap g).run s w = D.run s (w.map g) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

@[simp] theorem accepts_comap (D : DFA α) (g : β → α) (w : List β) :
    (D.comap g).accepts w = D.accepts (w.map g) := by
  rw [accepts, accepts, ← run_comap]; rfl

/-! ### Projection -/

/-- One step of saturation: add the states reachable by one letter of `Z`. -/
def grow (D : DFA β) (Z : Finset β) (T : Finset D.σ) : Finset D.σ :=
  T ∪ T.biUnion fun s => Z.image (D.step s)

/-- Saturation of `T` under the letters of `Z`, iterated at most `f` times. -/
def sat (D : DFA β) (Z : Finset β) : Fuel → Finset D.σ → Finset D.σ
  | .zero, T => T
  | .succ f, T => if grow D Z T ⊆ T then T else sat D Z f (grow D Z T)

/-- The states reachable from `T` along words of letters of `Z`. -/
def Reach (D : DFA β) (Z : Finset β) (T : Finset D.σ) (s' : D.σ) : Prop :=
  ∃ s ∈ T, ∃ u : List β, (∀ b ∈ u, b ∈ Z) ∧ D.run s u = s'

theorem subset_grow (D : DFA β) (Z : Finset β) (T : Finset D.σ) : T ⊆ grow D Z T :=
  Finset.subset_union_left

theorem reach_of_mem_grow {D : DFA β} {Z : Finset β} {T : Finset D.σ} {s' : D.σ}
    (h : s' ∈ grow D Z T) : Reach D Z T s' := by
  rcases Finset.mem_union.1 h with h | h
  · exact ⟨s', h, [], by simp, rfl⟩
  · obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, [b], by simpa using hb, rfl⟩

theorem reach_trans {D : DFA β} {Z : Finset β} {T T' : Finset D.σ}
    (h : ∀ s ∈ T', Reach D Z T s) {s' : D.σ} (h' : Reach D Z T' s') : Reach D Z T s' := by
  obtain ⟨s, hs, u, hu, rfl⟩ := h'
  obtain ⟨r, hr, v, hv, rfl⟩ := h s hs
  refine ⟨r, hr, v ++ u, fun b hb => ?_, run_append _ _ _ _⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact hv b hb
  · exact hu b hb

theorem reach_of_mem_sat {D : DFA β} {Z : Finset β} :
    ∀ (f : Fuel) (T : Finset D.σ) (s' : D.σ), s' ∈ sat D Z f T → Reach D Z T s'
  | .zero, T, s', h => ⟨s', h, [], by simp, rfl⟩
  | .succ f, T, s', h => by
    unfold sat at h
    split_ifs at h
    · exact ⟨s', h, [], by simp, rfl⟩
    · exact reach_trans (fun s hs => reach_of_mem_grow hs) (reach_of_mem_sat f _ s' h)

theorem subset_sat (D : DFA β) (Z : Finset β) :
    ∀ (f : Fuel) (T : Finset D.σ), T ⊆ sat D Z f T
  | .zero, _ => le_rfl
  | .succ f, T => by
    unfold sat
    split_ifs
    · exact le_rfl
    · exact (subset_grow D Z T).trans (subset_sat D Z f _)

/-- With enough iterations, the saturation is closed under the letters of `Z`. -/
theorem grow_sat_subset (D : DFA β) (Z : Finset β) :
    ∀ (f : Fuel) (T : Finset D.σ), Fintype.card D.σ ≤ T.card + f.val →
      grow D Z (sat D Z f T) ⊆ sat D Z f T
  | .zero, T, h => by
    have : T = Finset.univ := Finset.eq_univ_of_card T (le_antisymm (Finset.card_le_univ T) h)
    simp only [sat, this]
    exact Finset.subset_univ _
  | .succ f, T, h => by
    unfold sat
    split_ifs with hT
    · exact hT
    · apply grow_sat_subset D Z f
      have : T.card < (grow D Z T).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_grow D Z T,
          fun he => hT (he ▸ le_rfl)⟩)
      simp only [Fuel.val] at h
      omega

theorem mem_of_reach {D : DFA β} {Z : Finset β} {T S : Finset D.σ} (hTS : T ⊆ S)
    (hS : grow D Z S ⊆ S) {s' : D.σ} (h : Reach D Z T s') : s' ∈ S := by
  obtain ⟨s, hs, u, hu, rfl⟩ := h
  have hs' := hTS hs
  clear hs
  induction u generalizing s with
  | nil => exact hs'
  | cons b u ih =>
    exact ih (D.step s b) (fun c hc => hu c (List.mem_cons_of_mem _ hc)) (hS
      (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨s, hs', Finset.mem_image.2 ⟨b, hu b List.mem_cons_self, rfl⟩⟩)))

theorem mem_sat_iff (D : DFA β) (Z : Finset β) (T : Finset D.σ) (s' : D.σ) :
    s' ∈ sat D Z D.size T ↔ Reach D Z T s' :=
  ⟨reach_of_mem_sat _ _ _, mem_of_reach (subset_sat D Z _ T)
    (grow_sat_subset D Z _ T (D.hsize.trans (Nat.le_add_left _ _)))⟩

/-- The projection along `π : β → α`, given the fibres `lift a` of `π` and a padding letter `z`: it
accepts `w` when some word over `β` mapping to `w` followed by padding is accepted. -/
@[reducible] def proj (D : DFA β) (lift : α → Finset β) (z : α) : DFA α where
  σ := Finset D.σ
  size := .succ (Fuel.pow2m1 D.size)
  hsize := by
    rw [Fintype.card_finset, Fuel.val, Fuel.val_pow2m1]
    exact Nat.pow_le_pow_right two_pos D.hsize
  start := {D.start}
  step S a := S.biUnion fun s => (lift a).image (D.step s)
  acc S := decide (∃ s ∈ sat D (lift z) D.size S, D.acc s = true)

theorem mem_run_proj (D : DFA β) {π : β → α} {lift : α → Finset β}
    (hlift : ∀ a b, b ∈ lift a ↔ π b = a) (z : α) (S : Finset D.σ) (w : List α) (s' : D.σ) :
    s' ∈ (D.proj lift z).run S w ↔ ∃ s ∈ S, ∃ u : List β, u.map π = w ∧ D.run s u = s' := by
  induction w generalizing S with
  | nil =>
    constructor
    · intro h; exact ⟨s', h, [], rfl, rfl⟩
    · rintro ⟨s, hs, u, hu, rfl⟩
      rw [List.map_eq_nil_iff] at hu
      subst hu; exact hs
  | cons a w ih =>
    rw [run_cons, ih]
    constructor
    · rintro ⟨s1, hs1, u, hu, rfl⟩
      obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 hs1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
      exact ⟨s, hs, b :: u, by rw [List.map_cons, (hlift a b).1 hb, hu], rfl⟩
    · rintro ⟨s, hs, u, hu, rfl⟩
      cases u with
      | nil => exact absurd hu (by simp)
      | cons b u => ?_
      rw [List.map_cons, List.cons.injEq] at hu
      exact ⟨D.step s b, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2
        ⟨b, (hlift a b).2 hu.1, rfl⟩⟩, u, hu.2, rfl⟩

theorem accepts_proj (D : DFA β) {π : β → α} {lift : α → Finset β}
    (hlift : ∀ a b, b ∈ lift a ↔ π b = a) (z : α) (w : List α) :
    (D.proj lift z).accepts w = true ↔
      ∃ (u : List β) (j : ℕ), u.map π = w ++ List.replicate j z ∧ D.accepts u = true := by
  change decide _ = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨s, hs, hacc⟩
    obtain ⟨r, hr, v, hv, rfl⟩ := (mem_sat_iff _ _ _ _).1 hs
    obtain ⟨s0, hs0, u, hu, rfl⟩ := (mem_run_proj D hlift z _ w r).1 hr
    rw [Finset.mem_singleton.1 hs0] at hacc
    refine ⟨u ++ v, v.length, ?_, by rw [accepts, run_append]; exact hacc⟩
    rw [List.map_append, hu, List.eq_replicate_iff.2 ⟨List.length_map _, fun c hc => ?_⟩]
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact (hlift z b).1 (hv b hb)
  · rintro ⟨u, j, hu, hacc⟩
    have hlen : w.length ≤ u.length := by
      have := congrArg List.length hu; simp only [List.length_map, List.length_append] at this
      omega
    have h1 : (u.take w.length).map π = w := by
      rw [List.map_take, hu, List.take_left' rfl]
    have h2 : (u.drop w.length).map π = List.replicate j z := by
      rw [List.map_drop, hu, List.drop_left' rfl]
    have hr : D.run D.start (u.take w.length) ∈ (D.proj lift z).run {D.start} w :=
      (mem_run_proj D hlift z _ w _).2 ⟨D.start, Finset.mem_singleton_self _, _, h1, rfl⟩
    refine ⟨D.run D.start u, (mem_sat_iff _ _ _ _).2 ⟨_, hr, u.drop w.length, fun b hb => ?_, ?_⟩,
      hacc⟩
    · rw [hlift]
      have : π b ∈ (u.drop w.length).map π := List.mem_map_of_mem hb
      rw [h2] at this
      exact List.eq_of_mem_replicate this
    · rw [← run_append, List.take_append_drop]

end DFA

/-! ### Words and numbers -/

variable {b : ℕ}

/-- The numbers written by a word over digit tuples in base `b + 2`, least significant digit
first. -/
def val {n : ℕ} (w : List (Fin n → Fin (b + 2))) (i : Fin n) : ℕ :=
  w.foldr (fun a r => (a i : ℕ) + (b + 2) * r) 0

@[simp] theorem val_nil {n : ℕ} (i : Fin n) : val ([] : List (Fin n → Fin (b + 2))) i = 0 := rfl

@[simp] theorem val_cons {n : ℕ} (a : Fin n → Fin (b + 2)) (w : List (Fin n → Fin (b + 2)))
    (i : Fin n) : val (a :: w) i = a i + (b + 2) * val w i := rfl

theorem val_map {m n : ℕ} (g : Fin m → Fin n) (w : List (Fin n → Fin (b + 2))) (i : Fin m) :
    val (w.map fun a => a ∘ g) i = val w (g i) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem val_append_zero {n : ℕ} (w : List (Fin n → Fin (b + 2))) (j : ℕ) (i : Fin n) :
    val (w ++ List.replicate j 0) i = val w i := by
  induction w with
  | nil =>
    rw [List.nil_append]
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, val_cons, ih]; rfl
  | cons a w ih => simp [ih]

theorem digit_eq_iff {d e : Fin (b + 2)} {r s : ℕ} :
    (d : ℕ) + (b + 2) * r = e + (b + 2) * s ↔ d = e ∧ r = s := by
  constructor
  · intro h
    have h1 := congrArg (· % (b + 2)) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.2, Nat.mod_eq_of_lt e.2] at h1
    have hde : d = e := Fin.ext h1
    subst hde
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem digit_eq_zero_iff {d : Fin (b + 2)} {r : ℕ} :
    (d : ℕ) + (b + 2) * r = 0 ↔ d = 0 ∧ r = 0 := by
  constructor
  · intro h
    have h' := Nat.add_eq_zero_iff.1 h
    exact ⟨Fin.ext (by rw [Fin.val_zero]; exact h'.1),
      (Nat.mul_eq_zero.1 h'.2).resolve_left (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The base `b + 2` digits of `x`, padded or truncated to length `L`. -/
def digs : ℕ → ℕ → List (Fin (b + 2))
  | 0, _ => []
  | L + 1, x => ⟨x % (b + 2), Nat.mod_lt _ (by omega)⟩ :: digs L (x / (b + 2))

/-- The number written by a list of digits. -/
def dval (ds : List (Fin (b + 2))) : ℕ := ds.foldr (fun d r => (d : ℕ) + (b + 2) * r) 0

theorem length_digs (L x : ℕ) : (digs (b := b) L x).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [digs, ih]

theorem dval_digs (L x : ℕ) (hx : x < (b + 2) ^ L) : dval (digs (b := b) L x) = x := by
  induction L generalizing x with
  | zero => simp at hx; subst hx; rfl
  | succ L ih =>
    change x % (b + 2) + (b + 2) * dval (digs L (x / (b + 2))) = x
    rw [ih _ (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hx)), Nat.mod_add_div]

/-- Adding a last coordinate to each letter. -/
def snocWord {n : ℕ} (w : List (Fin n → Fin (b + 2))) (ds : List (Fin (b + 2))) :
    List (Fin (n + 1) → Fin (b + 2)) :=
  List.zipWith (fun a d => Fin.snoc (α := fun _ => Fin (b + 2)) a d) w ds

theorem snocWord_spec {n : ℕ} :
    ∀ (w : List (Fin n → Fin (b + 2))) (ds : List (Fin (b + 2))), w.length = ds.length →
      (snocWord w ds).map (fun c => c ∘ Fin.castSucc) = w ∧
        (∀ i, val (snocWord w ds) i.castSucc = val w i) ∧ val (snocWord w ds) (Fin.last n) = dval ds
  | [], [], _ => ⟨rfl, fun _ => rfl, rfl⟩
  | a :: w, d :: ds, h => by
    obtain ⟨h1, h2, h3⟩ := snocWord_spec w ds (by simpa using h)
    refine ⟨?_, fun i => ?_, ?_⟩
    · change (_ :: _) = _
      rw [List.cons.injEq]
      refine ⟨funext fun i => Fin.snoc_castSucc (α := fun _ => Fin (b + 2)) .., h1⟩
    · change ((Fin.snoc (α := fun _ => Fin (b + 2)) a d i.castSucc : Fin (b + 2)) : ℕ) +
        (b + 2) * val (snocWord w ds) i.castSucc = _
      rw [h2, Fin.snoc_castSucc]; rfl
    · change ((Fin.snoc (α := fun _ => Fin (b + 2)) a d (Fin.last n) : Fin (b + 2)) : ℕ) +
        (b + 2) * val (snocWord w ds) (Fin.last n) = _
      rw [h3, Fin.snoc_last]; rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

/-- The letters over `n + 1` variables extending a letter over `n` variables. -/
def liftLetter {n : ℕ} (a : Fin n → Fin (b + 2)) : Finset (Fin (n + 1) → Fin (b + 2)) :=
  Finset.univ.map ⟨fun d => Fin.snoc (α := fun _ => Fin (b + 2)) a d, fun d e h => by
    simpa using congrFun h (Fin.last n)⟩

theorem mem_liftLetter {n : ℕ} (a : Fin n → Fin (b + 2)) (c : Fin (n + 1) → Fin (b + 2)) :
    c ∈ liftLetter a ↔ c ∘ Fin.castSucc = a := by
  simp only [liftLetter, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨d, rfl⟩; funext i
    exact Fin.snoc_castSucc (α := fun _ => Fin (b + 2)) ..
  · rintro rfl; exact ⟨c (Fin.last n), Fin.snoc_init_self c⟩

/-- Projecting away the last variable: `∃ x`. -/
@[reducible] def projLast {n : ℕ} (D : DFA (Fin (n + 1) → Fin (b + 2))) :
    DFA (Fin n → Fin (b + 2)) :=
  D.proj liftLetter 0

theorem accepts_projLast {n : ℕ} (D : DFA (Fin (n + 1) → Fin (b + 2)))
    (P : (Fin (n + 1) → ℕ) → Prop) (hD : ∀ u, D.accepts u = true ↔ P (val u))
    (w : List (Fin n → Fin (b + 2))) :
    (projLast D).accepts w = true ↔ ∃ x, P (Fin.snoc (α := fun _ => ℕ) (val w) x) := by
  rw [DFA.accepts_proj D mem_liftLetter]
  constructor
  · rintro ⟨u, j, hu, hacc⟩
    refine ⟨val u (Fin.last n), ?_⟩
    have : val u = Fin.snoc (α := fun _ => ℕ) (val w) (val u (Fin.last n)) := by
      funext i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]
      | cast i => rw [Fin.snoc_castSucc, ← val_map, hu, val_append_zero]
    rw [← this]; exact (hD u).1 hacc
  · rintro ⟨x, hx⟩
    have hL : x < (b + 2) ^ (w.length + x) :=
      (Nat.lt_pow_self (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hlen : (w ++ List.replicate x 0).length = (digs (b := b) (w.length + x) x).length := by
      simp [length_digs]
    obtain ⟨h1, h2, h3⟩ := snocWord_spec _ _ hlen
    refine ⟨_, x, h1, (hD _).2 ?_⟩
    have : val (snocWord (w ++ List.replicate x 0) (digs (w.length + x) x)) =
        Fin.snoc (α := fun _ => ℕ) (val w) x := by
      funext i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last, h3, dval_digs _ _ hL]
      | cast i => rw [Fin.snoc_castSucc, h2, val_append_zero]
    rw [this]; exact hx

/-! ### Basic automata -/

section Basic

variable {n : ℕ}

/-- The automaton checking a condition on every letter. -/
@[reducible] def every (p : (Fin n → Fin (b + 2)) → Bool) : DFA (Fin n → Fin (b + 2)) where
  σ := Bool
  size := .ofNat 2
  hsize := by simp
  start := true
  step s a := s && p a
  acc s := s

theorem accepts_every (p : (Fin n → Fin (b + 2)) → Bool) (w : List (Fin n → Fin (b + 2))) :
    (every p).accepts w = true ↔ ∀ a ∈ w, p a = true := by
  have key : ∀ s, (every p).run s w = (s && w.all p) := by
    induction w with
    | nil => intro s; cases s <;> rfl
    | cons a w ih =>
      intro s; rw [DFA.run_cons, ih]; simp only [List.all_cons]; exact Bool.and_assoc _ _ _
  change (every p).run true w = true ↔ _
  rw [key]; simp

/-- `x_i = x_j`. -/
@[reducible] def eqA (i j : Fin n) : DFA (Fin n → Fin (b + 2)) := every fun a => decide (a i = a j)

theorem accepts_eqA (i j : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (eqA i j).accepts w = true ↔ val w i = val w j := by
  rw [eqA, accepts_every]
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.forall_mem_cons, decide_eq_true_eq] at ih ⊢
    rw [ih, val_cons, val_cons, digit_eq_iff]

/-- `x_i = 0`. -/
@[reducible] def zeroA (i : Fin n) : DFA (Fin n → Fin (b + 2)) := every fun a => decide (a i = 0)

theorem accepts_zeroA (i : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (zeroA i).accepts w = true ↔ val w i = 0 := by
  rw [zeroA, accepts_every]
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.forall_mem_cons, decide_eq_true_eq] at ih ⊢
    rw [ih, val_cons, digit_eq_zero_iff]

theorem val_cons_eq_one {a : Fin (b + 2)} {r : ℕ} : (a : ℕ) + (b + 2) * r = 1 ↔ a = 1 ∧ r = 0 := by
  have h1 : ((1 : Fin (b + 2)) : ℕ) + (b + 2) * 0 = 1 := by simp
  constructor
  · intro h; exact digit_eq_iff.1 (h.trans h1.symm)
  · rintro ⟨rfl, rfl⟩; exact h1

/-- `x_i = 1`: states `0` (start), `1` (read the digit `1`, then only zeros), `2` (reject). -/
@[reducible] def oneA (i : Fin n) : DFA (Fin n → Fin (b + 2)) where
  σ := Fin 3
  size := .ofNat 3
  hsize := by simp
  start := 0
  step s a := if s = 0 then (if a i = 1 then 1 else 2) else if s = 1 then
    (if a i = 0 then 1 else 2) else 2
  acc s := decide (s = 1)

theorem oneA_run_two (i : Fin n) (w : List (Fin n → Fin (b + 2))) : (oneA i).run 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem oneA_run_one (i : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (oneA i).acc ((oneA i).run 1 w) = true ↔ val w i = 0 := by
  induction w with
  | nil => simp [oneA]
  | cons a w ih =>
    rw [DFA.run_cons, val_cons, digit_eq_zero_iff]
    by_cases h : a i = 0
    · have : (oneA i).step 1 a = 1 := by simp [oneA, h]
      rw [this, ih]; simp [h]
    · have : (oneA i).step 1 a = 2 := by simp [oneA, h]
      rw [this, oneA_run_two]; simp [oneA, h]

theorem accepts_oneA (i : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (oneA i).accepts w = true ↔ val w i = 1 := by
  change (oneA i).acc ((oneA i).run 0 w) = true ↔ _
  cases w with
  | nil => simp [oneA]
  | cons a w =>
    rw [DFA.run_cons, val_cons, val_cons_eq_one]
    by_cases h : a i = 1
    · have : (oneA i).step 0 a = 1 := by simp [oneA, h]
      rw [this, oneA_run_one]; simp [h]
    · have : (oneA i).step 0 a = 2 := by simp [oneA, h]
      rw [this, oneA_run_two]; simp [oneA, h]

/-- `x_i + x_j = x_l`: states `0` and `1` are the carry, `2` rejects. -/
@[reducible] def addA (i j l : Fin n) : DFA (Fin n → Fin (b + 2)) where
  σ := Fin 3
  size := .ofNat 3
  hsize := by simp
  start := 0
  step s a := if s = 2 then 2 else
    if ((a i : ℕ) + a j + s) % (b + 2) = a l then
      (if (a i : ℕ) + a j + s < b + 2 then 0 else 1) else 2
  acc s := decide (s = 0)

theorem addA_run_two (i j l : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (addA i j l).run 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem addA_run (i j l : Fin n) (w : List (Fin n → Fin (b + 2))) (c : Fin 3) (hc : c.val ≤ 1) :
    (addA i j l).acc ((addA i j l).run c w) = true ↔ val w i + val w j + c = val w l := by
  induction w generalizing c with
  | nil =>
    simp only [DFA.run_nil, val_nil, zero_add, addA, decide_eq_true_eq, Fin.ext_iff,
      Fin.val_zero]
  | cons a w ih =>
    rw [DFA.run_cons, val_cons, val_cons, val_cons]
    have hc2 : c ≠ 2 := fun h => by subst h; simp at hc
    set t := (a i : ℕ) + a j + c with ht
    have hai := (a i).2
    have haj := (a j).2
    have htB : t < 2 * (b + 2) := by omega
    have key : (a i : ℕ) + (b + 2) * val w i + ((a j : ℕ) + (b + 2) * val w j) + c =
        ((⟨t % (b + 2), Nat.mod_lt _ (by omega)⟩ : Fin (b + 2)) : ℕ) +
          (b + 2) * (t / (b + 2) + val w i + val w j) := by
      have := Nat.mod_add_div t (b + 2)
      simp only
      nlinarith
    rw [key, digit_eq_iff, Fin.ext_iff]
    change _ ↔ t % (b + 2) = a l ∧ _
    by_cases h : t % (b + 2) = a l
    · have hdiv : t / (b + 2) = if t < b + 2 then 0 else 1 := by
        split_ifs with h'
        · exact Nat.div_eq_of_lt h'
        · exact Nat.div_eq_of_lt_le (by omega) (by omega)
      have hstep : (addA i j l).step c a = if t < b + 2 then 0 else 1 := by
        simp only [addA, hc2, if_false, ← ht, h, if_true]
      rw [hstep, ih _ (by split_ifs <;> simp)]
      simp only [h, true_and, hdiv]
      split_ifs <;> simp <;> omega
    · have hstep : (addA i j l).step c a = 2 := by
        simp only [addA, hc2, if_false, ← ht, h]
      rw [hstep, addA_run_two]
      simp [addA, h]

theorem accepts_addA (i j l : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (addA i j l).accepts w = true ↔ val w i + val w j = val w l :=
  addA_run i j l w 0 (by simp)

end Basic

/-! ### The automaton of `y = V_k x` -/

/-- `V_k x`, the largest power of `k` dividing `x` (`1` for `x = 0`), for `k = b + 2`. -/
def Vf (b x : ℕ) : ℕ := (b + 2) ^ padicValNat (b + 2) x

theorem Vf_zero : Vf b 0 = 1 := by
  unfold Vf; rw [Nat.padicValNat_def]; simp

theorem Vf_digit {d : Fin (b + 2)} (hd : d ≠ 0) (r : ℕ) : Vf b (d + (b + 2) * r) = 1 := by
  have hnd : ¬(b + 2) ∣ (d : ℕ) + (b + 2) * r := by
    intro h
    have := (Nat.dvd_add_left (Nat.dvd_mul_right (b + 2) r)).1 h
    exact hd (Fin.ext (Nat.eq_zero_of_dvd_of_lt this d.2))
  unfold Vf
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnd, pow_zero]

theorem Vf_mul {r : ℕ} (hr : r ≠ 0) : Vf b ((b + 2) * r) = (b + 2) * Vf b r := by
  rw [Vf, Vf, Nat.padicValNat_def, Nat.padicValNat_def, multiplicity_base_mul (by omega) hr,
    pow_succ']

theorem digit_eq_mul {d : Fin (b + 2)} {r s : ℕ} :
    (d : ℕ) + (b + 2) * r = (b + 2) * s ↔ d = 0 ∧ r = s := by
  have : (b + 2) * s = ((0 : Fin (b + 2)) : ℕ) + (b + 2) * s := by simp
  rw [this, digit_eq_iff]

section V

variable {n : ℕ}

/-- `x_j = V_k x_i`. States: `0` start, `1` all digits of `x_i` so far zero, `2` the first nonzero
digit of `x_i` was matched by the digit `1` of `x_j`, `3` guessing `x_i = 0` and `x_j = 1`,
`4` reject. -/
@[reducible] def vA (i j : Fin n) : DFA (Fin n → Fin (b + 2)) where
  σ := Fin 5
  size := .ofNat 5
  hsize := by simp
  start := 0
  step s a :=
    if s = 0 then
      (if a i ≠ 0 then (if a j = 1 then 2 else 4) else
        if a j = 1 then 3 else if a j = 0 then 1 else 4)
    else if s = 1 then
      (if a i ≠ 0 then (if a j = 1 then 2 else 4) else if a j = 0 then 1 else 4)
    else if s = 2 then (if a j = 0 then 2 else 4)
    else if s = 3 then (if a i = 0 ∧ a j = 0 then 3 else 4)
    else 4
  acc s := decide (s = 2 ∨ s = 3)

theorem vA_run_four (i j : Fin n) (w : List (Fin n → Fin (b + 2))) : (vA i j).run 4 w = 4 := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem vA_acc_four (i j : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (vA i j).acc ((vA i j).run 4 w) = false := by
  rw [vA_run_four]; rfl

theorem vA_run_two (i j : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (vA i j).acc ((vA i j).run 2 w) = true ↔ val w j = 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [DFA.run_cons, val_cons, digit_eq_zero_iff]
    by_cases h : a j = 0
    · have : (vA i j).step 2 a = 2 := by simp [h]
      rw [this, ih]; simp [h]
    · have : (vA i j).step 2 a = 4 := by simp [h]
      rw [this, vA_acc_four]; simp [h]

theorem vA_run_three (i j : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (vA i j).acc ((vA i j).run 3 w) = true ↔ val w i = 0 ∧ val w j = 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [DFA.run_cons, val_cons, val_cons, digit_eq_zero_iff, digit_eq_zero_iff]
    by_cases h : a i = 0 ∧ a j = 0
    · have : (vA i j).step 3 a = 3 := by simp [h]
      rw [this, ih]; simp [h]
    · have : (vA i j).step 3 a = 4 := by simp only [vA]; simp [h]
      rw [this, vA_acc_four]
      constructor
      · intro h'; cases h'
      · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact absurd ⟨h1, h2⟩ h

/-- After a nonzero digit of `x_i`. -/
theorem vA_nonzero (i j : Fin n) (a : Fin n → Fin (b + 2)) (w : List (Fin n → Fin (b + 2)))
    (s : Fin 5) (hs : s = 0 ∨ s = 1) (h : a i ≠ 0) :
    (vA i j).acc ((vA i j).run s (a :: w)) = true ↔
      (a i : ℕ) + (b + 2) * val w i ≠ 0 ∧
        (a j : ℕ) + (b + 2) * val w j = Vf b ((a i : ℕ) + (b + 2) * val w i) := by
  rw [DFA.run_cons]
  have hne : (a i : ℕ) + (b + 2) * val w i ≠ 0 := fun h' => h (digit_eq_zero_iff.1 h').1
  by_cases h' : a j = 1
  · have : (vA i j).step s a = 2 := by rcases hs with rfl | rfl <;> simp [h, h']
    rw [this, vA_run_two, Vf_digit h, val_cons_eq_one]; simp only [h', true_and, ne_eq, hne,
      not_false_eq_true]
  · have : (vA i j).step s a = 4 := by rcases hs with rfl | rfl <;> simp [h, h']
    rw [this, vA_acc_four, Vf_digit h, val_cons_eq_one]; simp [h']

theorem vA_run_one (i j : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (vA i j).acc ((vA i j).run 1 w) = true ↔ val w i ≠ 0 ∧ val w j = Vf b (val w i) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : a i = 0
    · rw [val_cons, val_cons, DFA.run_cons]
      have h0 : ((a i : Fin (b + 2)) : ℕ) = 0 := by simp [h]
      rw [h0, zero_add]
      by_cases hx : val w i = 0
      · rw [hx, mul_zero, Vf_zero]
        by_cases h' : a j = 0
        · have : (vA i j).step 1 a = 1 := by simp [h, h']
          rw [this, ih, hx]; simp
        · have : (vA i j).step 1 a = 4 := by simp [h, h']
          rw [this, vA_acc_four]; simp
      · rw [Vf_mul hx, digit_eq_mul]
        have hBx : (b + 2) * val w i ≠ 0 := Nat.mul_ne_zero (by omega) hx
        by_cases h' : a j = 0
        · have : (vA i j).step 1 a = 1 := by simp [h, h']
          rw [this, ih]; simp [hx, hBx, h']
        · have : (vA i j).step 1 a = 4 := by simp [h, h']
          rw [this, vA_acc_four]; simp [h']
    · exact vA_nonzero i j a w 1 (Or.inr rfl) h

theorem accepts_vA (i j : Fin n) (w : List (Fin n → Fin (b + 2))) :
    (vA i j).accepts w = true ↔ val w j = Vf b (val w i) := by
  change (vA i j).acc ((vA i j).run 0 w) = true ↔ _
  cases w with
  | nil => simp [Vf_zero]
  | cons a w =>
    by_cases h : a i = 0
    · rw [val_cons, val_cons, DFA.run_cons]
      have h0 : ((a i : Fin (b + 2)) : ℕ) = 0 := by simp [h]
      rw [h0, zero_add]
      by_cases hx : val w i = 0
      · rw [hx, mul_zero, Vf_zero, val_cons_eq_one]
        by_cases h' : a j = 1
        · have : (vA i j).step 0 a = 3 := by simp [h, h']
          rw [this, vA_run_three, hx]; simp [h']
        · by_cases h'' : a j = 0
          · have : (vA i j).step 0 a = 1 := by simp [h, h', h'']
            rw [this, vA_run_one, hx]; simp [h']
          · have : (vA i j).step 0 a = 4 := by simp [h, h', h'']
            rw [this, vA_acc_four]; simp [h']
      · rw [Vf_mul hx, digit_eq_mul]
        by_cases h' : a j = 1
        · have : (vA i j).step 0 a = 3 := by simp [h, h']
          rw [this, vA_run_three]; simp [hx, h']
        · by_cases h'' : a j = 0
          · have : (vA i j).step 0 a = 1 := by simp [h, h', h'']
            rw [this, vA_run_one]; simp [hx, h'']
          · have : (vA i j).step 0 a = 4 := by simp [h, h', h'']
            rw [this, vA_acc_four]; simp [h'']
    · have := vA_nonzero i j a w 0 (Or.inl rfl) h
      rw [this, val_cons, val_cons]
      exact and_iff_right (fun h' => h (digit_eq_zero_iff.1 h').1)

end V

/-! ### Terms and formulas -/

open FirstOrder FirstOrder.Language Structure FODecide.Theories

/-- Intersection. -/
@[reducible] def inter {α : Type} (D E : DFA α) : DFA α := D.prod E (· && ·)

@[simp] theorem accepts_inter {α : Type} (D E : DFA α) (w : List α) :
    (inter D E).accepts w = true ↔ D.accepts w = true ∧ E.accepts w = true := by
  simp [inter]

/-- Renaming the variables. -/
@[reducible] def rename {m n : ℕ} (D : DFA (Fin m → Fin (b + 2))) (g : Fin m → Fin n) :
    DFA (Fin n → Fin (b + 2)) := D.comap fun a => a ∘ g

theorem accepts_rename {m n : ℕ} (D : DFA (Fin m → Fin (b + 2))) (g : Fin m → Fin n)
    (P : (Fin m → ℕ) → Prop) (hD : ∀ u, D.accepts u = true ↔ P (val u))
    (w : List (Fin n → Fin (b + 2))) : (rename D g).accepts w = true ↔ P (fun i => val w (g i)) := by
  rw [rename, DFA.accepts_comap, hD]
  exact iff_of_eq (congrArg P (funext fun i => val_map g w i))

/-- The graph of `t₁ + t₂` from the graphs of `t₁` and `t₂`: the variables are `x`, `y`, `y₁`,
`y₂`, and `y₁`, `y₂` are projected away. -/
def addGraph {n : ℕ} (G₁ G₂ : DFA (Fin (n + 1) → Fin (b + 2))) : DFA (Fin (n + 1) → Fin (b + 2)) :=
  projLast <| projLast <| inter (inter
    (rename G₁ (Fin.lastCases (Fin.last (n + 1)).castSucc fun i => i.castSucc.castSucc.castSucc))
    (rename G₂ (Fin.lastCases (Fin.last (n + 2)) fun i => i.castSucc.castSucc.castSucc)))
    (addA (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc)

/-- The graph of `V_k t` from the graph of `t`: the variables are `x`, `y`, `y₁`. -/
def vGraph {n : ℕ} (G : DFA (Fin (n + 1) → Fin (b + 2))) : DFA (Fin (n + 1) → Fin (b + 2)) :=
  projLast <| inter
    (rename G (Fin.lastCases (Fin.last (n + 1)) fun i => i.castSucc.castSucc))
    (vA (Fin.last (n + 1)) (Fin.last n).castSucc)

/-- An automaton for the graph `y = t x` of a term, `y` being the last variable. -/
def graph {n : ℕ} : addUnaryLang.Term (Empty ⊕ Fin n) → DFA (Fin (n + 1) → Fin (b + 2))
  | .var (.inl e) => e.elim
  | .var (.inr i) => eqA i.castSucc (Fin.last n)
  | .func AddUnaryFunc.zero _ => zeroA (Fin.last n)
  | .func AddUnaryFunc.one _ => oneA (Fin.last n)
  | .func AddUnaryFunc.add ts => addGraph (graph (ts 0)) (graph (ts 1))
  | .func AddUnaryFunc.f ts => vGraph (graph (ts 0))

theorem graph_spec {n : ℕ} (t : addUnaryLang.Term (Empty ⊕ Fin n))
    (u : List (Fin (n + 1) → Fin (b + 2))) :
    (graph t).accepts u = true ↔ val u (Fin.last n) =
      letI := addUnaryStructure (Vf b); t.realize (Sum.elim Empty.elim fun i => val u i.castSucc) := by
  letI := addUnaryStructure (Vf b)
  induction t generalizing u with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · rw [graph, accepts_eqA]; exact eq_comm
  | @func l f ts ih =>
    cases f with
    | zero => rw [graph, accepts_zeroA]; rfl
    | one => rw [graph, accepts_oneA]; rfl
    | add =>
      have ih0 := fun u => ih 0 u
      have ih1 := fun u => ih 1 u
      rw [graph, addGraph]
      let Pin : (Fin (n + 1 + 1 + 1) → ℕ) → Prop := fun z =>
          (z (Fin.last (n + 1)).castSucc = (ts 0).realize (Sum.elim Empty.elim fun i =>
            z i.castSucc.castSucc.castSucc) ∧
          z (Fin.last (n + 2)) = (ts 1).realize (Sum.elim Empty.elim fun i =>
            z i.castSucc.castSucc.castSucc)) ∧
          z (Fin.last (n + 1)).castSucc + z (Fin.last (n + 2)) = z (Fin.last n).castSucc.castSucc
      have hin : ∀ u'', (inter (inter
          (rename (graph (ts 0)) (Fin.lastCases (Fin.last (n + 1)).castSucc
            fun i => i.castSucc.castSucc.castSucc))
          (rename (graph (ts 1)) (Fin.lastCases (Fin.last (n + 2))
            fun i => i.castSucc.castSucc.castSucc)))
          (addA (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
            (Fin.last n).castSucc.castSucc)).accepts u'' = true ↔ Pin (val u'') := fun u'' => by
        rw [accepts_inter, accepts_inter, accepts_addA,
          accepts_rename _ _ (fun z => z (Fin.last n) = (ts 0).realize (Sum.elim Empty.elim
            fun i => z i.castSucc)) ih0,
          accepts_rename _ _ (fun z => z (Fin.last n) = (ts 1).realize (Sum.elim Empty.elim
            fun i => z i.castSucc)) ih1]
        simp only [Pin, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hmid := accepts_projLast _ Pin hin
      rw [accepts_projLast _ (fun z => ∃ x, Pin (Fin.snoc z x)) hmid]
      simp only [Pin, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨y₁, y₂, ⟨h₁, h₂⟩, h⟩
        rw [← h, h₁, h₂]; rfl
      · intro h
        exact ⟨_, _, ⟨rfl, rfl⟩, h.symm⟩
    | f =>
      have ih0 := fun u => ih 0 u
      rw [graph, vGraph]
      let Pin : (Fin (n + 1 + 1) → ℕ) → Prop := fun z =>
          z (Fin.last (n + 1)) = (ts 0).realize (Sum.elim Empty.elim fun i =>
            z i.castSucc.castSucc) ∧ z (Fin.last n).castSucc = Vf b (z (Fin.last (n + 1)))
      have hin : ∀ u'', (inter
          (rename (graph (ts 0)) (Fin.lastCases (Fin.last (n + 1)) fun i => i.castSucc.castSucc))
          (vA (Fin.last (n + 1)) (Fin.last n).castSucc)).accepts u'' = true ↔
            Pin (val u'') := fun u'' => by
        rw [accepts_inter, accepts_vA,
          accepts_rename _ _ (fun z => z (Fin.last n) = (ts 0).realize (Sum.elim Empty.elim
            fun i => z i.castSucc)) ih0]
        simp only [Pin, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [accepts_projLast _ Pin hin]
      simp only [Pin, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨y₁, h₁, h⟩
        rw [h, h₁]; rfl
      · intro h
        exact ⟨_, rfl, h⟩

/-- An automaton for a formula. -/
def compile : {n : ℕ} → addUnaryLang.BoundedFormula Empty n → DFA (Fin n → Fin (b + 2))
  | _, .falsum => DFA.empty
  | _, .equal t₁ t₂ => projLast (inter (graph t₁) (graph t₂))
  | _, .rel r _ => (r : Empty).elim
  | _, .imp φ ψ => (compile φ).prod (compile ψ) fun p q => !p || q
  | _, .all φ => (projLast (compile φ).compl).compl

theorem compile_spec {n : ℕ} (φ : addUnaryLang.BoundedFormula Empty n)
    (w : List (Fin n → Fin (b + 2))) :
    (compile φ).accepts w = true ↔
      letI := addUnaryStructure (Vf b); φ.Realize Empty.elim (val w) := by
  letI := addUnaryStructure (Vf b)
  induction φ with
  | falsum => simp [compile, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    rw [compile]
    refine (accepts_projLast _ (fun z => z (Fin.last _) = t₁.realize (Sum.elim Empty.elim
      fun i => z i.castSucc) ∧ z (Fin.last _) = t₂.realize (Sum.elim Empty.elim
      fun i => z i.castSucc)) (fun u => by rw [accepts_inter, graph_spec, graph_spec]) w).trans ?_
    simp only [Fin.snoc_last, Fin.snoc_castSucc, BoundedFormula.Realize]
    constructor
    · rintro ⟨y, h₁, h₂⟩; rw [← h₁, ← h₂]
    · intro h; exact ⟨_, rfl, h⟩
  | rel r _ => exact (r : Empty).elim
  | imp φ ψ ihφ ihψ =>
    rw [compile, DFA.accepts_prod, BoundedFormula.realize_imp]
    have h1 := ihφ w
    have h2 := ihψ w
    revert h1 h2
    cases (compile φ).accepts w <;> cases (compile ψ).accepts w <;> simp <;> tauto
  | all φ ih =>
    rw [compile, DFA.accepts_compl, Bool.not_eq_true', ← Bool.not_eq_true,
      accepts_projLast _ (fun z => ¬ φ.Realize Empty.elim z) (fun u => by
        rw [DFA.accepts_compl, Bool.not_eq_true', ← Bool.not_eq_true]; exact not_congr (ih u))]
    simp [BoundedFormula.realize_all]

/-! ### The decision procedure -/

/-- Whether a sentence holds, in base `b + 2`. -/
def check (b : ℕ) (φ : addUnaryLang.Sentence) : Bool := (compile (b := b) φ).accepts []

theorem check_iff (b : ℕ) (φ : addUnaryLang.Sentence) :
    check b φ = true ↔ letI := addUnaryStructure (Vf b); ℕ ⊨ φ := by
  letI := addUnaryStructure (Vf b)
  rw [check, compile_spec]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

/-- The decision procedure for `Th(ℕ, 0, 1, +, V_k)`; it gives up for `k < 2`. -/
def dp : (k : ℕ) → letI := addUnaryStructure (k ^ padicValNat k ·);
    DecisionProcedure addUnaryLang ℕ
  | 0 => letI := addUnaryStructure (0 ^ padicValNat 0 ·); ⟨fun _ => none, fun _ _ h => nomatch h⟩
  | 1 => letI := addUnaryStructure (1 ^ padicValNat 1 ·); ⟨fun _ => none, fun _ _ h => nomatch h⟩
  | b + 2 => letI := addUnaryStructure (Vf b)
    ⟨fun φ => some (check b φ), fun φ _ h => by cases h; exact (check_iff b φ).symm⟩

theorem dp_isComplete (k : ℕ) (hk : 2 ≤ k) :
    letI := addUnaryStructure (k ^ padicValNat k ·); (dp k).IsComplete := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 2 := ⟨k - 2, by omega⟩
  intro φ; rfl

end FODecide.Buchi
