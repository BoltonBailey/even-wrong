/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Direct (orientation-preserving) affine isometric equivalences

This file defines `DirectAffineIsometryEquiv 𝕜 P P₂`, denoted `P ≃ᵃⁱ⁺[𝕜] P₂`, for affine isometric
equivalences whose linear part has determinant `1` (i.e. rotations/proper rigid motions plus a
translation, excluding reflections).

We work over a general `[CommRing 𝕜]` (requiring only `[SeminormedAddCommGroup V]`, `[Module 𝕜 V]`,
and `[NormedAddTorsor V P]`), so the type applies uniformly both to real Euclidean spaces
(`EuclideanSpace ℝ (Fin n) ≃ᵃⁱ⁺[ℝ] EuclideanSpace ℝ (Fin n)`, i.e. `SE(n)`) and to discrete
lattices such as `(ℤ × ℤ) ≃ᵃⁱ⁺[ℤ] (ℤ × ℤ)` (the grid rotations and translations).

When `[NormedField 𝕜]` and `[NormedSpace 𝕜 V]`, `DirectAffineIsometryEquiv 𝕜 P P₂` embeds into
Mathlib's `AffineIsometryEquiv 𝕜 P P₂` (`P ≃ᵃⁱ[𝕜] P₂`) as the subtype with `LinearMap.det = 1`.
-/

@[expose] public section

open Function

variable (𝕜 : Type*) {V : Type*} (P P₂ : Type*) {P₃ : Type*}
  [CommRing 𝕜] [SeminormedAddCommGroup V] [Module 𝕜 V]
  [PseudoMetricSpace P] [NormedAddTorsor V P]
  [PseudoMetricSpace P₂] [NormedAddTorsor V P₂]
  [PseudoMetricSpace P₃] [NormedAddTorsor V P₃]

/-- A direct (orientation-preserving) `𝕜`-affine isometric equivalence between two normed
add-torsors over the same module `V`, denoted `f : P ≃ᵃⁱ⁺[𝕜] P₂`: an affine equivalence whose
linear part preserves norms and has determinant `1` (excluding reflections). -/
structure DirectAffineIsometryEquiv extends P ≃ᵃ[𝕜] P₂ where
  /-- The linear part preserves norms. -/
  norm_map : ∀ x : V, ‖linear x‖ = ‖x‖
  /-- The linear part has determinant `1` (orientation-preserving / no reflections). -/
  det_linear : LinearMap.det (linear : V →ₗ[𝕜] V) = 1

variable {𝕜 P P₂}

@[inherit_doc]
notation:25 P " ≃ᵃⁱ⁺[" 𝕜:25 "] " P₂:0 => DirectAffineIsometryEquiv 𝕜 P P₂

namespace DirectAffineIsometryEquiv

variable (e : P ≃ᵃⁱ⁺[𝕜] P₂)

@[macro_inline]
instance : EquivLike (P ≃ᵃⁱ⁺[𝕜] P₂) P P₂ where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h _ := by
    cases f
    cases g
    congr
    simpa [DFunLike.coe_injective.eq_iff] using h

@[simp]
theorem coe_mk (e : P ≃ᵃ[𝕜] P₂) (hn : ∀ x : V, ‖e.linear x‖ = ‖x‖)
    (hd : LinearMap.det (e.linear : V →ₗ[𝕜] V) = 1) : ⇑(mk e hn hd) = e :=
  rfl

@[simp]
theorem coe_toAffineEquiv : ⇑e.toAffineEquiv = e :=
  rfl

theorem toAffineEquiv_injective :
    Injective (toAffineEquiv : (P ≃ᵃⁱ⁺[𝕜] P₂) → P ≃ᵃ[𝕜] P₂)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

@[ext]
theorem ext {e e' : P ≃ᵃⁱ⁺[𝕜] P₂} (h : ∀ x, e x = e' x) : e = e' :=
  toAffineEquiv_injective <| AffineEquiv.ext h

theorem coeFn_injective : @Injective (P ≃ᵃⁱ⁺[𝕜] P₂) (P → P₂) (fun f => f) :=
  DFunLike.coe_injective

@[simp]
theorem map_vadd (p : P) (v : V) : e (v +ᵥ p) = e.linear v +ᵥ e p :=
  e.toAffineEquiv.map_vadd p v

@[simp]
theorem map_vsub (p₁ p₂ : P) : e p₁ -ᵥ e p₂ = e.linear (p₁ -ᵥ p₂) := by
  conv_lhs => rw [← vsub_vadd p₁ p₂]
  rw [map_vadd, vadd_vsub]

@[simp]
theorem linearEquiv_det : LinearEquiv.det e.linear = 1 :=
  Units.ext <| by rw [LinearEquiv.coe_det, e.det_linear, Units.val_one]

@[simp]
theorem dist_map (x y : P) : dist (e x) (e y) = dist x y := by
  rw [dist_eq_norm_vsub V (e x) (e y), dist_eq_norm_vsub V x y, map_vsub, e.norm_map]

@[simp]
theorem edist_map (x y : P) : edist (e x) (e y) = edist x y := by
  simp [edist_dist]

protected theorem isometry : Isometry e :=
  Isometry.of_dist_eq e.dist_map

/-- Reinterpret a `DirectAffineIsometryEquiv` as an `IsometryEquiv`. -/
def toIsometryEquiv : P ≃ᵢ P₂ :=
  ⟨e.toEquiv, e.isometry⟩

@[simp]
theorem coe_toIsometryEquiv : ⇑e.toIsometryEquiv = e :=
  rfl

theorem toIsometryEquiv_injective :
    Injective (toIsometryEquiv : (P ≃ᵃⁱ⁺[𝕜] P₂) → P ≃ᵢ P₂) :=
  fun _ _ h => ext fun x => congrFun (congrArg DFunLike.coe h) x

/-- Construct a direct affine isometry equivalence from a map `e : P → P₂`, a linear equivalence
`L : V ≃ₗ[𝕜] V` preserving norms with determinant `1`, and a base point `p`. -/
def mk' (e : P → P₂) (L : V ≃ₗ[𝕜] V) (hnorm : ∀ x, ‖L x‖ = ‖x‖)
    (hdet : LinearMap.det (L : V →ₗ[𝕜] V) = 1) (p : P)
    (h : ∀ p' : P, e p' = L (p' -ᵥ p) +ᵥ e p) : P ≃ᵃⁱ⁺[𝕜] P₂ :=
  ⟨AffineEquiv.mk' e L p h, hnorm, hdet⟩

@[simp]
theorem coe_mk' (e : P → P₂) (L : V ≃ₗ[𝕜] V) (hnorm hdet p h) :
    ⇑(mk' e L hnorm hdet p h) = e :=
  rfl

@[simp]
theorem linear_mk' (e : P → P₂) (L : V ≃ₗ[𝕜] V) (hnorm hdet p h) :
    (mk' e L hnorm hdet p h).linear = L :=
  rfl

variable (𝕜 P)

/-- Identity map as a `DirectAffineIsometryEquiv`. -/
def refl : P ≃ᵃⁱ⁺[𝕜] P where
  toAffineEquiv := AffineEquiv.refl 𝕜 P
  norm_map _ := rfl
  det_linear := LinearMap.det_id

variable {𝕜 P}

instance : Inhabited (P ≃ᵃⁱ⁺[𝕜] P) :=
  ⟨refl 𝕜 P⟩

@[simp]
theorem coe_refl : ⇑(refl 𝕜 P) = id :=
  rfl

@[simp]
theorem toAffineEquiv_refl : (refl 𝕜 P).toAffineEquiv = AffineEquiv.refl 𝕜 P :=
  rfl

@[simp]
theorem toIsometryEquiv_refl : (refl 𝕜 P).toIsometryEquiv = IsometryEquiv.refl P :=
  rfl

/-- The inverse `DirectAffineIsometryEquiv`. -/
def symm : P₂ ≃ᵃⁱ⁺[𝕜] P where
  toAffineEquiv := e.toAffineEquiv.symm
  norm_map x := by
    have h := e.norm_map (e.linear.symm x)
    simpa using h.symm
  det_linear := by
    change LinearMap.det (e.linear.symm : V →ₗ[𝕜] V) = 1
    rw [← LinearEquiv.coe_inv_det, e.linearEquiv_det, inv_one, Units.val_one]

@[simp]
theorem apply_symm_apply (x : P₂) : e (e.symm x) = x :=
  e.toAffineEquiv.apply_symm_apply x

@[simp]
theorem symm_apply_apply (x : P) : e.symm (e x) = x :=
  e.toAffineEquiv.symm_apply_apply x

@[simp]
theorem symm_symm : e.symm.symm = e :=
  rfl

theorem symm_apply_eq {x y} : e.symm x = y ↔ x = e y :=
  e.toAffineEquiv.symm_apply_eq

theorem eq_symm_apply {x y} : y = e.symm x ↔ e y = x :=
  e.toAffineEquiv.eq_symm_apply

@[simp]
theorem toAffineEquiv_symm : e.symm.toAffineEquiv = e.toAffineEquiv.symm :=
  rfl

@[simp]
theorem toIsometryEquiv_symm : e.symm.toIsometryEquiv = e.toIsometryEquiv.symm :=
  rfl

/-- Composition of `DirectAffineIsometryEquiv`s. -/
def trans (e' : P₂ ≃ᵃⁱ⁺[𝕜] P₃) : P ≃ᵃⁱ⁺[𝕜] P₃ where
  toAffineEquiv := e.toAffineEquiv.trans e'.toAffineEquiv
  norm_map x := (e'.norm_map (e.linear x)).trans (e.norm_map x)
  det_linear := by
    change LinearMap.det ((e.linear.trans e'.linear : V ≃ₗ[𝕜] V) : V →ₗ[𝕜] V) = 1
    rw [← LinearEquiv.comp_coe, LinearMap.det_comp, e'.det_linear, e.det_linear, mul_one]

@[simp]
theorem coe_trans (e₁ : P ≃ᵃⁱ⁺[𝕜] P₂) (e₂ : P₂ ≃ᵃⁱ⁺[𝕜] P₃) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ :=
  rfl

@[simp]
theorem trans_refl : e.trans (refl 𝕜 P₂) = e :=
  ext fun _ => rfl

@[simp]
theorem refl_trans : (refl 𝕜 P).trans e = e :=
  ext fun _ => rfl

@[simp]
theorem self_trans_symm : e.trans e.symm = refl 𝕜 P :=
  ext e.symm_apply_apply

@[simp]
theorem symm_trans_self : e.symm.trans e = refl 𝕜 P₂ :=
  ext e.apply_symm_apply

theorem trans_assoc {P₄ : Type*} [PseudoMetricSpace P₄] [NormedAddTorsor V P₄]
    (e₁ : P ≃ᵃⁱ⁺[𝕜] P₂) (e₂ : P₂ ≃ᵃⁱ⁺[𝕜] P₃) (e₃ : P₃ ≃ᵃⁱ⁺[𝕜] P₄) :
    e₁.trans (e₂.trans e₃) = (e₁.trans e₂).trans e₃ :=
  rfl

/-- The group of direct (orientation-preserving) affine isometries of `P` (the special Euclidean
group `SE(P)` when `P` is a Euclidean space). -/
instance instGroup : Group (P ≃ᵃⁱ⁺[𝕜] P) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl 𝕜 P
  inv := symm
  one_mul := trans_refl
  mul_one := refl_trans
  mul_assoc _ _ _ := trans_assoc _ _ _
  inv_mul_cancel := self_trans_symm

@[simp]
theorem coe_one : ⇑(1 : P ≃ᵃⁱ⁺[𝕜] P) = id :=
  rfl

@[simp]
theorem coe_mul (e e' : P ≃ᵃⁱ⁺[𝕜] P) : ⇑(e * e') = e ∘ e' :=
  rfl

@[simp]
theorem coe_inv (e : P ≃ᵃⁱ⁺[𝕜] P) : ⇑e⁻¹ = e.symm :=
  rfl

variable (𝕜 P)

/-- Translation by `v` as a `DirectAffineIsometryEquiv`. -/
def constVAdd (v : V) : P ≃ᵃⁱ⁺[𝕜] P where
  toAffineEquiv := AffineEquiv.constVAdd 𝕜 P v
  norm_map _ := rfl
  det_linear := LinearMap.det_id

@[simp]
theorem coe_constVAdd (v : V) : ⇑(constVAdd 𝕜 P v) = (v +ᵥ ·) :=
  rfl

/-- The map `v ↦ v +ᵥ p` as a `DirectAffineIsometryEquiv`. -/
def vaddConst (p : P) : V ≃ᵃⁱ⁺[𝕜] P where
  toAffineEquiv := AffineEquiv.vaddConst 𝕜 p
  norm_map _ := rfl
  det_linear := LinearMap.det_id

@[simp]
theorem coe_vaddConst (p : P) : ⇑(vaddConst 𝕜 P p) = (· +ᵥ p) :=
  rfl

variable {𝕜 P}

section NormedField

variable {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' V]

/-- Reinterpret a `DirectAffineIsometryEquiv` as Mathlib's `AffineIsometryEquiv`
(`P ≃ᵃⁱ[𝕜'] P₂`). -/
def toAffineIsometryEquiv (e : P ≃ᵃⁱ⁺[𝕜'] P₂) : P ≃ᵃⁱ[𝕜'] P₂ :=
  ⟨e.toAffineEquiv, e.norm_map⟩

@[simp]
theorem coe_toAffineIsometryEquiv (e : P ≃ᵃⁱ⁺[𝕜'] P₂) : ⇑e.toAffineIsometryEquiv = e :=
  rfl

theorem toAffineIsometryEquiv_injective :
    Injective (toAffineIsometryEquiv : (P ≃ᵃⁱ⁺[𝕜'] P₂) → P ≃ᵃⁱ[𝕜'] P₂)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by
    have : _ = _ := congrArg AffineIsometryEquiv.toAffineEquiv h
    exact toAffineEquiv_injective this

/-- Upgrade an `AffineIsometryEquiv` whose linear part has determinant `1` to a
`DirectAffineIsometryEquiv`. -/
def ofAffineIsometryEquiv (e : P ≃ᵃⁱ[𝕜'] P₂)
    (h : LinearMap.det (e.linear : V →ₗ[𝕜'] V) = 1) : P ≃ᵃⁱ⁺[𝕜'] P₂ :=
  ⟨e.toAffineEquiv, e.norm_map, h⟩

@[simp]
theorem coe_ofAffineIsometryEquiv (e : P ≃ᵃⁱ[𝕜'] P₂)
    (h : LinearMap.det (e.linear : V →ₗ[𝕜'] V) = 1) :
    ⇑(ofAffineIsometryEquiv e h) = e :=
  rfl

/-- Equivalence between `P ≃ᵃⁱ⁺[𝕜'] P₂` and the subtype of `P ≃ᵃⁱ[𝕜'] P₂` with determinant `1`. -/
def equivSubtype :
    (P ≃ᵃⁱ⁺[𝕜'] P₂) ≃ { e : P ≃ᵃⁱ[𝕜'] P₂ // LinearMap.det (e.linear : V →ₗ[𝕜'] V) = 1 } where
  toFun e := ⟨e.toAffineIsometryEquiv, e.det_linear⟩
  invFun e := ofAffineIsometryEquiv e.1 e.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying `LinearIsometryEquiv` of a `DirectAffineIsometryEquiv`. -/
protected def linearIsometryEquiv (e : P ≃ᵃⁱ⁺[𝕜'] P₂) : V ≃ₗᵢ[𝕜'] V :=
  e.toAffineIsometryEquiv.linearIsometryEquiv

end NormedField

end DirectAffineIsometryEquiv
