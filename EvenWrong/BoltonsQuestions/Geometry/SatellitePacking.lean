/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # How many satellites fit in a circular orbit shell?
-/

@[expose] public section

namespace SatellitePacking

/-- Three-dimensional Euclidean space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

structure CircularOrbit where
  /-- Direction of the satellite at time `0`. -/
  u : E
  /-- Direction of the velocity at time `0`. -/
  v : E
  norm_u : ‖u‖ = 1
  norm_v : ‖v‖ = 1
  inner_uv : inner ℝ u v = 0

/-- The centre of a satellite on orbit `o` at time `t`. -/
noncomputable def CircularOrbit.location (o : CircularOrbit) (t : ℝ) : E :=
  (Real.cos t • o.u + Real.sin t • o.v)


/-- A family of satellites of radius `r` on orbits of radius `1` is collision-free when any two
distinct satellites keep their centres at distance at least `2r` at all times. -/
def CollisionFree {ι : Type*} (r : ℝ) (orbits : ι → CircularOrbit) : Prop :=
  ∀ t : ℝ, ∀ i j : ι, i ≠ j → 2 * r ≤ dist ((orbits i).location t) ((orbits j).location t)


/-- the function which tells us the maximum number of satellites that can fit in a circular orbit
shell of radius 1 with radius r.
-/
noncomputable def max_satellites (r : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ (orbits : Fin n → CircularOrbit), CollisionFree r orbits}

/-! ## Asymptotics as `r → 0`

Filling a single orbital track gives `Ω(1 / r)` satellites, while an area argument on the unit
sphere gives `O(1 / r ^ 2)`. The **Question** is on which side of the geometric mean `r ^ (-3/2)`
the true growth rate lies: the two statements below are the two possible answers. -/

open Asymptotics Filter Topology

/-- **Question (upper side).** The maximum number of satellites is `O(r ^ (-3/2))` as `r → 0⁺`. -/
theorem max_satellites_isBigO_rpow :
    (fun r : ℝ => (max_satellites r : ℝ)) =O[𝓝[>] 0] fun r => r ^ (-(3 / 2 : ℝ)) := by
  sorry

/-- **Question (lower side).** The maximum number of satellites is `Ω(r ^ (-3/2))` as `r → 0⁺`. -/
theorem rpow_isBigO_max_satellites :
    (fun r : ℝ => r ^ (-(3 / 2 : ℝ))) =O[𝓝[>] 0] fun r => (max_satellites r : ℝ) := by
  sorry



end SatellitePacking
