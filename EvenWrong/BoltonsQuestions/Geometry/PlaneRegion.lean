/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # Computable representations of regions of the plane

A `PlaneRegion R` says that the elements of `R` represent regions of the plane, in a way that lets
us compute intersections, differences and exact areas, and that includes the convex polygons with
rational vertices. The set `toSet r` represented by `r : R` is only used to say what the operations
mean, so programs using them can be run.

Regions are only described up to sets of zero area. This lets an implementation ignore which piece
owns a shared edge.

`PolygonalRegion` is an implementation: finite unions of convex polygons, cut along lines using
rational arithmetic.

TODO: check the AI has done this right
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal NNRat

/-- Embed a rational point into the plane. -/
noncomputable def toPlane (v : ℚ × ℚ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(v.1 : ℝ), (v.2 : ℝ)]

/-- The convex hull of a list of rational points. -/
def hullSet (V : List (ℚ × ℚ)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ convexHull ℝ (toPlane '' {v | v ∈ V})}

/-- `R` is a computable representation of regions of the plane, including convex polygons. -/
class PlaneRegion (R : Type) where
  /-- The set represented. This is only for specification. -/
  toSet : R → Set (EuclideanSpace ℝ (Fin 2))
  /-- The convex hull of a list of rational points. -/
  polygon : List (ℚ × ℚ) → R
  /-- The intersection of two regions. -/
  inter : R → R → R
  /-- The part of the first region outside of the second. -/
  diff : R → R → R
  /-- The area of a region. -/
  area : R → ℚ≥0
  measurableSet_toSet : ∀ r, MeasurableSet (toSet r)
  toSet_polygon : ∀ V, toSet (polygon V) =ᵐ[volume] hullSet V
  toSet_inter : ∀ r s, toSet (inter r s) =ᵐ[volume] (toSet r ∩ toSet s : Set _)
  toSet_diff : ∀ r s, toSet (diff r s) =ᵐ[volume] (toSet r \ toSet s : Set _)
  volume_toSet : ∀ r, volume (toSet r) = ((area r : ℝ≥0) : ℝ≥0∞)

namespace PolygonalRegion

/-! ## Convex pieces, as lists of vertices in counterclockwise order -/

/-- Twice the signed area of the triangle `a b p`, which is positive when `p` is to the left of the
line from `a` to `b`. -/
def cross (a b p : ℚ × ℚ) : ℚ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

/-- The directed edges of a polygon. -/
def edges (P : List (ℚ × ℚ)) : List ((ℚ × ℚ) × (ℚ × ℚ)) :=
  P.zip (P.rotate 1)

/-- The signed area of a polygon, by the shoelace formula. -/
def signedArea (P : List (ℚ × ℚ)) : ℚ :=
  ((edges P).map fun e => e.1.1 * e.2.2 - e.2.1 * e.1.2).sum / 2

/-- The part of a convex polygon to the left of the line from `a` to `b`. -/
def clip (a b : ℚ × ℚ) (P : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (edges P).flatMap fun (p, q) =>
    let dp := cross a b p
    let dq := cross a b q
    let t := dp / (dp - dq)
    (if 0 ≤ dp then [p] else []) ++
      if dp * dq < 0 then [(p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))] else []

/-- The intersection of two convex polygons. -/
def interPiece (P Q : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (edges Q).foldl (fun P e => clip e.1 e.2 P) P

/-- Cut `P` along the edges of `Q` in turn, keeping what is cut off by each. -/
def diffPiece (P Q : List (ℚ × ℚ)) : List (List (ℚ × ℚ)) :=
  ((edges Q).foldl (fun (P, out) e => (clip e.1 e.2 P, clip e.2 e.1 P :: out)) (P, [])).2

/-- Drop vertices from a chain, latest first, until it turns left towards `p`. -/
def pop (p : ℚ × ℚ) : List (ℚ × ℚ) → List (ℚ × ℚ)
  | a :: b :: t => if cross b a p ≤ 0 then pop p (b :: t) else a :: b :: t
  | l => l

/-- Half of the convex hull of a sorted list of points, without its last vertex. -/
def halfHull (V : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (V.foldl (fun chain p => p :: pop p chain) []).tail.reverse

/-- The convex hull of a list of points, by Andrew's monotone chain algorithm. -/
def hull (V : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  let V := V.dedup.mergeSort fun p q => decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2)
  halfHull V ++ halfHull V.reverse

/-- The vertices are those of a convex polygon of positive area, in counterclockwise order. -/
structure IsConvexPiece (P : List (ℚ × ℚ)) : Prop where
  nodup : P.Nodup
  left : ∀ e ∈ edges P, ∀ v ∈ P, 0 ≤ cross e.1 e.2 v
  area_pos : 0 < signedArea P

end PolygonalRegion

open PolygonalRegion

/-! ## Regions -/

/-- A finite union of convex polygons with rational vertices, which overlap only on their edges. -/
structure PolygonalRegion where
  /-- The convex pieces, as lists of vertices in counterclockwise order. -/
  pieces : List (List (ℚ × ℚ))
  isConvexPiece : ∀ P ∈ pieces, IsConvexPiece P
  aedisjoint : pieces.Pairwise fun P Q => AEDisjoint volume (hullSet P) (hullSet Q)

namespace PolygonalRegion

/-- Discard the pieces without area. -/
def prune (Ps : List (List (ℚ × ℚ))) : List (List (ℚ × ℚ)) :=
  Ps.filter fun P => 0 < signedArea P

/-- The set covered by the pieces. -/
def toSet (r : PolygonalRegion) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ P ∈ r.pieces, x ∈ hullSet P}

/-- The convex hull of a list of points. -/
def polygon (V : List (ℚ × ℚ)) : PolygonalRegion where
  pieces := prune [hull V]
  isConvexPiece := by sorry
  aedisjoint := List.Pairwise.filter _ (List.pairwise_singleton _ _)

/-- Intersect each pair of pieces. -/
def inter (r s : PolygonalRegion) : PolygonalRegion where
  pieces := prune (r.pieces.flatMap fun P => s.pieces.map (interPiece P))
  isConvexPiece := by sorry
  aedisjoint := by sorry

/-- Remove each piece of `s` from `r` in turn. -/
def diff (r s : PolygonalRegion) : PolygonalRegion where
  pieces := s.pieces.foldl (fun Ps Q => prune (Ps.flatMap (diffPiece · Q))) r.pieces
  isConvexPiece := by sorry
  aedisjoint := by sorry

/-- The total area of the pieces. -/
def area (r : PolygonalRegion) : ℚ≥0 :=
  (r.pieces.map fun P => (signedArea P).toNNRat).sum

instance : PlaneRegion PolygonalRegion where
  toSet := toSet
  polygon := polygon
  inter := inter
  diff := diff
  area := area
  measurableSet_toSet := by sorry
  toSet_polygon := by sorry
  toSet_inter := by sorry
  toSet_diff := by sorry
  volume_toSet := by sorry

end PolygonalRegion
