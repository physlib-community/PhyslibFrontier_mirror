/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Module
public import Mathlib.Geometry.Euclidean.Inversion.Basic
/-!

# The inversion of Euclidean anti-de Sitter space

## i. Overview

Euclidean anti-de Sitter space of dimension `d + 1` is covered by a radial coordinate `z > 0`
and a boundary position `x` in `d`-dimensional Euclidean space. The inversion divides the point
`(z, x)` by `z² + ‖x‖²`. On the conformal boundary, at `z = 0`, it is the usual inversion in the
unit sphere.

## ii. Key results

- `EuclideanAdS.inversion` : the inversion of a bulk point.
- `EuclideanAdS.inversion_zero_mk` : the action of the inversion on the boundary.

## iii. Table of contents

- A. The inversion

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (4), the inversion.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>. [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

namespace EuclideanAdS

variable {d : ℕ}

/-!

## A. The inversion

-/

/-- The inversion of Euclidean anti-de Sitter space in the unit hemisphere centred at the origin of
the boundary, which divides a bulk point by `z² + ‖x‖²`. The first component of a point is its
radial coordinate `z` and the second is its boundary position `x`. -/
def inversion (p : ℝ × Space d) : ℝ × Space d :=
  (p.1 / (p.1 ^ 2 + ‖p.2‖ ^ 2), (p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹ • p.2)

lemma inversion_apply (z : ℝ) (x : Space d) :
    inversion (z, x) = (z / (z ^ 2 + ‖x‖ ^ 2), (z ^ 2 + ‖x‖ ^ 2)⁻¹ • x) := rfl

/-- On the conformal boundary the inversion of anti-de Sitter space is the inversion in the unit
sphere. -/
lemma inversion_zero_mk (y : Space d) :
    inversion (0, y) = (0, EuclideanGeometry.inversion 0 1 y) := by
  obtain ⟨v, rfl⟩ := Space.eq_vadd_zero y
  simp [inversion_apply, EuclideanGeometry.inversion_eq_lineMap, AffineMap.lineMap_apply,
    dist_zero_right]

end EuclideanAdS
