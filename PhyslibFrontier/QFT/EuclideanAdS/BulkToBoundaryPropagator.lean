/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundaryPropagator
/-!

# The bulk-to-boundary propagator of Euclidean AdS₄

## i. Overview

The unnormalised bulk-to-boundary propagator of a scalar of boundary scaling dimension `Δ` is
`(X 3 / ‖X - boundaryPoint y‖ ^ 2) ^ Δ`, where `X` is the bulk point, `X 3` its last coordinate
and `y` the boundary position. A conformally coupled scalar has `m² L² = -2`, and `Δ = 1` is
one of its two boundary scaling dimensions.

Euclidean anti-de Sitter space of any dimension has a scalar bulk-to-boundary propagator, written
in terms of the radial coordinate and the boundary position of the bulk point. For a boundary of
dimension three it is the propagator of this file, with `X 3` as the radial coordinate.

## ii. Key results

- `EuclideanAdS.bulkToBoundaryPropagator` is the unnormalised propagator.
- `EuclideanAdS.bulkToBoundaryPropagator_eq_scalarBulkToBoundaryPropagator` says it is the scalar
  bulk-to-boundary propagator for a boundary of dimension three.

## iii. Table of contents

- A. The bulk-to-boundary propagator
- B. The propagator in any boundary dimension

## iv. References

* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 2, equation
  (2.21). <https://ar5iv.labs.arxiv.org/html/2201.09626#S2>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]

-/

@[expose] public section

noncomputable section

namespace EuclideanAdS

/-!

## A. The bulk-to-boundary propagator

-/

/-- The unnormalised bulk-to-boundary propagator of Euclidean AdS₄ from the boundary position
`y` to the bulk point `X`, for boundary scaling dimension `Δ`. It is the ratio of the last
coordinate of `X` to the squared distance from `X` to the boundary point at `y`, raised to the
power `Δ`. -/
def bulkToBoundaryPropagator (Δ : ℝ) (y : Space 3) (X : Space 4) : ℝ :=
  (X 3 / ‖X - boundaryPoint y‖ ^ 2) ^ Δ

lemma bulkToBoundaryPropagator_one (y : Space 3) (X : Space 4) :
    bulkToBoundaryPropagator 1 y X = X 3 / ‖X - boundaryPoint y‖ ^ 2 :=
  Real.rpow_one _

/-!

## B. The propagator in any boundary dimension

-/

/-- The bulk-to-boundary propagator of Euclidean AdS₄ is the scalar bulk-to-boundary propagator
for a boundary of dimension three, at the bulk point with radial coordinate `z` and boundary
position `x`. -/
lemma bulkToBoundaryPropagator_slice_symm (Δ : ℝ) (y : Space 3) (z : ℝ) (x : Space 3) :
    bulkToBoundaryPropagator Δ y ((Space.slice 3).symm (z, x)) =
      scalarBulkToBoundaryPropagator Δ y (z, x) := by
  have h : (Space.slice 3).symm (z, x) - boundaryPoint y = (Space.slice 3).symm (z, x - y) := by
    rw [boundaryPoint, ← map_sub, Prod.mk_sub_mk, sub_zero]
  rw [bulkToBoundaryPropagator, h, Space.norm_slice_symm_eq, Real.sq_sqrt (by positivity),
    Space.slice_symm_apply_self, Real.norm_eq_abs, sq_abs, scalarBulkToBoundaryPropagator_eq]

/-- The bulk-to-boundary propagator of Euclidean AdS₄ is the scalar bulk-to-boundary propagator
for a boundary of dimension three, with the last coordinate of the bulk point as its radial
coordinate. -/
lemma bulkToBoundaryPropagator_eq_scalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space 3)
    (X : Space 4) :
    bulkToBoundaryPropagator Δ y X = scalarBulkToBoundaryPropagator Δ y (Space.slice 3 X) := by
  rw [← bulkToBoundaryPropagator_slice_symm, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

end EuclideanAdS
