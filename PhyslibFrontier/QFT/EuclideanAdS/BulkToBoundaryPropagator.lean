/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!

# The bulk-to-boundary propagator of Euclidean AdS₄

## i. Overview

The unnormalised bulk-to-boundary propagator of a scalar of boundary scaling dimension `Δ` is
`(X 3 / ‖X - boundaryPoint y‖ ^ 2) ^ Δ`, where `X` is the bulk point, `X 3` its last coordinate
and `y` the boundary position. A conformally coupled scalar has `m² L² = -2`, and `Δ = 1` is
one of its two boundary scaling dimensions.

## ii. Key results

- `EuclideanAdS.bulkToBoundaryPropagator` is the unnormalised propagator.

## iii. Table of contents

- A. The bulk-to-boundary propagator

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

end EuclideanAdS
