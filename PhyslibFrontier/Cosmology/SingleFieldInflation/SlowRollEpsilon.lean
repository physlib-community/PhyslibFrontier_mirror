/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibFrontier.Cosmology.SingleFieldInflation.Basic
/-!

# The slow-roll parameter ε

## i. Overview

Inflation lasts while the inflaton rolls slowly down its potential `V(φ)`. The slow-roll parameter
`ε = (M²/2) (V'/V)²` measures the slope of the potential, with `M` the reduced Planck mass. It is a
pure number, and it is small while the field rolls slowly.

## ii. Key results

- `Cosmology.SingleFieldInflation.slowRollEpsilon` : the slow-roll parameter
  `ε = (M²/2) (V'/V)²`.
- `Cosmology.SingleFieldInflation.slowRollEpsilon_nonneg` : it is never negative.

## iii. Table of contents

- A. The slow-roll parameter `ε`

## iv. References

* D. Baumann, TASI Lectures on Inflation, section 6.2, equation (74).
  https://ar5iv.labs.arxiv.org/html/0907.5424#S6.E74. [ref: baumann_2009_tasi]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

variable (I : SingleFieldInflation)

/-!

## A. The slow-roll parameter `ε`

-/

/-- The slow-roll parameter `ε = (M²/2) (V'/V)²` at the field value `φ`, with `V` the inflaton
  potential and `M` the reduced Planck mass. It measures the slope of the potential. -/
def slowRollEpsilon (φ : ℝ) : ℝ :=
  I.reducedPlanckMass ^ 2 / 2 * (deriv I.potential φ / I.potential φ) ^ 2

/-- The slow-roll parameter is `ε = (M²/2) (V'/V)²` at the field value `φ`, with `V` the inflaton
  potential and `M` the reduced Planck mass. -/
lemma slowRollEpsilon_eq (φ : ℝ) :
    I.slowRollEpsilon φ =
      I.reducedPlanckMass ^ 2 / 2 * (deriv I.potential φ / I.potential φ) ^ 2 := rfl

/-- The slow-roll parameter `ε` is never negative. -/
lemma slowRollEpsilon_nonneg (φ : ℝ) : 0 ≤ I.slowRollEpsilon φ := by
  rw [slowRollEpsilon_eq]
  positivity

end Cosmology.SingleFieldInflation
