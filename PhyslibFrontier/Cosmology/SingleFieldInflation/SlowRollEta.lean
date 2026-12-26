/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibFrontier.Cosmology.SingleFieldInflation.Basic
/-!

# The slow-roll parameter η

## i. Overview

The slow-roll parameter `η = M² V''/V` measures the curvature of the inflaton potential `V(φ)`, with
`M` the reduced Planck mass. It is a pure number. Its size must be small for the slow roll of the
inflaton to last.

## ii. Key results

- `Cosmology.SingleFieldInflation.slowRollEta` : the slow-roll parameter `η = M² V''/V`.

## iii. Table of contents

- A. The slow-roll parameter `η`

## iv. References

* D. Baumann, TASI Lectures on Inflation, section 6.2, equation (75).
  https://ar5iv.labs.arxiv.org/html/0907.5424#S6.E75. [ref: baumann_2009_tasi]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

variable (I : SingleFieldInflation)

/-!

## A. The slow-roll parameter `η`

-/

/-- The slow-roll parameter `η = M² V''/V` at the field value `φ`, with `V` the inflaton potential
  and `M` the reduced Planck mass. It measures the curvature of the potential. -/
def slowRollEta (φ : ℝ) : ℝ :=
  I.reducedPlanckMass ^ 2 * deriv (deriv I.potential) φ / I.potential φ

/-- The slow-roll parameter is `η = M² V''/V` at the field value `φ`, with `V` the inflaton
  potential and `M` the reduced Planck mass. -/
lemma slowRollEta_eq (φ : ℝ) :
    I.slowRollEta φ =
      I.reducedPlanckMass ^ 2 * deriv (deriv I.potential) φ / I.potential φ := rfl

/-- Where the inflaton potential is nonzero, the slow-roll parameter `η` vanishes exactly when the
  second derivative of the potential vanishes. -/
lemma slowRollEta_eq_zero_iff {φ : ℝ} (hV : I.potential φ ≠ 0) :
    I.slowRollEta φ = 0 ↔ deriv (deriv I.potential) φ = 0 := by
  simp [slowRollEta_eq, I.reducedPlanckMass_ne_zero, hV]

end Cosmology.SingleFieldInflation
