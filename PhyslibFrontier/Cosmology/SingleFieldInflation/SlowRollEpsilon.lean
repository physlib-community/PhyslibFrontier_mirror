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

* D. Baumann, TASI Lectures on Inflation, Section 6.2, equation (74) (the slow-roll parameter
  `ε` of the potential). <https://ar5iv.labs.arxiv.org/html/0907.5424#S6.E74>.
  [ref: baumann_2009_tasi]
* A. R. Liddle and D. H. Lyth, COBE, gravitational waves, inflation and extended inflation,
  Phys. Lett. B 291 (1992), 391–398, Section 3, equations (11) and (13) (the slow-roll
  condition `ε ≪ 1` and the definition of `ε`, where `M² = m_P²/(8π)`).
  <https://ar5iv.labs.arxiv.org/html/astro-ph/9208007#S0.E13>. [ref: liddle_lyth_1992]
* A. R. Liddle, P. Parsons and J. D. Barrow, Formalising the slow-roll approximation in inflation,
  Phys. Rev. D 50 (1994), 7222–7232, Section 2.1, equation (2.6) (the same parameter,
  credited to Liddle and Lyth). <https://ar5iv.labs.arxiv.org/html/astro-ph/9408015#S2.E6>.
  [ref: liddle_parsons_barrow_1994]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

variable (I : SingleFieldInflation)

/-!

## A. The slow-roll parameter `ε`

-/

/-- The slow-roll parameter `ε = (M²/2) (V'/V)²` at the field value `φ`, with `V` the inflaton
  potential and `M` the reduced Planck mass. It measures the slope of the potential. This is
  equation (74) of Baumann. -/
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
