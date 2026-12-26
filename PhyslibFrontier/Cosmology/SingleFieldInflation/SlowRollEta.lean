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

* D. Baumann, TASI Lectures on Inflation, Section 6.2, equation (75) (the slow-roll parameter
  `η` of the potential). <https://ar5iv.labs.arxiv.org/html/0907.5424#S6.E75>.
  [ref: baumann_2009_tasi]
* A. R. Liddle and D. H. Lyth, COBE, gravitational waves, inflation and extended inflation,
  Phys. Lett. B 291 (1992), 391–398, Section 3, equations (12) and (14) (the slow-roll
  condition `|η| ≪ 1` and the definition of `η`, where `M² = m_P²/(8π)`).
  <https://ar5iv.labs.arxiv.org/html/astro-ph/9208007#S0.E14>. [ref: liddle_lyth_1992]
* A. R. Liddle, P. Parsons and J. D. Barrow, Formalising the slow-roll approximation in inflation,
  Phys. Rev. D 50 (1994), 7222–7232, Section 2.1, equation (2.7) (the same parameter,
  credited to Liddle and Lyth). <https://ar5iv.labs.arxiv.org/html/astro-ph/9408015#S2.E7>.
  [ref: liddle_parsons_barrow_1994]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

variable (I : SingleFieldInflation)

/-!

## A. The slow-roll parameter `η`

-/

/-- The slow-roll parameter `η = M² V''/V` at the field value `φ`, with `V` the inflaton potential
  and `M` the reduced Planck mass. It measures the curvature of the potential. This is equation
  (75) of Baumann. -/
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
