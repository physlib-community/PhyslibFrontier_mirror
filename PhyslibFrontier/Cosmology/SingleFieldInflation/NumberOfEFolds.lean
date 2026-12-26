/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibFrontier.Cosmology.SingleFieldInflation.Basic
/-!

# The number of e-folds of inflation

## i. Overview

The number of e-folds `N` is the logarithm of the factor by which the universe expands between the
time when the inflaton has the value `φ` and the end of inflation. In the slow-roll approximation
it is an integral over the field values the inflaton rolls through, `N = ∫ V / (M² V') dφ`. The
integral runs from the field value `φ_end` at the end of inflation to `φ`. Here `V` is the inflaton
potential and `M` is the reduced Planck mass.

## ii. Key results

- `Cosmology.SingleFieldInflation.numberOfEFolds` : the number of e-folds
  `N = ∫ V / (M² V') dφ`.
- `Cosmology.SingleFieldInflation.numberOfEFolds_nonneg` : it is not negative when the inflaton
  rolls down a nonnegative potential.

## iii. Table of contents

- A. The number of e-folds

## iv. References

* D. Baumann, TASI Lectures on Inflation, Section 6.2, equations (82) and (83) (the number of
  e-folds before the end of inflation, in units where `M = 1`).
  <https://ar5iv.labs.arxiv.org/html/0907.5424#S6.E82>. [ref: baumann_2009_tasi]
* A. R. Liddle and D. H. Lyth, COBE, gravitational waves, inflation and extended inflation,
  Phys. Lett. B 291 (1992), 391–398, Section 3, equation (15) (the number of Hubble times
  before the end of inflation as an integral of `V / V'`, where `M² = m_P²/(8π)`).
  <https://ar5iv.labs.arxiv.org/html/astro-ph/9208007#S0.E15>. [ref: liddle_lyth_1992]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

open Set

variable (I : SingleFieldInflation)

/-!

## A. The number of e-folds

-/

/-- The number of e-folds `N = ∫ V / (M² V') dφ` of slow-roll inflation, from the field value `φEnd`
  at the end of inflation to the field value `φ`. Here `V` is the inflaton potential and `M` is the
  reduced Planck mass. This is the slow-roll form of equation (82) of Baumann. -/
def numberOfEFolds (φEnd φ : ℝ) : ℝ :=
  ∫ x in φEnd..φ, I.potential x / (I.reducedPlanckMass ^ 2 * deriv I.potential x)

/-- The number of e-folds is `N = ∫ V / (M² V') dφ`, integrated from the field value `φEnd` at the
  end of inflation to the field value `φ`. Here `V` is the inflaton potential and `M` is the
  reduced Planck mass. -/
lemma numberOfEFolds_eq_integral (φEnd φ : ℝ) :
    I.numberOfEFolds φEnd φ =
      ∫ x in φEnd..φ, I.potential x / (I.reducedPlanckMass ^ 2 * deriv I.potential x) := rfl

/-- There are no e-folds left at the end of inflation. -/
@[simp]
lemma numberOfEFolds_self (φEnd : ℝ) : I.numberOfEFolds φEnd φEnd = 0 := by
  simp [numberOfEFolds_eq_integral]

/-- The number of e-folds is not negative when the inflaton rolls down a nonnegative potential from
  the field value `φ` to a smaller field value `φEnd`. -/
lemma numberOfEFolds_nonneg {φEnd φ : ℝ} (h : φEnd ≤ φ)
    (hV : ∀ x ∈ Icc φEnd φ, 0 ≤ I.potential x)
    (hV' : ∀ x ∈ Icc φEnd φ, 0 ≤ deriv I.potential x) : 0 ≤ I.numberOfEFolds φEnd φ := by
  rw [numberOfEFolds_eq_integral]
  exact intervalIntegral.integral_nonneg h fun x hx =>
    div_nonneg (hV x hx) (mul_nonneg (sq_nonneg _) (hV' x hx))

end Cosmology.SingleFieldInflation
