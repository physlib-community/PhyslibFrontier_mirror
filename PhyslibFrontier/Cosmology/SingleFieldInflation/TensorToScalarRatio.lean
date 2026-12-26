/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.SingleFieldInflation.SlowRollEpsilon
/-!

# The tensor-to-scalar ratio

## i. Overview

Inflation produces density perturbations, which are scalar, and gravitational waves, which are
tensor perturbations. The tensor-to-scalar ratio `r` compares the power in the two. To first order
in the slow-roll parameters it is `r = 16ε`, where `ε` measures the slope of the inflaton
potential. A measurement of `r` therefore measures this slope.

## ii. Key results

- `Cosmology.SingleFieldInflation.tensorToScalarRatio` : the tensor-to-scalar ratio `r = 16ε`.
- `Cosmology.SingleFieldInflation.tensorToScalarRatio_nonneg` : it is never negative.
- `Cosmology.SingleFieldInflation.tensorToScalarRatio_eq_zero_iff` : where the potential is
  nonzero, it vanishes exactly when the slope of the potential vanishes.

## iii. Table of contents

- A. The tensor-to-scalar ratio

## iv. References

* D. Baumann, TASI Lectures on Inflation, section 13, equation (225).
  https://ar5iv.labs.arxiv.org/html/0907.5424#S13. [ref: baumann_2009_tasi]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

variable (I : SingleFieldInflation)

/-!

## A. The tensor-to-scalar ratio

-/

/-- The tensor-to-scalar ratio `r = 16ε` of slow-roll inflation, for perturbations produced when the
  inflaton has the field value `φ`. Here `ε` is the slow-roll parameter at `φ`. -/
def tensorToScalarRatio (φ : ℝ) : ℝ := 16 * I.slowRollEpsilon φ

/-- The tensor-to-scalar ratio is `r = 16ε`, with `ε` the slow-roll parameter at the field value
  `φ`. -/
lemma tensorToScalarRatio_eq (φ : ℝ) : I.tensorToScalarRatio φ = 16 * I.slowRollEpsilon φ := rfl

/-- The tensor-to-scalar ratio is never negative. -/
lemma tensorToScalarRatio_nonneg (φ : ℝ) : 0 ≤ I.tensorToScalarRatio φ := by
  rw [tensorToScalarRatio_eq]
  exact mul_nonneg (by norm_num) (I.slowRollEpsilon_nonneg φ)

/-- Where the inflaton potential is nonzero, the tensor-to-scalar ratio vanishes exactly when the
  slope of the potential vanishes. -/
lemma tensorToScalarRatio_eq_zero_iff {φ : ℝ} (hV : I.potential φ ≠ 0) :
    I.tensorToScalarRatio φ = 0 ↔ deriv I.potential φ = 0 := by
  simp [tensorToScalarRatio_eq, slowRollEpsilon_eq, I.reducedPlanckMass_ne_zero, hV]

end Cosmology.SingleFieldInflation
