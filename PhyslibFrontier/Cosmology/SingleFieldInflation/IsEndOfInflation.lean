/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Tactic.FieldSimp
public import PhyslibFrontier.Cosmology.SingleFieldInflation.SlowRollEpsilon
/-!

# The end of inflation

## i. Overview

Inflation lasts while the slow-roll parameter `ε` of the inflaton potential is below one. In the
slow-roll approximation it ends at the field value where `ε = 1`.

## ii. Key results

- `SingleFieldInflation.IsEndOfInflation` : the condition `ε = 1` for the end of inflation.
- `SingleFieldInflation.isEndOfInflation_iff_sq` : the same condition as `M² V'² = 2V²`.

## iii. Table of contents

- A. The end of inflation

## iv. References

* None.

-/

@[expose] public section

namespace SingleFieldInflation

variable (I : SingleFieldInflation)

/-!

## A. The end of inflation

-/

/-- Inflation ends at the field value `φ` when the slow-roll parameter `ε` equals one there. -/
def IsEndOfInflation (φ : ℝ) : Prop := I.slowRollEpsilon φ = 1

/-- Inflation ends at the field value `φ` exactly when the slow-roll parameter `ε` equals one
  there. -/
lemma isEndOfInflation_iff {φ : ℝ} : I.IsEndOfInflation φ ↔ I.slowRollEpsilon φ = 1 := Iff.rfl

/-- Where the inflaton potential `V` is nonzero, inflation ends exactly when `M² V'² = 2V²`, with
  `M` the reduced Planck mass. -/
lemma isEndOfInflation_iff_sq {φ : ℝ} (hV : I.potential φ ≠ 0) :
    I.IsEndOfInflation φ ↔
      I.reducedPlanckMass ^ 2 * deriv I.potential φ ^ 2 = 2 * I.potential φ ^ 2 := by
  rw [isEndOfInflation_iff, slowRollEpsilon_eq]
  field_simp

end SingleFieldInflation
