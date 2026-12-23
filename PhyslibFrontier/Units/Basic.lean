/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Physlib.Units.Basic
public import Physlib.Units.WithDim.Basic

/-!
# Units helpers

A helper for unit changes of dimensionful quantities.

## i. Overview

Changing units rescales a dimensionful quantity by a nonzero factor, recorded as
`LTMCTUnitChoices.coe_dimScale_ne_zero`.

## ii. Key results

- `LTMCTUnitChoices.coe_dimScale_ne_zero` : the unit-conversion scale of a dimension is nonzero
  as a real number.

## iii. Table of contents

- A. Unit scales

## iv. References

-/
@[expose] public section

open Dimension NNReal LTMCTUnitChoices

/-!

## A. Unit scales

-/

namespace LTMCTUnitChoices

/-- Changing units rescales a dimensionful quantity by a nonzero factor. -/
lemma coe_dimScale_ne_zero (u1 u2 : LTMCTUnitChoices) (d : Dimension LTMCTDimensionBase) :
    (((u2.dimScale u1) d : ℝ≥0) : ℝ) ≠ 0 := by
  simp [LTMCTUnitChoices.dimScale_ne_zero]

end LTMCTUnitChoices
