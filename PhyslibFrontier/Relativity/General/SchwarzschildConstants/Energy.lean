/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.Basic
/-!

# Rest energy of a Schwarzschild black hole

## i. Overview

The energy increases linearly with the mass of the black hole.

## ii. Key results

- `SchwarzschildConstants.hasDerivAt_energy`

## iii. Table of contents

- A. Rest energy

## iv. References

* P. K. Townsend, Black Holes, equation (7.66), rest energy,
  https://arxiv.org/pdf/gr-qc/9707012#page=129. [ref: townsend1997_black_holes]

-/

@[expose] public section

namespace SchwarzschildConstants

variable (B : SchwarzschildConstants)

/-!

## A. Rest energy

-/

/-- The rest energy of a Schwarzschild black hole of mass `M`. -/
noncomputable def energy (M : ℝ) : ℝ := M * (B.speedOfLight : ℝ) ^ 2

lemma energy_def (M : ℝ) : B.energy M = M * (B.speedOfLight : ℝ) ^ 2 := rfl

/-- The mass derivative of the rest energy of a Schwarzschild black hole equals the square
of the speed of light. -/
lemma hasDerivAt_energy (M : ℝ) : HasDerivAt B.energy ((B.speedOfLight : ℝ) ^ 2) M := by
  rw [show B.energy = _ from funext B.energy_def]
  simpa using (hasDerivAt_id' M).mul_const ((B.speedOfLight : ℝ) ^ 2)

end SchwarzschildConstants
